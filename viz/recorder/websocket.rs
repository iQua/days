//! One-way, uncompressed RFC 6455 replay on loopback.

use std::io::{self, Read, Write};
use std::net::TcpStream;

pub fn upgrade(stream: &mut TcpStream) -> io::Result<()> {
    let response = handshake(&mut *stream)?;
    stream.write_all(response.as_bytes())
}

fn handshake(mut stream: impl Read) -> io::Result<String> {
    let bad = || io::Error::new(io::ErrorKind::InvalidData, "invalid WebSocket upgrade");
    let mut buf = [0; 8192];
    let mut n = 0;
    while !buf[..n].ends_with(b"\r\n\r\n") {
        if n == buf.len() {
            return Err(bad());
        }
        let count = stream.read(&mut buf[n..])?;
        if count == 0 {
            return Err(bad());
        }
        n += count;
    }
    let mut lines = std::str::from_utf8(&buf[..n - 4])
        .map_err(|_| bad())?
        .split("\r\n");
    let path = lines
        .next()
        .and_then(|s| s.strip_prefix("GET /"))
        .and_then(|s| s.strip_suffix(" HTTP/1.1"))
        .ok_or_else(bad)?;
    if !path.bytes().all(|b| b.is_ascii_graphic()) {
        return Err(bad());
    }
    let (mut host, mut upgrade, mut connection, mut version) = (false, false, false, false);
    let mut key = None;
    for line in lines {
        let (name, value) = line.split_once(':').ok_or_else(bad)?;
        if name.is_empty()
            || name.bytes().any(|b| !b.is_ascii_graphic())
            || value.bytes().any(|b| b.is_ascii_control() && b != b'\t')
        {
            return Err(bad());
        }
        let value = value.trim_ascii();
        let contains = |token| {
            value
                .split(',')
                .any(|s| s.trim_ascii().eq_ignore_ascii_case(token))
        };
        match name.to_ascii_lowercase().as_str() {
            "upgrade" => upgrade |= contains("websocket"),
            "connection" => connection |= contains("upgrade"),
            "host" if !host && !value.is_empty() => host = true,
            "sec-websocket-version" if !version && value == "13" => version = true,
            "sec-websocket-key" if key.is_none() => key = Some(value.as_bytes()),
            "host" | "sec-websocket-version" | "sec-websocket-key" | "transfer-encoding" => {
                return Err(bad());
            }
            "content-length" if value != "0" => return Err(bad()),
            _ => (),
        }
    }
    let key = key.ok_or_else(bad)?;
    // A canonical Base64 nonce of 16 bytes has 22 digits and two padding bytes.
    if !(host && upgrade && connection && version)
        || key.len() != 24
        || !key.ends_with(b"==")
        || !b"AQgw".contains(&key[21])
        || !key[..21].iter().all(|b| BASE64.contains(b))
    {
        return Err(bad());
    }
    Ok(format!(
        "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n\
        Connection: Upgrade\r\nSec-WebSocket-Accept: {}\r\n\r\n",
        accept(key)
    ))
}

const BASE64: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

// RFC 6455 §4.2.2. The 24-byte key and 36-byte GUID always fill exactly two
// SHA-1 blocks with padding. This challenge response provides no authentication.
fn accept(key: &[u8]) -> String {
    let mut input = [0u8; 128];
    input[..24].copy_from_slice(key);
    input[24..60].copy_from_slice(b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11");
    input[60] = 0x80;
    input[120..].copy_from_slice(&(60u64 * 8).to_be_bytes());
    let mut state = [
        0x67452301u32,
        0xefcdab89,
        0x98badcfe,
        0x10325476,
        0xc3d2e1f0,
    ];
    for block in input.as_chunks::<64>().0 {
        let mut words = [0u32; 80];
        for (w, bytes) in words.iter_mut().zip(block.as_chunks::<4>().0) {
            *w = u32::from_be_bytes(*bytes);
        }
        for i in 16..80 {
            words[i] = (words[i - 3] ^ words[i - 8] ^ words[i - 14] ^ words[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = state;
        for (i, w) in words.into_iter().enumerate() {
            let (f, k) = match i {
                0..20 => ((b & c) | (!b & d), 0x5a827999),
                20..40 => (b ^ c ^ d, 0x6ed9eba1),
                40..60 => ((b & c) | (b & d) | (c & d), 0x8f1bbcdc),
                _ => (b ^ c ^ d, 0xca62c1d6),
            };
            let next = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(w);
            [a, b, c, d, e] = [next, a, b.rotate_left(30), c, d];
        }
        for (h, v) in state.iter_mut().zip([a, b, c, d, e]) {
            *h = h.wrapping_add(v);
        }
    }
    let mut digest = [0; 21]; // Pad the 20-byte digest to a multiple of three.
    for (bytes, h) in digest.as_chunks_mut::<4>().0.iter_mut().zip(state) {
        *bytes = h.to_be_bytes();
    }
    let mut encoded = String::with_capacity(28);
    for &[a, b, c] in digest.as_chunks::<3>().0 {
        let word = u32::from_be_bytes([0, a, b, c]);
        for shift in [18, 12, 6, 0] {
            encoded.push(BASE64[((word >> shift) & 63) as usize] as char);
        }
    }
    encoded.pop();
    encoded.push('=');
    encoded
}

pub fn binary(stream: &mut impl Write, data: &[u8]) -> io::Result<()> {
    match data.len() {
        n @ 0..=125 => stream.write_all(&[0x82, n as u8])?,
        n @ 126..=65535 => {
            let [hi, lo] = (n as u16).to_be_bytes();
            stream.write_all(&[0x82, 126, hi, lo])?;
        }
        n => {
            let mut header = [0x82, 127, 0, 0, 0, 0, 0, 0, 0, 0];
            header[2..].copy_from_slice(&(n as u64).to_be_bytes());
            stream.write_all(&header)?;
        }
    }
    stream.write_all(data)
}

pub fn close(stream: &mut impl Write) -> io::Result<()> {
    stream.write_all(&[0x88, 2, 0x03, 0xe8]) // Normal closure (1000).
}

#[cfg(test)]
mod tests {
    use super::*;

    const REQUEST: &str = "GET /demo HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: WebSocket\r\n\
        connection: keep-alive, Upgrade\r\nSec-WebSocket-Version: 13\r\n\
        Sec-WebSocket-Extensions: permessage-deflate\r\n\
        Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n";

    #[test]
    fn rfc6455_accepts_a_split_request_without_negotiating_extensions() {
        let (a, b) = REQUEST.as_bytes().split_at(11);
        assert_eq!(
            handshake(a.chain(b)).unwrap(),
            "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n\
             Connection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n"
        );
    }

    #[test]
    fn refuses_malformed_or_unbounded_requests() {
        for (old, new) in [
            ("GET", "POST"),
            ("HTTP/1.1", "HTTP/1.0"),
            ("Host:", "Other:"),
            ("WebSocket\r", "other\r"),
            (", Upgrade", ", other"),
            ("Version: 13", "Version: 12"),
            ("ZQ==", "ZQ=!"),
            (
                "Sec-WebSocket-Key:",
                "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Key:",
            ),
            ("\r\n\r\n", "\r\n"),
        ] {
            assert!(
                handshake(REQUEST.replace(old, new).as_bytes()).is_err(),
                "{old}"
            );
        }
        assert!(handshake(io::repeat(b'x')).is_err());
    }

    #[test]
    fn unmasked_binary_frame_boundaries_and_normal_close() {
        for (size, header) in [
            (0, &[0x82, 0][..]),
            (125, &[0x82, 125]),
            (126, &[0x82, 126, 0, 126]),
            (65535, &[0x82, 126, 255, 255]),
            (65536, &[0x82, 127, 0, 0, 0, 0, 0, 1, 0, 0]),
        ] {
            let mut out = Vec::new();
            let data = vec![42; size];
            binary(&mut out, &data).unwrap();
            close(&mut out).unwrap();
            assert_eq!(out, [header, &data, &[0x88, 2, 3, 232]].concat());
        }
    }
}
