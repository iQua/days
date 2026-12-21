//! Admission shared by hierarchical AllReduce lowering and image validation.
//! One row is one participating server, one column a fixed physical rail.
#![allow(clippy::manual_is_multiple_of)]

/// Exchanges per rank per phase. Establish the shape before multiplying by
/// the step count. The product fits u64, twice the product need not.
pub fn steps(n: u64, g: u32, s: u32, total: u64) -> Option<u32> {
    if g == 0 || s == 0 || n > u32::MAX as u64 || n != g as u64 * s as u64 {
        return None;
    }
    let m = (g - 1) + (s - 1);
    if total == 0 || total % n != 0 || n * m as u64 > u32::MAX as u64 / 2 {
        return None;
    }
    Some(m)
}

/// The two widths established by placement, carried without a new image field.
pub fn channel(stride: u32, g: u32) -> u32 {
    stride * 65536 + g
}

fn cell(stride: u32, r: usize, host: u64, previous: u64, first: u64, column: u64) -> bool {
    let width = stride as u64;
    (r == 0 || previous < host) && host / width == first / width && host % width == column % width
}

/// The caller checks the rank count. Every row must select the same rails
/// as the first row and stay on one server. Strict order makes ranks unique.
pub fn placed(hosts: &[u64], g: u32, stride: u32) -> bool {
    if g == 0 || g > stride || stride >= 65536 {
        return false;
    }
    let mut r = 0;
    while r < hosts.len() {
        let lane = r % g as usize;
        let prev = if r == 0 { 0 } else { r - 1 };
        if !cell(
            stride,
            r,
            hosts[r],
            hosts[prev],
            hosts[r - lane],
            hosts[lane],
        ) {
            return false;
        }
        r += 1;
    }
    true
}
