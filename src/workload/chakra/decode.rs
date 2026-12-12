//! The subset of the pinned Chakra ET wire schema used by Days.

use super::ChakraError;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Trace {
    pub metadata: Metadata,
    pub nodes: Vec<Node>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Metadata {
    pub version: String,
    pub attributes: Vec<Attribute>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Node {
    pub id: u64,
    pub name: String,
    pub node_type: u64,
    pub data_deps: Vec<u64>,
    pub ctrl_deps: Vec<u64>,
    pub start_time_micros: u64,
    pub duration_micros: u64,
    pub attributes: Vec<Attribute>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Attribute {
    pub name: String,
    pub value: Option<AttributeValue>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AttributeValue {
    Int64(i64),
    Bool(bool),
    BoolList(Box<[bool]>),
    String(String),
}

/// Decode one raw rank file with a header followed by zero or more node records.
pub fn decode_et(bytes: &[u8]) -> Result<Trace, ChakraError> {
    let mut wire = Wire(bytes);
    let metadata = wire
        .bytes()
        .and_then(decode_metadata)
        .map_err(|error| invalid_record(0, error))?;
    let mut nodes = Vec::new();
    while !wire.0.is_empty() {
        let offset = bytes.len() - wire.0.len();
        nodes.push(
            wire.bytes()
                .and_then(decode_node)
                .map_err(|error| invalid_record(offset, error))?,
        );
    }
    Ok(Trace { metadata, nodes })
}

fn invalid_record(offset: usize, message: &str) -> ChakraError {
    ChakraError::new(
        "InvalidChakraEt",
        format!("record at offset {offset}: {message}"),
    )
}

type WireResult<T> = Result<T, &'static str>;

const VARINT: u8 = 0;
const FIXED64: u8 = 1;
const BYTES: u8 = 2;
const FIXED32: u8 = 5;

/// A bounded cursor into a file, record, or packed field. Lengths only borrow existing bytes.
struct Wire<'a>(&'a [u8]);

impl<'a> Wire<'a> {
    fn take(&mut self, length: usize) -> WireResult<&'a [u8]> {
        let (field, remaining) = self
            .0
            .split_at_checked(length)
            .ok_or("truncated field or record")?;
        self.0 = remaining;
        Ok(field)
    }

    fn varint(&mut self) -> WireResult<u64> {
        let mut result = 0;
        for shift in (0..=63).step_by(7) {
            let (&byte, remaining) = self.0.split_first().ok_or("truncated varint")?;
            self.0 = remaining;
            if shift == 63 && byte > 1 {
                return Err("varint exceeds uint64");
            }
            result |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(result);
            }
        }
        Err("varint exceeds uint64")
    }

    fn bytes(&mut self) -> WireResult<&'a [u8]> {
        let length = u32::try_from(self.varint()?).map_err(|_| "length exceeds uint32")?;
        self.take(length as usize)
    }

    fn tag(&mut self) -> WireResult<Option<(u32, u8)>> {
        if self.0.is_empty() {
            return Ok(None);
        }
        let key = u32::try_from(self.varint()?).map_err(|_| "field tag exceeds uint32")?;
        let field = key >> 3;
        if field == 0 {
            return Err("zero protobuf field number");
        }
        Ok(Some((field, (key & 7) as u8)))
    }

    fn scalar(&mut self, kind: u8) -> WireResult<u64> {
        expect_kind(kind, VARINT)?;
        self.varint()
    }

    fn message(&mut self, kind: u8) -> WireResult<&'a [u8]> {
        expect_kind(kind, BYTES)?;
        self.bytes()
    }

    fn string(&mut self, kind: u8) -> WireResult<String> {
        str::from_utf8(self.message(kind)?)
            .map(str::to_owned)
            .map_err(|_| "invalid UTF-8 in protobuf string")
    }

    fn repeated_varints(&mut self, kind: u8, mut push: impl FnMut(u64)) -> WireResult<()> {
        if kind == BYTES {
            let mut packed = Wire(self.bytes()?);
            while !packed.0.is_empty() {
                push(packed.varint()?);
            }
        } else {
            push(self.scalar(kind)?);
        }
        Ok(())
    }

    fn skip(&mut self, kind: u8) -> WireResult<()> {
        match kind {
            VARINT => {
                self.varint()?;
            }
            FIXED64 => {
                self.take(8)?;
            }
            BYTES => {
                self.bytes()?;
            }
            FIXED32 => {
                self.take(4)?;
            }
            _ => return Err("unsupported protobuf wire type"),
        }
        Ok(())
    }
}

fn expect_kind(actual: u8, expected: u8) -> WireResult<()> {
    if actual != expected {
        return Err("unexpected protobuf wire type for field");
    }
    Ok(())
}

fn decode_metadata(bytes: &[u8]) -> WireResult<Metadata> {
    let mut wire = Wire(bytes);
    let mut metadata = Metadata::default();
    while let Some((field, kind)) = wire.tag()? {
        match field {
            1 => metadata.version = wire.string(kind)?,
            2 => metadata
                .attributes
                .push(decode_attribute(wire.message(kind)?)?),
            _ => wire.skip(kind)?,
        }
    }
    Ok(metadata)
}

fn decode_node(bytes: &[u8]) -> WireResult<Node> {
    let mut wire = Wire(bytes);
    let mut node = Node::default();
    while let Some((field, kind)) = wire.tag()? {
        match field {
            1 => node.id = wire.scalar(kind)?,
            2 => node.name = wire.string(kind)?,
            3 => node.node_type = wire.scalar(kind)?,
            4 => wire.repeated_varints(kind, |id| node.ctrl_deps.push(id))?,
            5 => wire.repeated_varints(kind, |id| node.data_deps.push(id))?,
            6 => node.start_time_micros = wire.scalar(kind)?,
            7 => node.duration_micros = wire.scalar(kind)?,
            10 => node.attributes.push(decode_attribute(wire.message(kind)?)?),
            _ => wire.skip(kind)?,
        }
    }
    Ok(node)
}

fn decode_attribute(bytes: &[u8]) -> WireResult<Attribute> {
    let mut wire = Wire(bytes);
    let mut attribute = Attribute::default();
    // Repeated messages in the same oneof member merge. Accumulate their values
    // until another member is selected, then box once to keep Attribute compact.
    let mut bool_list = None;
    while let Some((field, kind)) = wire.tag()? {
        attribute.value = match (field, kind) {
            (1, _) => {
                attribute.name = wire.string(kind)?;
                continue;
            }
            (9, VARINT) => Some(AttributeValue::Int64(wire.varint()? as i64)),
            (27, VARINT) => Some(AttributeValue::Bool(wire.varint()? != 0)),
            (28, BYTES) => {
                let values = bool_list.get_or_insert_with(Vec::new);
                let mut list = Wire(wire.bytes()?);
                while let Some((field, kind)) = list.tag()? {
                    if field == 1 {
                        list.repeated_varints(kind, |value| values.push(value != 0))?;
                    } else {
                        list.skip(kind)?;
                    }
                }
                continue;
            }
            (29, BYTES) => Some(AttributeValue::String(wire.string(kind)?)),
            (3 | 21 | 25, FIXED64)
            | (5 | 19 | 23, FIXED32)
            | (7 | 11 | 13 | 15 | 17, VARINT)
            | (4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 30 | 31 | 32, BYTES) => {
                // An unmodeled member selects the oneof only with its schema wire type.
                wire.skip(kind)?;
                None
            }
            _ => {
                wire.skip(kind)?;
                continue;
            }
        };
        bool_list = None;
    }
    if let Some(values) = bool_list {
        attribute.value = Some(AttributeValue::BoolList(values.into_boxed_slice()));
    }
    Ok(attribute)
}
