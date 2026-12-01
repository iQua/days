//! Chakra execution traces on the Days rail fabric.

mod decode;
mod lower;
mod scenario;

pub use decode::{Attribute, AttributeValue, Metadata, Node, Trace, decode_et};
pub use lower::lower;
pub use scenario::{PreparedScenario, prepare};

/// A malformed or unsupported Chakra input, with a stable diagnostic name.
#[derive(Debug, thiserror::Error)]
#[error("{kind}: {message}")]
pub struct ChakraError {
    kind: &'static str,
    message: String,
}

impl ChakraError {
    fn new(kind: &'static str, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }

    fn at_path(mut self, path: &std::path::Path) -> Self {
        self.message = format!("{}: {}", path.display(), self.message);
        self
    }
}
