module
public import Aeneas
@[expose] public section

namespace RustRoceInit

/- Retain a diagnostic string for IO and TOML errors. These types occur
   only as payloads in unrelated CompileError and TopologyError variants.
   No extracted function constructs or inspects either kind of payload. -/
abbrev core.io.error.Error := String
abbrev toml.de.error.Error := String

end RustRoceInit
