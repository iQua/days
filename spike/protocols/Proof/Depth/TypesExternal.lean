module
public import Proof.DepthStore.Types
public import Proof.Ecn.Types
@[expose] public section

namespace RustDepth

/-- Both worklists use the same Rust slab and packet-kind declarations.
    Share their extracted representations to avoid duplicate instances. -/
abbrev packet_store.Slab := RustDepthStore.packet_store.Slab
abbrev image.PacketKind := RustEcn.image.PacketKind

end RustDepth
