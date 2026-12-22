import Proof.Dispatch.TcpInside

/-! # Hosts without a TCP sender

A run with per-packet spraying is proved for images without a TCP sender. Then a TCP
timeout finds no timer that is due, and no TCP acknowledgment arrives with success. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- No flow of the host is a TCP flow. -/
def NoTcp (h : image.HostState) : Prop := ∀ g ∈ h.generators.val, ∀ t, g.kind ≠ .Tcp t

/-- The run keeps the kinds of the senders, so a host stays without a TCP sender. -/
theorem NoTcp.still {net : image.SimulationImage} {x : Rust} (still : Still net x)
    (plain : ∀ s ∈ net.host_states.val, NoTcp s) {i : Nat} {h : image.HostState}
    (hostAt : (states x.hosts)[i]? = some h) : NoTcp h := by
  intro g mem t tcp
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
  have row : (senders x)[i]? = some h.generators.val := by
    rw [senders, List.getElem?_map, hostAt]; rfl
  obtain ⟨s, inside, g₀, member, same, _⟩ := Edges.source still row at'
  obtain ⟨t₀, tcp₀, _⟩ := TcpCounts.same_total same tcp
  exact plain s inside g₀ member t₀ tcp₀

end DispatchProof.HostArm
