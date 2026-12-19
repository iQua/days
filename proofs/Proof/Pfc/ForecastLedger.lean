import Proof.Pfc.ValidatedTable

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate

abbrev Packets (P : Type) := core.ops.function.FnMut P Unit (Option PacketDescriptor)

/-- A suffix of an issued TCP segment still in the ledger. It can be
resent starting at or after the cumulative acknowledgement. Inclusive
bounds allow either a whole segment or a partially acknowledged one. -/
def Suffix (pending : List PacketDescriptor) (status : GeneratorStatus)
    (tcp : TcpGenerator) (bytes : Nat) : Prop :=
  bytes = 0 ∨ ((status = .Scheduled ∨ status = .Blocked) ∧
    ∃ d ∈ pending, ∃ h, d.kind = .TcpData h ∧ h.sequence.val < tcp.next_sequence.val ∧
      h.sequence.val + d.size_bytes.val ≤ U64.max ∧
      max h.sequence.val tcp.highest_ack.val + bytes ≤ h.sequence.val + d.size_bytes.val)

variable {P : Type} {next : Packets P} {it : P} {out : U64}

private theorem ledger_scan (tcp : TcpGenerator) (pending : List PacketDescriptor)
    (enum : Enumerates next it pending) (initial : U64)
    (run : tcp_ledger_limit_loop next tcp.next_sequence tcp.highest_ack it initial = ok out) :
    initial.val ≤ out.val ∧
    ∀ d ∈ pending, ∀ h, d.kind = .TcpData h → h.sequence.val < tcp.next_sequence.val →
      h.sequence.val + d.size_bytes.val ≤ U64.max →
      h.sequence.val + d.size_bytes.val - max h.sequence.val tcp.highest_ack.val ≤ out.val := by
  induction pending generalizing it initial with
  | nil =>
    obtain ⟨_, empty⟩ := enum
    rw [tcp_ledger_limit_loop] at run
    simp only [empty, bind_ok, uncurry, ok.injEq] at run
    subst out
    simp
  | cons d tail ih =>
    obtain ⟨rest, head, more⟩ := enum
    rw [tcp_ledger_limit_loop] at run
    simp only [head, bind_ok, uncurry] at run
    suffices step : ∃ carry, tcp_ledger_limit_loop next tcp.next_sequence tcp.highest_ack rest
        carry = ok out ∧ initial.val ≤ carry.val ∧
        ∀ h, d.kind = .TcpData h → h.sequence.val < tcp.next_sequence.val →
          h.sequence.val + d.size_bytes.val ≤ U64.max →
          h.sequence.val + d.size_bytes.val - max h.sequence.val tcp.highest_ack.val ≤ carry.val by
      obtain ⟨carry, call, grows, lower⟩ := step
      obtain ⟨large, all⟩ := ih more carry call
      refine ⟨grows.trans large, ?_⟩
      intro packet member h eq issued valid
      rcases List.mem_cons.mp member with rfl | later
      · exact (lower h eq issued valid).trans large
      · exact all _ later h eq issued valid
    cases tag : d.kind <;> simp only [tag, lift, bind_ok] at run
    all_goals try exact ⟨initial, run, le_rfl, by simp⟩
    rename_i h
    have checked := U64.checked_add_bv_spec h.sequence d.size_bytes
    cases addition : U64.checked_add h.sequence d.size_bytes with
    | none =>
      rw [addition] at checked
      simp only [addition] at run
      exact ⟨initial, run, le_rfl, by simp; omega⟩
    | some finish =>
      rw [addition] at checked
      simp only [addition, UScalar.lt_equiv, gt_iff_lt] at run
      split at run
      · split at run
        · obtain ⟨suffix, cut, run⟩ := bound run
          have amount : suffix.val = finish.val - max h.sequence.val tcp.highest_ack.val := by
            obtain ⟨n, sub, eq, _⟩ := Protocols.success
              (U64.sub_spec (x := finish) (y := core.cmp.impls.OrdU64.max h.sequence tcp.highest_ack)
               (by rw [core.cmp.impls.OrdU64.max_val]; omega))
            rw [sub, ok.injEq] at cut
            subst n
            rwa [core.cmp.impls.OrdU64.max_val] at eq
          exact ⟨_, run, by rw [core.cmp.impls.OrdU64.max_val]; omega,
            by simp [core.cmp.impls.OrdU64.max_val]; omega⟩
        · exact ⟨initial, run, le_rfl, by simp; omega⟩
      · exact ⟨initial, run, le_rfl, by simp; omega⟩

/-- All outstanding suffixes are covered even when no fresh packet
remains. The packet inventory is the unfiltered group for this flow. -/
theorem ledger_covers {pending : List PacketDescriptor} {status : GeneratorStatus}
    {tcp : TcpGenerator} {bytes : Nat} (enum : Enumerates next it pending)
    (run : tcp_ledger_limit next status tcp it = ok out)
    (candidate : Suffix pending status tcp bytes) : bytes ≤ out.val := by
  rcases candidate with zero | ⟨state, d, member, h, tag, emitted, fits, size⟩
  · omega
  unfold tcp_ledger_limit at run
  rcases state with rfl | rfl <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift] at run
  all_goals
    obtain ⟨_, _, scan⟩ := bound run
    have result := (ledger_scan tcp pending enum _ scan).2 d member h tag emitted fits
    omega

end PfcControl.Validated.Forecast
