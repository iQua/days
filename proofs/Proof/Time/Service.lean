import Proof.Time.Path
import Proof.Time.Obligations

namespace ServiceProof

open Aeneas Aeneas.Std Result RustTime.event EventProof TimeProof

/-- Inputs after the selection and descriptor lookups. The sequence and
    buffer are those after an optional earlier control frame. -/
structure Service where
  parent : Event
  link : Hop
  payload : U64
  target : U64
  bytes : U64
  seq : U64
  hop : Nat
  marked : Bool

def Service.start (s : Service) := s.parent.key.time_ns

def Service.done (s : Service) (d : U64) : Recorded :=
  ⟨⟨⟨d, 1#u16, s.parent.target, s.seq⟩, s.parent.target, .TxComplete, s.payload⟩, some s.hop, false⟩

def Service.arrival (s : Service) (a next : U64) : Recorded :=
  ⟨⟨⟨a, 0#u16, s.parent.target, next⟩, s.target, .RemoteArrival, s.payload⟩, some s.hop, s.marked⟩

def Service.pair (s : Service) (d a next : U64) := [s.done d, s.arrival a next]

/-- The successful service suffix in host_tx_ready, switch_tx_ready and
    switch_credit_tx_ready. The lookups, selection, packet mutation and
    any preceding control emission are outside this composition. -/
def Sent (s : Service) (before : Children) (d a next last : U64) (out : Children) : Prop :=
  s.link.arrival_time_ns s.start s.bytes = ok (.Ok a) ∧
  U64.checked_sub a s.link.propagation_ns = some d ∧
  Batch s.parent s.seq before (s.pair d a next) last out

theorem pair_keys (s : Service) (d a next : U64) (phase : s.parent.key.phase.val = 2) :
    Keys s.parent s.seq.val (s.pair d a next) ↔
      s.start.val < d.val ∧ s.start.val < a.val ∧ next.val = s.seq.val + 1 := by
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  simp only [Keys, Service.pair, Service.done, Service.arrival, Service.start, KeyAt, lt,
    DaysExecutor.EventKey.lexLT, kind, DaysExecutor.eventPhase, key, phase,
    show (1#u16).val = 1 from rfl, show (0#u16).val = 0 from rfl]
  simp [and_comm]

theorem pair_iff (s : Service) (before : Children) (d a : U64)
    (phase : s.parent.key.phase.val = 2) :
    (∃ next last out, Batch s.parent s.seq before (s.pair d a next) last out) ↔
      s.seq.val + 2 ≤ U64.max ∧ before.val.length + 2 ≤ Usize.max ∧
        s.start.val < d.val ∧ s.start.val < a.val := by
  simp only [batch_iff, pair_keys _ _ _ _ phase, show ∀ n, (s.pair d a n).length = 2 from fun _ => rfl]
  constructor
  · rintro ⟨_, room, space, first, second, _⟩
    exact ⟨room, space, first, second⟩
  · rintro ⟨room, space, first, second⟩
    obtain ⟨next, eq⟩ := word (n := s.seq.val + 1) (by omega)
    exact ⟨next, room, space, first, second, eq⟩

theorem time_order (s : Service) (d a : U64)
    (run : s.link.arrival_time_ns s.start s.bytes = ok (.Ok a))
    (sub : U64.checked_sub a s.link.propagation_ns = some d) :
    d.val = s.start.val + DaysExecutor.serializationTimeNs s.bytes.val s.link.rate_bps.val ∧
      a.val = d.val + s.link.propagation_ns.val ∧
      (s.start.val < d.val ∧ s.start.val < a.val ↔ 0 < s.bytes.val) := by
  obtain ⟨depart, sub', due, remote⟩ := departure_refines _ _ _ _ run
  have := Option.some.inj (sub.symm.trans sub')
  subst depart
  refine ⟨due, remote, ?_⟩
  have rate := ((arrival_iff _ _ _ _).mp run).1
  have zero := ceil_le (8 * s.bytes.val * 1000000000) _ 0 rate
  rw [Nat.zero_mul] at zero
  unfold DaysExecutor.serializationTimeNs at due
  omega

/-- A canonical TxReady has phase 2. A zero-byte packet cannot advance
    its completion key, even when propagation takes positive time. -/
theorem sent_iff (s : Service) (before : Children) (phase : s.parent.key.phase.val = 2) :
    (∃ d a next last out, Sent s before d a next last out) ↔
      0 < s.link.rate_bps.val ∧ 0 < s.bytes.val ∧
      s.start.val + DaysExecutor.linkDelayNs (link s.link) s.bytes.val ≤ U64.max ∧
      s.seq.val + 2 ≤ U64.max ∧ before.val.length + 2 ≤ Usize.max := by
  constructor
  · rintro ⟨d, a, next, last, out, run, sub, batch⟩
    obtain ⟨rate, eq⟩ := (arrival_iff _ _ _ _).mp run
    obtain ⟨room, space, order⟩ := (pair_iff s before d a phase).mp ⟨next, last, out, batch⟩
    exact ⟨rate, (time_order _ _ _ run sub).2.2.mp order,
      by rw [← eq, U64.max_eq]; exact U64.le_max _, room, space⟩
  · rintro ⟨rate, size, bound, room, space⟩
    obtain ⟨a, eq⟩ := word bound
    have run := (arrival_iff _ _ _ _).mpr ⟨rate, eq⟩
    obtain ⟨d, sub, _, _⟩ := departure_refines _ _ _ _ run
    obtain ⟨next, last, out, batch⟩ := (pair_iff s before d a phase).mpr
      ⟨room, space, (time_order _ _ _ run sub).2.2.mpr size⟩
    exact ⟨d, a, next, last, out, run, sub, batch⟩

variable {s : Service} {before out : Children} {d a next last : U64}

theorem sent_result (sent : Sent s before d a next last out) :
    d.val = s.start.val + DaysExecutor.serializationTimeNs s.bytes.val s.link.rate_bps.val ∧
    a.val = d.val + s.link.propagation_ns.val ∧ next.val = s.seq.val + 1 ∧
    last.val = s.seq.val + 2 ∧ out.val = before.val ++ [(s.done d).event, (s.arrival a next).event] := by
  obtain ⟨due, atTarget, _⟩ := time_order s d a sent.1 sent.2.1
  obtain ⟨keys, count, appended⟩ := batch_result sent.2.2
  exact ⟨due, atTarget, keys.2.1.2.1, count, appended⟩

theorem sent_unique {d' a' next' last' : U64} {out' : Children}
    (left : Sent s before d a next last out) (right : Sent s before d' a' next' last' out') :
    d = d' ∧ a = a' ∧ next = next' ∧ last = last' ∧ out = out' := by
  obtain ⟨due, dest, inc, count, appended⟩ := sent_result left
  obtain ⟨due', dest', inc', count', appended'⟩ := sent_result right
  have hd := (UScalar.eq_equiv _ _).mpr (due.trans due'.symm)
  have hn := (UScalar.eq_equiv _ _).mpr (inc.trans inc'.symm)
  subst d' next'
  have ha := (UScalar.eq_equiv _ _).mpr (dest.trans dest'.symm)
  subst a'
  exact ⟨rfl, rfl, rfl, (UScalar.eq_equiv _ _).mpr (count.trans count'.symm),
    alloc.vec.Vec.ext _ _ (appended.trans appended'.symm)⟩

end ServiceProof
