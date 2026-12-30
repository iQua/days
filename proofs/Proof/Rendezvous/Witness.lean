import Proof.Rendezvous.Timing

/-! Four hand-built messages for the unit test `rendezvous::tests::witness`. They meet the
premises of `lower` in isolation. They do not form an admitted collective declaration. -/

namespace RendezvousWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec RendezvousProof

/-- Ranks 0 and 1 send in turn over the network; ranks 1 and 2 share a server. What a message waits
for is in `acked` and `delivered`. -/
def ring : Exchange where
  stages := [⟨⟨.sendRecv, 0, 0, 0⟩, 1, 0, 5, .entry⟩, ⟨⟨.sendRecv, 0, 1, 0⟩, 0, 0, 3, .entry⟩,
    ⟨⟨.sendRecv, 0, 0, 1⟩, 1, 0, 2, .entry⟩, ⟨⟨.sendRecv, 0, 1, 1⟩, 2, 0, 9, .entry⟩]
  crosses a b := decide (a + b = 1)
  entry i := decide (i < 1)
  acked i := if i = 2 then [0] else []
  delivered i := if i = 1 ∨ i = 3 then [0] else if i = 2 then [1] else []

/-- Two slots of two bytes and a consumption of seven nanoseconds. -/
def config : RConfig := ⟨2#u32, 2#u64, 64#u64, none, 7#u64⟩

def vec (l : List U32) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from l h

def messages : Slice RMessage := Slice.from
  [⟨0#u32, 0#u32, 1#u32, 5#u64, true, true, vec [], vec []⟩,
   ⟨0#u32, 1#u32, 0#u32, 3#u64, true, false, vec [], vec [0#u32]⟩,
   ⟨0#u32, 0#u32, 1#u32, 2#u64, true, false, vec [0#u32], vec [1#u32]⟩,
   ⟨0#u32, 1#u32, 2#u32, 9#u64, false, false, vec [], vec [0#u32]⟩] (by scalar_tac)

/-- A table as a list of its entries. -/
abbrev Entries := List ((U32 × U32 × U32) × U32)

def entries : scenario.compile.rendezvous.Numbers Entries where
  get n k := ok (n.lookup k)
  put n k v := ok ((k, v) :: n)

theorem table : Table entries (fun n k => n.lookup k) where
  get _ _ := rfl
  put n k v := ⟨_, rfl, fun q => by
    simp only [List.lookup_cons]
    by_cases h : q = k
    · simp [h]
    · have : (q == k) = false := by simpa using h
      simp [h, this]⟩

theorem valid : (configOf config).valid = true := by decide

theorem linked : Linked ring where
  known := by decide
  few := by
    intro i h
    have small : (ring.acked i).length + (ring.delivered i).length ≤ 2 := by
      revert i; decide
    have e : maxSlots = 32 := rfl
    have big : 4294967295 ≤ Usize.max := by scalar_tac
    rw [e]; omega

theorem forward : Forward ring := by
  intro k hk n hn p hp m
  have all : ∀ k < ring.lines.length, ∀ n < (ring.sizes k).length, ∀ p ∈ ring.acked (ring.global k n),
      ∀ q ∈ ring.place p, q.1 = k → q.2 < n := by decide
  exact fun e => all k hk n hn p hp (k, m) e rfl

theorem described : Describes ring messages.val where
  length := rfl
  message := by
    intro i h h'
    have : i < 4 := h'
    match i, this with
    | 0, _ | 1, _ | 2, _ | 3, _ => refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The stages in the order of the specification. -/
theorem stages : (ring.outs (configOf config)).map (fun o => (o.atom, o.message, o.bytes)) =
    [(.message 3, 3, 9),
     (.chunk 0 (.cts 0), 0, 64), (.chunk 0 (.cts 1), 0, 64), (.chunk 0 (.cts 2), 0, 64),
     (.chunk 0 (.cts 3), 2, 64),
     (.chunk 0 (.data 0), 0, 2), (.chunk 0 (.data 1), 0, 2), (.chunk 0 (.data 2), 0, 1),
     (.chunk 0 (.data 3), 2, 2),
     (.chunk 0 (.copy 0), 0, 0), (.chunk 0 (.copy 1), 0, 0), (.chunk 0 (.copy 2), 0, 0),
     (.chunk 0 (.copy 3), 2, 0),
     (.chunk 1 (.cts 0), 1, 64), (.chunk 1 (.cts 1), 1, 64),
     (.chunk 1 (.data 0), 1, 2), (.chunk 1 (.data 1), 1, 1),
     (.chunk 1 (.copy 0), 1, 0), (.chunk 1 (.copy 1), 1, 0)] := by decide

/-- The last chunk from rank 0 waits for the acknowledgement of the message before it, chunks 1
and 2, for the delay after the last chunk from rank 1, and for its CTS. -/
theorem last_chunk : let o := ring.task (configOf config) 0 (.data 3)
    (o.own = [.chunk 0 (.data 0), .chunk 0 (.data 1), .chunk 0 (.data 1), .chunk 0 (.data 2),
      .chunk 1 (.copy 1)]) ∧
      o.incoming = [.chunk 0 (.cts 2), .chunk 0 (.cts 3)] ∧ o.entry = true := by decide

/-- `lower` accepts the collective, returns these stages, and a run that keeps the waits it
returns is one that keeps the waits of the specification. -/
theorem lowers : ∃ p v n, scenario.compile.rendezvous.lower entries config messages [] =
      ok (.Ok (p, v), n) ∧ Planned (configOf config) ring p ∧
      List.Forall₂ (Same (configOf config) ring) v.val (ring.outs (configOf config)) ∧
      ∀ r : Run, r.Keeps (lowered v.val) ↔ r.Keeps (specified (ring.outs (configOf config))) := by
  obtain ⟨r, n, run, result⟩ := lower_refines entries _ table config valid ring linked messages
    described (by decide) [] (fun _ => rfl)
  match r, run, result with
  | .Ok (p, v), run, ⟨_, _, plan, same⟩ =>
    exact ⟨p, v, n, run, plan, same, lower_keeps valid linked forward same⟩
  | .Err .Local, _, h =>
    have : (ring.stages.any fun s => ring.crosses s.pos.rank s.target) = true := by decide
    exact absurd (this.symm.trans h) (by decide)
  | .Err .Count, _, h =>
    have : ¬ 2 ^ 32 ≤ flowCount (configOf config) ring.crosses ring.stages := by decide
    exact absurd h this
  | .Err .Bytes, _, h =>
    have small : ∀ o ∈ ring.outs (configOf config), ¬ 2 ^ 64 ≤ demand (configOf config) ring o := by
      decide
    obtain ⟨o, ho, more⟩ := h
    exact absurd more (small o ho)

end RendezvousWitness
