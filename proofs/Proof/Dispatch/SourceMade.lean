import Proof.Dispatch.PairMade
import Proof.Dispatch.Facts
import Proof.Source.Constant

/-! # What a tick of a rate or DCQCN source makes and keeps

A tick may send the packet of its token. It leaves the token for the next tick, or makes
the packet of the next one, or ends. `Successor` names the three cases, for both sources.
`rate_step` and `dcqcn_step` also say what the run needs of the sender. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime Sizes PairTick
open Completion

/-- What follows a tick with the packet `d`: `next` is the next tick, `fresh` a new packet
    for it, and `terminal` says that `d` ends unsent. -/
inductive Successor (node : event.NodeId) (count next seq : U64) (d : image.PacketDescriptor) :
    Bool → Option (event.PayloadId × U64) → Option image.PacketDescriptor → Bool → Prop
  | sent {f : image.PacketDescriptor} {id : event.PayloadId} {time : U64} (is : f.id = id)
      (named : event.PayloadId.from_node_sequence node count next = ok (some id)) (more : seq.val = next.val + 1) (flow : f.flow = d.flow) (data : f.kind = .Data) (plain : f.ecn_marked = false) :
      Successor node count next seq d true (some (id, time)) (some f) false
  | waits {time : U64} (same : seq = next) : Successor node count next seq d false (some (d.id, time)) none false
  | ends {emitted : Bool} (same : seq = next) : Successor node count next seq d emitted none none (!emitted)

section
attribute [local irreducible] U64.checked_add

private theorem counted {node : event.NodeId} {count next next' : U64} {id : event.PayloadId}
    {o o' : Option _} {r : core.result.Result event.PayloadId scalar.ExecutionError}
    {r' : core.result.Result U64 scalar.ExecutionError} {e e' : scalar.ExecutionError}
    (alloc : scalar.allocate_payload_id node count next = ok o) (named : core.option.Option.ok_or o e = ok r)
    (one : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue id))
    (grown : lift (U64.checked_add next 1#u64) = ok o') (room : core.option.Option.ok_or o' e' = ok r')
    (two : core.result.Result.Insts.CoreOpsTry.branch r' = ok (.Continue next')) :
    event.PayloadId.from_node_sequence node count next = ok (some id) ∧ next'.val = next.val + 1 := by
  cases present one named
  cases present two room
  exact ⟨alloc, plus (Completion.same grown)⟩

theorem successor_follows {node : event.NodeId} {count stop next : U64} {a : event.Event} {d : image.PacketDescriptor}
    {g : image.FlowGeneratorState} {r : image.RateGenerator} {scale tick : U128} {emitted : Bool} :
    Holds (scalar.source.successor node count stop a d g r scale tick emitted next) fun res =>
      ∀ s, res.1 = .Ok s → Successor node count next res.2.2 d emitted s.next s.fresh s.terminal ∧
        ∃ e, res.2.1 = { g with next_emission := e } := by
  unfold scalar.source.successor
  unwind
  all_goals intro s eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨.ends rfl, _, rfl⟩)
    | (cases eq; subst_vars; exact ⟨.waits rfl, _, rfl⟩)
    | skip
  · cases eq
    have both := counted ‹scalar.allocate_payload_id _ _ _ = _› ‹_› ‹_› ‹lift (U64.checked_add _ _) = _› ‹_› ‹_›
    obtain rfl : emitted = true := ‹_›
    exact ⟨.sent rfl both.1 both.2 rfl rfl rfl, _, rfl⟩
  · cases eq
    obtain rfl : emitted = false := by simpa using ‹¬emitted = true›
    exact ⟨.waits rfl, _, rfl⟩

private theorem grew {a b v : U64} {o : Option U64} {e : scalar.ExecutionError} {r : core.result.Result U64 scalar.ExecutionError}
    (add : lift (U64.checked_add a b) = ok o) (room : core.option.Option.ok_or o e = ok r)
    (one : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : v.val = a.val + b.val := by
  cases present one room
  exact plus (Completion.same add)

theorem count_counts {node : event.NodeId} {g : image.FlowGeneratorState} {size sourced : U64} :
    Holds (scalar.source.count node g size sourced) fun res => res.1 = .Ok () →
      ∃ p b, res.2.1 = { g with packets_emitted := p, bytes_emitted := b } ∧ b.val = g.bytes_emitted.val + size.val := by
  unfold scalar.source.count
  unwind
  all_goals intro eq
  all_goals first
    | (simp at eq; done)
    | exact ⟨_, _, rfl, grew ‹lift (U64.checked_add g.bytes_emitted _) = _› ‹_› ‹_›⟩

theorem count_keeps {node : event.NodeId} {g : image.FlowGeneratorState} {size sourced : U64} {res}
    (run : scalar.source.count node g size sourced = ok res) (one : res.1 = .Ok ()) :
    res.2.1.kind = g.kind ∧ res.2.1.flow = g.flow ∧ res.2.1.next_emission = g.next_emission ∧
      res.2.1.bytes_emitted.val = g.bytes_emitted.val + size.val := by
  obtain ⟨_, _, eq, bytes⟩ := count_counts _ run one
  rw [eq]; exact ⟨rfl, rfl, rfl, bytes⟩

end

/-- A tick sends one whole packet, or all that is left. -/
theorem Edge.step {size total n p : Nat} (at' : Edge size total n) (one : p = min size (total - n)) : Edge size total (n + p) := by
  rcases at' with done | whole
  · subst done; left; omega
  · rcases Nat.lt_or_ge (total - n) size with less | more
    · by_cases over : n ≤ total
      · left; omega
      · right; rw [one, Nat.min_eq_right less.le, Nat.sub_eq_zero_of_le (Nat.le_of_not_le over)]; exact whole
    · right
      rw [one, Nat.min_eq_left more, Nat.add_mod_right]; exact whole

private theorem pending {s t : image.GeneratorStatus} {b : Bool}
    (run : core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus s t = ok b)
    (off : ¬b = true) (live : t ≠ .Finished) : s ≠ .Finished := by
  rw [SourceProof.ne_status] at run
  cases Completion.same run
  rintro rfl
  cases t <;> simp [SourceProof.status] at off live

/-- The size that the tick checks of the packet of its timer. -/
theorem whole_next {d : image.PacketDescriptor} {size total sent : U64} {v : Unit}
    {r : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.source.next_packet d size total sent = ok r)
    (went' : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) :
    d.size_bytes.val = min size.val (total.val - sent.val) := by
  rw [went went', SourceProof.next_packet_checks] at run
  split at run
  · assumption
  · cases Completion.same run

/-- **One tick of a source.** A stale token changes nothing. Any other tick is of a
    sender that is not done, and keeps what the run says of it. -/
inductive Stepped (node : event.NodeId) (count next seq sourced sourced' : U64) (d : image.PacketDescriptor)
    (g g' : image.FlowGeneratorState) :
    Option (Bool × Option (event.PayloadId × U64) × Option image.PacketDescriptor × Bool) → Prop
  | stale (same : g' = g) (none' : seq = next) (kept : sourced' = sourced) : Stepped node count next seq sourced sourced' d g g' none
  | step {emitted after fresh terminal} (follows : Successor node count next seq d emitted after fresh terminal)
      (fixed : fixedOf g' = fixedOf g) (live : ¬Idle g) (counted : ∀ sel, Counted sel g → Counted sel g')
      (untcp : ∀ t, g.kind ≠ .Tcp t) :
      Stepped node count next seq sourced sourced' d g g' (some (emitted, after, fresh, terminal))

theorem Stepped.fixed {node : event.NodeId} {count next seq sourced sourced' : U64} {d : image.PacketDescriptor}
    {g g' : image.FlowGeneratorState} {o} (stepped : Stepped node count next seq sourced sourced' d g g' o) : fixedOf g' = fixedOf g := by
  cases stepped with
  | stale same => rw [same]
  | step _ fixed => exact fixed

theorem rate_step {node : event.NodeId} {count stop next sourced : U64} {a : event.Event} {d : image.PacketDescriptor}
    {g : image.FlowGeneratorState} :
    Holds (scalar.source.rate node count stop a d g next sourced) fun res =>
      ∀ o, res.1 = .Ok o → Stepped node count next res.2.2.1 sourced res.2.2.2 d g res.2.1
        (o.map fun t => (t.emitted, t.next, t.fresh, t.terminal)) := by
  unfold scalar.source.rate
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact .stale rfl rfl rfl)
    | (cases eq
       have kind : g.kind = .Rate _ := ‹_›
       have live : ¬Idle g := by
         first
           | exact pending ‹core.cmp.PartialEq.ne.trait_default _ g.next_emission.status image.GeneratorStatus.Scheduled = _› ‹_› (by simp)
           | exact pending ‹core.cmp.PartialEq.ne.trait_default _ g.next_emission.status image.GeneratorStatus.Blocked = _› ‹_› (by simp)
       have fits := whole_next ‹scalar.source.next_packet _ _ _ _ = _› ‹_›
       obtain ⟨follows, _, same⟩ := successor_follows _ ‹scalar.source.successor _ _ _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›)
       first
         | (obtain ⟨k, flow, _, bytes⟩ := count_keeps ‹scalar.source.count _ _ _ _ = _› (went ‹_›)
            refine .step follows ?_ live (fun sel counted => ?_) (by rw [kind]; nofun)
            · simp only [fixedOf, kind, same, flow]
            · unfold Counted at counted ⊢
              rw [kind] at counted
              simp only [same, bytes]
              exact counted.step fits)
         | (refine .step follows ?_ live (fun sel counted => ?_) (by rw [kind]; nofun)
            · simp only [fixedOf, kind, same]
            · unfold Counted at counted ⊢
              rw [kind] at counted
              simp only [same]
              exact counted))

/-- The freeze of the controller keeps the sizes. -/
private theorem settles_rate {frozen : Bool} {advance : dcqcn.DcqcnAdvance} {s : image.DcqcnGenerator} {bound : U64} :
    Holds (if frozen then do
        let (settled, dc1) ← dcqcn.DcqcnController.settle s.controller bound
        let i1 ← advance.alpha_ticks + settled.alpha_ticks
        let i2 ← advance.increase_fires + settled.increase_fires
        let i3 ← advance.decrease_cuts + settled.decrease_cuts
        ok (({ alpha_ticks := i1, increase_fires := i2, decrease_cuts := i3 } : dcqcn.DcqcnAdvance), { s with controller := dc1 })
      else ok (advance, s)) fun res => res.2.rate = s.rate := by
  unwind <;> rfl

theorem dcqcn_step {node : event.NodeId} {count stop next sourced : U64} {full : Bool} {a : event.Event}
    {d : image.PacketDescriptor} {g : image.FlowGeneratorState} {record : Option dcqcn.DcqcnTransitionRecord} :
    Holds (scalar.dcqcn.tick node count stop full a d g next sourced record) fun res =>
      ∀ o, res.1 = .Ok o → Stepped node count next res.2.2.1 sourced res.2.2.2.1 d g res.2.1
        (o.map fun t => (t.emitted, t.next, t.fresh, t.terminal)) := by
  unfold scalar.dcqcn.tick
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact .stale rfl rfl rfl)
    | (have fits := whole_next ‹scalar.source.next_packet _ _ _ _ = _› ‹_›
       have kind : g.kind = .Dcqcn _ := ‹_›
       have live : ¬Idle g := by
         first
           | exact pending ‹core.cmp.PartialEq.ne.trait_default _ g.next_emission.status image.GeneratorStatus.Scheduled = _› ‹_› (by simp)
           | exact pending ‹core.cmp.PartialEq.ne.trait_default _ g.next_emission.status image.GeneratorStatus.Blocked = _› ‹_› (by simp)
       have now := ‹image.FlowGeneratorState.kind (Prod.fst (Prod.snd _)) = _›
       obtain ⟨follows, _, same⟩ := successor_follows _ ‹scalar.source.successor _ _ _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›)
       first
         | (obtain ⟨k, flow, _, bytes⟩ := count_keeps ‹scalar.source.count _ _ _ _ = _› (went ‹_›)
            have after := (congrArg image.FlowGeneratorState.kind same).trans k
            first
              | (rw [now] at after; cases after; done)
              | (rw [now] at after
                 cases after
                 have rate := settles_rate _ ‹(if _ then _ else _) = ok (_, _)›
                 dsimp only at rate
                 cases eq
                 refine .step follows ?_ live (fun sel counted => ?_) (by rw [kind]; nofun)
                 · simp only [fixedOf, kind, same, flow, rate]
                 · unfold Counted at counted ⊢
                   rw [kind] at counted
                   simp only [same, bytes, rate]
                   exact counted.step fits))
         | (have after := congrArg image.FlowGeneratorState.kind same
            first
              | (rw [now] at after; cases after; done)
              | (rw [now] at after
                 cases after
                 have rate := settles_rate _ ‹(if _ then _ else _) = ok (_, _)›
                 dsimp only at rate
                 cases eq
                 refine .step follows ?_ live (fun sel counted => ?_) (by rw [kind]; nofun)
                 · simp only [fixedOf, kind, same, rate]
                 · unfold Counted at counted ⊢
                   rw [kind] at counted
                   simp only [same, rate]
                   exact counted)))

end DispatchProof.HostArm
