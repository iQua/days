import Proof.Round.Threads.Together
import Proof.Round.Round

/-! # The rounds of all threads

The main induction: the loop of the coordinator (`Leading`) and the loops of all workers (`Life`) go forward together, one round at a time, and what the workers
did are the rounds of `Rounds`. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof RoundCode
open DispatchProof.Completion (bound same)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S PORTS : Bool} {pin : Node → Nat → Prop}
  {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {all : List Node}

/-! ## The numbers in the messages of a worker -/

/-- What the life of a worker says about the numbers in its messages. -/
structure Numbers (w : cpu.rounds.Worker H M) (cs : List cpu.rounds.Command) (ms : List (List cpu.rounds.Batch)) (oss : List (List (Usize × cpu.rounds.Batch)))
    (rs : List cpu.rounds.RoundReply) (last : cpu.rounds.Worker H M) : Prop where
  merged : ∀ j m, ms[j]? = some m → ∀ b ∈ m, b.round.val + 1 = j + w.round.val
  sent : ∀ j os, oss[j]? = some os → ∀ b ∈ os, b.2.round.val = j + w.round.val
  replies : ∀ r ∈ rs, r.worker.val = w.worker.val % 2 ^ 32
  worker : last.worker = w.worker
  sizes : cs.length = rs.length + 1
  ends : ∃ runs a, cs = runs ++ [.Finish a] ∧ ∀ a, .Finish a ∉ runs

theorem Life.numbers (links : Links L out said) {w last : cpu.rounds.Worker H M} {cs ms oss rs} (life : Life c p HPCC S PORTS L out said w cs ms oss rs last) : Numbers w cs ms oss rs last := by
  induction life with
  | @finish w last bs a merge _ =>
    obtain ⟨worker, _, _, number⟩ := merge.counts links
    refine ⟨fun j m at' b mem => ?_, by simp, by simp, worker, rfl, [], a, rfl, by simp⟩
    cases j with
    | zero => cases at'; simpa using number b mem
    | succ j => simp at at'
  | @round w w₁ w₂ last bs h a os r cs ms oss rs t t₁ merge _ run sent told _ ih =>
    obtain ⟨worker, round, _, number⟩ := merge.counts links
    obtain ⟨bs', r', turned, sent', told'⟩ := round_turned links run
    rw [sent] at sent'
    rw [told] at told'
    cases List.append_cancel_left sent'
    cases List.append_cancel_left told'
    refine ⟨fun j m at' b mem => ?_, fun j m at' b mem => ?_, fun q mem => ?_, ih.worker.trans (turned.worker.trans worker), by simp [ih.sizes], ?_⟩
    · cases j with
      | zero => cases at'; simpa using number b mem
      | succ j => have := ih.merged j m at' b mem; rw [turned.round, round] at this; omega
    · cases j with
      | zero => cases at'; rw [turned.number b mem, round]; simp
      | succ j => have := ih.sent j m at' b mem; rw [turned.round, round] at this; omega
    · rcases List.mem_cons.mp mem with rfl | mem
      · rw [turned.reply.2.1, worker]
      · rw [ih.replies q mem, turned.worker, worker]
    · obtain ⟨runs, a', is, no⟩ := ih.ends
      exact ⟨.Run h a :: runs, a', by rw [is]; rfl, fun a mem => by rcases List.mem_cons.mp mem with h | h; cases h; exact no a h⟩

/-! ## The commands -/

/-- The commands for worker `i`. -/
def ordersFor (i : Nat) (cs : List (Usize × cpu.rounds.Command)) : List cpu.rounds.Command := (cs.filter fun e => e.1.val = i).map Prod.snd

theorem ordersFor_append (i : Nat) (a b) : ordersFor i (a ++ b) = ordersFor i a ++ ordersFor i b := by simp [ordersFor]

variable {J : Type}

/-- What the loop of the coordinator keeps, and the commands that it sent. -/
theorem Leading.commands {delay stop} {s s' s₂ : cpu.rounds.Coordinator J} {css rss cs} (leading : Leading delay stop s css rss s') (finish : Commanded s' none cs s₂)
    (len : s.batches.val.length = s.replied.val.length) {i : Nat} (less : i < s.replied.val.length) : s'.replied.val.length = s.replied.val.length ∧ css.length = rss.length ∧
      ∃ runs a, ordersFor i (css.flatten ++ cs) = runs ++ [.Finish a] ∧ runs.length = rss.length ∧ ∀ a, .Finish a ∉ runs := by
  induction leading with
  | @over s _ =>
    obtain ⟨a, at'⟩ : ∃ a, s.batches.val[i]? = some a := ⟨_, List.getElem?_eq_getElem (len ▸ less)⟩
    exact ⟨rfl, rfl, [], a, by simpa [ordersFor, order] using finish.each i a at', rfl, by simp⟩
  | @round s s₁ s₂ s₃ last cs' rs css rss first horizon _ sent got _ kept _ ih =>
    have size : s₃.batches.val.length = s.batches.val.length ∧ s₃.replied.val.length = s.replied.val.length := by
      rw [kept.2.1, kept.2.2.1, got.size.2.1, got.size.2.2, sent.batches, sent.replied]; simp
    obtain ⟨one, two, runs, a, is, count, no⟩ := ih finish (by rw [size.1, size.2, len]) (by rw [size.2]; exact less)
    obtain ⟨b, at'⟩ : ∃ a, s.batches.val[i]? = some a := ⟨_, List.getElem?_eq_getElem (len ▸ less)⟩
    refine ⟨one.trans size.2, by simp [two], order (some (UScalar.cast .U64 horizon)) b :: runs, a, ?_, by simp [count], fun a mem => ?_⟩
    · rw [List.flatten_cons, List.append_assoc, ordersFor_append, is]
      have := sent.each i b at'
      unfold ordersFor
      rw [this]; rfl
    · rcases List.mem_cons.mp mem with h | h
      · cases h
      · exact no a h

/-- A worker that finished took all its commands. -/
theorem whole_prefix {a b r r' : List cpu.rounds.Command} {n n'} (part : a <+: b) (one : a = r ++ [.Finish n]) (two : b = r' ++ [.Finish n']) (no : ∀ n, .Finish n ∉ r') : a = b := by
  obtain ⟨t, rfl⟩ := part
  rcases List.eq_nil_or_concat t with rfl | ⟨t, x, rfl⟩
  · simp
  · rw [List.concat_eq_append, ← List.append_assoc] at two
    have := (List.append_inj' two rfl).1
    exact absurd (by rw [← this, one]; simp) (no n)

/-! ## One round after the other -/

/-- Between two rounds. The workers `W` have the state `y`, and the messages of the round before, `F v` for worker `v`, are not merged yet. -/
structure Between (c : Containers H M A) (p : cpu.StaticPlacement) (HPCC S PORTS : Bool) (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch))
    (said : T → List cpu.rounds.RoundReply) {n : Usize} (B : Fin n.val → Bool) (all : List Node) (pin : Node → Nat → Prop) (ends : Fin n.val → cpu.rounds.Worker H M)
    (s : cpu.rounds.Coordinator J) (told : List (Usize × cpu.rounds.Command)) (rss : List (List (cpu.rounds.Reply J))) (W : Fin n.val → cpu.rounds.Worker H M) (y : Node → Seat)
    (F : Fin n.val → List Mail) (flight : List Mail) (ms : Fin n.val → List (List cpu.rounds.Batch)) (oss : Fin n.val → List (List (Usize × cpu.rounds.Batch)))
    (rs : Fin n.val → List cpu.rounds.RoundReply) : Prop where
  sizes : s.least_ns.val.length = n.val ∧ s.batches.val.length = n.val ∧ s.replied.val.length = n.val
  holds : ∀ v, Holds c p (W v) y pin
  suited : Suited HPCC S all y
  selected : ∀ k ∈ all, workerPorts (y k).state.image = ok PORTS
  mode : ∀ v, nodes (W v) ≠ [] → B v = PORTS
  fresh : ∀ v, (W v).merged = 0#u64
  workers : ∀ v, (W v).worker = number v
  nodes : all.Perm ((List.finRange n.val).flatMap fun v => nodes (W v))
  lives : ∀ v, Life c p HPCC S (B v) L out said (W v) (ordersFor v.val told) (ms v) (oss v) (rs v) (ends v)
  /-- As many batches as the coordinator counted for a worker are all batches for it. -/
  waits : ∀ (v : Fin n.val) a, s.batches.val[v.val]? = some a → ∀ m, (ms v)[0]? = some m → m.length = a.val → ∃ gss, List.Forall₂ (Good HPCC S PORTS) m gss ∧ gss.flatten.Perm (F v)
  flies : flight.Perm ((List.finRange n.val).flatMap F)
  replies : ∀ (j : Nat) (G : List (cpu.rounds.Reply J)), rss[j]? = some G → ∃ q : Fin n.val → cpu.rounds.RoundReply, (∀ v, (rs v)[j]? = some (q v)) ∧
    G.Perm ((List.finRange n.val).map fun v => .Round (q v))
  batches : ∀ (v : Fin n.val) (j : Nat) m, (ms v)[j + 1]? = some m → m.Subperm ((List.finRange n.val).flatMap fun u => sentFor v.val ((oss u)[j]?.getD []))
  due : Due s.least_ns.val all y flight

theorem apart_nodes {n : Usize} {W : Fin n.val → cpu.rounds.Worker H M} {y : Node → Seat} (holds : ∀ v, Holds c p (W v) y pin) (workers : ∀ v, (W v).worker = number v) :
    ∀ v u, ∀ k, k ∈ nodes (W v) → k ∈ nodes (W u) → v = u := by
  intro v u k one two
  have := belongs_once (Holds.owned (holds v) one) (Holds.owned (holds u) two)
  rw [workers, workers] at this
  exact Fin.ext (by simpa [number] using congrArg UScalar.val this)

/-- The workers merge the messages of the round before. -/
theorem merge_flight (push : Pushes c) (links : Links L out said) {n : Usize} {B : Fin n.val → Bool} {W W' : Fin n.val → cpu.rounds.Worker H M} {y : Node → Seat} {F : Fin n.val → List Mail}
    {flight : List Mail} {ms : Fin n.val → List cpu.rounds.Batch} {gss : Fin n.val → List (List Mail)} (holds : ∀ v, Holds c p (W v) y pin) (workers : ∀ v, (W v).worker = number v)
    (perm : all.Perm ((List.finRange n.val).flatMap fun v => nodes (W v))) (flies : flight.Perm ((List.finRange n.val).flatMap F)) (merging : ∀ v, Merging c p HPCC S (B v) L (W v) (ms v) (W' v))
    (mode : ∀ v, nodes (W v) ≠ [] → B v = PORTS) (good : ∀ v, List.Forall₂ (Good HPCC S PORTS) (ms v) (gss v)) (are : ∀ v, (gss v).flatten.Perm (F v)) :
    ∃ z, Merged c.marks all flight y z ∧ ∀ v, Holds c p (W' v) z pin ∧ nodes (W' v) = nodes (W v) := by
  obtain ⟨z, merged, holds', _⟩ := merged_workers (all := all) push links merging mode good (fun v k mem => perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, mem⟩))
    (apart_nodes holds workers) (List.nodup_finRange n.val) fun v _ => holds v
  exact ⟨z, Merged.perm merged ((flat_perm fun v _ => are v).trans flies.symm), fun v => holds' v (List.mem_finRange v)⟩

theorem Life.finish_inv {w last : cpu.rounds.Worker H M} {a ms oss rs} (life : Life c p HPCC S PORTS L out said w [.Finish a] ms oss rs last) :
    ∃ bs, ms = [bs] ∧ Merging c p HPCC S PORTS L w bs last ∧ last.merged = a := by
  cases life with
  | finish merge all => exact ⟨_, rfl, merge, all⟩

theorem Life.round_inv {w last : cpu.rounds.Worker H M} {h a cs ms oss rs} (life : Life c p HPCC S PORTS L out said w (.Run h a :: cs) ms oss rs last) :
    ∃ bs w₁ w₂ os r ms' oss' rs', ∃ t t₁ : T, ms = bs :: ms' ∧ oss = os :: oss' ∧ rs = r :: rs' ∧ Merging c p HPCC S PORTS L w bs w₁ ∧ w₁.merged = a ∧
      cpu.rounds.run_round HPCC S PORTS c.store.heap c.store.map c.search.ops L w₁ h p t = ok (.Ok (), w₂, t₁) ∧ out t₁ = out t ++ os ∧ said t₁ = said t ++ [r] ∧
      Life c p HPCC S PORTS L out said w₂ cs ms' oss' rs' last := by
  cases life with
  | round merge all run sent told rest => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, merge, all, run, sent, told, rest⟩

/-- **The rounds of all threads.** From a state between two rounds, the workers merge the messages of the round before, and then all make rounds until the end. -/
theorem all_rounds (push : Pushes c) (links : Links L out said) {n : Usize} {B : Fin n.val → Bool} {ends : Fin n.val → cpu.rounds.Worker H M} {delay : Option U64} {stop : U128} (fits : stop.val ≤ U64.max)
    {s s' s₂ : cpu.rounds.Coordinator J} {css rss cs} (leading : Leading delay stop s css rss s') (finish : Commanded s' none cs s₂) :
    ∀ {W : Fin n.val → cpu.rounds.Worker H M} {y F flight ms oss rs}, Between c p HPCC S PORTS L out said B all pin ends s (css.flatten ++ cs) rss W y F flight ms oss rs →
      ∃ z z', Merged c.marks all flight y z ∧ Rounds c.marks HPCC S all pin delay stop z z' ∧ (∀ v, Holds c p (ends v) z' pin) ∧
        all.Perm ((List.finRange n.val).flatMap fun v => nodes (ends v)) := by
  classical
  induction leading with
  | @over s over =>
    intro W y F flight ms oss rs X
    have least : s.least_ns.deref.val = s.least_ns.val := Slice.from_val ..
    have each (v : Fin n.val) : ∃ bs gss, Merging c p HPCC S (B v) L (W v) bs (ends v) ∧ List.Forall₂ (Good HPCC S PORTS) bs gss ∧ gss.flatten.Perm (F v) := by
      obtain ⟨a, at'⟩ : ∃ a, s.batches.val[v.val]? = some a := ⟨_, List.getElem?_eq_getElem (by rw [X.sizes.2.1]; exact v.isLt)⟩
      have life := X.lives v
      rw [show ordersFor v.val (List.flatten [] ++ cs) = [.Finish a] by simpa [ordersFor, order] using finish.each v.val a at'] at life
      obtain ⟨bs, is, merge, count⟩ := Life.finish_inv life
      have := (merge.counts links).2.2.1
      rw [count, X.fresh v] at this
      obtain ⟨gss, good, perm⟩ := X.waits v a at' bs (by rw [is]; rfl) (by simpa using this.symm)
      exact ⟨bs, gss, merge, good, perm⟩
    choose bs gss merging good perm using each
    obtain ⟨z, merged, holds⟩ := merge_flight push links X.holds X.workers X.nodes X.flies merging X.mode good perm
    refine ⟨z, z, merged, .over (minima := s.least_ns.deref) ?_ over, fun v => (holds v).1, by simpa only [(holds _).2] using X.nodes⟩
    rw [least]; exact X.due.reports merged
  | @round s s₁ s₂' s₃ last cs' rs' css rss first horizon next sent got full kept _ ih =>
    intro W y F flight ms oss rs X
    have least : s.least_ns.deref.val = s.least_ns.val := Slice.from_val ..
    have each (v : Fin n.val) : ∃ a bs w₁ w₂ os r ms' oss' rs', ∃ t t₁ : T, s.batches.val[v.val]? = some a ∧ ms v = bs :: ms' ∧ oss v = os :: oss' ∧ rs v = r :: rs' ∧ Merging c p HPCC S (B v) L (W v) bs w₁ ∧
        w₁.merged = a ∧ cpu.rounds.run_round HPCC S (B v) c.store.heap c.store.map c.search.ops L w₁ (UScalar.cast .U64 horizon) p t = ok (.Ok (), w₂, t₁) ∧ out t₁ = out t ++ os ∧
        said t₁ = said t ++ [r] ∧ Life c p HPCC S (B v) L out said w₂ (ordersFor v.val (css.flatten ++ cs)) ms' oss' rs' (ends v) := by
      obtain ⟨a, at'⟩ : ∃ a, s.batches.val[v.val]? = some a := ⟨_, List.getElem?_eq_getElem (by rw [X.sizes.2.1]; exact v.isLt)⟩
      have life := X.lives v
      have first' : ordersFor v.val cs' = [order (some (UScalar.cast .U64 horizon)) a] := sent.each v.val a at'
      rw [List.flatten_cons, List.append_assoc, ordersFor_append, first'] at life
      obtain ⟨bs, w₁, w₂, os, r, ms', oss', rs', t, t₁, all⟩ := Life.round_inv life
      exact ⟨a, bs, w₁, w₂, os, r, ms', oss', rs', t, t₁, at', all⟩
    choose a bs W₁ W₂ os r ms' oss' rs'' t t₁ at' isM isO isR merging count run outs saids lives using each
    -- the merges
    have good (v : Fin n.val) : ∃ gss, List.Forall₂ (Good HPCC S PORTS) (bs v) gss ∧ gss.flatten.Perm (F v) := by
      have := ((merging v).counts links).2.2.1
      rw [count v, X.fresh v] at this
      exact X.waits v (a v) (at' v) (bs v) (by rw [isM v]; rfl) (by simpa using this.symm)
    choose gss good perm using good
    obtain ⟨z, merged, holds⟩ := merge_flight push links X.holds X.workers X.nodes X.flies merging X.mode good perm
    have workers₁ (v : Fin n.val) : (W₁ v).worker = number v := ((merging v).counts links).1.trans (X.workers v)
    have nodes₁ : all.Perm ((List.finRange n.val).flatMap fun v => nodes (W₁ v)) := by simpa only [(holds _).2] using X.nodes
    have apart := apart_nodes (fun v => (holds v).1) workers₁
    -- the round of each worker
    have turn (v : Fin n.val) := RoundCode.run_round (c := c) (p := p) (HPCC := HPCC) (S := S) L out said push links (holds v).1
      ((X.suited.merged merged).sub fun k mem => nodes₁.mem_iff.mpr (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, mem⟩)) (run v)
    choose zs fss bs' r' turns holds₂ out' said' told stays past round₂ fresh none' using turn
    have eqo : bs' = os := funext fun v => List.append_cancel_left ((out' v).symm.trans (outs v))
    have eqr : r' = r := funext fun v => by have := List.append_cancel_left ((said' v).symm.trans (saids v)); simpa using this
    subst eqo eqr
    obtain ⟨y', isY⟩ := joined apart zs z
    obtain ⟨fs, isF⟩ := joined apart fss fun _ => []
    have told (v : Fin n.val) : Told p (W₁ v) (UScalar.cast .U64 horizon) fs y' (bs' v) (r' v) := Told.congr (told v) (fun k mem => isF v k mem) fun k mem => isY v k mem
    have nodes₂ (v : Fin n.val) : nodes (W₂ v) = nodes (W₁ v) := (stays v).2.1
    -- the replies
    obtain ⟨q, isQ, perm'⟩ := X.replies 0 rs' rfl
    have eqq : q = r' := funext fun v => by have := isQ v; rw [isR v] at this; exact (Option.some.inj this).symm
    subst eqq
    have sizes₁ : s₁.least_ns.val.length = n.val ∧ s₁.batches.val.length = n.val ∧ s₁.replied.val.length = n.val := by
      rw [sent.rest.1, sent.batches, sent.replied]; simpa using X.sizes
    have few (v : Fin n.val) : ∀ b ∈ bs' v, b.1.val < n.val := fun b mem => by
      have := got.owners _ (perm'.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange v))) b.1.val (((told v).reply.2.2 _).mpr ⟨b, mem, rfl⟩)
      rwa [sizes₁.2.1] at this
    have cast : (UScalar.cast .U64 horizon : U64).val = horizon.val := by
      obtain ⟨o, run, _, is⟩ := HorizonProof.next_horizon_refines s.least_ns.deref delay stop
      cases same (next.symm.trans run)
      have := (is first horizon rfl).2
      unfold HorizonProof.horizonFrom at this
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt ?_
      have : horizon.val ≤ stop.val := by rw [this]; exact Nat.min_le_left _ _
      have : (U64.max : Nat) < 2 ^ UScalarTy.U64.numBits := by rw [U64.max_eq]; norm_num [UScalarTy.numBits]
      omega
    have allTurns : ∀ k ∈ all, Turns c.marks HPCC S (flag HPCC (z k).state) PORTS horizon.val (pin k) k (z k) (fs k) (y' k) := fun k mem => by
      obtain ⟨v, _, mem⟩ := List.mem_flatMap.mp (nodes₁.mem_iff.mp mem)
      obtain ⟨lp, mem', rfl⟩ := List.mem_map.mp mem
      rw [isF v _ mem, isY v _ mem, ← cast]
      have chosen := X.mode v (by rw [← (holds v).2]; exact List.ne_nil_of_mem mem)
      exact chosen ▸ turns v lp mem'
    have selected (k) (mem : k ∈ all) : workerPorts (z k).state.image = ok PORTS := by
      rw [merged.image k]; exact X.selected k mem
    have steps (v : Fin n.val) (k) (mem : k ∈ nodes (W₁ v)) :=
      allTurns k (nodes₁.mem_iff.mpr (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, mem⟩))
    have plain (off : S = false) (v : Fin n.val) : ∀ k ∈ nodes (W₁ v), ∀ f ∈ fs k, f.choice = none := by
      subst off; exact fun k mem => Turns.plain (steps v k mem)
    have bare (off : HPCC = false) (v : Fin n.val) : ∀ k ∈ nodes (W₁ v), ∀ f ∈ fs k, f.record = none := by
      subst off; exact fun k mem => RoundProof.Turns.bare (steps v k mem)
    have noRows (off : PORTS = false) (v : Fin n.val) : ∀ k ∈ nodes (W₁ v), ∀ f ∈ fs k, f.option = none := by
      subst off; exact fun k mem => RoundProof.Turns.no_options (steps v k mem)
    -- the next round
    have least₃ (t : U64) : some t ∈ s₃.least_ns.val ↔ ∃ v, (q v).least_ns = some t := by
      rw [kept.1, got.minima (by rw [full, sizes₁.2.2, X.sizes.2.2]) (by rw [sizes₁.1, sizes₁.2.2]) fun e mem => ?_]
      · constructor
        · rintro ⟨e, mem, is⟩
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp (perm'.mem_iff.mp mem)
          exact ⟨v, Option.some.inj is⟩
        · rintro ⟨v, is⟩
          exact ⟨_, perm'.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange v)), congrArg some is⟩
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp (perm'.mem_iff.mp mem)
        exact ⟨_, rfl⟩
    have next' : Between c p HPCC S PORTS L out said B all pin ends s₃ (css.flatten ++ cs) rss W₂ y' (fun v => (List.finRange n.val).flatMap fun u => sentTo p (W₁ u) fs (number v))
        (all.flatMap fs) ms' oss' rs'' := by
      refine ⟨by rw [kept.1, kept.2.1, kept.2.2.1, got.size.1, got.size.2.1, got.size.2.2]; exact sizes₁, fun v => Holds.congr (holds₂ v) fun k mem => isY v k (nodes₂ v ▸ mem),
        (X.suited.merged merged).turned allTurns,
        fun k mem => by rw [turns_image (allTurns k mem)]; exact selected k mem,
        fun v => by rw [nodes₂, (holds v).2]; exact X.mode v, fresh,
        fun v => (stays v).1.trans (workers₁ v), by simpa only [nodes₂] using nodes₁, lives, fun v b here m is len => ?_, flight_split told few nodes₁,
        fun j G here => ?_, fun v j m here => ?_, due_round told nodes₁ least₃⟩
      · refine gathered told plain bare noRows v ?_ ?_
        · have := X.batches v 0 m (by rw [isM v]; exact is)
          simpa [isO] using this
        · rw [len]
          have zero : s₁.batches.val[v.val]? = some 0#u64 := by rw [sent.batches, List.getElem?_replicate, X.sizes.2.1]; simp
          obtain ⟨b', here', sum⟩ := got.batches v.val _ zero
          rw [kept.2.1, here'] at here
          cases here
          rw [sum, show (0#u64 : U64).val = 0 from rfl, Nat.zero_add, perm'.countP_eq, List.countP_map]
          exact List.countP_congr fun u _ => by simp only [Function.comp, Owes]; exact decide_eq_true_iff.trans decide_eq_true_iff.symm
      · obtain ⟨q', isQ', perm''⟩ := X.replies (j + 1) G here
        exact ⟨q', fun v => by have := isQ' v; rw [isR v] at this; exact this, perm''⟩
      · have := X.batches v (j + 1) m (by rw [isM v]; exact here)
        simpa [isO] using this
    obtain ⟨z₁, z', merged', rounds, final⟩ := ih finish next'
    refine ⟨z, z', merged, .round (minima := s.least_ns.deref) (by rw [least]; exact X.due.reports merged) next selected allTurns merged' rounds, final⟩

end ThreadCode
