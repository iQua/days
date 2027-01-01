import Proof.Round.Threads.Gather

/-! # One round of all workers

The turns of all workers, the messages that they send, and the reports: what `Rounds` needs of one round, from the round of each worker. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof RoundCode
open DispatchProof.Completion (bound same)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S PORTS : Bool} {x y z : Node → Seat} {pin : Node → Nat → Prop}
  {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {all : List Node} {m : Mark}
  {n : Usize} {W W' : Fin n.val → cpu.rounds.Worker H M}

/-! ## Lists -/

theorem flat_append {B C : Type} (f g : B → List C) : ∀ l : List B, (l.flatMap fun b => f b ++ g b).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .refl _
  | b :: l => by
    simp only [List.flatMap_cons]
    refine ((flat_append f g l).append_left _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- The order of two loops does not matter. -/
theorem flat_swap {B C D : Type} (f : B → C → List D) (k : List C) : ∀ l : List B, (l.flatMap fun b => k.flatMap (f b)).Perm (k.flatMap fun c => l.flatMap fun b => f b c)
  | [] => by simp
  | b :: l => by
    simp only [List.flatMap_cons]
    exact ((flat_swap f k l).append_left _).trans (flat_append _ _ k).symm

theorem flat_perm {B C : Type} {f g : B → List C} : ∀ {l : List B}, (∀ b ∈ l, (f b).Perm (g b)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | b :: l, h => by
    simp only [List.flatMap_cons]
    exact (h b List.mem_cons_self).append (flat_perm fun b mem => h b (List.mem_cons_of_mem _ mem))

theorem flat_forall {B C D : Type} {R : C → D → Prop} {f : B → List C} {g : B → List D} (h : ∀ b, List.Forall₂ R (f b) (g b)) : ∀ l : List B, List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [] => .nil
  | b :: l => by simp only [List.flatMap_cons]; exact List.rel_append (h b) (flat_forall h l)

theorem flat_flatten {B C : Type} (f : B → List (List C)) : ∀ l : List B, (l.flatMap f).flatten = l.flatMap fun b => (f b).flatten
  | [] => rfl
  | b :: l => by simp only [List.flatMap_cons, List.flatten_append, flat_flatten f l]

open Classical in
theorem flat_count {B C : Type} {f : B → List C} {P : B → Prop} (h : ∀ b, (f b).length = if P b then 1 else 0) : ∀ l : List B, (l.flatMap f).length = l.countP fun b => P b
  | [] => rfl
  | b :: l => by rw [List.flatMap_cons, List.length_append, flat_count h l, h, List.countP_cons]; simp only [decide_eq_true_eq]; omega

/-! ## The messages of a worker -/

/-- Without spraying no message has a path choice. -/
theorem Turns.plain {F : Bool} {h : Nat} {q : Nat → Prop} {k : Node} {a b : Seat} {fs : List Mail} (turns : Turns m HPCC false F PORTS h q k a fs b) : ∀ f ∈ fs, f.choice = none := by
  have plain {kept l bs gs l'} (hands : Hands false kept l bs gs l') : ∀ f ∈ gs, f.choice = none := by
    induction hands with
    | nil => simp
    | cons _ choice _ ih => exact List.forall_mem_cons.mpr ⟨choice, ih⟩
  induction turns with
  | over => simp
  | turn _ turn _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hands, _⟩ := turn
    exact fun f mem => (List.mem_append.mp mem).elim (plain hands f) (ih f)

/-- `Told` looks only at the LPs of the worker. -/
theorem Told.congr {w : cpu.rounds.Worker H M} {h : U64} {fs gs : Node → List Mail} {bs r} (told : Told p w h fs z bs r) (eqf : ∀ k ∈ nodes w, gs k = fs k)
    (eqz : ∀ k ∈ nodes w, y k = z k) : Told p w h gs y bs r := by
  have here {lp : cpu.CpuLp H M} (mem : lp ∈ w.lps.val) : lp.node ∈ nodes w := List.mem_map_of_mem mem
  have sent (o : Usize) : sentTo p w gs o = sentTo p w fs o := by
    unfold sentTo; rw [List.flatMap_congr fun lp mem => eqf _ (here mem)]
  refine ⟨told.once, told.form, fun b mem => by rw [sent]; exact told.mails b mem, fun lp mem => by rw [eqf _ (here mem)]; exact told.all lp mem,
    fun lp mem => by rw [eqf _ (here mem)]; exact told.late lp mem, told.reply, ?_⟩
  have := told.least
  cases h : r.least_ns with
  | none => rw [h] at this; exact fun lp mem => by rw [eqf _ (here mem), eqz _ (here mem)]; exact this lp mem
  | some t =>
    rw [h] at this
    obtain ⟨one, lp, mem, two⟩ := this
    exact ⟨fun lp mem => by rw [eqf _ (here mem), eqz _ (here mem)]; exact one lp mem, lp, mem, by rw [eqf _ (here mem), eqz _ (here mem)]; exact two⟩

/-- A worker sends to worker `v` one batch with all messages for it, or none. -/
theorem sent_one {w : cpu.rounds.Worker H M} {h : U64} {fs : Node → List Mail} {bs r} (told : Told p w h fs z bs r) (plain : S = false → ∀ k ∈ nodes w, ∀ f ∈ fs k, f.choice = none)
    (bare : HPCC = false → ∀ k ∈ nodes w, ∀ f ∈ fs k, f.record = none)
    (noRows : PORTS = false → ∀ k ∈ nodes w, ∀ f ∈ fs k, f.option = none)
    (v : Fin n.val) : ∃ gss, List.Forall₂ (Good HPCC S PORTS) (sentFor v.val bs) gss ∧ gss.flatten.Perm (sentTo p w fs (number v)) ∧
      ((∃ b ∈ bs, b.1.val = v.val) → (sentFor v.val bs).length = 1) ∧ ((¬∃ b ∈ bs, b.1.val = v.val) → (sentFor v.val bs).length = 0) := by
  classical
  by_cases some' : ∃ b ∈ bs, b.1.val = v.val
  · obtain ⟨b, mem, is⟩ := some'
    have one : bs.filter (fun a => a.1.val = v.val) = [b] := by
      have once : (bs.map fun a => a.1.val).Nodup := by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact told.once.imp fun lt => Nat.ne_of_lt lt
      refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup ((List.Nodup.of_map _ once).filter _) (List.nodup_singleton _)).mpr fun e => ?_)
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨mem', eq⟩; exact List.inj_on_of_nodup_map once mem' mem (eq.trans is.symm)
      · rintro rfl; exact ⟨mem, is⟩
    obtain ⟨gs, carries, perm⟩ := told.mails b mem
    have eq : b.1 = number v := UScalar.eq_of_val_eq (by simpa [number] using is)
    rw [eq] at perm
    refine ⟨[gs], ?_, by simpa using perm, fun _ => by unfold sentFor; rw [one]; rfl, fun no => absurd ⟨b, mem, is⟩ no⟩
    unfold sentFor
    rw [one]
    have among {f} (mem : f ∈ gs) : ∃ k ∈ nodes w, f ∈ fs k := by
      have := perm.mem_iff.mp mem
      unfold sentTo at this
      obtain ⟨lp, mem', inside⟩ := List.mem_flatMap.mp (List.mem_filter.mp this).1
      exact ⟨_, List.mem_map_of_mem mem', inside⟩
    refine .cons ⟨carries, fun off => ?_, fun off => ?_, fun off => ?_⟩ .nil
    · have none' : gs.filterMap (fun f => f.choice.map fun e => (f.event.target, (⟨e.payload, e.value⟩ : spray.SprayPacketChoice))) = [] :=
      List.filterMap_eq_nil_iff.mpr fun f mem => by
        obtain ⟨k, at', inside⟩ := among mem
        rw [plain off k at' f inside]; rfl
      exact (none' ▸ carries.2.2.1).eq_nil
    · have := carries.2.1.1
      rw [no_records fun f mem => by obtain ⟨k, at', inside⟩ := among mem; exact bare off k at' f inside] at this
      exact this.eq_nil
    · have rows := carries.2.2.2
      apply List.Perm.eq_nil
      refine rows.trans ?_
      rw [List.filterMap_eq_nil_iff.mpr (by
        intro f mem
        obtain ⟨k, at', inside⟩ := among mem
        rw [noRows off k at' f inside]; rfl)]
  · have none' : bs.filter (fun a => a.1.val = v.val) = [] := List.filter_eq_nil_iff.mpr fun b mem is => some' ⟨b, mem, of_decide_eq_true is⟩
    refine ⟨[], by unfold sentFor; rw [none']; exact .nil, ?_, fun h => absurd h some', fun _ => by unfold sentFor; rw [none']; rfl⟩
    have : sentTo p w fs (number v) = [] := by
      unfold sentTo
      refine List.filter_eq_nil_iff.mpr fun f mem own => some' ?_
      obtain ⟨lp, mem', inside⟩ := List.mem_flatMap.mp mem
      obtain ⟨b, mem₁, own'⟩ := told.all lp mem' f inside
      exact ⟨b, mem₁, by rw [belongs_once own' (of_decide_eq_true own)]; simp [number]⟩
    rw [this]; exact .refl _

/-! ## The messages of all workers -/

open Classical in
/-- **A worker that merges as many batches as were sent to it merges all of them**, and so all messages for it. -/
theorem gathered {h : U64} {fs : Node → List Mail} {os : Fin n.val → List (Usize × cpu.rounds.Batch)} {r : Fin n.val → cpu.rounds.RoundReply}
    (told : ∀ v, Told p (W v) h fs y (os v) (r v)) (plain : S = false → ∀ v, ∀ k ∈ nodes (W v), ∀ f ∈ fs k, f.choice = none)
    (bare : HPCC = false → ∀ v, ∀ k ∈ nodes (W v), ∀ f ∈ fs k, f.record = none)
    (noRows : PORTS = false → ∀ v, ∀ k ∈ nodes (W v), ∀ f ∈ fs k, f.option = none) (v : Fin n.val) {bs : List cpu.rounds.Batch}
    (part : bs.Subperm ((List.finRange n.val).flatMap fun u => sentFor v.val (os u))) (count : bs.length = (List.finRange n.val).countP fun u => Has (r u).owners v.val) :
    ∃ gss, List.Forall₂ (Good HPCC S PORTS) bs gss ∧ gss.flatten.Perm ((List.finRange n.val).flatMap fun u => sentTo p (W u) fs (number v)) := by
  have each (u : Fin n.val) := sent_one (HPCC := HPCC) (S := S) (PORTS := PORTS) (told u) (fun off => plain off u) (fun off => bare off u) (fun off => noRows off u) v
  choose gss good perm one none' using each
  have len : ((List.finRange n.val).flatMap fun u => sentFor v.val (os u)).length = (List.finRange n.val).countP fun u => Has (r u).owners v.val := by
    refine flat_count (fun u => ?_) _
    have := (told u).reply.2.2 v.val
    split
    · next has => exact one u (this.mp has)
    · next no => exact none' u fun h => no (this.mpr h)
  have full := part.perm_of_length_le (by omega)
  obtain ⟨gs, rel, eq⟩ := List.perm_comp_forall₂ full (flat_forall good (List.finRange n.val))
  refine ⟨gs, rel, eq.flatten.trans ?_⟩
  rw [flat_flatten]
  exact flat_perm fun u _ => perm u

open Classical in
/-- A list is made of the parts that `P` gives each worker, if each element is for one worker. -/
theorem split_owned {k : Nat} {B : Type} {P : Fin k → B → Prop} {l : List B} (one : ∀ a ∈ l, ∃ v, P v a ∧ ∀ u, P u a → u = v) :
    l.Perm ((List.finRange k).flatMap fun v => l.filter fun a => P v a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨v, own, sole⟩ := one a List.mem_cons_self
    have split : (List.finRange k).flatMap (fun u => (a :: l).filter fun a => P u a) = (List.finRange k).flatMap fun u => (if u = v then [a] else []) ++ l.filter fun a => P u a := by
      refine List.flatMap_congr fun u _ => ?_
      by_cases h : u = v
      · subst h; simp [own]
      · have : ¬P u a := fun h' => h (sole u h')
        simp [h, this]
    rw [split]
    refine List.Perm.trans ?_ (flat_append _ _ _).symm
    have here : ((List.finRange k).flatMap fun u => if u = v then [a] else []) = [a] := by
      have go : ∀ s : List (Fin k), s.Nodup → (s.flatMap fun u => if u = v then [a] else []) = if v ∈ s then [a] else [] := by
        intro s
        induction s with
        | nil => simp
        | cons u s ih =>
          intro once
          obtain ⟨new, once⟩ := List.nodup_cons.mp once
          rw [List.flatMap_cons, ih once]
          by_cases h : u = v
          · subst h; simp [new]
          · simp [h, Ne.symm h]
      rw [go _ (List.nodup_finRange k), ite_eq_left (List.mem_finRange v)]
    rw [here]
    exact (ih fun a mem => one a (List.mem_cons_of_mem _ mem)).cons a

/-- All messages of the round are the messages for the workers. -/
theorem flight_split {h : U64} {fs : Node → List Mail} {os : Fin n.val → List (Usize × cpu.rounds.Batch)} {r : Fin n.val → cpu.rounds.RoundReply}
    (told : ∀ v, Told p (W v) h fs y (os v) (r v)) (few : ∀ v, ∀ b ∈ os v, b.1.val < n.val) (perm : all.Perm ((List.finRange n.val).flatMap fun v => nodes (W v))) :
    (all.flatMap fs).Perm ((List.finRange n.val).flatMap fun v => (List.finRange n.val).flatMap fun u => sentTo p (W u) fs (number v)) := by
  classical
  have one : (all.flatMap fs).Perm ((List.finRange n.val).flatMap fun u => (nodes (W u)).flatMap fs) := by
    have := perm.flatMap_right fs
    rwa [List.flatMap_assoc] at this
  refine one.trans (List.Perm.trans (flat_perm fun u _ => ?_) (flat_swap _ _ _))
  have eq : (nodes (W u)).flatMap fs = (W u).lps.val.flatMap fun lp => fs lp.node := by unfold nodes; rw [List.flatMap_map]
  rw [eq]
  refine split_owned (P := fun (v : Fin n.val) (f : Mail) => Belongs p f.event.target (number v)) fun f mem => ?_
  obtain ⟨lp, mem', inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨b, mem₁, own⟩ := (told u).all lp mem' f inside
  have eq : b.1 = number ⟨b.1.val, few u b mem₁⟩ := UScalar.eq_of_val_eq (by simp [number])
  refine ⟨⟨b.1.val, few u b mem₁⟩, eq ▸ own, fun v own' => Fin.ext ?_⟩
  have := congrArg UScalar.val (belongs_once own' own)
  simpa [number] using this

/-! ## One state for all workers -/

/-- The functions of the workers are one function, because a node has one worker. -/
theorem joined {k : Nat} {B : Type} {l : Fin k → List Node} (apart : ∀ v u, ∀ a, a ∈ l v → a ∈ l u → v = u) (f : Fin k → Node → B) (d : Node → B) :
    ∃ g : Node → B, ∀ v, ∀ a ∈ l v, g a = f v a := by
  classical
  refine ⟨fun a => if h : ∃ v, a ∈ l v then f h.choose a else d a, fun v a mem => ?_⟩
  have h : ∃ v, a ∈ l v := ⟨v, mem⟩
  dsimp only
  rw [dite_eq_left h, apart _ v a h.choose_spec mem]

/-! ## The reports -/

/-- **The reports name the least times** of what is pending and of what is on the way. -/
structure Due (minima : List (Option U64)) (all : List Node) (y : Node → Seat) (flight : List Mail) : Prop where
  real : ∀ t, some t ∈ minima → (∃ k ∈ all, ∃ e ∈ (y k).events, e.key.timeNs = t.val) ∨ ∃ f ∈ flight, f.event.key.time_ns.val = t.val
  pending : ∀ k ∈ all, ∀ e ∈ (y k).events, ∃ t, some t ∈ minima ∧ t.val ≤ e.key.timeNs
  flies : ∀ f ∈ flight, ∃ t, some t ∈ minima ∧ t.val ≤ f.event.key.time_ns.val

/-- After the merges the same reports name the least times of what is pending. -/
theorem Due.reports {minima : List (Option U64)} {flight : List Mail} (due : Due minima all y flight) (merged : Merged m all flight y z) :
    HorizonProof.Reports minima (all.flatMap fun k => (z k).events) := by
  have mem (e : Event) : e ∈ all.flatMap (fun k => (z k).events) ↔ ∃ k ∈ all, e ∈ (z k).events := List.mem_flatMap
  refine ⟨fun t told => ?_, fun e inside => ?_⟩
  · rcases due.real t told with ⟨k, mem', e, inside, is⟩ | ⟨f, mem', is⟩
    · exact ⟨e, (mem e).mpr ((Merged.events merged e).mpr (.inl ⟨k, mem', inside⟩)), is⟩
    · exact ⟨f.shown m, (mem _).mpr ((Merged.events merged _).mpr (.inr ⟨f, mem', rfl⟩)), is⟩
  · rcases (Merged.events merged e).mp ((mem e).mp inside) with ⟨k, mem', inside⟩ | ⟨f, mem', rfl⟩
    · exact due.pending k mem' e inside
    · exact due.flies f mem'

/-- **If each worker replied, the coordinator has all their reports, and no other.** -/
theorem Taken.minima {J : Type} {s s' : cpu.rounds.Coordinator J} {rs : List (cpu.rounds.Reply J)} (taken : Taken s rs s') (len : rs.length = s.replied.val.length)
    (len' : s.least_ns.val.length = s.replied.val.length) (told : ∀ r ∈ rs, ∃ l, reports r = some l) (t : U64) :
    some t ∈ s'.least_ns.val ↔ ∃ r ∈ rs, reports r = some (some t) := by
  constructor
  · intro mem
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
    have less := (List.getElem?_eq_some_iff.mp at').1
    rw [taken.size.1, len'] at less
    have full := (List.subperm_of_subset taken.once (l₂ := List.range s.replied.val.length) fun i h => by
      obtain ⟨r, h', rfl⟩ := List.mem_map.mp h
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp (taken.fresh r h')).1).perm_of_length_le (by simp [len])
    obtain ⟨r, mem', rfl⟩ := List.mem_map.mp (full.mem_iff.mpr (List.mem_range.mpr less))
    obtain ⟨l, is⟩ := told r mem'
    have := taken.least r mem' l is
    rw [at'] at this
    cases this
    exact ⟨r, mem', is⟩
  · rintro ⟨r, mem, is⟩
    exact List.mem_of_getElem? (taken.least r mem _ is)

/-- The reports of a round. -/
theorem due_round {h : U64} {fs : Node → List Mail} {os : Fin n.val → List (Usize × cpu.rounds.Batch)} {r : Fin n.val → cpu.rounds.RoundReply}
    (told : ∀ v, Told p (W v) h fs y (os v) (r v)) (perm : all.Perm ((List.finRange n.val).flatMap fun v => nodes (W v))) {minima : List (Option U64)}
    (are : ∀ t, some t ∈ minima ↔ ∃ v, (r v).least_ns = some t) : Due minima all y (all.flatMap fs) := by
  have owner {k : Node} (mem : k ∈ all) : ∃ v, ∃ lp ∈ (W v).lps.val, lp.node = k := by
    obtain ⟨v, _, mem⟩ := List.mem_flatMap.mp (perm.mem_iff.mp mem)
    obtain ⟨lp, mem, is⟩ := List.mem_map.mp mem
    exact ⟨v, lp, mem, is⟩
  have inside {v : Fin n.val} {lp : cpu.CpuLp H M} (mem : lp ∈ (W v).lps.val) : lp.node ∈ all :=
    perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map_of_mem mem⟩)
  have some' (v : Fin n.val) : match (r v).least_ns with
      | none => ∀ lp ∈ (W v).lps.val, (y lp.node).events = [] ∧ fs lp.node = []
      | some t => (∀ lp ∈ (W v).lps.val, (∀ e ∈ (y lp.node).events, t.val ≤ e.key.timeNs) ∧ ∀ f ∈ fs lp.node, t.val ≤ f.event.key.time_ns.val) ∧
        ∃ lp ∈ (W v).lps.val, (∃ e ∈ (y lp.node).events, e.key.timeNs = t.val) ∨ ∃ f ∈ fs lp.node, f.event.key.time_ns.val = t.val := (told v).least
  refine ⟨fun t mem => ?_, fun k mem e here => ?_, fun f mem => ?_⟩
  · obtain ⟨v, is⟩ := (are t).mp mem
    have := some' v
    rw [is] at this
    obtain ⟨_, lp, mem, h | ⟨f, h, is⟩⟩ := this
    · exact .inl ⟨_, inside mem, h⟩
    · exact .inr ⟨f, List.mem_flatMap.mpr ⟨_, inside mem, h⟩, is⟩
  · obtain ⟨v, lp, own, rfl⟩ := owner mem
    have := some' v
    cases is : (r v).least_ns with
    | none => rw [is] at this; rw [(this lp own).1] at here; cases here
    | some t => rw [is] at this; exact ⟨t, (are t).mpr ⟨v, is⟩, (this.1 lp own).1 e here⟩
  · obtain ⟨k, mem, here⟩ := List.mem_flatMap.mp mem
    obtain ⟨v, lp, own, rfl⟩ := owner mem
    have := some' v
    cases is : (r v).least_ns with
    | none => rw [is] at this; rw [(this lp own).2] at here; cases here
    | some t => rw [is] at this; exact ⟨t, (are t).mpr ⟨v, is⟩, (this.1 lp own).2 f here⟩

end ThreadCode
