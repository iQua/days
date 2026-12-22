import Proof.Nvls.Bindings

/-!
From checked receipts to all and only the inputs of a stripe. Imported
runs are strictly increasing. Thus testing the channel of each internal
predecessor and counting them suffices. The external runs are compared
after filtering out those predecessors, with equality at a physical host.
Private timers cannot appear at an entry by the shared group check.
-/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

def InternalInput (a : Index) (e : Action) (i : Nat) :=
  e.isTimer = true ∧ ∃ s, (a.read i).kind = .wire s ∧
    validate.nvls.receipt s (word32 (channel a.width.val e.index)) = ok true

structure Inputs (a : Index) (e : Action) (ids : List Nat) : Prop where
  count : validate.nvls.entry_count a.n e.isTimer (word32 ids.length) = ok true
  each : ∀ i ∈ ids, InternalInput a e i

structure Entry (a : Index) (e : Action) (x : IndexedRow) : Prop where
  outside : ∀ i ∈ x.acks, i ∉ a.ids
  localRun : x.acks.Perm (a.enter x.source.val).1
  external : (a.external x.inbound).Perm (a.enter x.source.val).2.1
  inputs : Inputs a e (a.internal x.inbound)

def localOne : List Nat → Option U64
  | [i] => some (word64 i)
  | _ => none

def CheckWait (a : Index) (e : Action) (x : IndexedRow) :=
  if e.entry then Entry a e x
  else validate.nvls.gate (localOne x.acks) (word32 x.inbound.length)
    (word64 (a.fid (.reduce e.index))) = ok true

def Outside (a : Index) (w : Waits) := ∀ i ∈ w.1 ++ w.2.1, i ∉ a.ids

structure ExactWait (a : Index) (p : Profile) (e : Action) (x : IndexedRow) : Prop where
  external : e.entry = true → Outside a (a.enter x.source.val)
  waits : HasWaits x (requiredWaits p a.fid e (a.enter x.source.val))

variable {a : Index} {p : Profile} {e f : Action} {x : IndexedRow} {i j : Nat}

private theorem internal_iff (b : Bindings a p) (he : e ∈ p.actions) (hi : i ∈ a.ids) :
    InternalInput a e i ↔ i ∈ (e.inbound p).map a.fid := by
  have limit : channel a.width.val e.index < 2^32 := by
    have bound := b.shape.widthBound
    have active := action_index_lt b.shape.valid he
    unfold channel
    omega
  constructor
  · rintro ⟨timer,s,kind,receipt⟩
    obtain ⟨f,hf,id,row⟩ := b.read hi
    have r := row.wire kind
    obtain ⟨ch,tag⟩ := (receipt_iff ..).mp receipt
    have val : s.channel.val = channel a.width.val e.index := by
      rw [ch,word32_val limit]
    have index : f.index = e.index := Nat.add_left_cancel (r.channel.symm.trans val)
    have phase := r.phase.symm.trans tag
    have wire := r.wire
    refine List.mem_map.mpr ⟨f,?_,id⟩
    have valid := (mem_actions b.shape.valid).mp hf
    cases e <;> cases f <;> try contradiction
    simp only [Action.index] at index
    cases index
    exact input_iff.mpr ⟨rfl,valid.2⟩
  · intro mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    have valid := (wait_decreases b.shape.valid he (List.mem_append_right _ hf)).1
    have facts : e.isTimer = true ∧ f.isTimer = false ∧
        f.index = e.index ∧ phaseOf f = .Reduce := by
      cases e with
      | send | deliver => simp [Action.inbound] at hf
      | reduce j =>
        obtain ⟨_,_,_,rfl⟩ := mem_inputs.mp hf
        exact ⟨rfl,rfl,rfl,rfl⟩
    have role := (b.rows f valid).role
    rw [ExactRole,ite_eq_right (by simp [facts.2.1])] at role
    obtain ⟨s,kind,ok,_⟩ := role
    refine ⟨facts.1,s,kind,(receipt_iff ..).mpr ⟨?_,ok.phase.trans facts.2.2.2⟩⟩
    rw [UScalar.eq_equiv,ok.channel,facts.2.2.1,word32_val limit]

private theorem inbound_nodup (b : Bindings a p) (he : e ∈ p.actions) :
    ((e.inbound p).map a.fid).Nodup := by
  have nd : (e.inbound p).Nodup := by
    cases e with
    | send | deliver => exact List.nodup_nil
    | reduce j =>
      exact List.Nodup.map (f := Action.send j) (fun _ _ eq => (Action.send.inj eq).2)
        (List.nodup_range.filter _)
  apply nd.map_on
  intro f hf g hg eq
  have mf := (wait_decreases b.shape.valid he (List.mem_append_right _ hf)).1
  have mg := (wait_decreases b.shape.valid he (List.mem_append_right _ hg)).1
  have same : a.row f = a.row g := congrArg a.read eq
  exact Bound.unique b.shape mf mg (b.rows f mf) (same.symm ▸ b.rows g mg)

theorem inputs_iff (t : Table a) (b : Bindings a p) (he : e ∈ p.actions) :
    Inputs a e (a.internal (a.row e).inbound) ↔
      (a.internal (a.row e).inbound).Perm ((e.inbound p).map a.fid) := by
  have hit := b.present he
  have npos : 0 < a.n.val := by
    rw [← b.shape.ranks]
    have := ranks_two b.shape.valid
    omega
  have small : (a.internal (a.row e).inbound).length < 2^32 :=
    Nat.lt_of_le_of_lt (List.length_filter_le ..) (t.run _ hit)
  have len : ((e.inbound p).map a.fid).length =
      if e.isTimer then a.n.val - 1 else 0 := by
    rw [List.length_map,← b.shape.ranks]
    cases e <;> simp [Action.inbound,Action.isTimer,input_length b.shape.valid]
  have check := entry_count_iff a.n e.isTimer (word32 (a.internal (a.row e).inbound).length) npos
  rw [word32_val small,← len] at check
  have seen : ∀ i ∈ a.internal (a.row e).inbound,
      InternalInput a e i ↔ i ∈ (e.inbound p).map a.fid := by
    intro i hi
    exact internal_iff b he (of_decide_eq_true (List.mem_filter.mp hi).2)
  constructor
  · intro chosen
    exact full_list ((t.increasing _ hit).2.nodup.filter _) (inbound_nodup b he)
      (fun {i} hi => (seen i hi).mp (chosen.each i hi)) (check.mp chosen.count)
  · intro perm
    exact ⟨check.mpr perm.length_eq, fun i hi => (seen i hi).mpr (perm.subset hi)⟩


private theorem split_run (a : Index) (ids : List Nat) :
    (a.external ids ++ a.internal ids).Perm ids := by
  simpa [Index.external,Index.internal] using List.filter_append_perm (fun i => decide (i ∉ a.ids)) ids

private theorem runs (b : Bindings a p) (he : e ∈ p.actions)
    (outside : Outside a (a.enter x.source.val))
    (perm : x.inbound.Perm ((a.enter x.source.val).2.1 ++ (e.inbound p).map a.fid)) :
    (a.external x.inbound).Perm (a.enter x.source.val).2.1 ∧
      (a.internal x.inbound).Perm ((e.inbound p).map a.fid) := by
  have ext i hi := outside i (List.mem_append_right _ hi)
  have own : ∀ i ∈ (e.inbound p).map a.fid, i ∈ a.ids := by
    intro i hi
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
    exact b.present (wait_decreases b.shape.valid he (List.mem_append_right _ hf)).1
  constructor
  · have eq := perm.filter (fun i => decide (i ∉ a.ids))
    rw [List.filter_append,List.filter_eq_self.mpr (fun i hi => decide_eq_true (ext i hi)),
      (List.filter_eq_nil_iff (l := (e.inbound p).map a.fid)).mpr (fun i hi => by simp [own i hi]),List.append_nil] at eq
    exact eq
  · have eq := perm.filter (fun i => decide (i ∈ a.ids))
    rw [List.filter_append,(List.filter_eq_nil_iff (l := (a.enter x.source.val).2.1)).mpr (fun i hi => by simp [ext i hi]),
      List.filter_eq_self.mpr (fun i hi => decide_eq_true (own i hi)),List.nil_append] at eq
    exact eq

private theorem incoming_bytes (t : Table a) (b : Bindings a p) (he : e ∈ p.actions)
    (perm : (a.row e).inbound.Perm
      ((a.enter (a.row e).source.val).2.1 ++ (e.inbound p).map a.fid)) :
    (a.row e).required = (a.enter (a.row e).source.val).2.2 + payload p (e.inbound p) := by
  have hit := b.present he
  have bytes : (a.row e).required = ((a.row e).inbound.map a.size).sum := t.bytes _ hit
  have ext : (a.enter (a.row e).source.val).2.2 =
      ((a.enter (a.row e).source.val).2.1.map a.size).sum := t.external _ hit
  rw [bytes,(perm.map a.size).sum_nat,List.map_append,List.sum_append_nat,ext,List.map_map,payload]
  have same : (e.inbound p).map (a.size ∘ a.fid) = (e.inbound p).map (Action.bytes p) := by
    apply List.map_congr_left
    intro f hf
    exact (b.rows f (wait_decreases b.shape.valid he (List.mem_append_right _ hf)).1).size
  rw [same]

private theorem entry_iff (t : Table a) (b : Bindings a p) (he : e ∈ p.actions)
    (entry : e.entry = true) :
    Entry a e (a.row e) ↔ ExactWait a p e (a.row e) := by
  have localNil : e.localWaits = [] := by cases e <;> first | rfl | contradiction
  constructor
  · intro ok
    have perm := (split_run a (a.row e).inbound).symm.trans
      (ok.external.append ((inputs_iff t b he).mp ok.inputs))
    refine ⟨fun _ i hi => ?_,?_⟩
    · rcases List.mem_append.mp hi with ack | arrived
      · exact ok.outside _ (ok.localRun.symm.subset ack)
      · exact of_decide_eq_true (List.mem_filter.mp (ok.external.symm.subset arrived)).2
    · simp only [requiredWaits,entry,↓reduceIte,localNil,List.map_nil,List.append_nil]
      exact ⟨ok.localRun,perm,incoming_bytes t b he perm⟩
  · intro ok
    have w := ok.waits
    simp only [requiredWaits,entry,↓reduceIte,localNil,List.map_nil,List.append_nil] at w
    have outside := ok.external entry
    obtain ⟨external,inside⟩ := runs b he outside w.inbound
    exact ⟨fun i hi => outside i (List.mem_append_left _ (w.acks.subset hi)),
      w.acks,external,(inputs_iff t b he).mpr inside⟩

theorem Entry.agree (t : Table a) {y : IndexedRow}
    (left : Entry a e x) (right : Entry a f y)
    (hx : ∃ i ∈ a.ids, x = a.read i) (hy : ∃ i ∈ a.ids, y = a.read i)
    (host : x.source = y.source) :
    x.acks = y.acks ∧ a.external x.inbound = a.external y.inbound := by
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  have ack := left.localRun
  have got := left.external
  rw [host] at ack got
  have asymm (l r : Nat) (_ : l < r) (_ : r < l) : l = r := by omega
  exact ⟨List.Perm.eq_of_pairwise (fun l r _ _ => asymm l r)
      (t.increasing i hi).1 (t.increasing j hj).1 (ack.trans right.localRun.symm),
    List.Perm.eq_of_pairwise (fun l r _ _ => asymm l r)
      ((t.increasing i hi).2.filter _) ((t.increasing j hj).2.filter _)
      (got.trans right.external.symm)⟩


private theorem local_one_iff {xs : List Nat} {v : Nat} (small : ∀ i ∈ xs, i < 2^64)
    (bound : v < 2^64) :
    localOne xs = some (word64 v) ↔ xs = [v] := by
  match xs with
  | [] | _ :: _ :: _ => simp [localOne]
  | [i] =>
    rw [localOne,Option.some.injEq,UScalar.eq_equiv,word64_val (small i (by simp)),word64_val bound]
    simp

private theorem broadcast_iff (t : Table a) (b : Bindings a p) (he : e ∈ p.actions)
    (entry : e.entry = false) :
    validate.nvls.gate (localOne (a.row e).acks) (word32 (a.row e).inbound.length)
      (word64 (a.fid (.reduce e.index))) = ok true ↔ ExactWait a p e (a.row e) := by
  have hit := b.present he
  have timer : Action.reduce e.index ∈ p.actions :=
    (mem_actions b.shape.valid).mpr (action_index_lt b.shape.valid he)
  have bound := t.bounds _ (b.present timer)
  have localRun : e.localWaits = [.reduce e.index] := by cases e <;> first | rfl | contradiction
  have inRun : e.inbound p = [] := by cases e <;> first | rfl | contradiction
  have bytes : (a.row e).required = ((a.row e).inbound.map a.size).sum := t.bytes _ hit
  rw [gate_iff,local_one_iff (xs := (a.row e).acks) (t.ackBound _ hit) bound,
    word32_val (x := (a.row e).inbound.length) (t.run _ hit),
    List.length_eq_zero_iff]
  constructor
  · rintro ⟨localEq,inEq⟩
    refine ⟨by simp [entry],?_⟩
    simpa [requiredWaits,entry,inRun,localRun,localEq,inEq,bytes,payload] using
      (show HasWaits (a.row e) ([a.fid (.reduce e.index)],[],0) from
        ⟨List.perm_singleton.mpr localEq,by rw [inEq],by simp [bytes,inEq]⟩)
  · intro exactWait
    have localEq := exactWait.waits.acks
    have inEq := exactWait.waits.inbound
    simpa [requiredWaits,entry,localRun,inRun] using And.intro localEq inEq

theorem check_wait_iff (t : Table a) (b : Bindings a p) (he : e ∈ p.actions) :
    CheckWait a e (a.row e) ↔ ExactWait a p e (a.row e) := by
  unfold CheckWait
  cases entry : e.entry with
  | true => exact entry_iff t b he entry
  | false => exact broadcast_iff t b he entry


def Index.eachChannel (a : Index) : Bool :=
  (List.range a.k.val).all fun j => a.ids.countP (a.atChannel j) == 2 * (a.n.val - 1)

/-- The aggregate cardinality in HeaderPass is the sum obtained from
these two checks. Here we also recover both checks in their original
form, using the positions at every channel, not just the aggregate. -/
theorem Bindings.summary (b : Bindings a p) :
    validate.nvls.judge (a.id,a.n,a.total) a.k a.eachChannel a.width a.previous a.gpus = ok true ∧
    a.ids.countP a.isTimer = a.k.val := by
  have every : a.eachChannel = true := by
    simp only [Index.eachChannel,List.all_eq_true,List.mem_range,beq_iff_eq,← b.shape.stripes]
    exact fun j hj => b.every_channel hj
  have checks := b.shape.dimensions
  have count := checks.2.2.2.2.2.2.1
  rw [every.trans count.symm,judge_iff]
  exact ⟨checks,b.timer_count⟩

structure Accepted (a : Index) (d : U64) : Prop where
  header : HeaderPass a
  judge : validate.nvls.judge (a.id,a.n,a.total) a.k a.eachChannel a.width a.previous a.gpus = ok true
  timers : a.ids.countP a.isTimer = a.k.val
  rows : ∀ e ∈ (a.reconstructed d).actions,
    a.fid e ∈ a.ids ∧ CheckRow a (a.reconstructed d) e (a.row e)
  waits : ∀ e ∈ (a.reconstructed d).actions, CheckWait a e (a.row e)

structure Schedule (a : Index) (p : Profile) : Prop extends Bindings a p where
  waits : ∀ e ∈ p.actions, ExactWait a p e (a.row e)

theorem accepted_iff (t : Table a) {d : U64} (hd : 0 < d.val) :
    Accepted a d ↔ Schedule a (a.reconstructed d) := by
  constructor
  · intro run
    have b := bindings_of_scan t (run.header.reconstruct hd) run.rows
    exact ⟨b,fun e he => (check_wait_iff t b he).mp (run.waits e he)⟩
  · intro s
    have b := s.toBindings
    exact ⟨s.shape.checked,b.summary.1,b.summary.2,
      fun e he => ⟨b.present he,(check_row_iff s.shape he).mpr (s.rows e he)⟩,
      fun e he => (check_wait_iff t b he).mpr (s.waits e he)⟩

/-! The validator visits the timer and both directions of each
one-based nonhead step. A lookup uses the live slot slice. -/

def readHead (a : Index) (j : U32) : Result U32 := do
  let slot ← j % word32 a.slots.length
  Slice.index_usize a.slots (UScalar.cast .Usize slot)

theorem Shape.read_head (s : Shape a p) (j : U32) :
    ∃ h, readHead a j = ok h ∧ h.val = p.head j.val := by
  have pos : 0 < a.slots.length := by rw [s.headsLength]; exact heads_pos s.valid
  have short := word32_val (x := a.slots.length) (by rw [s.headsLength]; exact s.headBound)
  obtain ⟨slot,run,modulo⟩ := success (U32.rem_spec j (y := word32 a.slots.length)
    (by rw [short]; exact Nat.ne_of_gt pos))
  rw [short] at modulo
  have hi : (UScalar.cast .Usize slot).val < a.slots.length := by
    rw [U32.cast_Usize_val_eq,modulo]
    exact Nat.mod_lt _ pos
  obtain ⟨head,get,val⟩ := success (Slice.index_usize_spec a.slots _ hi)
  refine ⟨head,by rw [readHead,run,bind_ok,get],?_⟩
  rw [Profile.head,s.heads,List.length_map]
  have lt := Nat.mod_lt j.val pos
  simp [val,modulo,List.getD_eq_getElem?_getD,lt]

def Visits (a : Index) (P : Action → Prop) : Prop :=
  ∀ j : U32, j.val < a.k.val →
    ∃ h, readHead a j = ok h ∧ P (.reduce j.val) ∧
    ∀ i : U32, 0 < i.val → i.val < a.n.val →
      ∃ r, nvls.peer h i = ok r ∧ P (.send j.val r.val) ∧ P (.deliver j.val r.val)

theorem visits_iff (s : Shape a p) (P : Action → Prop) :
    Visits a P ↔ ∀ e ∈ p.actions, P e := by
  constructor
  · intro scan
    have stripe (j : Nat) (hj : j < p.stripes) :
        P (.reduce j) ∧ ∀ r < p.ranks, r ≠ p.head j → P (.send j r) ∧ P (.deliver j r) := by
      have jv := word32_val (x := j) (by have := stripes_bound s.valid;omega)
      obtain ⟨h,get,timer,peers⟩ := scan (word32 j) (by rwa [jv,← s.stripes])
      obtain ⟨x,read,xv⟩ := s.read_head (word32 j)
      rw [get,Result.ok.injEq] at read
      rw [jv,← read] at xv
      rw [jv] at timer peers
      refine ⟨timer,?_⟩
      intro r hr ne
      have bound := step_bounds (head_lt s.valid j) hr ne
      let i := step (p.head j) r
      have iv := word32_val (x := i) (Nat.lt_trans bound.2 (rank_bound s.valid))
      have lo : 0 < (word32 i).val := by rw [iv];exact bound.1
      have hi : (word32 i).val < a.n.val := by rw [iv,← s.ranks];exact bound.2
      obtain ⟨y,atPeer,sent⟩ := peers (word32 i) lo hi
      obtain ⟨z,run,zv⟩ := peer_refines h (word32 i) lo
      rw [atPeer,Result.ok.injEq] at run
      rw [← run,xv,iv,peer_step ne] at zv
      rwa [zv] at sent
    intro e he
    have ok := (mem_actions s.valid).mp he
    cases e with
    | send j r => exact ((stripe _ ok.1).2 _ ok.2.1 ok.2.2).1
    | reduce j => exact (stripe _ ok).1
    | deliver j r => exact ((stripe _ ok.1).2 _ ok.2.1 ok.2.2).2
  · intro all j hj
    rw [← s.stripes] at hj
    obtain ⟨h,get,hv⟩ := s.read_head j
    refine ⟨h,get,all _ ((mem_actions s.valid).mpr hj),?_⟩
    intro i lo hi
    rw [← s.ranks] at hi
    obtain ⟨r,run,rv⟩ := peer_refines h i lo
    rw [hv] at rv
    have valid : r.val < p.ranks ∧ r.val ≠ p.head j.val := by
      rw [rv]
      exact peer_bounds _ lo hi
    exact ⟨r,run,all _ ((mem_actions s.valid).mpr ⟨hj,valid⟩),
      all _ ((mem_actions s.valid).mpr ⟨hj,valid⟩)⟩

theorem indexed_iff (t : Table a) {d : U64} (hd : 0 < d.val) :
    HeaderPass a ∧ Visits a (fun e => a.fid e ∈ a.ids ∧
      CheckRow a (a.reconstructed d) e (a.row e) ∧ CheckWait a e (a.row e)) ↔
    Schedule a (a.reconstructed d) := by
  constructor
  · rintro ⟨header,loop⟩
    have shape := header.reconstruct hd
    have all := (visits_iff shape _).mp loop
    have b := bindings_of_scan t shape (fun e he => ⟨(all e he).1,(all e he).2.1⟩)
    exact ⟨b,fun e he => (check_wait_iff t b he).mp (all e he).2.2⟩
  · intro schedule
    have check := (accepted_iff t hd).mpr schedule
    exact ⟨check.header,(visits_iff schedule.shape _).mpr fun e he =>
      ⟨(check.rows e he).1,(check.rows e he).2,check.waits e he⟩⟩

end NvlsProof
