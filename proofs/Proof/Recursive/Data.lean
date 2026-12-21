import Proof.Recursive.Volume

/-! Symbolic dataflow on the scheduled wire intervals. A symbolic item names
one logical block and one original contributor. The exchange below takes the
two endpoints' preceding data and uses only membership of the transmitted
blocks. The ownership and contribution formulas are invariants of that run. -/

namespace RecursiveSpec

variable {d k r b i : Nat} {p : Profile} {e : Edge}

/-! ## Two independent partitions -/

theorem owns_succ (d r b : Nat) :
    owns (d+1) r b ↔ owns d r b ∧ bit d b = bit d r := by
  unfold owns bit
  rw [Nat.pow_succ]
  constructor
  · intro eq
    constructor
    · rw [← Nat.mod_mul_right_mod b (2^d) 2, eq, Nat.mod_mul_right_mod]
    · rw [← Nat.mod_mul_right_div_self b (2^d) 2, eq, Nat.mod_mul_right_div_self]
  · rintro ⟨low,high⟩
    rw [Nat.mod_mul, Nat.mod_mul, low, high]

theorem contributes_step (d r i : Nat) :
    contributes d r i ↔ contributes (d+1) r i ∧ bit d i = bit d r := by
  unfold contributes bit
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

theorem owns_peer (d r b : Nat) : owns d (peer d r) b ↔ owns d r b := by
  rw [owns, owns, peer_mod]

theorem contributes_peer (d r i : Nat) :
    contributes (d+1) (peer d r) i ↔ contributes (d+1) r i := by
  rw [contributes, contributes, peer_div]

private theorem side (d r x : Nat) : bit d x = bit d r ∨ bit d x = bit d (peer d r) := by
  have := bit_lt d x
  have := bit_lt d r
  rw [bit_peer]
  omega

theorem owns_split (d r b : Nat) :
    owns d r b ↔ owns (d+1) r b ∨ owns (d+1) (peer d r) b := by
  rw [owns_succ, owns_succ, owns_peer, ← and_or_left, and_iff_left (side d r b)]

theorem owns_disjoint (d r b : Nat) :
    ¬ (owns (d+1) r b ∧ owns (d+1) (peer d r) b) := by
  rw [owns_succ, owns_succ, bit_peer]
  omega

theorem contributes_split (d r i : Nat) :
    contributes (d+1) r i ↔ contributes d r i ∨ contributes d (peer d r) i := by
  rw [contributes_step d r i, contributes_step d (peer d r) i, contributes_peer,
    ← and_or_left, and_iff_left (side d r i)]

theorem contributes_disjoint (d r i : Nat) :
    ¬ (contributes d r i ∧ contributes d (peer d r) i) := by
  rw [contributes_step d r i, contributes_step d (peer d r) i, bit_peer]
  omega

theorem opposite_blocks (h : p.fits = true) (he : e ∈ edges p) :
    b ∈ (e.opposite p).blocks p ↔ b < p.ranks ∧
      owns (e.depth p + 1) (if e.gather then e.target p else e.rank) b := by
  rw [mem_blocks h (opposite_mem h he), opposite_target]
  rfl

/-- The two crossing messages partition the old interval in scatter
and the new interval in gather. -/
theorem exchange_cover (h : p.fits = true) (he : e ∈ edges p) :
    b ∈ e.blocks p ∨ b ∈ (e.opposite p).blocks p ↔ b < p.ranks ∧ owns (e.depth p) e.rank b := by
  rw [mem_blocks h he, opposite_blocks h he, ← and_or_left, owns_split (e.depth p) e.rank b]
  cases g : e.gather <;> simp [Edge.target, or_comm]

theorem exchange_disjoint (h : p.fits = true) (he : e ∈ edges p) :
    ¬ (b ∈ e.blocks p ∧ b ∈ (e.opposite p).blocks p) := by
  rw [mem_blocks h he, opposite_blocks h he]
  have disjoint := owns_disjoint (e.depth p) e.rank b
  cases g : e.gather
  · exact fun h => disjoint ⟨h.2.2,h.1.2⟩
  · exact fun h => disjoint ⟨h.1.2,h.2.2⟩

/-- The gather message from the peer travels on the same byte interval
as the prior scatter message to the peer, with the same ordered blocks. -/
theorem inverse_gather (hd : d < p.depth) (r : Nat) :
    let scatter : Edge := ⟨false,r,d+1⟩
    let gather : Edge := ⟨true,r,p.depth-d⟩
    scatter.target p = gather.target p ∧
    scatter.chunk p = (gather.opposite p).chunk p ∧
    scatter.blocks p = (gather.opposite p).blocks p ∧
    (scatter.opposite p).chunk p = gather.chunk p ∧
    (scatter.opposite p).blocks p = gather.blocks p := by
  have revDepth : p.depth - (p.depth-d) = d := by omega
  simp [Edge.target, Edge.opposite, Edge.chunk, Edge.blocks, Edge.depth,
    start, revDepth, peer_involutive]

/-! ## Symbolic execution

The state records the original inputs available at each rank. At a
scatter step the sender discards the transmitted blocks. At a gather
step it keeps them. In both cases it incorporates the peer's payload. -/

abbrev Contents := Nat → Nat → Nat → Prop

def sent (p : Profile) (s : Contents) (e : Edge) (b i : Nat) : Prop :=
  s e.rank b i ∧ b ∈ e.blocks p

def retained (p : Profile) (s : Contents) (e : Edge) (b i : Nat) : Prop :=
  s e.rank b i ∧ (e.gather = true ∨ b ∉ e.blocks p)

def exchange (p : Profile) (s : Contents) (e : Edge) (b i : Nat) : Prop :=
  retained p s e b i ∨ sent p s (e.opposite p) b i

def run (p : Profile) (g : Bool) (initial : Contents) : Nat → Contents
  | 0 => initial
  | step+1 => fun r => exchange p (run p g initial step) ⟨g,r,step+1⟩

def inputs (p : Profile) : Contents := fun r b i => b < p.ranks ∧ i = r

def single : Contents := fun r b i => b = r ∧ i = b

def Scatter (p : Profile) (d : Nat) (s : Contents) : Prop :=
  ∀ r < p.ranks, ∀ b i, s r b i ↔ b < p.ranks ∧ i < p.ranks ∧ scatterData d r b i

def Gather (p : Profile) (reduced : Bool) (d : Nat) (s : Contents) : Prop :=
  ∀ r < p.ranks, ∀ b i, s r b i ↔ b < p.ranks ∧ i < p.ranks ∧ gatherData reduced d r b i

variable {s : Contents} {reduced : Bool}

/-- Both operands of a scatter merge concern exactly the retained
half. Their contributor sets are disjoint and exhaust the next group. -/
theorem scatter_exchange (h : p.fits = true) (he : e ∈ edges p) (g : e.gather = false)
    (state : Scatter p (e.depth p) s) (b i : Nat) :
    ¬ (retained p s e b i ∧ sent p s (e.opposite p) b i) ∧
    (exchange p s e b i ↔ b < p.ranks ∧ i < p.ranks ∧ scatterData (e.depth p+1) e.rank b i) := by
  let keep := b < p.ranks ∧ i < p.ranks ∧ owns (e.depth p+1) e.rank b
  have split := owns_split (e.depth p) e.rank b
  have kept : retained p s e b i ↔ keep ∧ contributes (e.depth p) e.rank i := by
    rw [retained, state _ (mem_edges.mp he).2.1, scatterData, mem_blocks h he, g]
    simp only [Bool.false_eq_true, false_or, ↓reduceIte]
    constructor
    · rintro ⟨⟨hb,hi,old,got⟩,absent⟩
      exact ⟨⟨hb,hi,(split.mp old).resolve_right (fun x => absent ⟨hb,x⟩)⟩,got⟩
    · rintro ⟨⟨hb,hi,now⟩,got⟩
      exact ⟨⟨hb,hi,split.mpr (.inl now),got⟩, fun x => owns_disjoint _ _ _ ⟨now,x.2⟩⟩
  have incoming : sent p s (e.opposite p) b i ↔ keep ∧ contributes (e.depth p) (e.target p) i := by
    rw [sent, opposite_blocks h he, g, show (e.opposite p).rank = e.target p from rfl,
      state _ (target_lt h he), scatterData]
    simp only [Bool.false_eq_true, ↓reduceIte, Edge.target, owns_peer]
    exact ⟨fun ⟨⟨hb,hi,_,got⟩,_,now⟩ => ⟨⟨hb,hi,now⟩,got⟩,
      fun ⟨⟨hb,hi,now⟩,got⟩ => ⟨⟨hb,hi,split.mpr (.inl now),got⟩,hb,now⟩⟩
  rw [exchange, kept, incoming, ← and_or_left]
  exact ⟨fun ⟨x,y⟩ => contributes_disjoint _ _ _ ⟨x.2,y.2⟩, by
    rw [Edge.target, ← contributes_split]
    simp only [keep, scatterData, and_assoc]⟩

/-- In gather the two operands have disjoint blocks. Each block retains
its own set of contributors, including in a standalone gather. -/
theorem gather_exchange (h : p.fits = true) (he : e ∈ edges p) (g : e.gather = true)
    (state : Gather p reduced (e.depth p+1) s) (b i : Nat) :
    ¬ (retained p s e b i ∧ sent p s (e.opposite p) b i) ∧
    (exchange p s e b i ↔ b < p.ranks ∧ i < p.ranks ∧ gatherData reduced (e.depth p) e.rank b i) := by
  let items := b < p.ranks ∧ i < p.ranks ∧ (reduced = true ∨ i = b)
  have kept : retained p s e b i ↔ items ∧ owns (e.depth p+1) e.rank b := by
    rw [retained, state _ (mem_edges.mp he).2.1, g]
    simp [items, gatherData, and_assoc, and_left_comm, and_comm]
  have incoming : sent p s (e.opposite p) b i ↔ items ∧ owns (e.depth p+1) (e.target p) b := by
    rw [sent, opposite_blocks h he, g, show (e.opposite p).rank = e.target p from rfl,
      state _ (target_lt h he)]
    simp [items, gatherData, and_assoc, and_left_comm, and_comm]
  rw [exchange, kept, incoming, ← and_or_left]
  exact ⟨fun ⟨x,y⟩ => owns_disjoint _ _ _ ⟨x.2,y.2⟩, by
    rw [Edge.target, ← owns_split]
    simp only [items, gatherData, and_assoc, and_left_comm, and_comm]⟩

/-! ## Complete phases and rank order -/

theorem scatter_run (h : p.fits = true) (hg : false ∈ p.op.phases) (hd : d ≤ p.depth) :
    Scatter p d (run p false (inputs p) d) := by
  induction d with
  | zero =>
    intro r hr b i
    simp [run, inputs, scatterData, owns, contributes]
    omega
  | succ d ih =>
    intro r hr b i
    let e : Edge := ⟨false,r,d+1⟩
    have he : e ∈ edges p := mem_edges.mpr ⟨hg,hr,Nat.succ_pos _,hd⟩
    exact (scatter_exchange h he rfl (ih (by omega)) b i).2

theorem gather_run (h : p.fits = true) (hg : true ∈ p.op.phases)
    (init : Gather p reduced p.depth s) (hd : d ≤ p.depth) :
    Gather p reduced (p.depth-d) (run p true s d) := by
  induction d with
  | zero => exact init
  | succ d ih =>
    intro r hr b i
    let e : Edge := ⟨true,r,d+1⟩
    have he : e ∈ edges p := mem_edges.mpr ⟨hg,hr,Nat.succ_pos _,hd⟩
    have prior : Gather p reduced (e.depth p+1) (run p true s d) := by
      rw [show e.depth p+1 = p.depth-d by simp [e, Edge.depth]; omega]
      exact ih (by omega)
    exact (gather_exchange h he rfl prior b i).2

theorem owns_rank (h : p.fits = true) (hr : r < p.ranks) (hb : b < p.ranks) :
    owns p.depth r b ↔ b = r := by
  rw [owns, ← ranks_eq h, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hb]

theorem contributes_all (h : p.fits = true) (hr : r < p.ranks) (hi : i < p.ranks) :
    contributes p.depth r i := by
  rw [contributes, ← ranks_eq h, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hi]

theorem scatter_result (h : p.fits = true) (hg : false ∈ p.op.phases)
    (hr : r < p.ranks) (b i : Nat) :
    run p false (inputs p) p.depth r b i ↔ b = r ∧ i < p.ranks := by
  rw [scatter_run h hg (Nat.le_refl _) _ hr, scatterData]
  constructor
  · rintro ⟨hb,hi,ho,_⟩
    exact ⟨(owns_rank h hr hb).mp ho,hi⟩
  · rintro ⟨rfl,hi⟩
    exact ⟨hr,hi,rfl,contributes_all h hr hi⟩

theorem gather_single (h : p.fits = true) : Gather p false p.depth single := by
  intro r hr b i
  simp only [single, gatherData, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨hr,hr,rfl,rfl⟩
  · rintro ⟨hb,_,ho,rfl⟩
    exact ⟨(owns_rank h hr hb).mp ho,rfl⟩

theorem gather_after_scatter (h : p.fits = true) (hg : false ∈ p.op.phases) :
    Gather p true p.depth (run p false (inputs p) p.depth) := by
  intro r hr b i
  rw [scatter_result h hg hr]
  simp only [gatherData, true_or, and_true]
  constructor
  · rintro ⟨rfl,hi⟩
    exact ⟨hr,hi,rfl⟩
  · rintro ⟨hb,hi,ho⟩
    exact ⟨(owns_rank h hr hb).mp ho,hi⟩

theorem gather_result (h : p.fits = true) (hg : true ∈ p.op.phases)
    (init : Gather p reduced p.depth s) (hr : r < p.ranks) (b i : Nat) :
    run p true s p.depth r b i ↔ b < p.ranks ∧ i < p.ranks ∧ (reduced = true ∨ i = b) := by
  rw [gather_run h hg init (Nat.le_refl _) _ hr]
  simp [gatherData, owns, Nat.mod_one]

/-- Input to the indicated phase. In the combined schedule the second phase
starts at the result of the first. -/
def phaseInput (p : Profile) (g : Bool) : Contents :=
  if g then
    if p.op = .allReduce then run p false (inputs p) p.depth else single
  else inputs p

def output (p : Profile) : Contents :=
  let g := p.op != .reduceScatter
  run p g (phaseInput p g) p.depth

/-- Rank r receives every contribution to exactly block r. -/
theorem reduce_scatter_result (h : p.fits = true) (op : p.op = .reduceScatter)
    (hr : r < p.ranks) (b i : Nat) : output p r b i ↔ b = r ∧ i < p.ranks := by
  simpa [output, phaseInput, op] using scatter_result h (by simp [op, Op.phases]) hr b i

/-- The item in every logical output position b came from source b. -/
theorem all_gather_result (h : p.fits = true) (op : p.op = .allGather)
    (hr : r < p.ranks) (b i : Nat) : output p r b i ↔ b < p.ranks ∧ i = b := by
  have g : (p.op != .reduceScatter) = true := by rw [op]; rfl
  simp only [output, g]
  simp [phaseInput, op]
  rw [gather_result h (by simp [op, Op.phases]) (gather_single h) hr]
  simp
  omega

/-- All logical output positions at every rank have every contributor. -/
theorem all_reduce_result (h : p.fits = true) (op : p.op = .allReduce)
    (hr : r < p.ranks) (b i : Nat) : output p r b i ↔ b < p.ranks ∧ i < p.ranks := by
  have g : (p.op != .reduceScatter) = true := by rw [op]; rfl
  have init := gather_after_scatter h (by simp [op, Op.phases])
  simp only [output, g]
  simpa [phaseInput, op] using gather_result h (by simp [op, Op.phases]) init hr b i

/-! ## Data dependencies

The phase recurrence has a local reading. Each non-entry row consumes
only its two listed predecessors. No other rank needs to be ready. -/

def beforeSend (p : Profile) (e : Edge) : Contents :=
  run p e.gather (phaseInput p e.gather) (e.step-1)

private theorem after_send (p : Profile) (a : Edge) (hs : 1 ≤ a.step) (b i : Nat) :
    run p a.gather (phaseInput p a.gather) a.step a.rank b i ↔
      retained p (beforeSend p a) a b i ∨
      sent p (beforeSend p (a.opposite p)) (a.opposite p) b i := by
  cases a with
  | mk phase rank step =>
    cases step with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hs)
    | succ _ => rfl

theorem data_from_waits {a c : Edge} (he : e ∈ edges p) (hw : e.waits p = some (a,c))
    (b i : Nat) :
    beforeSend p e e.rank b i ↔
      retained p (beforeSend p a) a b i ∨ sent p (beforeSend p c) c b i := by
  obtain ⟨prev,hp,eq⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨mem,rank,_⟩ := previous_mem he hp
  have prior : beforeSend p e = run p prev.gather (phaseInput p prev.gather) prev.step := by
    unfold Edge.previous at hp
    split at hp
    · cases hp; rfl
    · split at hp
      · rename_i boundary
        obtain ⟨g,op⟩ := Bool.and_eq_true_iff.mp boundary
        have one : e.step = 1 := by have := (mem_edges.mp he).2.2.1; omega
        cases hp
        simp [beforeSend, one, g, phaseInput, beq_iff_eq.mp op, run]
      · contradiction
  rw [prior, ← rank]
  exact after_send p prev (mem_edges.mp mem).2.2.1 b i

theorem data_from_last {a c : Edge} (hl : last p r = some (a,c)) (b i : Nat) :
    output p r b i ↔ retained p (beforeSend p a) a b i ∨ sent p (beforeSend p c) c b i := by
  unfold last at hl
  split at hl
  · contradiction
  · cases hl
    exact after_send p ⟨p.op != .reduceScatter,r,p.depth⟩ (by simp; omega) b i

theorem data_at_entry (he : e ∈ edges p) (hw : e.waits p = none) :
    beforeSend p e = if p.op = .allGather then single else inputs p := by
  obtain ⟨phase,_,lo,hi⟩ := mem_edges.mp he
  have first := (waits_none he).mp hw
  have one : e.step = 1 := by unfold Edge.round at first; omega
  cases op : p.op <;> cases g : e.gather <;>
    simp [op,g,one,Op.phases,Edge.round,beforeSend,phaseInput,run] at phase first ⊢
  omega

/-- Every input identity enters each merge at most once. -/
theorem unique_input (h : p.fits = true) (he : e ∈ edges p) (b i : Nat) :
    ¬ (retained p (beforeSend p e) e b i ∧
      sent p (beforeSend p (e.opposite p)) (e.opposite p) b i) := by
  obtain ⟨phase,_,lo,hi⟩ := mem_edges.mp he
  cases g : e.gather
  · have state : Scatter p (e.depth p) (beforeSend p e) := by
      rw [g] at phase
      simp [beforeSend, phaseInput, Edge.depth, g]
      exact scatter_run h phase (by omega)
    exact (scatter_exchange h he g state b i).1
  · have state : Gather p (p.op == .allReduce) (e.depth p+1) (beforeSend p e) := by
      rw [g] at phase
      have init : Gather p (p.op == .allReduce) p.depth (phaseInput p true) := by
        cases op : p.op
        · simp [phaseInput, op]
          exact gather_after_scatter h (by simp [op, Op.phases])
        · simp [op,Op.phases] at phase
        · simp [phaseInput, op]
          exact gather_single h
      rw [show e.depth p+1 = p.depth-(e.step-1) by simp [Edge.depth,g]; omega]
      simp only [beforeSend, g]
      exact gather_run h phase init (by omega)
    exact (gather_exchange h he g state b i).1

end RecursiveSpec
