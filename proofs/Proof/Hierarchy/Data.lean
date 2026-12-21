import Proof.Hierarchy.Ring

/-!
Each predicate tracks one original contribution. The scatter recurrence
starts each newly arriving block with the rank's own input and combines it
with the predecessor's message. The gather recurrence retains the previous
blocks and adds only the predecessor's designated block. Unary rings have
zero updates in both recurrences.
-/

namespace HierarchySpec

variable {n r d i j u : Nat} {p : Profile} {e : Edge}

/-- Arguments after the round are the rank, the block and the original source. -/
def scatter (n : Nat) (input : Nat → Nat → Nat → Prop) : Nat → Nat → Nat → Nat → Prop
  | 0, r, j, u => input r j u
  | d+1, r, j, u =>
      input r j u ∨
        (j = back n (d+1) (back n 1 r) ∧ scatter n input d (back n 1 r) j u)

def gather (n : Nat) (owned : Nat → Nat → Prop) : Nat → Nat → Nat → Nat → Prop
  | 0, r, j, u => j = r ∧ owned r u
  | d+1, r, j, u =>
      gather n owned d r j u ∨
        (j = back n d (back n 1 r) ∧ gather n owned d (back n 1 r) j u)

variable {input : Nat → Nat → Nat → Prop} {owned : Nat → Nat → Prop}

theorem scatter_iff (hr : r < n) (hd : d < n) (hj : j = back n (d+1) r) :
    scatter n input d r j u ↔ ∃ i < n, covered n d r i ∧ input i j u := by
  induction d generalizing r with
  | zero =>
    rw [scatter]
    exact ⟨fun h => ⟨r,hr,(covered_zero hr).mpr rfl,h⟩,by
      rintro ⟨i,hi,c,x⟩
      rwa [← (covered_zero hi).mp c]⟩
  | succ d ih =>
    have hn : 0 < n := by omega
    rw [back_succ hr hd] at hj
    rw [scatter,ih (back_lt hn 1 r) (by omega) hj]
    constructor
    · rintro (x | ⟨_,i,hi,c,x⟩)
      · exact ⟨r,hr,(covered_succ hr hr hd).mpr (.inl rfl),x⟩
      · exact ⟨i,hi,(covered_succ hi hr hd).mpr (.inr c),x⟩
    · rintro ⟨i,hi,c,x⟩
      rcases (covered_succ hi hr hd).mp c with eq | more
      · exact .inl (eq ▸ x)
      · exact .inr ⟨hj,i,hi,more,x⟩

theorem scatter_complete (hr : r < n) :
    scatter n input (n-1) r r u ↔ ∃ i < n, input i r u := by
  rw [scatter_iff hr (by omega) (by rw [Nat.sub_add_cancel (show 1 ≤ n by omega),back_full hr])]
  exact ⟨fun ⟨i,h,_,x⟩ => ⟨i,h,x⟩,fun ⟨i,h,x⟩ => ⟨i,h,covered_full h hr,x⟩⟩

/-- The disjunction in the scatter step combines disjoint source sets. -/
theorem scatter_disjoint (hr : r < n) (hd : d+1 < n) (hj : j = back n (d+1) (back n 1 r))
    (partition : ∀ a b, a < n → b < n → input a j u → input b j u → a = b) :
    input r j u → ¬scatter n input d (back n 1 r) j u := by
  intro x y
  obtain ⟨i,hi,c,z⟩ := (scatter_iff (back_lt (by omega) 1 r) (by omega) hj).mp y
  exact fresh_local hr hd ((partition i r hi hr z x) ▸ c)

theorem gather_iff (hr : r < n) (hd : d < n) :
    gather n owned d r j u ↔ j < n ∧ covered n d r j ∧ owned j u := by
  induction d generalizing r with
  | zero =>
    rw [gather]
    constructor
    · rintro ⟨rfl,x⟩; exact ⟨hr,(covered_zero hr).mpr rfl,x⟩
    · rintro ⟨hj,c,x⟩
      obtain rfl := (covered_zero hj).mp c
      exact ⟨rfl,x⟩
  | succ d ih =>
    have hn : 0 < n := by omega
    rw [gather,ih hr (by omega),ih (back_lt hn _ _) (by omega),← back_succ hr (by omega)]
    constructor
    · rintro (⟨hj,c,x⟩ | ⟨eq,hj,_,x⟩)
      · exact ⟨hj,(covered_new hj hr hd).mpr (.inl c),x⟩
      · exact ⟨hj,(covered_new hj hr hd).mpr (.inr eq),x⟩
    · rintro ⟨hj,c,x⟩
      rcases (covered_new hj hr hd).mp c with prior | eq
      · exact .inl ⟨hj,prior,x⟩
      · refine .inr ⟨eq,hj,⟨d,Nat.le_refl d,?_⟩,x⟩
        rw [eq,back_succ hr (by omega),back_add (back_lt hn _ _) (by omega)]

theorem gather_complete (hr : r < n) :
    gather n owned (n-1) r j u ↔ j < n ∧ owned j u := by
  rw [gather_iff hr (by omega)]
  exact ⟨fun ⟨hj,_,x⟩ => ⟨hj,x⟩,fun ⟨hj,x⟩ => ⟨hj,covered_full hj hr,x⟩⟩

theorem gather_disjoint (hr : r < n) (hd : d+1 < n) (hj : j = back n d (back n 1 r)) :
    ¬gather n owned d r j u := by
  rw [← back_succ hr (by omega)] at hj
  exact fun x => fresh_gather hr hd (hj ▸ ((gather_iff hr (by omega)).mp x).2.1)


/-! ## Two reductions and two gathers -/

/-- For a fixed sub-block, each lane starts with its own symbol. -/
def initial (p : Profile) (server lane _block u : Nat) :=
  u = server * p.localRanks + lane

def localReduced (p : Profile) (lane server _part u : Nat) :=
  scatter p.localRanks (initial p server) (p.localRanks-1) lane lane u

def railReduced (p : Profile) (lane part u : Nat) :=
  scatter p.servers (localReduced p lane) (p.servers-1) part part u

def railGathered (p : Profile) (server part lane u : Nat) :=
  gather p.servers (railReduced p lane) (p.servers-1) server part u

def output (p : Profile) (dest lane part u : Nat) :=
  dest < p.ranks ∧ gather p.localRanks (railGathered p (dest / p.localRanks) part)
    (p.localRanks-1) (dest % p.localRanks) lane u

variable {lane server part dest : Nat}

theorem local_reduced_iff (hl : lane < p.localRanks) :
    localReduced p lane server part u ↔ u / p.localRanks = server := by
  have pos : 0 < p.localRanks := by omega
  rw [localReduced,scatter_complete hl]
  constructor
  · rintro ⟨a,ha,eq⟩
    unfold initial at eq
    rw [eq,Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt ha,Nat.add_zero]
  · rintro rfl
    exact ⟨u % p.localRanks,Nat.mod_lt _ pos,(Nat.div_add_mod' u p.localRanks).symm⟩

theorem local_disjoint (hr : r < p.localRanks) (hd : d+1 < p.localRanks)
    (hj : j = back p.localRanks (d+1) (back p.localRanks 1 r)) :
    initial p server r j u →
      ¬scatter p.localRanks (initial p server) d (back p.localRanks 1 r) j u := by
  apply scatter_disjoint hr hd hj
  intro a b _ _ eq eq'
  exact Nat.add_left_cancel (Eq.trans (Eq.symm eq) eq')

theorem rail_disjoint (hl : lane < p.localRanks) (hr : r < p.servers)
    (hd : d+1 < p.servers) (hj : j = back p.servers (d+1) (back p.servers 1 r)) :
    localReduced p lane r j u →
      ¬scatter p.servers (localReduced p lane) d (back p.servers 1 r) j u := by
  apply scatter_disjoint hr hd hj
  intro a b _ _ x y
  exact ((local_reduced_iff hl).mp x).symm.trans ((local_reduced_iff hl).mp y)

theorem rail_reduced_iff (hl : lane < p.localRanks) (hp : part < p.servers) :
    railReduced p lane part u ↔ u < p.ranks := by
  rw [railReduced,scatter_complete hp]
  simp only [local_reduced_iff hl]
  have pos : 0 < p.localRanks := by omega
  rw [Profile.ranks,Nat.mul_comm,← Nat.div_lt_iff_lt_mul pos]
  exact ⟨fun ⟨a,ha,eq⟩ => eq.symm ▸ ha,fun h => ⟨_,h,rfl⟩⟩

theorem rail_gathered_iff (hl : lane < p.localRanks) (hs : server < p.servers) :
    railGathered p server part lane u ↔ part < p.servers ∧ u < p.ranks := by
  rw [railGathered,gather_complete hs]
  exact and_congr_right fun hp => rail_reduced_iff hl hp

/-- All ranks receive all original contributions for every block, including
    when one or both dimensions have no sends. -/
theorem all_reduce_result (h : p.fits = true) :
    output p dest lane part u ↔ result p dest lane part u := by
  unfold output result
  apply and_congr_right
  intro hd
  obtain ⟨hs,hl⟩ := coord_bounds h hd
  rw [gather_complete hl]
  exact and_congr_right fun hlane => rail_gathered_iff hlane hs


/-! ## Relating the recurrences to the actual rank and block of each message -/

/-- Absolute byte offsets decompose in lane-major, sub-block-minor order. -/
def byteLane (p : Profile) (x : Nat) := x / (p.total / p.localRanks)
def bytePart (p : Profile) (x : Nat) := x / (p.total / p.ranks) % p.servers

def Edge.sendsByte (e : Edge) (p : Profile) (x : Nat) : Prop :=
  (e.chunk p).1 ≤ x ∧ x < (e.chunk p).1 + (e.chunk p).2

private theorem inside {x w j : Nat} (hw : 0 < w) :
    j*w ≤ x ∧ x < j*w+w ↔ x/w = j := by
  rw [← Nat.succ_mul,← Nat.le_div_iff_mul_le hw,← Nat.div_lt_iff_lt_mul hw]
  omega

theorem sends_byte_iff (h : p.fits = true) (he : e ∈ edges p) (x : Nat) :
    e.sendsByte p x ↔
      if e.rail p then byteLane p x = e.rank % p.localRanks ∧ bytePart p x = e.owner p
      else byteLane p x = e.owner p := by
  unfold Edge.sendsByte
  cases rail : e.rail p <;> simp only [Edge.chunk,rail,Bool.false_eq_true,↓reduceIte]
  · exact inside (slice_bytes h).1
  · have pos := ((fits_iff p).mp h).2.1
    have small : e.owner p < p.servers := by simpa [Edge.width,rail] using owner_lt he
    have same : byteLane p x = x / (p.total / p.ranks) / p.servers := by
      rw [byteLane,slice_width h,Nat.div_div_eq_div_mul,Nat.mul_comm]
    rw [inside (block_bytes h).1,same,bytePart,Nat.div_mod_unique pos,
      and_iff_left small,Nat.mul_comm p.servers,Nat.add_comm (e.owner p),eq_comm]

theorem all_reduce_bytes (h : p.fits = true) {x : Nat} (hx : x < p.total) :
    output p dest (byteLane p x) (bytePart p x) u ↔ dest < p.ranks ∧ u < p.ranks := by
  have hl : byteLane p x < p.localRanks :=
    (Nat.div_lt_iff_lt_mul (slice_bytes h).1).mpr (by rwa [(slice_bytes h).2])
  have hp : bytePart p x < p.servers := Nat.mod_lt _ ((fits_iff p).mp h).2.1
  simp [all_reduce_result h,result,hl,hp]

/-- At receiver coordinate r the predecessor's step j is exactly the
    message read by the recurrence at step j, including the lane on a rail. -/
theorem incoming_byte (h : p.fits = true) (he : e ∈ edges p) (x : Nat) :
    let source := back (e.width p) 1 (e.coord p)
    let block := back (e.width p) (e.index p - e.gather.toNat) source
    (e.incoming p).rank = e.atCoord p source ∧
    ((e.incoming p).sendsByte p x ↔
      if e.rail p then byteLane p x = e.rank % p.localRanks ∧ bytePart p x = block
      else byteLane p x = block) := by
  refine ⟨rfl,?_⟩
  have same : (e.incoming p).rail p = e.rail p := rfl
  rw [sends_byte_iff h (incoming_mem h he),owner_eq (incoming_mem h he),incoming_coord h he,same]
  cases rail : e.rail p
  · rfl
  · have eq : (e.incoming p).rank % p.localRanks = e.rank % p.localRanks := by
      simp [Edge.incoming,Edge.atCoord,rail,Nat.mul_add_mod_self_right]
    rw [eq]
    rfl


/-- Scratch state for byte x at rank e.rank, in this edge's current ring.
    A rail state is used only for its own lane. -/
def Edge.symbol (e : Edge) (p : Profile) (d x u : Nat) : Prop :=
  let block := if e.rail p then bytePart p x else byteLane p x
  let server := e.rank / p.localRanks
  if e.gather then
    let owned := if e.rail p then railReduced p (byteLane p x)
      else railGathered p server (bytePart p x)
    HierarchySpec.gather (e.width p) owned d (e.coord p) block u
  else
    let input := if e.rail p then localReduced p (byteLane p x) else initial p server
    scatter (e.width p) input d (e.coord p) block u

variable {x : Nat}

theorem incoming_server (h : p.fits = true) (he : e ∈ edges p) (a : e.rail p = false) :
    (e.incoming p).rank / p.localRanks = e.rank / p.localRanks := by
  have pos := ((fits_iff p).mp h).1
  have small := Nat.mod_lt (e.coord p + e.width p - 1) (Nat.lt_trans (by decide) (width_pos he))
  have w : e.width p = p.localRanks := by simp [Edge.width,a]
  rw [w] at small
  simp only [Edge.incoming,Edge.atCoord,a,Bool.false_eq_true,↓reduceIte,w]
  rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero]

/-- The extra operand in each update is precisely the payload and absolute
    byte range of the preceding neighbor. This uses the actual incoming
    edge, also present in the next step's wait pair or in the rank's exit. -/
theorem symbol_step (h : p.fits = true) (he : e ∈ edges p)
    (active : e.rail p = true → byteLane p x = e.rank % p.localRanks) :
    e.symbol p (e.index p) x u ↔
      e.symbol p (if e.gather then e.index p - 1 else 0) x u ∨
      ((e.incoming p).sendsByte p x ∧
        (e.incoming p).symbol p (e.index p - 1) x u) := by
  have same : (e.incoming p).rail p = e.rail p := rfl
  have width : (e.incoming p).width p = e.width p := rfl
  have gt : (e.incoming p).gather = e.gather := rfl
  have fromRank : (e.incoming p).coord p = back (e.width p) 1 (e.coord p) :=
    incoming_coord h he
  have prior := (incoming_byte h he x).2
  cases k : e.index p with
  | zero => have lo := (index_bounds he).1; omega
  | succ d =>
    rw [prior]
    cases a : e.rail p
    · have server := incoming_server h he a
      cases g : e.gather <;>
        simp [Edge.symbol,same,gt,width,fromRank,server,g,a,k,scatter,gather]
    · have lane := active a
      cases g : e.gather <;>
        simp [Edge.symbol,same,gt,width,fromRank,lane,g,a,k,scatter,gather]


/-- At a change of ring the just-completed scratch state is still the
    current state. A dimension with no work takes no rounds. -/
def state (p : Profile) (r t x u : Nat) : Prop :=
  let lane := byteLane p x
  let part := bytePart p x
  let a := r / p.localRanks
  let b := r % p.localRanks
  if t < p.localRanks then scatter p.localRanks (initial p a) t b lane u
  else if t ≤ p.steps then
    scatter p.servers (localReduced p lane) (t - (p.localRanks-1)) a part u
  else if t - p.steps < p.servers then
    gather p.servers (railReduced p lane) (t - p.steps) a part u
  else gather p.localRanks (railGathered p a part) (t - p.steps - (p.servers-1)) b lane u

theorem state_start (h : p.fits = true) :
    state p r 0 x u ↔ u = r := by
  have pos := ((fits_iff p).mp h).1
  simp [state,pos,scatter,initial,Nat.div_add_mod']

theorem state_after (h : p.fits = true) (he : e ∈ edges p) :
    state p e.rank (e.round p) x u ↔ e.symbol p (e.index p) x u := by
  obtain ⟨_,lo,hi⟩ := mem_edges.mp he
  obtain ⟨gp,sp,_⟩ := (fits_iff p).mp h
  cases g : e.gather <;> cases a : e.rail p <;>
    simp [state,Edge.round,Edge.symbol,Edge.width,Edge.coord,Edge.index,g,a] <;>
    simp [Edge.rail,g] at a
  · intro; omega
  · rw [ite_eq_right (by omega),ite_eq_left hi]
  · unfold Profile.steps at *
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  · unfold Profile.steps at *
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left a]


private theorem sends_first (h : p.fits = true) (he : e ∈ edges p)
    (sent : e.sendsByte p x) (g : e.gather = true) (i : e.index p = 1) :
    byteLane p x = e.rank % p.localRanks ∧
      (e.rail p = true → bytePart p x = e.rank / p.localRanks) := by
  have own : e.owner p = e.coord p := by
    rw [owner_eq he,g,i,show 1-true.toNat = 0 from rfl,back_zero (coord_lt h he)]
  rw [sends_byte_iff h he,own] at sent
  cases a : e.rail p <;> simp [a,Edge.coord] at sent ⊢ <;> assumption

/-- A sent byte always reads the own-rank state from the immediately
    preceding round. This includes all axis crossings and skipped phases. -/
theorem state_before (h : p.fits = true) (he : e ∈ edges p) (sent : e.sendsByte p x) :
    state p e.rank (e.round p - 1) x u ↔ e.symbol p (e.index p - 1) x u := by
  obtain ⟨hr,lo,hi⟩ := mem_edges.mp he
  obtain ⟨gp,sp,_⟩ := (fits_iff p).mp h
  cases g : e.gather <;> cases a : e.rail p
  · have lt : e.step < p.localRanks := by simpa [Edge.rail,g] using a
    simp [state,Edge.round,Edge.symbol,Edge.width,Edge.coord,Edge.index,g,a,
      show e.step-1 < p.localRanks by omega]
  · have le : p.localRanks ≤ e.step := by simpa [Edge.rail,g] using a
    have lane : byteLane p x = e.rank % p.localRanks := by
      rw [sends_byte_iff h he,ite_eq_left a] at sent
      exact sent.1
    simp only [state,Edge.round,Edge.symbol,Edge.width,Edge.coord,Edge.index,g,a,
      Bool.false_eq_true,↓reduceIte,Nat.zero_add]
    by_cases first : e.step = p.localRanks
    · rw [first,ite_eq_left (by omega),
        show p.localRanks-(p.localRanks-1)-1 = 0 by omega,scatter,lane]
      rfl
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      rw [show e.step-1-(p.localRanks-1) = e.step-(p.localRanks-1)-1 by omega]
  · have le : p.servers ≤ e.step := by simpa [Edge.rail,g] using a
    have count : p.steps = p.localRanks-1 + (p.servers-1) := rfl
    simp only [state,Edge.round,Edge.symbol,Edge.width,Edge.coord,Edge.index,g,a,
      Bool.false_eq_true,↓reduceIte]
    by_cases first : e.step = p.servers
    · have lane := (sends_first h he sent g (by simp [Edge.index,g,a]; omega)).1
      rw [first,show p.servers-(p.servers-1)-1 = 0 by omega,gather,lane,and_iff_right rfl]
      by_cases s : p.servers = 1
      · have server := (coord_bounds h hr).1
        rw [s] at server
        have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ server)
        simp [railGathered,railReduced,bytePart,s,Nat.mod_one,gather,scatter,zero,localReduced,
          show p.steps = p.localRanks - 1 by omega,show p.localRanks-1 < p.localRanks by omega]
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),
          show p.steps+p.servers-1-p.steps = p.servers-1 by omega,ite_eq_left (by omega)]
        rfl
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        show p.steps+e.step-1-p.steps-(p.servers-1) = e.step-(p.servers-1)-1 by omega]
  · have lt : e.step < p.servers := by simpa [Edge.rail,g] using a
    have count : p.steps = p.localRanks-1 + (p.servers-1) := rfl
    simp only [state,Edge.round,Edge.symbol,Edge.width,Edge.coord,Edge.index,g,a,↓reduceIte]
    by_cases first : e.step = 1
    · have part := (sends_first h he sent g (by simp [Edge.index,g,a,first])).2 a
      rw [first,Nat.add_sub_cancel,ite_eq_right (by omega),ite_eq_left (by omega),
        show p.steps-(p.localRanks-1) = p.servers-1 by omega,Nat.sub_self,gather,part,
        and_iff_right rfl]
      rfl
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),
        show p.steps+e.step-1-p.steps = e.step-1 by omega,ite_eq_left (by omega)]


/-- The two waits guard the right send and the right receive. In particular
    after a change of axis the source, block and size come from the prior
    axis. The sender supplies its own immediately preceding state. -/
theorem wait_payload (h : p.fits = true) (he : e ∈ edges p)
    {a b : Edge} (hw : e.waits p = some (a,b))
    (active : a.rail p = true → byteLane p x = a.rank % p.localRanks) :
    state p e.rank (e.round p - 1) x u ↔
      a.symbol p (if a.gather then a.index p - 1 else 0) x u ∨
      (b.sendsByte p x ∧ state p b.rank (b.round p - 1) x u) := by
  obtain ⟨ha,hb,rank,_,ord,_⟩ := waits_decrease h he hw
  obtain ⟨c,_,eq⟩ := Option.map_eq_some_iff.mp hw
  cases eq
  rw [← rank,← ord,Nat.add_sub_cancel,state_after h ha,symbol_step h ha active]
  exact or_congr_right (and_congr_right fun sent => (state_before h hb sent).symm)

/-- Release at the final rank-local pair yields all symbols. The 1×1
    identity has no pair and releases the original input directly. -/
theorem state_finish (h : p.fits = true) (hr : r < p.ranks) (hx : x < p.total) :
    state p r (rounds p) x u ↔ u < p.ranks := by
  obtain ⟨gp,sp,_⟩ := (fits_iff p).mp h
  have count : p.steps = p.localRanks-1 + (p.servers-1) := rfl
  have hs := (coord_bounds h hr).1
  have bytes := all_reduce_bytes (dest := r) (u := u) h hx
  rw [and_iff_right hr,output,and_iff_right hr] at bytes
  by_cases id : p.steps = 0
  · have one : p.ranks = 1 := by
      rw [Profile.ranks,show p.localRanks = 1 by omega,show p.servers = 1 by omega]
    rw [rounds,id,Nat.mul_zero,state_start h]
    omega
  by_cases single : p.localRanks = 1
  · have last : rounds p - p.steps = p.servers - 1 := by unfold rounds; omega
    have hl : byteLane p x < p.localRanks :=
      (Nat.div_lt_iff_lt_mul (slice_bytes h).1).mpr (by rwa [(slice_bytes h).2])
    have hp : bytePart p x < p.servers := Nat.mod_lt _ sp
    simp only [state,ite_eq_right (show ¬ rounds p < p.localRanks by unfold rounds; omega),
      ite_eq_right (show ¬ rounds p ≤ p.steps by unfold rounds; omega),last,
      ite_eq_left (show p.servers-1 < p.servers by omega)]
    exact (rail_gathered_iff hl hs).trans (and_iff_right hp)
  · have two : rounds p = 2 * p.steps := rfl
    simp only [state]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show rounds p-p.steps-(p.servers-1) = p.localRanks-1 by omega]
    exact bytes

end HierarchySpec
