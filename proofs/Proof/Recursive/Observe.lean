import Proof.Recursive.Spec

/-!
The witness observes three contiguous transfer groups followed by three
compute groups. Its IDs index the whole flow table. Hosts and LPs coincide
on the eight-host star, including the permuted rank lists. Reconstruct all
initial fields from the declarations and independent schedule.
-/

namespace RecursiveWitness

open RecursiveSpec

structure Row where
  role : List Nat
  flow : List Nat
  carrier : List Nat
  acks : List Nat
  inbound : List Nat
  progress : List Nat
  deriving DecidableEq, Repr

structure Capture where
  groups : List String
  rows : List Row
  deriving DecidableEq, Repr

abbrev Waits := List Nat × List Nat × Nat

def flowId (p : Profile) (base : Nat) (e : Edge) := base + (edges p).idxOf e

def pair (p : Profile) (base : Nat) (s t : Edge) : Waits :=
  ([flowId p base s], [flowId p base t], (t.chunk p).2)

def finish (p : Profile) (base : Nat) (hosts : List Nat) (src : Nat) : Waits :=
  match last p (hosts.idxOf src) with
  | none => ([],[],0)
  | some (s,t) => pair p base s t

/-- Every compute ID follows every collective ID. -/
def withTimer (base : Nat) (hosts : List Nat) (src : Nat) (prior : Waits) : Waits :=
  (prior.1 ++ [base + hosts.idxOf src], prior.2)

def waits (p : Profile) (base : Nat) (e : Edge) (entry : Waits) : Waits :=
  match e.waits p with
  | none => entry
  | some (s,t) => pair p base s t

def tag : Op → Nat
  | .allReduce => 6
  | .reduceScatter => 7
  | .allGather => 8

private def descriptor (id src dst fabric : Nat) : List Nat :=
  [id, src, dst, src, dst, 0, 0, fabric]

def transfer (p : Profile) (hosts : List Nat) (group carrier id r dst step : Nat)
    (gather : Bool) (chunk : Nat × Nat) (w : Waits) : Row :=
  ⟨[0, group, p.ranks, r, tag p.op, p.total, gather.toNat, 0, step, 0, 5, chunk.1, chunk.2],
   descriptor id (hosts.getD r 0) (hosts.getD dst 0) 1,
   [carrier,chunk.2,500], w.1, w.2.1, [w.2.2,0,0,0]⟩

def sent (p : Profile) (hosts : List Nat) (group carrier base : Nat)
    (entry : Nat → Waits) (e : Edge) : Row :=
  transfer p hosts group carrier (flowId p base e) e.rank (e.target p) e.step e.gather
    (e.chunk p) (waits p base e (entry (hosts.getD e.rank 0)))

def transfers (p : Profile) (hosts : List Nat) (group carrier base : Nat)
    (entry : Nat → Waits) : List Row :=
  (edges p).map (sent p hosts group carrier base entry)

def timer (hosts : List Nat) (group duration base : Nat) (entry : Nat → Waits) (r src : Nat) : Row :=
  let (acks, inbound, demand) := entry src
  ⟨[1,group,hosts.length,r,duration], descriptor (base+r) src src 0, [2,0,0],
    acks, inbound, [demand,0,0,(acks.isEmpty && inbound.isEmpty).toNat]⟩

def computes (hosts : List Nat) (group duration base : Nat) (entry : Nat → Waits) : List Row :=
  hosts.mapIdx (timer hosts group duration base entry)

private def hostsText (hs : List Nat) := String.intercalate ";" (hs.map toString)

def observe (a b c : Profile) (xs ys initial middle final : List Nat) : Capture :=
  let n := (edges a).length
  let m := n + (edges b).length
  let timers := m + (edges c).length
  let mid := timers + initial.length
  let out := mid + middle.length
  let groups := [
    s!"collective,0,0x676c6f62616c,0x626567696e,{hostsText xs},,,recursive_allreduce,equal_remainder_last,tcp,0,0,0,0,{a.total},500,",
    s!"collective,1,0x7368617264,0x6d6964646c65;0x676c6f62616c,{hostsText ys},,,recursive_reduce_scatter,equal_remainder_last,roce,1,0,0,0,{b.total},500,",
    s!"collective,2,,0x6f7574;0x7368617264,{hostsText ys},,,recursive_allgather,equal_remainder_last,tcp,2,0,0,0,{c.total},500,",
    s!"compute,0,0x626567696e,,{hostsText initial},,,,,compute,,0,0,2000,0,0,",
    s!"compute,1,0x6d6964646c65,0x676c6f62616c,{hostsText middle},,,,,compute,,0,0,1000,0,0,",
    s!"compute,2,0x6f7574,0x7368617264,{hostsText final},,,,,compute,,0,0,1500,0,0,"]
  ⟨groups,
    transfers a xs 0 0 0 (fun h => withTimer timers initial h ([],[],0)) ++
    transfers b ys 1 1 n (fun h => withTimer mid middle h (finish a 0 xs h)) ++
    transfers c ys 2 0 m (fun h => withTimer out final h (finish b n ys h)) ++
    computes initial 0 2000 timers (fun _ => ([],[],0)) ++
    computes middle 1 1000 mid (finish a 0 xs) ++
    computes final 2 1500 out (finish b n ys)⟩

theorem observe_length (a b c : Profile) (xs ys initial middle final : List Nat) :
    (observe a b c xs ys initial middle final).rows.length =
      (edges a).length + (edges b).length + (edges c).length +
        initial.length + middle.length + final.length := by
  simp [observe, transfers, computes, Nat.add_assoc]

/-- Lookup by a canonical absolute flow ID in a table with any prefix and suffix. -/
def Table (rows : List Row) (p : Profile) (hosts : List Nat) (group carrier base : Nat)
    (entry : Nat → Waits) : Prop :=
  ∀ e ∈ edges p, rows[flowId p base e]? = some (sent p hosts group carrier base entry e)

theorem table_of_slice {rows : List Row} {p : Profile} {hosts : List Nat}
    {group carrier base : Nat} {entry : Nat → Waits} (before after : List Row)
    (atBase : before.length = base)
    (eq : rows = before ++ transfers p hosts group carrier base entry ++ after) :
    Table rows p hosts group carrier base entry := by
  intro e he
  have lt := List.idxOf_lt_length_of_mem he
  rw [eq, List.append_assoc, flowId, List.getElem?_append_right (by omega), atBase,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [transfers] using lt),
    transfers, List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
  rfl

def TimerTable (rows : List Row) (hosts : List Nat) (group duration base : Nat)
    (entry : Nat → Waits) : Prop :=
  ∀ r src, hosts[r]? = some src →
    rows[base + r]? = some (timer hosts group duration base entry r src)

theorem timers_of_slice {rows : List Row} {hosts : List Nat}
    {group duration base : Nat} {entry : Nat → Waits} (before after : List Row)
    (atBase : before.length = base)
    (eq : rows = before ++ computes hosts group duration base entry ++ after) :
    TimerTable rows hosts group duration base entry := by
  intro r src hr
  have lt := (List.getElem?_eq_some_iff.mp hr).choose
  rw [eq, List.append_assoc, List.getElem?_append_right (by omega), atBase,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [computes] using lt),
    computes, List.getElem?_mapIdx, hr]
  rfl

end RecursiveWitness
