import Proof.Tcp.Checked

/-! Close the ACK index over the actual sequence of event rows. The
lookup is the binary search in the initial table. No preclassified bit
or extra-trigger count is an input. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std Result RustTime Admit

set_option maxHeartbeats 800000

abbrev Lookup (T : Type) := core.ops.function.FnOnce T event.EventKey (Option event.Event)

def classify {T : Type} (get : Lookup T) (arg : T) (prop first : U64) :
    core.ops.function.FnOnce event.Event Unit Bool :=
  ⟨fun e _ => validate.tcp.serialized get e prop first arg⟩

def rawRow (call : core.ops.function.FnOnce event.Event Unit Bool) (stop : U64)
    (v : Result Acks) (e : event.Event) : Result Acks := do
  let a ← v
  a.observe call e.key.time_ns (decide (e.key.time_ns.val ≤ stop.val)) e

def sorted (es : List event.Event) : Prop :=
  es.Pairwise (fun a b => a.key.time_ns.val ≤ b.key.time_ns.val)

theorem annotate {T : Type} (get : Lookup T) (arg : T) (prop first : U64)
    (lookup : event.EventKey → Option event.Event) (read : ∀ k, get.call_once arg k = ok (lookup k))
    (es : List event.Event) :
    ∃ imp : List Arrival, imp.map Arrival.event = es ∧
      (∀ e ∈ imp, (classify get arg prop first).call_once e.event () = ok e.serial) ∧
      (∀ e ∈ imp, e.serial → e.atNs - prop.val ≤ first.val ∨
        sibling e.event lookup (e.atNs - prop.val) e.event.key.origin_seq.val) := by
  induction es with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons e es ih =>
    obtain ⟨tail,rows,call,rule⟩ := ih
    obtain ⟨b,run,iff⟩ := serialized get arg e prop first lookup read
    refine ⟨⟨e,b⟩ :: tail,by rw [List.map_cons, rows],?_,?_⟩
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact run
      · exact call a later
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact iff.mp
      · exact rule a later

/-- The ACK subsequence for one sender inherits initial-table order.
The only link premise needed to turn the credited bits into a schedule
is ownership of a validated completion sibling on that final link. -/
theorem observations {T : Type} (get : Lookup T) (arg : T) (prop first stop : U64)
    (lookup : event.EventKey → Option event.Event) (read : ∀ k, get.call_once arg k = ok (lookup k))
    (es : List event.Event) (order : sorted es) (size : es.length ≤ TcpStream.word)
    (services : List Service)
    (positive : ∀ s ∈ services, s.start < s.finish)
    (after : ∀ s ∈ services, first.val ≤ s.start)
    (link : services.Pairwise (fun a b => a.finish ≤ b.start))
    (pending : ∀ e ∈ es, first.val < e.key.time_ns.val - prop.val →
      sibling e lookup (e.key.time_ns.val - prop.val) e.key.origin_seq.val →
      ∀ s ∈ services, e.key.time_ns.val - prop.val ≤ s.start) :
    ∃ a imp, es.foldl (rawRow (classify get arg prop first) stop) (ok emptyIndex) = ok a ∧
      imp.map Arrival.event = es ∧ counts a = index stop.val imp ∧ ordered imp ∧
      Channel first.val prop.val imp services lookup := by
  obtain ⟨imp,eq,calls,rule⟩ := annotate get arg prop first lookup read es
  subst es
  obtain ⟨a,run,val⟩ := scan_index (classify get arg prop first) Arrival.event stop.val imp calls
    (by simpa using size)
  refine ⟨a,imp,?_,rfl,val,?_,positive,after,link,rule,?_⟩
  · rw [List.foldl_map]
    exact run
  · rw [sorted,List.pairwise_map] at order
    exact order
  · intro e mem
    exact pending e.event (List.mem_map.mpr ⟨e,mem,rfl⟩)

end TcpProof.Runtime
