import Proof.Tcp.Observations
import Proof.Tcp.Status

/-! V-to-host composition for any nonempty prefix. The FEL and final
link interfaces are expressed in event times. The observations, the
first admissible instant, the index and the two numeric bounds are all
computed. With no in-horizon events, Run.idle covers the empty run. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std Result RustTime Admit Host

set_option maxHeartbeats 1100000

def timestamp (e : event.Event) := e.key.time_ns

def arrivals (stop prop : U64) (es : List event.Event) (services : List Service) (t : ℕ) : ℕ :=
  ((es.map (fun e => e.key.time_ns.val)).filter (fun t => decide (t ≤ stop.val))).count t +
    (returned prop.val services).count t

theorem actual_arrivals (stop prop : U64) (imp : List Arrival) (services : List Service) :
    arrivals stop prop (imp.map Arrival.event) services = traffic stop.val prop.val imp services := by
  have same : ((imp.map Arrival.event).map (fun e => e.key.time_ns.val)).filter
      (fun t => decide (t ≤ stop.val)) = times stop.val imp := by
    induction imp with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons,List.filter_cons,decide_eq_true_eq,times,Arrival.inside,
        Arrival.atNs] at ih ⊢
      split <;> simp_all only [decide_eq_true_eq,ite_true,ite_false,List.map_cons,Arrival.atNs]
  funext t
  rw [arrivals,traffic,same]

/-- The event-table interface supplies the per-flow subsequence and
ordinary key and index lookups. The service interface supplies the
actual link order and a still-live completion's exclusion interval.
The hypotheses contain no computed bound or classification bits. -/
theorem checked_prefix {T U : Type}
    (get : Lookup T) (arg : T) (lookup : event.EventKey → Option event.Event)
    (read : ∀ k, get.call_once arg k = ok (lookup k))
    (getCounts : core.ops.function.FnOnce U event.FlowId Acks) (table : U)
    (stop prop : U64) (e : event.Event) (rest es : List event.Event)
    (order : sorted (e :: rest)) (size : (e :: rest).length ≤ TcpStream.word)
    (perFlow : es.Sublist (e :: rest)) (first : e.key.time_ns.val ≤ stop.val)
    (services : List Service)
    (positive : ∀ s ∈ services, s.start < s.finish)
    (after : ∀ s ∈ services, e.key.time_ns.val ≤ s.start)
    (link : services.Pairwise (fun a b => a.finish ≤ b.start))
    (pending : ∀ a ∈ es, e.key.time_ns.val < a.key.time_ns.val - prop.val →
      sibling a lookup (a.key.time_ns.val - prop.val) a.key.origin_seq.val →
      ∀ s ∈ services, a.key.time_ns.val - prop.val ≤ s.start)
    (g : Gen) (s : Sender) (a : Acks) (held : Bool) (v : Valid s)
    (entry : StatusCheck g s a held)
    (indexRead : getCounts.call_once table g.flow = ok a)
    (indexed : es.foldl (rawRow (classify get arg prop e.key.time_ns) stop)
      (ok emptyIndex) = ok a)
    {q : Point} {n k len : ℕ} (horizon : len ≤ stop.val - e.key.time_ns.val + 1)
    (history : Span (arrivals stop prop es services) (earliest g.next_emission)
      e.key.time_ns.val len (point s held) q n k) :
    ∃ triggers cap left answer,
      scan stop none ((e :: rest).map timestamp) = ok (some e.key.time_ns) ∧
      validate.tcp.triggers getCounts stop (some e.key.time_ns) g table = ok triggers ∧
      validate.tcp.capacity s g.next_emission stop triggers = ok cap ∧
      validate.tcp.remaining s.total_bytes s.next_sequence s.mss_bytes = ok left ∧
      validate.tcp.attempt_bound left triggers = ok answer ∧
      (cap = .Ok () → s.timer_generation.val + k ≤ word) ∧
      (∀ b ∈ attemptAnswer s g.next_emission answer, n ≤ b.val) := by
  obtain ⟨firstCall,within⟩ := scan_first stop ((e :: rest).map timestamp)
    (by rw [List.pairwise_map]; exact order)
  have head_eq : head stop ((e :: rest).map timestamp) = some e.key.time_ns := by
    simp [head,timestamp,first]
  rw [head_eq] at firstCall within
  obtain ⟨a',imp,call,raw,counts,ordered,channel⟩ :=
    observations get arg prop e.key.time_ns stop lookup read es
      (List.Pairwise.sublist perFlow order) (perFlow.length_le.trans size)
      services positive after link pending
  rw [indexed,ok.injEq] at call
  subst a'
  rw [← raw, actual_arrivals] at history
  obtain ⟨trig,cap,l,out,result⟩ :=
    checked getCounts table g s a stop _ imp held q n k entry.entry v indexRead counts ordered
      within (.active channel horizon history)
  exact ⟨trig,cap,l,out,firstCall,result⟩

end TcpProof.Runtime
