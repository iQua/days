import Proof.Dispatch.ReadyLaunch
import Proof.Dispatch.ReadyViews
import Proof.Dispatch.AdaptiveReady
import Proof.Dispatch.PathVia

/-! # What a ready token reads from its switch and its current path -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {bits : SentBits} {x y : Rust} {slot j : Nat} {R N L K : Row Kept} {p : PortRow}

theorem Installed.network (M : Installed bits x y slot j R N p L K) : L.rest.net = x.image := by
  rw [M.input, localRow]
  have base : R.rest.net = x.image := by obtain ⟨_, rfl⟩ := row_of M.old; rfl
  change (atPort R j).net = _
  unfold atPort
  split <;> exact base

theorem Installed.tuning {net : image.SimulationImage} {q : image.SwitchQueueState}
    (M : Installed bits x y slot j R N p L K) (still : HostArm.Still net x) (one : L.rest.queues = [q]) :
    ∃ ws, (HostArm.wires net.switch_states.val)[slot]? = some ws ∧
      (q.egress_link, q.pfc.isSome, tuningOf q) ∈ ws := by
  rw [M.input] at one
  exact port_tuning still M.old M.found one

theorem marksOf.mem {id : Nat} {t : Table} (mem : id ∈ marksOf t R) : id ∈ R.wire := by
  rcases List.mem_append.mp mem with wait | serving
  · exact List.mem_append_left _ (List.mem_filter.mp wait).1
  apply List.mem_append_right
  rw [Row.committed_eq]; exact PortRow.marks_committed _ serving

/-- A later reroute may extend the path past this switch. Its outgoing
    link is already settled by the time a packet waits for service. -/
theorem forwarded {k : Kept} {u v : Option spray.DecodedPath} {packet : image.PacketDescriptor}
    {l : TimeProof.Hop} {t : U64} {net : image.SimulationImage}
    (same : Trip.Matches (Trip.Shares net) (.outgoing l.source.val) u v)
    (onNet : k.net = net) (path : wayOut u k packet = some (l, t)) : wayOut v k packet = some (l, t) := by
  unfold wayOut at *
  split at path
  · rename_i q _
    obtain ⟨egress, is, hit⟩ := Option.bind_eq_some_iff.mp path
    simp only [is, Option.bind_some]
    rw [onNet] at hit ⊢
    exact Trip.forwarded same hit
  · cases path

theorem ReadyInput.make {trim spray : Bool} {via : HostArm.Paths} {good : Kept → Prop}
    {a : Raw} {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}
    (old : ((hostStorage bits).rows x .switch)[slot]? = some R)
    (ports : PerPort good a.key.time_ns.val ((hostStorage bits).table x) R)
    (tuned : Tuned image net trim) (still : HostArm.Still net x)
    (real : Real (hostStorage bits) x) (unique : R.wire.Nodup)
    (read : ∀ {i : Nat} {payload : event.PayloadId} {e} {way}, R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload →
      HostArm.decodes spray x e.descriptor = ok way → Routing.adaptive net = false →
        way = via e.descriptor.id) :
    ReadyInput bits spray trim good via x a R := by
  refine ⟨unique, ports, fun _ _ hit => fitted_at tuned still old ports hit, fun off p inside e stored way decoded => ?_⟩
  have one := switch_layout real off old
  have hit : R.ports[0]? = some (fieldsOf R) := by rw [fields_one one]; rfl
  have names : Named x R.queue := names_at ports hit
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
  have id : e.descriptor.id.val = p := by
    have := congrArg (·[i]?) names
    simp only [seenIn, List.getElem?_map, at', Option.map_some, stored, Option.some.injEq] at this
    exact this
  rw [← id] at at' stored
  exact read at' stored rfl decoded (by rw [← still.image]; exact off)

theorem ReadyAt.progress {hpcc spray trim : Bool} {policy : Policy}
    {node : image.NodeDescriptor} {a : Raw} {blank out : alloc.vec.Vec event.Event}
    (T : ReadyAt bits hpcc spray trim policy x y node a blank out slot j R N p L K) :
    ∃ last : U64, K.cursor = last.val ∧ L.cursor ≤ last.val ∧ (K.busy ≠ none → L.cursor + 2 ≤ last.val) := by
  cases T with
  | idle M free _ after =>
    have start : ∃ seq : U64, R.cursor = seq.val := by
      obtain ⟨s, rfl⟩ := row_of M.old
      exact ⟨s.next_origin_seq, rfl⟩
    obtain ⟨seq, eq⟩ := start
    have initial : L.cursor = seq.val := by rw [M.input]; exact eq
    exact ⟨seq, by rw [after]; exact initial, initial.le, fun ne =>
      absurd (show K.busy = none by rw [after]; exact free) ne⟩
  | @serve i payload e link target arrival departure first cursor last way mid frame _ _ _ _ _ after _ _ _ _ _ _ _
      _ _ _ arrives departs started prior send =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, cursor, 0, false⟩
    obtain ⟨_, sent⟩ := HostArm.service_sent (v := v) arrives departs send
    have final : last.val = cursor.val + 2 := (sent_result sent).2.2.2.1
    have count := (batch_result prior).2.1
    exact ⟨last, by rw [after]; rfl, by omega, fun _ => by omega⟩

end DispatchProof.SwitchReady
