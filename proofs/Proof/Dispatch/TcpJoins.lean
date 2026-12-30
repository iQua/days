import Proof.Dispatch.TcpSend
import Proof.Dispatch.Queues
import Proof.Dispatch.HostArm
import Proof.Tcp.Prepare

/-! # A TCP plan joins the host's queue

`installs` states what one successful `install_tcp_attempts` does to the host,
to the packet table and to the emitted events. `numbered` says from which part
of the host's counter the plan's ids come. The first-segment arrival, an
acknowledgment and the TCP timeout get their `Joins` from the two. -/

namespace DispatchProof.TcpSend

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival
open EventProof hiding Children
open Model (emits)

/-! ## The ids of a plan -/

theorem fresh_ids {owner nodes flow now : Nat} : ∀ (sizes : List Nat) (seq cursor : Nat),
    ∀ d ∈ TcpHost.fresh owner nodes flow now seq cursor sizes, ∃ i < sizes.length,
      d.id = TcpHost.payload owner nodes (cursor + i)
  | [], _, _, _, mem => by cases mem
  | n :: ns, seq, cursor, d, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, less, eq⟩ := fresh_ids ns _ _ d mem
      exact ⟨i + 1, by simpa using less, by rw [eq, Nat.add_assoc, Nat.add_comm 1]⟩

/-- **The ids of a prepared plan** come from the host's counter, between its
    values before and after. -/
theorem numbered {x : TcpProof.Host.Source} {s t : TcpProof.Host.Sender} {cursor count c a : U64}
    {r : TcpProof.Host.Retry} {enable : Bool} {ps : TcpProof.Host.Packets}
    (batch : TcpProof.Host.BatchResult x s cursor count r enable t c a ps)
    (small : x.node.val < x.nodes.val) :
    cursor.val ≤ c.val ∧ ∀ p ∈ ps.val.map (·.id.val), p % x.nodes.val = x.node.val ∧
      cursor.val ≤ p / x.nodes.val ∧ p / x.nodes.val < c.val := by
  refine ⟨by rw [batch.used]; omega, fun p mem => ?_⟩
  obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at', rfl⟩ := List.getElem_of_mem inside
  have lt : i < (TcpProof.Host.batch x s r enable cursor).length := batch.data.length_eq ▸ at'
  have carried := (List.forall₂_iff_get.mp batch.data).2 i at' lt
  have labelled : (ps.val[i]).id.val = (TcpProof.Host.batch x s r enable cursor)[i].id := by
    have one : TcpProof.Host.carries ps.val[i] = some (TcpProof.Host.batch x s r enable cursor)[i] := carried.1
    unfold TcpProof.Host.carries at one
    split at one
    · exact congrArg TcpHost.Data.id (Option.some.inj one)
    · cases one
  have made : ∃ k < TcpProof.Host.attempts s r enable,
      (ps.val[i]).id.val = TcpHost.payload x.node.val x.nodes.val (cursor.val + k) := by
    rw [labelled]
    have mem := List.getElem_mem lt
    revert mem
    generalize (TcpProof.Host.batch x s r enable cursor)[i] = d
    intro mem
    unfold TcpProof.Host.batch TcpHost.burst at mem
    cases r with
    | none =>
      obtain ⟨k, less, eq⟩ := fresh_ids _ _ _ d mem
      exact ⟨k, by simpa [TcpProof.Host.attempts] using less, eq⟩
    | some pair =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨0, by simp [TcpProof.Host.attempts], rfl⟩
      · obtain ⟨k, less, eq⟩ := fresh_ids _ _ _ d mem
        refine ⟨k + 1, by simp only [TcpProof.Host.attempts, Option.toList_some, List.length_singleton]; omega, ?_⟩
        rw [eq, Nat.add_assoc, Nat.add_comm 1]
  obtain ⟨k, less, eq⟩ := made
  have := batch.used
  rw [eq, TcpHost.payload, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt small]
  omega

/-! ## The timer and the wake -/

/-- What `tcp::issue` sends, in its order. -/
def issues (parent : event.Event) (timer : Option image.TcpTimerState)
    (ready : Option event.PayloadId) : List scalar.ChildEmission :=
  (timer.map fun t => ⟨parent.target, .RetransmissionTimeout, t.attempt, t.deadline_ns⟩).toList ++
    (ready.map fun p => ⟨parent.target, .TxReady, p, parent.key.time_ns⟩).toList

/-- The wake is due at once. -/
theorem issues_due {parent : event.Event} {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} :
    ∀ o ∈ issues parent timer ready, o.kind = .TxReady → o.time_ns = parent.key.time_ns := by
  intro o inside is
  unfold issues at inside
  rcases List.mem_append.mp inside with inside | inside
  · cases timer <;> simp at inside
    subst inside; cases is
  · cases ready <;> simp at inside
    subst inside; rfl

/-- **The rows of `tcp::issue`**, from its success alone. -/
theorem issued_rows {parent : event.Event} {node : event.NodeId} {timer : Option image.TcpTimerState}
    {ready : Option event.PayloadId} {seq last : U64} {before out : Children}
    (owner : node = parent.target)
    (run : scalar.tcp.issue node parent timer ready seq before = ok (.Ok (), last, out)) :
    ∃ rows, Batch parent seq before rows last out ∧
      rows.map Recorded.wire = emits parent seq.val (issues parent timer ready) ∧
      ∀ row ∈ rows, row.event.target = parent.target ∧ row.marked = false ∧
        (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout) := by
  subst owner
  have wake : ∀ {seq last : U64} {before out : Children} {p : event.PayloadId},
      scalar.switch.ChildEmission.emit ⟨parent.target, .TxReady, p, parent.key.time_ns⟩ parent.target
        seq parent before = ok (.Ok (), last, out) →
      ∃ row : Recorded, Batch parent seq before [row] last out ∧ row.wire =
          ⟨⟨parent.key.time_ns.val, DaysExecutor.eventPhase .txReady, parent.target.val, seq.val⟩,
            parent.target.val, .txReady, p.val, false⟩ ∧
        row.event.target = parent.target ∧ row.marked = false ∧ row.event.kind = .TxReady := by
    intro seq last before out p run
    obtain ⟨phase, named, wrote⟩ := HostArm.emitted_one rfl run
    refine ⟨⟨_, none, false⟩, .cons wrote (.nil ..), ?_, rfl, rfl, rfl⟩
    simp only [Recorded.wire, EventProof.wire, key, named]; rfl
  unfold scalar.tcp.issue at run
  cases timer with
  | none =>
    cases ready with
    | none =>
      cases same run
      exact ⟨[], .nil .., rfl, by simp⟩
    | some p =>
      obtain ⟨⟨r, n, mid⟩, send, run⟩ := bound run
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases same run
      obtain ⟨row, batch, wire, here⟩ := wake send
      refine ⟨[row], batch, by simp only [List.map_singleton, wire]; rfl, fun r mem => ?_⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨here.1, here.2.1, .inl here.2.2⟩
  | some t =>
    obtain ⟨⟨r, n, mid⟩, send, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨phase, named, wrote⟩ := HostArm.emitted_one rfl send
    have next := (wrote_spec wrote).2.1
    cases ready with
    | none =>
      cases same run
      refine ⟨[⟨_, none, false⟩], .cons wrote (.nil ..), ?_, fun r mem => ?_⟩
      · simp only [List.map_singleton, Recorded.wire, EventProof.wire, key, named]; rfl
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨rfl, rfl, .inr rfl⟩
    | some p =>
      obtain ⟨⟨r, n', mid'⟩, send', run⟩ := bound run
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u =>
      simp only [uncurry, bind_ok] at run
      cases same run
      obtain ⟨row, batch, wire, here⟩ := wake send'
      refine ⟨⟨_, none, false⟩ :: [row], .cons wrote batch, ?_, fun r mem => ?_⟩
      · rw [List.map_cons, List.map_singleton, wire, next]
        simp only [Recorded.wire, EventProof.wire, key, named]
        rfl
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨rfl, rfl, .inr rfl⟩
        · obtain rfl := List.mem_singleton.mp mem
          exact ⟨here.1, here.2.1, .inl here.2.2⟩

/-! ## The whole installation -/

/-- **What one successful `install_tcp_attempts` does.** -/
theorem installs {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {plan : scalar.TcpSendPlan} {before out : Children} {t : scalar.HostTables} {h : image.HostState}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = parent.target)
    (inv : Inv x.packets)
    (run : scalar.host.TransitionState.install_tcp_attempts SPRAY x node parent plan before =
      ok (.Ok (), y, out)) :
    ∃ q ready pending seq rows,
      Sent x y t node.state_slot.val
        { h with queue := q, tx_ready_pending := pending, next_origin_seq := seq } ∧
      Inv y.packets ∧ SwitchArm.saved y.packets = SwitchArm.saved x.packets ∧ entries y = Enter parent.key.time_ns (entries x) plan.packets.val ∧
      q.contents.Perm (h.queue.contents ++ plan.packets.val.map (·.id)) ∧
      (plan.packets.val.map (·.id.val)).Nodup ∧
      (∀ p ∈ plan.packets.val, entries x p.id.val = none) ∧
      DrawsAll x y (drawing SPRAY plan.packets.val) ∧ Completion.Wrote (plan.packets.val.map .sourced) x y ∧
      scalar.tcp.wake fifo q h.in_service h.tx_ready_pending = ok (ready, pending) ∧
      Batch parent h.next_origin_seq before rows seq out ∧
      rows.map Recorded.wire = emits parent h.next_origin_seq.val (issues parent plan.timer ready) ∧
      ∀ row ∈ rows, row.event.target = parent.target ∧ row.marked = false ∧
        (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout) := by
  obtain ⟨w, leave, last⟩ := installed run
  obtain ⟨q, sent, inv', lengths, order, distinct, absent, after, injects, books⟩ := left _ whole table hostAt inv leave
  obtain ⟨packets, states, sprayer, kept, set⟩ := sent
  obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
  obtain ⟨h', ready, pending, seq, at', wake, send, states', rfl, set'⟩ :=
    issued (x := { x with
        packets := packets, hosts := retable x.hosts { t with states := states }, spray := sprayer, summary := summary
        observed_packets := observed, departures := departures, mechanism_transitions := mechanism })
      (t := { t with states := states }) whole (tableOf_retable _ _) last
  have hostAt' : states.val[node.state_slot.val]? = some { h with queue := q } := by
    rw [set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hostAt).1]
  obtain rfl := Option.some.inj (at'.symm.trans hostAt')
  obtain ⟨rows, batch, wires, all⟩ := issued_rows owner send
  refine ⟨q, ready, pending, seq, rows, ⟨packets, states', sprayer, ⟨summary, observed, departures, mechanism, by simp only [retable_retable]⟩, ?_⟩,
    inv', lengths, after, order, distinct, absent, (injects.after rfl rfl), books.frame rfl rfl, wake, batch, wires, all⟩
  rw [set', set, List.set_set]

end DispatchProof.TcpSend
