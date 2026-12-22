import Proof.Tcp.Plan

/-! Both installation passes visit packets in order. Ledger conflicts and
fallible sends stop at the first failure. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime Bank Ledger

set_option maxHeartbeats 850000

variable {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
  {read : L → Flow → Option S}

theorem record_loop (c : Contract ops view read) (l : L) (ps : Slice Packet)
    (i : Usize) (le : i.val ≤ ps.val.length) :
    ∃ r l', scalar.tcp.record_attempts_loop ops l ps i = ok (r, l') ∧
      pass raw (content view read l) (ps.val.drop i.val) = outcome r (content view read l') := by
  rw [scalar.tcp.record_attempts_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨_, _, rfl, rfl⟩
  case isTrue =>
    rename_i lt
    obtain ⟨r, m, one, value⟩ := seed_segment c l ps.val[i.val]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt,
      bind_ok, one, uncurry, List.drop_eq_getElem_cons lt, Bank.pass, value]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, _, rfl, rfl⟩
    | Ok _ =>
      obtain ⟨j, add, step⟩ := Protocols.success
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at step
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, add, outcome, Option.bind_some]
      rw [← step]
      exact record_loop c m ps j (by omega)
termination_by ps.val.length - i.val
decreasing_by omega

theorem record_attempts (c : Contract ops view read) (l : L) (ps : Slice Packet) :
    ∃ r l', scalar.tcp.record_attempts ops l ps = ok (r, l') ∧
      pass raw (content view read l) ps.val = outcome r (content view read l') :=
  record_loop c l ps 0#usize (by simp)

abbrev Sent := core.result.Result Unit Error
abbrev Sink (T : Type) := scalar.tcp.SegmentSink T

/-- `send` is what the sink does with one segment of `node` at time `now`. -/
def Sends {T : Type} (sink : Sink T) (spray : Bool) (node : image.NodeDescriptor) (now : U64)
    (send : T → Packet → Sent × T) : Prop :=
  ∀ t p, sink.send spray t node now p = ok (send t p)

variable {T : Type} {spray : Bool} {node : image.NodeDescriptor} {now : U64}

def enqueue (send : T → Packet → Sent × T) : T → List Packet → Sent × T
  | t, [] => (.Ok (),t)
  | t, p :: ps =>
    match send t p with
    | (.Ok (), t') => enqueue send t' ps
    | (.Err e, t') => (.Err e,t')

theorem publish_loop (sink : Sink T) (send : T → Packet → Sent × T)
    (call : Sends sink spray node now send)
    (ps : Slice Packet) (t : T) (i : Usize) (le : i.val ≤ ps.val.length) :
    scalar.tcp.publish_loop spray sink t node now ps i = ok (enqueue send t (ps.val.drop i.val)) := by
  rw [scalar.tcp.publish_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  case isTrue =>
    rename_i lt
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt,
      bind_ok, call t, List.drop_eq_getElem_cons lt, enqueue]
    cases send t ps.val[i.val] with
    | mk r t' =>
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok u =>
        obtain ⟨j, add, step⟩ := Protocols.success
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        change j.val = i.val + 1 at step
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, add, uncurry]
        rw [← step]
        exact publish_loop sink send call ps t' j (by omega)
termination_by ps.val.length - i.val
decreasing_by omega

theorem publish (sink : Sink T) (send : T → Packet → Sent × T)
    (call : Sends sink spray node now send) (ps : Slice Packet) (t : T) :
    scalar.tcp.publish spray sink t node now ps = ok (enqueue send t ps.val) :=
  publish_loop sink send call ps t 0#usize (by simp)

/-- No permission to wake an already busy or pending transmitter. -/
def ready (busy : Option U64) (pending : Bool) (head : Option U64) : Option U64 :=
  if busy.isSome || pending then none else head

theorem wake (queue : scalar.pfc.host.Queue T) (q : T) (busy : Option U64)
    (pending : Bool) (head : Option U64) (peek : queue.head q = ok head) :
    scalar.tcp.wake queue q busy pending = ok
      (ready busy pending head, pending || (ready busy pending head).isSome) := by
  cases busy <;> cases pending <;> cases head <;>
    simp [scalar.tcp.wake, core.option.Option.is_some, ready, peek, bind_ok]

end TcpProof.Host
