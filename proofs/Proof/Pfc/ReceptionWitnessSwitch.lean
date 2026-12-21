import Proof.Pfc.ReceptionWitnessCut

/-! Two arrivals at the same FIFO switch. A PAUSE builds its six-packet
index. At the later cut the controller is already active, so restoring
the queue builds the order before the RESUME is dispatched. -/

namespace PfcControl.Reception.Witness.Fifo

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.scalar.pfc.order (PfcClassOrder)
open alloc.vec (Vec)

private def path (a b c d e : LinkId) : Vec LinkId :=
  Vec.from [a, b, c, d, e] (by simp; scalar_tac)

def flow0 : FlowDescriptor :=
  ⟨0#u64, 0#u64, 2#u64, 3#u8, 3#u8, false, path 0#u64 5#u64 14#u64 15#u64 8#u64,
    path 2#u64 9#u64 17#u64 12#u64 4#u64⟩

def flow1 : FlowDescriptor :=
  ⟨1#u64, 1#u64, 2#u64, 0#u8, 0#u8, false, path 1#u64 7#u64 14#u64 15#u64 8#u64,
    path 2#u64 9#u64 17#u64 13#u64 6#u64⟩

def data (f : FlowDescriptor) (id : PayloadId) : FlowDescriptor × PacketDescriptor :=
  ⟨f, id, f.id, 1000#u64, false, .Data⟩

def pause : Input :=
  ⟨⟨14#u64, .Switch, 10#u32⟩, ⟨11064#u64, 0#u16, 15#u64, 29#u64⟩, 14#u64, 537#u64,
    true, 100000#u64, 32#u64, some 73#u64, BoundedSet.empty,
    [data flow0 90#u64, data flow1 91#u64, data flow1 109#u64,
      data flow1 127#u64, data flow1 145#u64, data flow1 163#u64],
    by simp; scalar_tac, true⟩

def resume : Input :=
  ⟨⟨14#u64, .Switch, 10#u32⟩, ⟨14064#u64, 0#u16, 15#u64, 40#u64⟩, 14#u64, 735#u64,
    false, 100000#u64, 41#u64, some 127#u64, ⟨[15#u64], by simp, by simp; scalar_tac⟩,
    [data flow0 90#u64, data flow1 145#u64, data flow1 163#u64,
      data flow1 181#u64, data flow1 199#u64, data flow1 217#u64],
    by simp; scalar_tac, true⟩

private abbrev Keys := Option (PfcClassOrder (Slice U64))

variable (i : Input)

private def ops := Model.ops i.slot [flow0, flow1]

private def egress (keys : Keys) : Model.PortData :=
  ⟨some i.link, ⟨some i.sets, i.busy, false, i.cursor, i.fifo, (i.ring, Slice.new _)⟩, keys⟩

private def store (keys : Keys) : Model.Store :=
  ⟨some (egress i keys), true, [], i.packets⟩

private def Queue : Prop :=
  Residents (Model.flows [flow0, flow1]) i.packets (i.ring, Slice.new _) i.port.waiting

private theorem queue (h : i = pause ∨ i = resume) : Queue i := by
  refine ⟨?_, by simpa [Input.port] using i.allocated, i.waiting,
    by simp [Input.ring], rfl, ?_, ?_⟩
  · rcases h with rfl | rfl <;> decide
  · intro x mem
    rcases h with rfl | rfl <;> simp only [pause, resume, List.mem_cons, List.not_mem_nil,
      or_false] at mem <;> rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x mem
    rcases h with rfl | rfl <;> simp only [pause, resume, List.mem_cons, List.not_mem_nil,
      or_false] at mem <;> rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨_, rfl, rfl⟩, rfl⟩

private def Loaded (keys : Keys) : Prop :=
  if i.held.values.isEmpty then keys = none else
    ∃ reads, pfc.reception.ensure (ops i) (store i none) i.slot 0#usize =
      ok (.Ok reads, store i keys) ∧ reads.val = i.waiting.length

/-- The initial map is either empty or populated by the real restore
function. The final map is present and its exact stable class partition
is tied to the control effects on the same physical store. -/
def Realized (c : Capture) : Prop :=
  c = i.capture [] ∧ ∃ keys actual out controllers order reads final,
    let plan := step .switch i.port i.frame
    let changed := { (egress i keys).store (written controllers actual) with keys := order }
    Loaded i keys ∧ keys.isSome = !i.pause ∧
    pfc.reception.switch (ops i) (store i keys) i.slot i.owner i.event i.header (Vec.new _) =
      ok (.Ok (), final, out) ∧
    State OrderedSet.ids controllers i.busy actual.ready actual.cursor (committed i.port plan) ∧
    Numbered i.port plan (Vec.new _) out actual.cursor ∧
    OrderResult Slice.val (egress i keys) i.port i.frame actual order reads ∧
    order.isSome ∧ reads.val = (if i.pause then i.waiting.length else 0) ∧
    Delivered plan [] { store i keys with owner := some changed } final (.Ok ()) ∧
    final.owner = some changed

private theorem apply_at (h : i = pause ∨ i = resume) (keys : Keys)
    (loaded : Loaded i keys) (present : keys.isSome = !i.pause)
    (old : Indexed Slice.val keys i.port.waiting i.cursor) : Realized i (i.capture []) := by
  have phase : i.key.phase = 0#u16 := by rcases h with rfl | rfl <;> rfl
  have fifo : i.fifo = true := by rcases h with rfl | rfl <;> rfl
  have space : i.held.values.length < Usize.max := by
    rcases h with rfl | rfl <;> simp [pause, resume, BoundedSet.empty] <;> scalar_tac
  have success : (step .switch i.port i.frame).failure = none := by
    have busy : i.port.busy.isNone = false := by rcases h with rfl | rfl <;> rfl
    have no : wake i.port i.frame = none := by simp [wake, busy]
    have fits : i.port.cursor ≤ maxWord := by rcases h with rfl | rfl <;> decide
    simp [step, Step.failure, restartPairs, no, requests, issue, fits]
  obtain ⟨actual, out, controllers, order, reads, _, _, status, final, run, installed,
    numbered, result, _, _, delivered, done⟩ :=
    switch_refines (Model.switch_ops i.slot [flow0, flow1]) OrderedSet.model
      (t := store i keys) (e := egress i keys) rfl (i.wire phase) (by simp [addressed, egress,
        Input.frame]) (sets := i.sets) rfl i.state (i.room space) (queue i h) old
      i.owner (Vec.new _) (by simp; scalar_tac) (by simp [store])
  have statusOk : status = .Ok () := by
    obtain ⟨_, id, _, terminal, _, exit⟩ := delivered.row
    change Exit _ (outcome (i.packets id).isSome (step .switch i.port i.frame)) status at exit
    simpa [outcome, i.resident id terminal, success, Exit] using exit
  subst status
  refine ⟨rfl, keys, actual, out, controllers, order, reads, final, loaded, present, run,
    installed, numbered, result, ?_, ?_, delivered, done⟩
  · rw [result.present]
    simp [indexed, egress, fifo, Input.frame, present]
  · cases action : i.pause with
    | false =>
      exact result.cached (by simp [egress, present, action])
    | true =>
      rw [result.probes]
      simp [egress, fifo, Input.frame, present, action, Input.port]

theorem pause_applies : Realized pause (pause.capture []) :=
  apply_at pause (.inl rfl) none rfl rfl (by simp [Indexed])

theorem resume_applies : Realized resume (resume.capture []) := by
  obtain ⟨reads, out, keys, run, installed, built⟩ :=
    ensure_refines (Model.switch_ops resume.slot [flow0, flow1]) (t := store resume none)
      (e := egress resume none) rfl rfl (queue resume (.inr rfl)) (by simp [Indexed, egress])
  have resumed : out = store resume keys := installed
  subst out
  exact apply_at resume (.inr rfl) keys ⟨reads, run, built.probes⟩ built.present built.table

end PfcControl.Reception.Witness.Fifo
