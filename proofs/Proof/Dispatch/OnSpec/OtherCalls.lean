import Proof.Dispatch.OnSpec.HostStands

/-! # The calls that serve no queue pair

TCP, the constant sources, the rate sources and DCQCN have calls of their own. Each call that returns served a sender of its kind, so it
wrote no queue pair, and a DCQCN source stays admitted (`Sourced`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState}

theorem constant_made {next next' nodes stop : U64} {o}
    (run : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : ∃ c, g'.kind = .Constant c := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next) fun res => ∀ t, res.1 = .Ok t → ∃ c, res.2.1.kind = .Constant c := by
    unfold scalar.source.constant
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, ‹_›⟩
  exact all _ run _ rfl

theorem tcp_stored {t : image.TcpGenerator} {o} (run : scalar.tcp.store g t = ok o) : o.kind = .Tcp t := by
  unfold scalar.tcp.store at run
  cases same run; rfl

theorem tcp_expired {node : event.NodeId} {hit} (run : scalar.tcp.timeout g node a = ok (some hit, g')) : ∃ t, g'.kind = .Tcp t := by
  have all : Sizes.Holds (scalar.tcp.timeout g node a) fun res => ∀ hit, res.1 = some hit → ∃ t, res.2.kind = .Tcp t := by
    unfold scalar.tcp.timeout
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, rfl⟩
  exact all _ run _ rfl

theorem tcp_prepared {source : scalar.tcp.Source} {next next' sourced sourced' : U64} {choice fill reserved plan}
    (run : scalar.tcp.prepare source g next sourced choice fill reserved = ok (.Ok plan, g', next', sourced')) : ∃ t, g'.kind = .Tcp t := by
  have all : Sizes.Holds (scalar.tcp.prepare source g next sourced choice fill reserved) fun res => ∀ t, res.1 = .Ok t → ∃ t, res.2.1.kind = .Tcp t := by
    unfold scalar.tcp.prepare
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, tcp_stored ‹_›⟩
  exact all _ run _ rfl

theorem tcp_first {node : event.NodeId} {now : U64} {header} {sourced sourced' : U64}
    (run : scalar.tcp.initial node now d header g sourced = ok (.Ok (), g', sourced')) : ∃ t, g'.kind = .Tcp t := by
  have all : Sizes.Holds (scalar.tcp.initial node now d header g sourced) fun res => ∀ t, res.1 = .Ok t → ∃ t, res.2.1.kind = .Tcp t := by
    unfold scalar.tcp.initial
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, tcp_stored ‹_›⟩
  exact all _ run _ rfl

theorem tcp_heard {DCTCP : Bool} {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack} {full : Bool} {note}
    (run : scalar.tcp.feedback DCTCP node key flow h full g = ok (.Ok note, g')) : ∃ t, g'.kind = .Tcp t := by
  have all : Sizes.Holds (scalar.tcp.feedback DCTCP node key flow h full g) fun res => ∀ t, res.1 = .Ok t → ∃ t, res.2.kind = .Tcp t := by
    unfold scalar.tcp.feedback
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, tcp_stored ‹_›⟩
  exact all _ run _ rfl

/-- The tick of a rate source leaves a rate source. -/
theorem rate_ticked {next sourced seq total nodes stop : U64} {o}
    (run : scalar.source.rate a.target nodes stop a d g next sourced = ok (.Ok o, g', seq, total)) : ∃ r, g'.kind = .Rate r := by
  have all : Sizes.Holds (scalar.source.rate a.target nodes stop a d g next sourced) fun res => ∀ t, res.1 = .Ok t → ∃ r, res.2.1.kind = .Rate r := by
    unfold scalar.source.rate
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, rfl⟩
  exact all _ run _ rfl

/-- A step of a DCQCN source leaves an admitted DCQCN source. -/
theorem Sourced.dcqcn {stop : U64} {c : image.DcqcnGenerator} (kind : g.kind = .Dcqcn c) (kind' : ∃ c', g'.kind = .Dcqcn c')
    (step : Fed stop g c → ∃ c', g'.kind = .Dcqcn c' ∧ Fed stop g' c') : Sourced stop g g' := by
  refine ⟨?_, fun fed c'' is => ?_⟩
  · obtain ⟨_, kind'⟩ := kind'
    rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> cases kind'.symm.trans is
  · obtain ⟨_, is', good⟩ := step (fed c kind)
    cases is.symm.trans is'
    exact good

theorem dcqcn_ticked {node : event.NodeId} {count stop : U64} {full : Bool} {next sourced seq total : U64}
    {record record' : Option dcqcn.DcqcnTransitionRecord} {t}
    (run : scalar.dcqcn.tick node count stop full a d g next sourced record = ok (.Ok t, g', seq, total, record')) : ∃ c, g'.kind = .Dcqcn c := by
  have all : Sizes.Holds (scalar.dcqcn.tick node count stop full a d g next sourced record)
      fun res => ∀ t, res.1 = .Ok t → ∃ c, res.2.1.kind = .Dcqcn c := by
    unfold scalar.dcqcn.tick
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, rfl⟩
  exact all _ run _ rfl

theorem dcqcn_noted {node : event.NodeId} {flow : event.FlowId} {o} (run : scalar.dcqcn.feedback a node flow g = ok (.Ok o, g')) :
    ∃ c, g'.kind = .Dcqcn c := by
  have all : Sizes.Holds (scalar.dcqcn.feedback a node flow g) fun res => ∀ t, res.1 = .Ok t → ∃ c, res.2.kind = .Dcqcn c := by
    unfold scalar.dcqcn.feedback
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, rfl⟩
      | exact ⟨_, ‹_›⟩
  exact all _ run _ rfl

/-- **The tick of a rate source or of a DCQCN source.** -/
theorem Sourced.ticked {next sourced seq total : U64} {o : SourceTick.Decision} {source : scalar.TickSource}
    (step : SourceSteps net a d g next sourced o g' seq total source) (time : a.key.time_ns.val ≤ net.stop_time_ns.val) :
    Sourced net.stop_time_ns g g' := by
  cases source with
  | Compute => exact step.elim
  | Rate =>
    obtain ⟨_, _, _, run, _⟩ := step
    exact .rate (rate_ticked run).choose_spec
  | Dcqcn =>
    obtain ⟨count, t, _, run, _⟩ := step
    obtain ⟨d, is⟩ := due run
    refine .dcqcn is.1 (dcqcn_ticked run) fun fed => ?_
    obtain ⟨d', h⟩ := DcqcnProof.tick_preserves _ _ _ _ _ _ _ _ _ is (fed.now (by rw [is.2.2.2]; exact time)) _ _ _ _ run
    exact ⟨d', h.kind, _, le_rfl, h⟩

/-- **A notification at a DCQCN source.** -/
theorem Sourced.noted {node : event.NodeId} {flow : event.FlowId} {stop : U64} {o}
    (step : scalar.dcqcn.feedback a node flow g = ok (.Ok o, g')) : Sourced stop g g' := by
  obtain ⟨d, is⟩ := noticed step
  refine .dcqcn is (dcqcn_noted step) fun ⟨limit, le, h⟩ => ?_
  obtain ⟨d', h'⟩ := DcqcnProof.feedback_preserves _ _ _ h _ step
  exact ⟨d', h'.kind, limit, le, h'⟩

end DispatchProof.OnSpec
