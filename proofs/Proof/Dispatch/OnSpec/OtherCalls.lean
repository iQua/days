import Proof.Dispatch.OnSpec.HostStands

/-! # The calls that serve no queue pair

Each successful TCP or constant source call leaves a sender of the same kind, so the call changes no queue pair. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState}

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

theorem first_tcp {node : event.NodeId} {now : U64} {header} {sourced sourced' : U64}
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

end DispatchProof.OnSpec
