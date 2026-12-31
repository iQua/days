import Proof.Accept.Evaluate
import Proof.Accept.BbrRows
import Proof.Accept.Interpret
import Proof.Accept.Facts
import Proof.Accept.SackHosts
import Proof.Accept.SackOptions
import Proof.Accept.PortRows
import Proof.Accept.SackChecks
import Proof.Accept.Images.Bbr

/-! # The checks of BBR accept a compiled image

The image is that of `tests/accept/Bbr.toml`: one flow with BBR that has sent nothing, and a flow of one packet that takes the place in the queue.
The theorems run the extracted checks of `validate/bbr.rs` and `validate/sack.rs` on it. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- The generator of the flow with BBR. -/
def generator : image.FlowGeneratorState := (hosts[1].generators.val[0]?).get (by rfl)

/-- Its TCP state. -/
def tcp : image.TcpGenerator := (match generator.kind with | .Tcp t => some t | _ => none).get (by rfl)

/-- Its row. -/
def row : sack.bbr.BbrSender := (((HostArm.scores hosts[1].tcp_receivers).bind (·.bbr)).get (by rfl)).senders.entries[0].2

attribute [local simp] vec_val slice_val' generator tcp row hosts packets HostArm.scores freshSender emptyRanges freshPackets

/-- **`bbr::sender` accepts the sender.** -/
theorem row_checked : BbrRow compiled 1#u64 generator tcp freshSender row where
  accepted := by compute [closedShl, closedMin, closedMax, lit_max, core.cmp.impls.OrdU64.min, core.cmp.impls.OrdU64.max]
  joined := by compute
  fresh _ := by compute [closedShl, closedMin, closedMax, lit_max, core.cmp.impls.OrdU64.min, core.cmp.impls.OrdU64.max]
  token := ⟨packets[2], by look [], rfl, by compute⟩
  rearmable := by compute
  whole := by compute
  apart timer active := by cases active
  departs := ⟨slice [], by compute, [], by look [], rfl⟩

/-- Only host 1 has rows of BBR. -/
theorem lone_row {s : image.HostState} (ms : s ∈ hosts) {rows : HostArm.SenderTables} {host : image.BbrHost} (is : HostArm.scores s.tcp_receivers = some rows)
    (on : rows.bbr = some host) : s = hosts[1] ∧ rows.senders.entries = [(1#u64, freshSender)] ∧ host.senders.entries = [(1#u64, row)] := by
  unfold hosts at ms
  rcases List.mem_cons.mp ms with rfl | ms
  · cases is
  rcases List.mem_cons.mp ms with rfl | ms
  · cases is
    cases on
    exact ⟨rfl, rfl, rfl⟩
  · cases List.mem_singleton.mp ms
    cases is
    cases on

theorem lone_paced {s : image.HostState} (ms : s ∈ hosts) {flow : event.FlowId} (paced : HostArm.WithBbr (HostArm.scores s.tcp_receivers) flow) : s = hosts[1] := by
  obtain ⟨_, _, _, is, on, _⟩ := HostArm.paced_row.mp paced
  exact (lone_row ms is on).1

/-- **The rows of BBR of the image.** -/
theorem bbr_rows : BbrRows compiled where
  senders d md kind s at' rows host is on e mem := by
    obtain ⟨rfl, senders, own⟩ := lone_row (List.mem_of_getElem? at') is on
    rw [own] at mem
    cases List.mem_singleton.mp mem
    have node : d.id = 1#u64 := by
      revert d
      each []
      all_goals first | exact fun _ _ => rfl | exact fun _ at' => absurd (congrArg (Option.map (·.egress_link.val)) at') (by decide) | exact fun kind => nomatch kind
    exact ⟨generator, by simp, rfl, tcp, freshSender, rfl, by rw [senders]; exact List.mem_singleton.mpr rfl, node ▸ row_checked⟩
  keys s ms rows host is on := by
    obtain ⟨_, _, own⟩ := lone_row ms is on
    rw [own]
    exact List.nodup_singleton _
  silent s ms g mg paced t kind _ f found := by
    obtain rfl := lone_paced ms paced
    obtain rfl : g = generator := by simpa using mg
    have : HostArm.flowOf compiled generator.flow = some flows[1] := by unfold HostArm.flowOf; compute
    cases Option.some.inj (this.symm.trans found)
    exact ⟨nodes[2], by look [], rfl, hosts[2], rfl, _, freshReceiver, rfl, by simp, _, by simp; rfl, rfl, false, by compute [freshReceiver],
      fun _ => by look [TcpAnswer]⟩
  entering s ms g mg paced _ := by
    obtain rfl := lone_paced ms paced
    obtain rfl : g = generator := by simpa using mg
    exact ⟨events[1], by look [], rfl, rfl⟩

/-! ## The checks of SACK -/

/-- The validator accepts the scoreboard. -/
theorem senders : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, ∀ t, Sack.tcpOf g = some t →
    validate.sack.sender freshSender t g.next_emission.status = ok true := by
  each []
  all_goals
    intro t is
    simp only [Sack.tcpOf, Option.some.injEq, reduceCtorEq] at is
    try
      subst is
      compute
      exact Sack.room (fun h => if h.val < 4000 then ok false else ok true) fun h le => ite_eq_right (by omega)

/-- The validator accepts the row of the receiver. -/
theorem receivers : validate.sack.receiver freshReceiver 0#u64 4000#u64 = ok true := by
  have sorted := Sack.nothing (alloc.vec.Vec.with_capacity sack.Range 0#usize).slice rfl
  compute [freshReceiver]
  erw [sorted]
  compute

/-- Each table of scoreboards has its flows once, and each scoreboard is new. -/
theorem rows : ∀ s ∈ compiled.host_states.val, ∀ table, s.tcp_receivers = .WithSack table →
    (table.senders.entries.map Prod.fst).Nodup ∧ ∀ e ∈ table.senders.entries, e.2 = freshSender := by
  each []
  all_goals
    intro table is
    cases is
    try simp

/-- The switches on the path of the acknowledgments. -/
def replies : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global := ⟨[5#u64, 8#u64, 10#u64]⟩

/-- Each switch on this path has a SACK table, and no other one has. -/
theorem gathers : validate.sack.gather compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref replies ⟨[]⟩ =
    ok (.Ok (), ⟨[]⟩, ⟨[]⟩) := by
  compute [replies, alloc.collections.btree.set.BTreeSet.remove, Entries.remove, Entries.others, alloc.collections.btree.set.BTreeSet.units]

theorem settles : validate.sack.settle (Sack.fine _) (Sack.fine _) (Sack.fine _) compiled.initial_packets.deref ⟨[]⟩ () () () = ok (.Ok ()) := by
  compute [Sack.fine, alloc.collections.btree.map.BTreeMap.is_empty]

theorem checked : Options.Checked (Sack.fine _) (Sack.fine _) compiled () () :=
  ⟨Unit, Sack.fine _, (), _, _, _, _, gathers, settles⟩

end DispatchProof.Accept.Bbr
