import Proof.Dispatch.OnSpec.FalconBeside

/-! # A timeout of another sender at a host with Falcon -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Attempts (Origin Writes)
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open TcpProof.Host (expired)

theorem issued {k : HostArm.Kept} (now : Occurs net k) :
    ∀ g ∈ k.state.generators.val, IdsIssued net.nodes.val.length k.state.next_payload_seq.val g := by
  obtain ⟨x, slot, s, still, host, state, _⟩ := now
  rw [state]
  have := at_host still.issued host
  exact this

theorem tcp_other (kind : g.kind = .Tcp t) : ∀ h, g.kind ≠ .Falcon h :=
  fun _ is => nomatch kind.symm.trans is

private theorem inserted {packet : image.PacketDescriptor} (flow : packet.flow = g.flow)
    (kind : kindOf packet.kind = .data) :
    Attempts.Joined (q.insertIdx (TcpTimeout.spot packet now q)
      (some (some now.val, { packet with ecn_marked := false }))) g.flow packet.id :=
  ⟨some now.val, { packet with ecn_marked := false },
    (List.perm_insertIdx _ _ (spot_le packet now q)).mem_iff.mpr (.head _), rfl, flow, kind⟩

theorem tcp_timeout (now : Occurs net input.privateState.rest) (one : OneSender net)
    (does : TcpTimeout.Timeouts input a plan) : Ordinary input a plan := by
  have good : ∀ g ∈ input.privateState.rest.state.generators.val, ∀ s, g.kind = .Tcp s → TcpProof.Host.Valid s :=
    fun g mem s kind => ((TcpCounts.counted_tcp kind).mp (now.counted g mem)).1.valid
  cases does with
  | stale => exact ⟨.same rfl rfl rfl (.refl _), rfl⟩
  | @repairs flow i position nodes step next packet ready R _ =>
    obtain ⟨g, g', s, m, s', z, p, L⟩ := TcpTimeout.lapsed
      (fun g s at' kind => (good g (List.mem_of_getElem? at') s kind).control) R.steps
    have own := now.named R.index R.finds L.sender
    obtain rfl := (List.cons.inj (L.one.symm.trans R.one)).1
    obtain ⟨_, _, _, _, _, _, gens, rfl⟩ := L.frame
    obtain ⟨_, same, _, _, _, kind, _⟩ := L.carries
    refine ⟨?_, rfl⟩
    refine Apart.set L.sender (tcp_other L.kind') (Attempts.timeout_sack L (inserted (same.trans own.symm) ?_))
      gens rfl rfl (.insert ?_)
    · rw [kind]; rfl
    · change falconPacket p.kind = false
      rw [kind]; rfl
  | @due hit gs choice i q g1 g2 nodes plan o ready plain R _ =>
    obtain ⟨r, gs', run, first⟩ := TcpProof.Host.expire _ a.target a (fun g mem => good g mem)
    have eq := same (R.expires.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨position, g, g', _, sender, _, shrinks, rfl⟩ := first
    have sender : input.privateState.rest.state.generators.val[position.val]? = some g := sender
    obtain ⟨s, e, c, rto, kind, armed, _, _, rfl, rfl, _⟩ := shrinks.effect
    have over := ((issued now g (List.mem_of_getElem? sender) s kind).2.2 _ armed).1
    obtain rfl : q = position := now.lone one sender R.index R.finds (by
      have := (List.getElem?_eq_some_iff.mp R.sender).1
      rwa [Slice.set_val_eq, List.length_set] at this)
    have values : (input.privateState.rest.state.generators.deref_mut.1.set q
        { g with kind := .Tcp (expired s c rto) }).val =
          input.privateState.rest.state.generators.val.set q.val { g with kind := .Tcp (expired s c rto) } :=
      Slice.set_val_eq _ _ _
    obtain rfl := Option.some.inj ((List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1).symm.trans
      ((congrArg (·[q.val]?) values.symm).trans R.sender))
    obtain ⟨_, owns, ⟨_, data⟩, _⟩ := (TcpMade.prepared R.prepares).1.each 0 o.packet (by rw [R.one]; rfl)
    have expired' : Writes g { g with kind := .Tcp (expired s c rto) } [] := by
      rintro p ⟨t, is, _, claim⟩
      obtain rfl := image.FlowGeneratorKind.Tcp.inj is
      rcases claim with last | ⟨_, off, _⟩
      · exact .inl ⟨rfl, s, kind, over, .inl last⟩
      · cases off
    refine ⟨?_, rfl⟩
    refine Apart.set sender (tcp_other (tcp_prepared R.prepares).choose_spec)
      (expired'.trans (Attempts.prepare rfl rfl (fun is => absurd is over) R.prepares ?_)) ?_ rfl rfl (.insert ?_)
    · intro d mem
      rw [R.one] at mem
      cases List.mem_singleton.mp mem
      exact inserted owns (by rw [data]; rfl)
    · change o.generators.val = _
      rw [R.stores, Slice.set_val_eq, List.set_set]; rfl
    · change falconPacket o.packet.kind = false
      rw [data]; rfl

end DispatchProof.OnSpec.Falcon
