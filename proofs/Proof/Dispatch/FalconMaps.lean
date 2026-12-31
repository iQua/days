import Proof.Dispatch.Facts
import Proof.Falcon.Ends

/-! # Private endpoint maps and live extended ACKs

The map that stores a sender or receiver is private to its LP. A service can
write a live bitmap into the host without writing either map. Conversely a
borrow and return of an endpoint preserves the live table. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime FalconProof

variable {host : Option image.SwiftHostReceivers} {flow : event.FlowId}

@[simp] theorem senderAt_withoutBitmaps (x : Option image.SwiftHostReceivers) (f : event.FlowId) :
    senderAt (withoutBitmaps x) f = senderAt x f := by
  rcases x with _ | ⟨_, _ | _⟩ <;> rfl

@[simp] theorem receiverAt_withoutBitmaps (x : Option image.SwiftHostReceivers) (f : event.FlowId) :
    receiverAt (withoutBitmaps x) f = receiverAt x f := by
  rcases x with _ | ⟨_, _ | _⟩ <;> rfl

@[simp] theorem swift_withoutBitmaps (x : Option image.SwiftHostReceivers) :
    (withoutBitmaps x).map (·.receivers) = x.map (·.receivers) := by
  rcases x with _ | ⟨_, _ | _⟩ <;> rfl

/-- An update to a single sender, on the private part of a row. -/
def PutTx (flow : event.FlowId) (s s' : falcon.FalconSender) (x y : Option image.SwiftHostReceivers) : Prop :=
  ∃ back, scalar.host.falcon.sender_mut x flow = ok (some s, back) ∧ y = back (some s')

theorem PutTx.once {s s' t t' : falcon.FalconSender} {x y z : Option image.SwiftHostReceivers}
    (one : PutTx flow s s' x y) (two : PutTx flow t t' x z) : s = t ∧ (s' = t' → y = z) := by
  obtain ⟨_, ran, rfl⟩ := one
  obtain ⟨_, ran', rfl⟩ := two
  cases CardProof.same (ran.symm.trans ran')
  exact ⟨rfl, by rintro rfl; rfl⟩

theorem PutTx.changed {s s' : falcon.FalconSender} {x y : Option image.SwiftHostReceivers} (put : PutTx flow s s' x y) :
    senderAt x flow = some s ∧ PutSender flow s' x y := by
  obtain ⟨_, ran, rfl⟩ := put
  have eq := sender_mut_ran ran
  exact ⟨eq.1.symm, (eq.2.2 s rfl).2 _⟩

/-- Returning a sender leaves every receiver and every bitmap in its place.
    It can be performed with the live rows erased. -/
theorem PutTx.private_part {s s' : falcon.FalconSender} {x y : Option image.SwiftHostReceivers} (put : PutTx flow s s' x y) :
    bitmapsOf y = bitmapsOf x ∧ falconReceivers y = falconReceivers x ∧
    PutTx flow s s' (withoutBitmaps x) (withoutBitmaps y) := by
  obtain ⟨_, ran, rfl⟩ := put
  unfold scalar.host.falcon.sender_mut at ran
  obtain ⟨⟨f, put⟩, first, ran⟩ := CardProof.ran ran
  cases f with
  | none => cases CardProof.same ran
  | some f =>
  obtain ⟨⟨q, back⟩, lookup, ran⟩ := CardProof.ran ran
  cases CardProof.same ran
  rcases x with _ | ⟨rs, _ | host⟩ <;> cases CardProof.same first
  let write := fun (fn : Option falcon.FalconSender → _) v =>
    some (image.SwiftHostReceivers.mk rs (some { f with senders := fn v, live := ⟨[]⟩ }))
  refine ⟨rfl, rfl, write back, ?_, rfl⟩
  simp only [scalar.host.falcon.sender_mut, withoutBitmaps, scalar.host.falcon.ends, bind_ok]
  change Aeneas.Std.bind (alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd f.senders flow)
      (fun p => ok (p.1, write p.2)) = _
  rw [lookup, bind_ok]

/-- A borrow of the receiver map, with the actual row that is put back. -/
def PutRx (flow : event.FlowId) (r r' : falcon.FalconReceiver) (x y : Option image.SwiftHostReceivers) : Prop :=
  ∃ f put back, scalar.host.falcon.ends x = ok (some f, put) ∧
    alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd f.receivers flow =
        ok (some r, back) ∧ y = put (some { f with receivers := back (some r') })

variable {r r' : falcon.FalconReceiver} {x y : Option image.SwiftHostReceivers}

theorem PutRx.once {t t' : falcon.FalconReceiver} {z : Option image.SwiftHostReceivers}
    (one : PutRx flow r r' x y) (two : PutRx flow t t' x z) : r = t ∧ (r' = t' → y = z) := by
  obtain ⟨_, _, _, a, b, rfl⟩ := one
  obtain ⟨_, _, _, c, d, rfl⟩ := two
  cases CardProof.same (a.symm.trans c)
  cases CardProof.same (b.symm.trans d)
  exact ⟨rfl, by rintro rfl; rfl⟩

theorem PutRx.changed (update : PutRx flow r r' x y) :
    receiverAt x flow = some r ∧ PutReceiver flow r' x y := by
  obtain ⟨_, _, _, a, b, rfl⟩ := update
  have eq := receiver_ran a b
  exact ⟨eq.1.symm, (eq.2.2 r rfl).2 _⟩

theorem PutRx.private_part (update : PutRx flow r r' x y) :
    bitmapsOf y = bitmapsOf x ∧ PutRx flow r r' (withoutBitmaps x) (withoutBitmaps y) := by
  obtain ⟨_, _, back, a, b, rfl⟩ := update
  rcases x with _ | ⟨rs, _ | f⟩
  · cases CardProof.same a
  · cases CardProof.same a
  simp only [scalar.host.falcon.ends] at a
  cases CardProof.same a
  exact ⟨rfl, _, _, back, rfl, b, rfl⟩

theorem PutRx.place (update : PutRx flow r r' x y) :
    ∃ l t, falconReceivers x = l ++ (flow, r) :: t ∧ falconReceivers y = l ++ (flow, r') :: t := by
  obtain ⟨f, put, back, a, b, rfl⟩ := update
  obtain ⟨l, t, was, now⟩ := lent_place b
  have eq := ends_ran a
  exact ⟨l, t, by simp only [falconReceivers, ← show some f = x.bind (·.falcon) from eq.1,
      Option.map_some, Option.getD_some, was],
    by unfold falconReceivers; rw [show (put _).bind (·.falcon) = _ from ((eq.2.2 _ rfl).2 _).1]; exact now _⟩

theorem PutRx.fixed (update : PutRx flow r r' x y) (token : r'.ack_timer_payload = r.ack_timer_payload) :
    (falconReceivers y).flatMap (falconReplies ·.1) = (falconReceivers x).flatMap (falconReplies ·.1) ∧
    (falconReceivers y).map (·.2.ack_timer_payload) = (falconReceivers x).map (·.2.ack_timer_payload) := by
  obtain ⟨l, t, a, b⟩ := update.place
  simp [a, b, token]

theorem PutTx.receivers {flow : event.FlowId} {s t : falcon.FalconSender} {old : image.HostState}
    {ends : Option image.SwiftHostReceivers} (put : PutTx flow s t old.swift_receivers ends) :
    receiversOf { old with swift_receivers := ends } = receiversOf old := by
  have swift := congrArg (fun m => (m.map (·.val)).getD []) put.changed.2.swift
  simp only [Option.map_map, Function.comp_def] at swift
  simp only [receiversOf, swift, put.private_part.2.1]

end DispatchProof.HostArm
