import Proof.Dispatch.AdaptiveRestore
import Proof.Dispatch.HighBytes

/-! # Both classes of every loaded port have the right byte counts -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion SwitchArm

variable {im : Start.Image} {mode : scalar.ObservationMode} {x : State}

def Balanced (x : State) (slot j : Nat) (q : image.SwitchQueueState) : Prop :=
  ∃ row cached, x.switch_queue_bytes.val[slot]? = some row ∧ row.val[j]? = some cached ∧
    cached.val = bytes x q.queue.contents ∧
    (high q).val = bytes x (Completion.high q.pfc)

theorem high_list (q : image.SwitchQueueState) :
    Completion.high q.pfc = ((trimOf q.pfc).map (·.high.contents)).getD [] := by
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem tallied (start : Start.Starts im mode x) (valid : Start.Tallied im)
    (kinds : Start.Raised im) {s : image.SwitchState} {q : image.SwitchQueueState}
    (member : s ∈ im.switch_states.val) (held : q ∈ s.queues.val) :
    (high q).val = bytes x (Completion.high q.pfc) := by
  rw [high_list, high]
  cases port : trimOf q.pfc with
  | none => rfl
  | some t =>
    obtain ⟨sizes, total, entries⟩ := valid s member q held t port
    change t.high_bytes.val = bytes x t.high.contents
    rw [total]
    have all : ∀ id ∈ t.high.contents, ∃ p, enqueued x id = some p ∧ p.bytes = sizes id := by
      intro id mem
      obtain ⟨d, initial, rfl, size⟩ := entries _ mem
      have kind := kinds _ member _ held _ initial (by rw [high_list, port]; exact mem)
      obtain ⟨e, stored, eq⟩ := start.stored (d := d) (List.mem_filter.mpr ⟨initial, by simp [kind]⟩)
      refine ⟨QueueRole.packetOf d, ?_, size.symm⟩
      change ((Start.packets x d.id.val).map _) = _
      rw [stored, Option.map_some, eq]
    generalize t.high.contents = ids at all ⊢
    induction ids with
    | nil => rfl
    | cons id ids ih =>
      obtain ⟨p, found, value⟩ := all id (by simp)
      rw [List.map_cons, List.sum_cons, ih (fun id h => all id (by simp [h]))]
      simp [bytes, found, value]

private theorem copy_high {q q' : image.SwitchQueueState} (copy : Start.QueueCopy q q') :
    high q' = high q ∧ Completion.high q'.pfc = Completion.high q.pfc := by
  rw [copy.1]
  simp only [high_list, high]
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> exact ⟨rfl, rfl⟩

private theorem original {α : Type} {rel : α → α → Prop} {xs ys : List α}
    (copy : List.Forall₂ rel xs ys) {y : α} (mem : y ∈ ys) : ∃ z ∈ xs, rel z y := by
  induction copy with
  | nil => cases mem
  | @cons a b _ _ rel _ tail =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨a, .head _, rel⟩
    obtain ⟨z, found, eq⟩ := tail rest
    exact ⟨z, .tail _ found, eq⟩

theorem balanced_start (start : Start.Starts im mode x) (valid : Start.Tallied im)
    (kinds : Start.Raised im) {slot j : Nat} {s : image.SwitchState} {q : image.SwitchQueueState}
    (read : x.switch_states.val[slot]? = some s) (found : s.queues.val[j]? = some q) :
    Balanced x slot j q := by
  obtain ⟨v, _, at', _, all⟩ := start.metered read
  obtain ⟨m, _, b, run⟩ := all j q found
  obtain ⟨s₀, ms, _, copies⟩ := original start.switches (List.mem_of_getElem? read)
  obtain ⟨q₀, mq, copy⟩ := original copies (List.mem_of_getElem? found)
  obtain ⟨charge, ids⟩ := copy_high copy
  exact ⟨v, m, at', b, restored start.store run, by rw [charge, ids]; exact tallied start valid kinds ms mq⟩

theorem Balanced.depth {slot j : Nat} {s : image.SwitchState} {q : image.SwitchQueueState}
    {row : alloc.vec.Vec U64} {cached : U64} (h : Balanced x slot j q)
    (first : x.switch_queue_bytes.val[slot]? = some row) (second : row.val[j]? = some cached) :
    (view x s q).depth = cached.val + (high q).val := by
  obtain ⟨v, b, at', found, low, top⟩ := h
  cases Option.some.inj (at'.symm.trans first)
  cases Option.some.inj (found.symm.trans second)
  simp only [QueueSpec.Port.depth, view, waitingPackets, List.filterMap_append, List.map_append,
    List.sum_append, low, top, bytes, Nat.add_comm]

end DispatchProof.AdaptiveArm
