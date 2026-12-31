import Proof.Accept.Rows
import Proof.Tcp.Admission

/-! # What the validator says about the packet ids and the stages of TCP senders

`tcp::unreleased` checks a sender whose stage has not started, `senders::scheduled` the packet that a sender sends next, and
`tcp::attempts` the timer of a sender that waits. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start

variable {im : Image}

/-- **`tcp::unreleased` accepted each TCP sender whose stage has not started.** -/
def Unstarted (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ (i : Nat) g t stage, s.generators.val[i]? = some g → s.stages.val[i]? = some (some stage) →
    stage.activated = false → g.kind = .Tcp t → ∃ acks, validate.tcp.unreleased g t acks = ok (.Ok ())

theorem pristine_of {g : image.FlowGeneratorState} {t : image.TcpGenerator} {acks : validate.PreloadedTcpAcks}
    (run : validate.tcp.unreleased g t acks = ok (.Ok ())) : TcpProof.Admit.Pristine g t := by
  obtain ⟨_, again, yes, _⟩ := TcpProof.Admit.unreleased g t acks
  exact (yes.mp (same (again.symm.trans run))).1

theorem Unstarted.unreleased (u : Unstarted im) : ∀ s ∈ im.host_states.val, HostArm.Unreleased (HostArm.scores s.tcp_receivers) s.generators.val s.stages.val := by
  intro s mem i g stage t at' there off kind
  obtain ⟨_, run⟩ := u s mem i g t stage at' there off kind
  have clean := pristine_of run
  refine ⟨fun _ => ⟨clean.1, fun t' same => ?_⟩, fun _ t' same _ => ?_⟩ <;> obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind.symm.trans same)
  · rw [clean.2.2.2.1]; rfl
  · rw [clean.2.2.2.2.2.1]; rfl

/-- **A sender with BBR waits for the time of its next packet** (`bbr::waits`). Its scoreboard and its row are those of the host. -/
def Waiting (s : image.HostState) (g : image.FlowGeneratorState) (t : image.TcpGenerator) : Prop :=
  ∃ rows host board row, HostArm.scores s.tcp_receivers = some rows ∧ rows.bbr = some host ∧ (g.flow, board) ∈ rows.senders.entries ∧
    (g.flow, row) ∈ host.senders.entries ∧ validate.bbr.waits t board row = ok true

/-- Such a sender has nothing in flight and no timer. -/
theorem Waiting.idle {s : image.HostState} {g : image.FlowGeneratorState} {t : image.TcpGenerator} (w : Waiting s g t) :
    t.bytes_in_flight = 0#u64 ∧ t.active_timer = none := by
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := w
  unfold validate.bbr.waits at run
  split at run
  · rename_i empty
    dsimp only at run
    split at run
    · rename_i off
      exact ⟨empty, by simpa using off⟩
    · simp at run
  · simp at run

/-- **The checks of the packet ids of a TCP sender**: `senders::scheduled` if its next packet waits for its event, and `tcp::attempts` if it
    waits for an answer. A sender whose stage has not started passed `tcp::unreleased` in place of the second, and a sender with BBR that waits
    for the time of its next packet passed `bbr::waits`. -/
def Attempted (im : Image) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ (i : Nat) g t, s.generators.val[i]? = some g →
    g.kind = .Tcp t → ∀ nodes : U64, nodes.val = im.nodes.val.length →
      (g.next_emission.status = .Scheduled →
        validate.senders.scheduled g.next_emission.payload d.id nodes s.next_payload_seq g.packets_emitted = ok (.Ok ())) ∧
      (g.next_emission.status = .Blocked → (∀ stage, s.stages.val[i]? = some (some stage) → stage.activated = true) →
        Waiting s g t ∨ ∃ timer, validate.tcp.attempts t d.id nodes s.next_payload_seq = ok (.Ok timer))

/-- **A scheduled id is one that its owner made.** -/
theorem scheduled_below {p : event.PayloadId} {owner : event.NodeId} {nodes next emitted : U64}
    (run : validate.senders.scheduled p owner nodes next emitted = ok (.Ok ())) (low : owner.val < nodes.val) : p.val / nodes.val < next.val := by
  unfold validate.senders.scheduled at run
  split at run
  · simp at run
  rename_i above
  split at run
  · simp at run
  have positive : nodes.val ≠ 0 := by omega
  have above : owner.val ≤ p.val := by simpa [UScalar.lt_equiv] using above
  obtain ⟨o, sub, run⟩ := bound run
  obtain ⟨o', sub', offset, _⟩ := Protocols.success (U64.sub_spec (x := p) (y := owner) above)
  cases same (sub.symm.trans sub')
  obtain ⟨r, rem, run⟩ := bound run
  obtain ⟨r', rem', rest⟩ := Protocols.success (UScalar.rem_spec o positive)
  cases same (rem.symm.trans rem')
  split at run
  · simp at run
  rename_i zero
  obtain ⟨q, div, run⟩ := bound run
  obtain ⟨q', div', quotient⟩ := UScalar.div_spec o positive
  cases same (div.symm.trans div')
  split at run
  · simp at run
  rename_i below
  have zero : o.val % nodes.val = 0 := by rw [← rest]; simpa [UScalar.eq_equiv] using zero
  have below : q.val < next.val := by simpa [UScalar.le_equiv] using below
  obtain ⟨k, multiple⟩ := Nat.dvd_of_mod_eq_zero zero
  have eq : p.val = owner.val + nodes.val * k := by omega
  rw [quotient, multiple, Nat.mul_div_cancel_left _ (by omega)] at below
  rw [eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt low]
  omega

theorem attempts_read {t : image.TcpGenerator} {owner : event.NodeId} {nodes next : U64} {timer : image.TcpTimerState}
    (run : validate.tcp.attempts t owner nodes next = ok (.Ok timer)) :
    t.active_timer = some timer ∧
      validate.senders.allocated timer.attempt owner nodes next = ok true ∧
      validate.senders.allocated t.last_attempt owner nodes next = ok true := by
  unfold validate.tcp.attempts at run
  obtain ⟨r, armed, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok found =>
  obtain ⟨b, one, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  obtain ⟨b, two, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  obtain rfl : found = timer := by simpa using run
  refine ⟨?_, one, two⟩
  unfold validate.tcp.armed at armed
  cases on : t.active_timer with
  | none => simp [on] at armed
  | some e =>
    simp only [on] at armed
    repeat (split at armed; · simp at armed)
    simp_all

theorem attempts_below {t : image.TcpGenerator} {owner : event.NodeId} {nodes next : U64} {timer : image.TcpTimerState}
    (run : validate.tcp.attempts t owner nodes next = ok (.Ok timer)) (low : owner.val < nodes.val) :
    t.active_timer = some timer ∧ timer.attempt.val / nodes.val < next.val ∧ t.last_attempt.val / nodes.val < next.val := by
  obtain ⟨armed, one, two⟩ := attempts_read run
  exact ⟨armed, (Check.allocated one low).2, (Check.allocated two low).2⟩

/-- **Each id that a TCP sender holds is below the counter of its host.** -/
theorem Attempted.issued (a : Attempted im) (u : Unstarted im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i)
    (statuses : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t →
      ∃ left, validate.tcp.status g.next_emission.status t left = ok (.Ok ())) :
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, HostArm.IdsIssued im.nodes.val.length s.next_payload_seq.val g := by
  intro s mem g mg t kind
  obtain ⟨slot, here⟩ := List.getElem?_of_mem mem
  obtain ⟨i, at'⟩ := List.getElem?_of_mem mg
  have inside := (hosts.2 slot).mpr (List.getElem?_eq_some_iff.mp here).1
  simp only [Slots.named, List.mem_filterMap, Option.ite_none_right_eq_some] at inside
  obtain ⟨d, md, host, own⟩ := inside
  obtain rfl := Option.some.inj own
  have host : d.kind = .Host := by cases k : d.kind with
    | Host => rfl
    | Switch => rw [k] at host; exact nomatch host
  obtain ⟨j, there⟩ := List.getElem?_of_mem md
  have low : d.id.val < im.nodes.val.length := by rw [dense j d there]; exact (List.getElem?_eq_some_iff.mp there).1
  obtain ⟨nodes, eq⟩ : ∃ n : U64, n.val = im.nodes.val.length := ⟨UScalar.cast .U64 im.nodes.len, by simp⟩
  obtain ⟨next, waits⟩ := a d md host s here i g t at' kind nodes eq
  rw [← eq] at low ⊢
  obtain ⟨left, status⟩ := statuses s mem g mg t kind
  have idle (other : g.next_emission.status ≠ .Blocked) : t.active_timer = none :=
    Option.not_isSome_iff_eq_none.mp fun on => other ((status_done status).2 on)
  unfold validate.tcp.status at status
  cases is : g.next_emission.status with
  | Scheduled =>
    rw [is] at status
    have off : t.active_timer = none := idle (by simp [is])
    exact ⟨fun _ => scheduled_below (next is) low, fun no => absurd rfl no, fun e on => by simp [off] at on⟩
  | Stopped => rw [is] at status; simp at status
  | Finished =>
    rw [is] at status
    have off : t.active_timer = none := idle (by simp [is])
    have empty : t.bytes_in_flight = 0#u64 := by by_contra some'; simp_all
    exact ⟨nofun, fun _ some' => absurd (congrArg UScalar.val empty) some', fun e on => by simp [off] at on⟩
  | Blocked =>
    refine ⟨nofun, ?_⟩
    by_cases asleep : ∃ stage, s.stages.val[i]? = some (some stage) ∧ stage.activated = false
    · obtain ⟨stage, there, off⟩ := asleep
      obtain ⟨_, run⟩ := u s mem i g t stage at' there off kind
      obtain ⟨_, _, _, _, _, empty, _, _, _, _, none', _⟩ := pristine_of run
      exact ⟨fun _ some' => absurd (congrArg UScalar.val empty) some', fun e on => by simp [none'] at on⟩
    · rcases waits is fun stage there => by
        cases on : stage.activated with
        | true => rfl
        | false => exact absurd ⟨stage, there, on⟩ asleep with paced | ⟨timer, run⟩
      · obtain ⟨empty, none'⟩ := paced.idle
        exact ⟨fun _ some' => absurd (congrArg UScalar.val empty) some', fun e on => by simp [none'] at on⟩
      obtain ⟨own, one, two⟩ := attempts_below run low
      exact ⟨fun _ _ => two, fun e on => ⟨nofun, by obtain rfl := Option.some.inj (own.symm.trans on); exact one⟩⟩

end DispatchProof.Accept
