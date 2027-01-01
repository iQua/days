import Proof.Dispatch.HostState

/-! # The one port of a host

The card, timer and transport arms see just one queue and one possible
transmission, regardless of the layout of any switch. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion SwitchArm

variable {bits : SentBits} {x y : Rust} {slot : Nat} {R N : Row Kept}

theorem host_layout (old : ((hostStorage bits).rows x .host)[slot]? = some R) : R.layout = none := by
  have read : (hosts bits x)[slot]? = some R := old
  rw [hosts, List.getElem?_mapIdx] at read
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp read
  subst R
  rfl

theorem host_one (old : ((hostStorage bits).rows x .host)[slot]? = some R) :
    R = Row.one R.queue R.busy R.sent R.wake R.departed R.cursor R.rest := by
  obtain ⟨p, eq⟩ := R.singleton (host_layout old)
  cases R
  cases eq
  rfl

theorem host_marks (one : R.layout = none) :
    PortRow.marked R.ports = R.busy.toList.filter (fun _ => R.sent) := by
  obtain ⟨p, eq⟩ := R.singleton one
  cases R
  cases eq
  rfl

theorem decode_host (one : R.layout = none) (t : Table) :
    decode (R := Role Kept) (k := .host) t R =
      ⟨⟨R.wake, R.departed, R.cursor, R.queue.map (fun p => (t p).map Resident.seen),
        R.busy.toList.map t.serving, R.rest, none⟩, R.queue, R.busy.toList,
        (R.queue.filter fun p => (t p).any Resident.marked) ++ R.busy.toList.filter (fun _ => R.sent)⟩ := by
  obtain ⟨p, eq⟩ := R.singleton one
  cases R
  cases eq
  rfl

theorem decode_host_row (t : Table) (queue : List Nat) (busy : Option Nat) (sent wake : Bool)
    (departed cursor : Nat) (rest : Kept) :
    decode (R := Role Kept) (k := .host) t (Row.one queue busy sent wake departed cursor rest) =
      ⟨⟨wake, departed, cursor, queue.map (fun p => (t p).map Resident.seen),
        busy.toList.map t.serving, rest, none⟩, queue, busy.toList,
        (queue.filter fun p => (t p).any Resident.marked) ++ busy.toList.filter (fun _ => sent)⟩ := by
  cases busy <;> rfl

theorem host_serving (old : ((hostStorage bits).rows x .host)[slot]? = some R)
    (own : (hostStorage bits).rows y .host = ((hostStorage bits).rows x .host).set slot N)
    (switches : (hostStorage bits).rows y .switch = (hostStorage bits).rows x .switch)
    (p : Nat) :
    serving (hostStorage bits) y p + R.busy.toList.count p =
      serving (hostStorage bits) x p + N.busy.toList.count p := by
  have next : ((hostStorage bits).rows y .host)[slot]? = some N := by
    rw [own]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1
  have count := transmissions_replaced (T := Role Kept .host) (p := p) (u := N) old
  have before : (@Row.committed (Role Kept .host) R) = R.busy.toList := R.committed_one (host_layout old)
  have after : (@Row.committed (Role Kept .host) N) = N.busy.toList := N.committed_one (host_layout next)
  erw [before, after] at count
  rw [serving, serving, own, switches]
  omega

theorem no_transmissions {H : Type} {S : Storage Rust (Role H)} {p : Nat}
    (absent : ∀ (k : NodeKind) (i : Nat) (r : Row (Role H k)), (S.rows x k)[i]? = some r → p ∉ r.wire) : serving S x p = 0 := by
  have clear (k : NodeKind) : transmissions (S.rows x k) p = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro mem
    obtain ⟨r, inside, holds⟩ := List.mem_flatMap.mp mem
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp inside
    exact absent k i r at_i (List.mem_append_right _ holds)
  exact Nat.add_eq_zero_iff.mpr ⟨clear .host, clear .switch⟩

end DispatchProof.HostArm
