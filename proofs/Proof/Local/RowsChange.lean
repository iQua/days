import Proof.Local.RowsLive

/-! # Changing one row on the filtered side -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (states)
open DispatchProof.SwitchArm (ReplyTable)
open scalar.sack.TransitionState (put_sack take_sack)

variable {R : Owed} {bit : Bool} {n t : Node} {g k y z z₁ : State} {a b : ReplyTable}
  {q : event.PayloadId} {row : image.SackReply}

private def refillHost (bit : Bool) (s : image.HostState) (u : ReplyTable) : image.HostState :=
  if bit then reblock s (s.tcp_receivers, some u)
  else match s.tcp_receivers with
    | .WithSack p => { s with tcp_receivers := .WithSack { p with live := u } }
    | _ => s

private theorem HostLive.replace {bit mk} (H : HostLive bit mk) (t u : ReplyTable) :
    refillHost bit (mk t) u = mk u := by
  cases H <;> rfl

private def refillPort (a : image.SwitchQueueState) (u : ReplyTable) : image.SwitchQueueState :=
  match a.pfc with
  | some (.Sack p) => { a with pfc := some (.Sack { p with live := u }) }
  | _ => a

private theorem refill_host (F G : ReplyDebts) (s : image.HostState) (bit : Bool)
    (other : ∀ b, b ≠ bit → G b = F b) :
    lessHost G s = refillHost bit (lessHost F s) (lessRows (G bit) (hostRows s bit)) := by
  cases bit
  · unfold lessHost refillHost hostRows
    rw [other true (by decide)]
    cases s.tcp_receivers <;> rfl
  · unfold lessHost refillHost hostRows reblock
    rw [other false (by decide)]
    rcases s.swift_receivers with _ | ⟨_, _ | _⟩ <;> rfl

private theorem refill_port (F G : Rows) (a : image.SwitchQueueState) :
    { a with pfc := lessControl G a.pfc } =
      refillPort { a with pfc := lessControl F a.pfc } (lessRows G (portRows a)) := by
  unfold refillPort portRows
  rcases a.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- Only the selected LP changes its flight set. The table law determines the new filtered entry. -/
theorem Owing.alter {p : Nat} {d : Option image.SackReply} (O : Owing R g k) (W : LiveWrite n bit k y a b)
    (change : ∀ u, Holding (R.table n bit) u → lessRows (R.table n bit) u = a →
      Holding ((R.set n bit p d).table n bit) u ∧ lessRows ((R.set n bit p d).table n bit) u = b) :
    Owing (R.set n bit p d) g y := by
  let S := R.set n bit p d
  have hostSame (i) (h : i ≠ (home n).val) : S.host i = R.host i := by
    funext b j; unfold S Owed.set; split <;> first | rfl | exact ite_eq_right (fun e => h e.1)
  have portSame (i) (h : i ≠ (home n).val) : S.port i = R.port i := by
    funext j; unfold S Owed.set; split <;> first | rfl | exact ite_eq_right (fun e => h e.1)
  change Owing S g y
  cases W with
  | host kind form rest laid here write =>
    have other (b) (ne : b ≠ bit) : S.host (home n).val b = R.host (home n).val b := by
      funext p; simp [S, Owed.set, kind, ne]
    have ports : S.port = R.port := by simp [S, Owed.set, kind]
    have switches : y.switch_states = k.switch_states := by rw [rest]
    simp only [Owed.table, kind] at change
    rw [O.hosts, List.getElem?_mapIdx] at here
    obtain ⟨s, was, eq⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨has, next⟩ := change _ (O.hostHas _ _ was bit) (by rw [← hostRows_less, eq, form.read])
    refine ⟨O.whole, by rw [rest, O.rest], ?_, laid.trans O.laid, by rw [switches, O.size], ?_, ?_, ?_⟩
    · rw [write, O.hosts]
      apply List.ext_getElem?
      intro i
      rw [set_look (by rw [List.getElem?_mapIdx, was]; exact congrArg some eq : ((states g.hosts).mapIdx
        fun i s => lessHost (R.host i) s)[(home n).val]? = _), List.getElem?_mapIdx, List.getElem?_mapIdx]
      split
      · subst i
        rw [was, Option.map_some, refill_host (R.host (home n).val) _ _ bit other, eq, next, form.replace]
      · rw [hostSame i ‹_›]
    · rw [switches, ports]; exact O.ports
    · intro i s' h
      by_cases same : i = (home n).val
      · subst i; cases was.symm.trans h
        intro b
        by_cases hit : b = bit
        · subst b; exact has
        · rw [other b hit]; exact O.hostHas _ _ was b
      · rw [hostSame i same]; exact O.hostHas _ _ h
    · rw [ports]; exact O.portHas
  | @port base queues out old port kind rest here first put write =>
    have hosts : S.host = R.host := by simp [S, Owed.set, kind]
    have hs : y.hosts = k.hosts := by rw [rest]
    simp only [Owed.table, kind] at change
    obtain ⟨s, was⟩ : ∃ s, g.switch_states.val[(home n).val]? = some s :=
      ⟨_, List.getElem?_eq_getElem (O.size ▸ (List.getElem?_eq_some_iff.mp here).1)⟩
    obtain ⟨v, eq, mapped⟩ := O.ports _ _ _ was here
    have aligned := congrArg image.SwitchState.queues eq
    dsimp only at aligned
    subst v
    rw [mapped, List.getElem?_mapIdx] at first
    obtain ⟨u, head, same⟩ := Option.map_eq_some_iff.mp first
    rw [ite_eq_left rfl] at same
    obtain ⟨has, next⟩ := change _ (O.portHas _ _ _ was head) (by rw [← portRows_less, same]; rfl)
    refine ⟨O.whole, by rw [rest, O.rest], by rw [hs, hosts, O.hosts], by rw [hs, O.laid],
      by rw [write, List.length_set, O.size], ?_, by rw [hosts]; exact O.hostHas, ?_⟩
    · intro i s' w' h e
      rw [write, set_look here] at e
      split at e
      · subst i; cases was.symm.trans h; cases e
        refine ⟨out, congrArg (fun x : image.SwitchState => { x with queues := out }) eq, ?_⟩
        rw [put, mapped]
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_set, List.getElem?_mapIdx, List.getElem?_mapIdx]
        by_cases zero : j = 0
        · subst j
          have inside := (List.getElem?_eq_some_iff.mp head).1
          simp only [List.length_mapIdx, inside, ite_true, head, Option.map_some]
          rw [refill_port (R.port (home n).val), same, next]; rfl
        · simp only [ite_eq_right (Ne.symm zero), ite_eq_right zero]
      · rw [portSame i ‹_›]; exact O.ports _ _ _ h e
    · intro i s' a' h e
      by_cases hit : i = (home n).val
      · subst i; cases was.symm.trans h; cases head.symm.trans e; exact has
      · rw [portSame i hit]; exact O.portHas _ _ _ h e

/-- Undo the last serial insertion and put its row in flight instead. -/
theorem Owing.unput (O : Owing R g y)
    (put : put_sack z₁ t q row = ok (.Ok (), y)) : Owing (R.add t q.val row) g z₁ := by
  obtain ⟨a, back, b, live, insert, rfl⟩ := put_parts put
  have unchanged := (Rowed.live live b).rest
  have slots : z₁.local_node = .none := by
    have h : (back (.Ok b)).local_node = .none := by rw [O.rest]; exact O.whole
    rwa [unchanged] at h
  refine O.alter (live_write slots live b).symm fun u held eq => ?_
  rw [← eq] at insert
  exact held.leaves insert (Owed.at_set _ _ _ _ _)

set_option linter.unusedVariables false in
/-- Round supplies the entire handover. The last put alone determines the state without the row. -/
theorem Owing.leaves (O : Owing R g y) (take : take_sack z n q bit = ok (.Ok row, z₁))
    (mem : t ∈ g.image.nodes.val) (put : put_sack z₁ t q row = ok (.Ok (), y)) :
    Owing (R.add t q.val row) g z₁ := O.unput put

/-- An entry present on the filtered side cannot be in flight. -/
theorem Owing.visible (O : Owing R g y) (W : LiveWrite t bit y z₁ a b) (p : Nat)
    (present : SwitchArm.replyIn a p ≠ .none) : R.table t bit p = .none := by
  have expose (u : ReplyTable) (eq : lessRows (R.table t bit) u = a) : R.table t bit p = .none := by
    rw [← eq, less_lookup] at present
    split at present
    · assumption
    · exact absurd rfl present
  cases W with
  | host kind form _ _ here _ =>
    rw [O.hosts, List.getElem?_mapIdx] at here
    obtain ⟨s, _, eq⟩ := Option.map_eq_some_iff.mp here
    exact expose (hostRows s bit) (by rw [Owed.table, kind, ← hostRows_less, eq, form.read])
  | port kind _ here first _ _ =>
    obtain ⟨s, at'⟩ : ∃ s, g.switch_states.val[(home t).val]? = some s :=
      ⟨_, List.getElem?_eq_getElem (O.size ▸ (List.getElem?_eq_some_iff.mp here).1)⟩
    obtain ⟨v, eq, mapped⟩ := O.ports _ _ _ at' here
    have aligned := congrArg image.SwitchState.queues eq
    dsimp only at aligned
    subst v
    rw [mapped, List.getElem?_mapIdx] at first
    obtain ⟨u, _, same⟩ := Option.map_eq_some_iff.mp first
    rw [ite_eq_left rfl] at same
    exact expose (portRows u) (by rw [Owed.table, kind, ← portRows_less, same]; rfl)

/-- Before adding a departing row, its packet key is fresh at the destination. -/
theorem Owing.fresh (O : Owing R g y) (take : take_sack z n q bit = ok (.Ok row, z₁))
    (mem : t ∈ g.image.nodes.val) (put : put_sack z₁ t q row = ok (.Ok (), y)) : R.table t (HostArm.SackTable.tagged row) q.val = .none := by
  have after := O.leaves take mem put
  have slots : z₁.local_node = .none := by rw [after.rest]; exact O.whole
  obtain ⟨_, _, u, live, insert, rfl⟩ := put_parts put
  exact O.visible (live_write slots live u).symm q.val (by rw [(HostArm.SackTable.inserted insert).now]; nofun)

theorem Owing.receive (O : Owing R g k) (whole : k.local_node = .none) (due : R.table n (HostArm.SackTable.tagged row) q.val = some row)
    (put : put_sack k n q row = ok (.Ok (), y)) : Owing (R.drop n q.val row) g y := by
  obtain ⟨a, back, b, live, insert, rfl⟩ := put_parts put
  refine O.alter (live_write whole live b) fun u held eq => ?_
  rw [← eq] at insert
  obtain ⟨has, next⟩ := held.arrives due insert (Owed.at_set R n _ q.val .none)
  exact ⟨has, next.symm⟩

end LocalProof
