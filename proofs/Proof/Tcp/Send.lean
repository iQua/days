import Proof.Tcp.Dispatch

/-! Composition at prepare_tcp_attempts. Resource premises use the
requested work before executing the selector, planner and ledger loop. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank

set_option maxHeartbeats 1100000

theorem selected_gap {s : Sender} {q : Queue} {r : Retry} (sel : Selected s q r) :
    ∀ p ∈ r, Gap s p.1 := by
  cases r with
  | none => simp
  | some p =>
    intro pair mem
    cases (Option.some.inj mem)
    exact sel.1

theorem prepare_and_record {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
    {read : L → Flow → Option S} (c : Contract ops view read) (l : L)
    (x : Source) (g : Gen) (s : Sender) (cursor sourced : U64) (r : Request)
    (kind : g.kind = .Tcp s) (bytes : g.bytes_emitted = s.next_sequence)
    (v : Valid s) (timed : Timed s) (slot : Option ℕ)
    (tiled : Tiled s.highest_ack.val s.next_sequence.val slot (content view read l x.flow))
    (gap : ∀ k ∈ r.retry, Gap s k) (held : slot.isSome → r.fill = false)
    (ids : Space x.node x.nodes cursor (Runtime.packets s r.fill r.retry))
    (space : Runtime.packets s r.fill r.retry ≤ Usize.max)
    (cap : g.packets_emitted.val + (chosen r.fill s).length ≤ word)
    (source : sourced.val + Runtime.packets s r.fill r.retry ≤ word)
    (room : Needs s r.fill r.reserved → s.timer_generation.val < word)
    (time : Needs s r.fill r.reserved → x.now.val + s.rto_ns.val ≤ word) :
    ∃ choice t tm c' a src ps l',
      scalar.tcp.select ops l x.flow r.retry = ok (.Ok choice) ∧
      scalar.tcp.prepare x g cursor sourced choice r.fill r.reserved =
        ok (.Ok ⟨ps,tm⟩, planned g (armed t tm) a r.reserved,c',src) ∧
      scalar.tcp.record_attempts ops l ps.slice = ok (.Ok (),l') ∧
      choice.map Prod.fst = r.retry ∧ Selected s (content view read l x.flow) choice ∧
      BatchResult x s cursor g.packets_emitted choice r.fill t c' a ps ∧
      tm.map clock = install x t r.reserved ∧
      (∀ timer ∈ tm, x.now.val < timer.deadline_ns.val) ∧
      Valid (armed t tm) ∧ Timed (armed t tm) ∧
      (∀ p ∈ ps.val, InStream x s.total_bytes.val p) ∧
      Tiled (armed t tm).highest_ack.val (armed t tm).next_sequence.val slot
        (content view read l' x.flow) ∧
      Bank.pass raw (content view read l) ps.val = some (content view read l') ∧
      src.val = sourced.val + Runtime.packets s r.fill r.retry ∧
      Admit.Balanced (armed t tm) (planned g (armed t tm) a r.reserved).feedback ∧
      Runtime.point (armed t tm) r.reserved = Runtime.finish x.now.val s r.fill r.reserved ∧
      (armed t tm).timer_generation.val =
        s.timer_generation.val + (Runtime.wants s r.fill r.reserved).toNat ∧
      ps.val.length = Runtime.packets s r.fill r.retry := by
  obtain ⟨choice,first,retry,sel⟩ := select c l x.flow s r.retry tiled.adm gap
  have cost := Runtime.selected_cost s choice r.fill
  rw [retry] at cost
  rw [← cost] at ids space source
  obtain ⟨t,tm,c',a,src,ps,run,b,installed,valid,count,bal⟩ :=
    prepare x g s cursor sourced choice r.fill r.reserved kind bytes v (selected_gap sel)
      ids space cap source room time
  obtain ⟨l',record,effect,keep⟩ :=
    install_ledger c l x s t r.fill cursor g.packets_emitted c' a choice ps ps.slice rfl slot
      v held tiled sel b
  have live := timed.batch b
  have point := Runtime.batch_point b installed
  rw [retry] at point
  rw [cost] at count
  exact ⟨choice,t,tm,c',a,src,ps,l',first,run,record,retry,sel,b,installed,timer_later live installed,
    valid,live.install installed,batch_range v tiled.adm sel b,by cases tm <;> exact keep,
    effect,count,bal,point⟩

end TcpProof.Host
