import Proof.Dispatch.OnSpec.HistoryReady

/-! # A packet and its reply row across a switch

TCP reads the SACK field of the handoff. Falcon reads the bitmap
field and also keeps a bound on the time of transmission. -/

namespace DispatchProof.OnSpec.History

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

abbrev WithTime := (Nat → Prop) → image.PacketDescriptor → Option image.SackReply → Prop

structure PortProperty (W : WithTime) (read : SideRecords → Option image.SackReply) : Prop where
  later : ∀ {P Q d row}, (∀ t, P t → Q t) → W P d row → W Q d row
  queued : ∀ {P row}, AtQueue fun d => W P d row
  control : ∀ {P d row}, ¬Carrying (kindOf d.kind) → W P d row
  sent : ∀ {P y i d row}, W P (unmarked (transmitted y i d)) row → W P d row
  hand : ∀ {P d row target}, W P d row → (SackTable.carries d.kind = true → SackTable.Delivered target row) →
    W P d (read target)
  field : ∀ target, target.sack = target.bitmap → target.sack = read target

def OnPort (W : WithTime) (s : MachineState Rows) (st : RoleState Rows .switch) : Prop :=
  ∀ t d, some (t, d) ∈ st.privateState.waiting →
    W (Since s) d (blocks st.privateState.layout st.privateState.rest d.id.val)

variable {H M A Y : Type} {run : Setting H M A Y} {W : WithTime} {read : SideRecords → Option image.SackReply}
    {m u : MachineState Rows} {id slot : Nat} {a : Raw} {mark : Bool}
    {port : RoleState Rows .switch} {out : TransitionResult Rows .switch} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}

theorem transfers (keeps : PortProperty W read) (step : Crossing run m (switchFrame id slot a mark port out) u)
    (before : OnPort W m port)
    (came : ∀ e ∈ m.pending, e.kind = .remoteArrival → ∀ d, Carries run e d →
      W (· ≤ e.key.timeNs) d (read (run.values.carried e.payload e.target)))
    (listed : Listed run.image run.values.identity) (options : run.TRIM = true)
    (call : bodies run arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark port seq rows req out) :
    OnPort W u out.nextState ∧ ∀ e ∈ out.children, e.kind = .remoteArrival → ∀ d, Carries run e d →
      W (· ≤ e.key.timeNs) d (read (run.values.carried e.payload e.target)) := by
  have waiting : OnPort W u port := fun _ _ mem =>
    keeps.later (fun _ prev => prev.moves step) (before _ _ mem)
  rcases at_switch rfl call with call | call | call
  · obtain ⟨priv, q, marks, _, _, _, _, _, _, rfl, ⟨unique, _⟩, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, eq⟩ := pick
      subst out
      refine ⟨?_, fun _ mem => by cases mem⟩
      intro t d mem
      change W (Since u) d (blocks (priv.spend (run.port.slot a)).layout (priv.spend (run.port.slot a)).rest d.id.val)
      erw [spent_blocks]
      exact waiting t d (by simpa only [idleFrame, Private.spend_waiting] using mem)
    · rename_i i chosen
      obtain ⟨service, due, arr, next, leaves, first, _, eq⟩ := pick
      obtain ⟨stamp, packet, there, _⟩ := leaves.packet
      have named : packet.id.val = service.payload.val := Falcon.selected_id step there leaves.at'
      obtain ⟨others, handed⟩ := hands step options (List.nodup_append.mp unique).1 leaves.at' there named chosen
        leaves.handed (by rw [eq]; rfl) (by rw [eq]; rfl)
      have busy : out.nextState.committedService[priv.before (run.port.slot a)]? = some service.payload.val := by
        rw [eq]; exact priv.engage_at _ _
      refine ⟨?_, fun e child remote d carried => ?_⟩
      · intro time d mem
        obtain ⟨_, sync⟩ := step.result
        have off : d.id.val ≠ service.payload.val := by
          rw [← step.here] at mem busy
          obtain ⟨_, loc⟩ := List.mem_iff_getElem?.mp mem
          have sound : Sound run.image u := sync.valid.2.2.2.2.1
          exact (List.nodup_append.mp (sound.copies _ step.member)).2.2 _ (List.mem_of_getElem?
            (Falcon.queued_id sync step.member loc)) _ (List.mem_of_getElem? busy)
        rw [others _ off]
        rw [eq] at mem
        simp only [serveFrame, Private.launch_waiting] at mem
        exact waiting time d (List.mem_of_mem_eraseIdx mem)
      have sent : e ∈ out.children := child
      rw [eq] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases List.mem_append.mp inside with ahead | pair
      · have lane := (first _ (Option.mem_toList.mp ahead)).lane
        exact keeps.control fun data => lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))
      simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
      rcases pair with rfl | rfl
      · cases remote
      have onLink : out.nextState.privateState.serving[priv.before (run.port.slot a)]? = some (some (stamp, packet)) := by
        rw [eq]
        have sends : (run.port.select priv.layout a).sends .switch priv.waiting[i]?.toList a = [some (stamp, packet)] := by
          cases layout : priv.layout <;> rw [there] <;> rfl
        simp only [serveFrame, sends]
        exact priv.launch_at _ _ _ _ _ _ _ step.service_count
      obtain ⟨y, written⟩ := step.served_at child remote carried busy onLink
      have seen := before stamp packet (List.mem_of_getElem? there)
      rw [named] at seen
      have move := keeps.hand seen handed
      rw [written] at move
      exact keeps.later (fun _ prev => (prev _ step.live).trans (step.later _ (step.child child))) (keeps.sent move)
  · obtain ⟨priv, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := call
    refine ⟨?_, fun e mem remote => ?_⟩
    · intro time d mem
      change W (Since u) d (blocks
        (Model.completed priv ((ports HostArm.finishing).finishAt .switch priv a) reserve a.payload.val).layout
        ((ports HostArm.finishing).finishAt .switch priv a) d.id.val)
      erw [completed_blocks]
      exact waiting time d mem
    change e ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases remote
    · cases mem
  · obtain ⟨priv, q, busy, marks, l, call⟩ := call
    have arrived : (wire a mark).kind = .remoteArrival := by change EventProof.kind a.kind = _; rw [call.remote]; rfl
    have seen : Shows (fun d => W (· ≤ a.key.time_ns.val) d (read (run.values.carried a.payload.val a.target.val)))
        (run.values.content a.payload.val a.target.val) :=
      fun time _ got => came _ step.live arrived _ ⟨time, got⟩
    refine ⟨?_, fun e child remote d carried => ?_⟩
    · have table := installsAt step call
      have col : (run.values.carried a.payload.val a.target.val).sack =
          read (run.values.carried a.payload.val a.target.val) := keeps.field _ (Falcon.port_row step arrived rfl)
      have names : Shows (fun d => d.id.val = a.payload.val) l.seen := by
        obtain ⟨_, sync⟩ := step.source
        refine Shows.landsAt (W := fun d => d.id.val = a.payload.val) ?_ ?_ call.does
        · refine ⟨fun h => h, ?_⟩
          intro d net link size same; unfold SwitchArrive.reshaped; split <;> exact same
        · exact fun time d got => Falcon.incoming_id sync step.live arrived ⟨time, got⟩
      have added := seen.landsAt keeps.queued call.does
      have read' := call.read
      subst port
      rw [call.result]
      change ∀ t d, some (t, d) ∈ l.waiting priv.waiting →
        W (Since u) d (blocks (priv.layout.map (l.install a)) l.rest d.id.val)
      erw [table]
      unfold Landing.waiting
      cases l.place <;> dsimp only
      · exact waiting
      · intro time d mem
        rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
        · simp only [names time d eq.symm, SwitchReady.brought, ite_true, col]
          exact keeps.later (fun _ prev e pending => prev.trans (step.later e pending)) (added _ _ eq.symm)
        · have off : d.id.val ≠ a.payload.val := Falcon.before_arrival step (.inl arrived) was
          simp only [SwitchReady.brought, ite_eq_right off]
          exact waiting time d was
    · have sent : e ∈ out.children := child
      rw [call.result] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases call.sends x inside with woken | first
      · change EventProof.kind x.event.kind = _ at remote
        rw [woken.kind] at remote; cases remote
      · exact keeps.control fun data => first.lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))

end DispatchProof.OnSpec.History
