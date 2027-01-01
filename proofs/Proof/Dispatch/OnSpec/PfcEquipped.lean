import Proof.Dispatch.OnSpec.PfcEnabled
import Proof.Dispatch.OnSpec.PortSoundRun

/-! # The monitor table at dispatch

The synchronized row supplies the configuration even for outputs which
do not carry the packet. At its physical index we can read both the
queue and its static channel to the sender. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive
open AdaptivePfcSpec (Site)
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {slot j : Nat} {a : Raw}
    {x : Rust} {before : MachineState Rows} {w : Row Kept} {q : image.SwitchQueueState}
    {site : Site} {s : View} {mark : Bool}

structure Setup (r : Setting H M A Y) : Prop where
  static : StaticImageWellFormed r.image
  checked : PortConfig r
  mode : Routing.adaptive r.net = true
  enabled : Enabled r.net
  options : Start.Choosing r.TRIM r.net
  classes : Classed r.net
  roots : Rooted r.image r.net

structure Address (r : Setting H M A Y) (a : Raw) (site : Site) : Prop where
  node : a.target.val = site.node
  count : r.net.nodes.val.length = site.count
  lanes : site.lane = lane r.image a.target.val

private theorem configured {t : Table} {p : PortRow}
    (good : Configured r.good w) (found : w.ports[j]? = some p) (config : PortConfig r) :
    Ported r.HPCC r.TRIM r.image r.net (localAt (decode t w) j).privateState.rest := by
  have ready := good j p found
  rw [config.ported, atPort] at ready
  cases layout : w.layout with
  | none =>
    rw [local_one (show (decode (R := Role SwitchReady.H) (k := .switch) t w).privateState.layout = none from layout)]
    rw [layout] at ready
    exact ready
  | some ps =>
    have ports := Option.some.inj ((Row.layout_some (r := w) (by rw [layout]; nofun)).symm.trans layout)
    subst ps
    rw [local_many (show (decode (R := Role SwitchReady.H) (k := .switch) t w).privateState.layout = _ from layout) found]
    rw [layout] at ready
    exact ready

private theorem equipped (setup : Setup r) (address : Address r a site)
    (sync : Synced r.image r.shape x before)
    (member : (⟨a.target.val, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (input : s = before.localState ⟨a.target.val, .switch, slot⟩)
    (at' : s.privateState.rest.queues[j]? = some q)
    (one : (localAt s j).privateState.rest.queues = [q]) :
    trimOf q.pfc = none ∧
      ∀ p, pfcOf q.pfc = some p → Channels r.image (localAt s j).privateState.rest.net a site p := by
  have net : (localAt s j).privateState.rest.net = r.net := by
    rw [local_net, input]; exact (layout_of sync _ member).1
  rw [net]
  obtain ⟨arena, _, _, _, _, good, _, _, _, _, _, during⟩ := sync
  have trace : r.During x before := during
  have read := arena _ member
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at read
  obtain ⟨w, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ read)
  rw [input, ← eq] at at' one
  change w.rest.queues[j]? = some q at at'
  obtain ⟨noTrim, home⟩ := installed setup.enabled setup.options setup.roots member trace.still row
    (List.mem_of_getElem? at')
  refine ⟨noTrim, fun p which => ⟨setup.static, address.node, address.count, address.lanes, ?_⟩⟩
  have size : w.ports.length = w.rest.queues.length := by
    change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes
      x.switch_pfc_orders x.image))[slot]? = some w at row
    rw [List.getElem?_mapIdx] at row
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp row
    simp [SwitchArm.row]
  have fit : j < w.ports.length := size ▸ (List.getElem?_eq_some_iff.mp at').1
  have valid := configured (t := (hostStorage r.values.sent).table x) (good w (List.mem_of_getElem? row))
    (List.getElem?_eq_getElem fit) setup.checked
  have watch := (ported_metered valid (by simp only [SwitchReady.paused, one, which]; rfl)).2
  have present : q.pfc.isSome = true := by
    cases h : q.pfc with
    | none => rw [h] at which; cases which
    | some => rfl
  obtain ⟨e, l, out, link, source⟩ := home present
  rw [← source]
  exact watch q p e l one which out link

theorem port_facts (setup : Setup r) (address : Address r a site)
    (sync : Synced r.image r.shape x before)
    (member : (⟨a.target.val, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (input : s = before.localState ⟨a.target.val, .switch, slot⟩)
    (pending : wire a mark ∈ before.pending)
    (counts : BalancedPorts s) (single : SingleTotal s) (sound : SoundPorts s)
    (at' : s.privateState.rest.queues[j]? = some q) :
    PortFacts r s a site j q := by
  have cls : Classed (localAt s j).privateState.rest.net := by
    rw [local_net, input, (layout_of sync _ member).1]
    exact setup.classes
  have base := equipped setup address sync member input at'
  subst s
  cases layout : (before.localState ⟨a.target.val, .switch, slot⟩).privateState.layout with
  | none =>
    have info := single_port setup.checked setup.mode sync member pending layout
    obtain ⟨p, sole⟩ := info.port.single
    have same : q = p := List.mem_singleton.mp (sole ▸ List.mem_of_getElem? at')
    subst p
    have one := local_one (j := j) layout
    rw [one] at base
    refine ⟨at', by rw [one]; exact sole, ?_, ?_, ?_, ?_, ?_, cls, ?_, (base sole).1, ?_⟩
    all_goals rw [one]
    · exact info.port
    · exact info.busy
    · exact info.length
    · exact single layout
    · exact sound.one
    · exact (base sole).2
    · exact info.credit
  | some ps =>
    have links := local_ports setup.checked sync member pending layout
    have fit : j < ps.length := by rw [← links.lengths]; exact (List.getElem?_eq_some_iff.mp at').1
    have found := List.getElem?_eq_getElem fit
    have view := local_many layout found
    have facts := links.localPort _ _ found
    have one : (localAt (before.localState ⟨a.target.val, .switch, slot⟩) j).privateState.rest.queues = [q] := by
      rw [view]
      simp only [localView, Kept.focus, at', Option.toList_some]
    refine ⟨at', one, ?_, ?_, ?_, ?_, ?_, cls, (base one).2, (base one).1, ?_⟩
    all_goals rw [view]
    · exact facts.1
    · change ps[j].busy.toList.length ≤ 1
      cases ps[j].busy <;> simp
    · exact (paired sync member).line layout found
    · exact counts ps layout j _ found
    · exact sound j
    · exact facts.2.1.1

end DispatchProof.OnSpec.Adaptive.Pause
