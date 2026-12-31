import Proof.Pfc.ForecastInclude
import Proof.Pfc.ForecastSource

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast
open Admission (Counters word packetClass)

abbrev ResidentEntry := FlowDescriptor × PacketDescriptor × PacketPosition
abbrev GeneratorEntry := FlowDescriptor × FlowGeneratorState × U64
abbrev Residents (R : Type) := core.ops.function.FnMut R Unit (Option ResidentEntry)
abbrev Sources (S E : Type) :=
  core.ops.function.FnMut S Unit (Option (core.result.Result GeneratorEntry E))

def path (f : FlowDescriptor) (k : PacketKind) : List LinkId :=
  match k with
  | .Data | .TcpData _ | .RoceData _ | .SwiftData _ | .HpccData _ | .RoceTrimmed _
  | .FalconData _ => f.route.val
  | .RocePacingTimer | .HpccPacingTimer | .StageNotify | .SwiftPacingTimer | .SwiftDrainTimer
  | .FalconPacingTimer | .FalconAckTimer | .TcpPacingTimer => []
  | _ => f.reverse_route.val

private theorem route_path (f : FlowDescriptor) (k : PacketKind) :
    ∃ r, packet_route f k = ok r ∧ r.val = path f k := by
  cases k <;> refine ⟨_, rfl, ?_⟩ <;> first | rfl | simp [path, alloc.vec.Vec.deref]

/-- Execution positions are ordinary inputs. The forward/reverse choice
and the class of a generic or typed reply are *not* inventory lookups. -/
def residentAt (link : LinkId) (p size : Nat) (entry : ResidentEntry) : Prop :=
  let (f, d, position) := entry
  packetClass f d.kind = p ∧ d.size_bytes.val = size ∧
    ∃ i, (path f d.kind)[i]? = some link ∧ reaches position i

def generatedAt (v : Inventory) (link : LinkId) (p size : Nat) (entry : GeneratorEntry) : Prop :=
  let (f, g, n) := entry
  ∃ suffix answer, Trimmed v g suffix ∧
    offers (source v f g suffix) (decide (n.val ≠ 0)) answer size ∧
    (if answer then f.feedback_priority.val else f.priority.val) = p ∧
    link ∈ (if answer then f.reverse_route.val else f.route.val)

/-- One opportunity in the entire image, irrespective of the egress
subsequently chosen for this link. -/
def Possible (v : Inventory) (resident : List ResidentEntry) (staged : List GeneratorEntry)
    (link : LinkId) (p size : Nat) : Prop :=
  (∃ entry ∈ resident, residentAt link p size entry) ∨
  (∃ entry ∈ staged, generatedAt v link p size entry)

variable {D R S P T E : Type} {ops : Limits D} (db : Maxima ops)
  {s t : D} {before : Counters} {link : LinkId} {p : Nat}

private theorem scan_residents {next : Residents R} {it : R} {entries : List ResidentEntry}
    (hp : p < 8) (present : db.row s link = some before)
    (enum : Enumerates next it entries)
    (run : frames_loop0 ops next s it = ok t) :
    ∃ after, db.row t link = some after ∧ word before p ≤ word after p ∧
      ∀ entry ∈ entries, ∀ size, residentAt link p size entry → size ≤ word after p := by
  induction entries generalizing it s before with
  | nil =>
    obtain ⟨_, empty⟩ := enum
    rw [frames_loop0] at run
    simp only [empty, bind_ok, uncurry, ok.injEq] at run
    subst t
    exact ⟨_, present, le_rfl, by simp⟩
  | cons e tail ih =>
    obtain ⟨f, d, position⟩ := e
    obtain ⟨rest, head, more⟩ := enum
    obtain ⟨r, route, pathEq⟩ := route_path f d.kind
    obtain ⟨c, classify, same, _⟩ := Admission.packet_priority_refines f d.kind
    rw [frames_loop0] at run
    simp only [head, bind_ok, uncurry, route, classify] at run
    obtain ⟨mid, change, run⟩ := bound run
    obtain ⟨row, atMid, grows, here⟩ := included db hp present change
    obtain ⟨after, final, big, later⟩ := ih atMid more run
    refine ⟨after, final, grows.trans big, ?_⟩
    intro entry member size on
    rcases List.mem_cons.mp member with rfl | there
    · obtain ⟨prio, rfl, i, crossing, possible⟩ := on
      exact (here i (by rwa [pathEq]) possible (same.trans prio)).trans big
    · exact later _ there _ on

private def fresh : PacketPosition := ⟨core.num.Usize.MAX, core.num.Usize.MAX⟩

private def Placed (ops : Limits D) (s t : D) (route : Slice LinkId) (c : U8) (bytes : U64) :
    Prop := (bytes = 0#u64 ∧ s = t) ∨ «include» ops s route fresh c bytes = ok t

private theorem placed {route : Slice LinkId} {c : U8} {bytes : U64}
    (hp : p < 8) (present : db.row s link = some before)
    (run : Placed ops s t route c bytes) :
    ∃ after, db.row t link = some after ∧ word before p ≤ word after p ∧
      (link ∈ route.val → c.val = p → bytes.val ≤ word after p) := by
  rcases run with ⟨rfl, rfl⟩ | step
  · exact ⟨_, present, le_rfl, fun _ _ => Nat.zero_le _⟩
  obtain ⟨after, final, grows, all⟩ := included db hp present step
  refine ⟨after, final, grows, ?_⟩
  intro member same
  obtain ⟨i, atHop⟩ := List.mem_iff_getElem?.mp member
  exact all i atHop (.inl rfl) same

variable {packets : Packets P} {transport : Transport T} {ctx : T} {v : Inventory}

private theorem scan_generators {next : Sources S E} {it : S} {entries : List GeneratorEntry}
    (supply : Supply packets transport ctx v) (hp : p < 8)
    (present : db.row s link = some before)
    (enum : Enumerates next it (entries.map core.result.Result.Ok))
    (run : frames_loop1 ops transport next s ctx it = ok (.Ok (), t)) :
    ∃ after, db.row t link = some after ∧ word before p ≤ word after p ∧
      ∀ entry ∈ entries, ∀ size, generatedAt v link p size entry → size ≤ word after p := by
  induction entries generalizing it s before with
  | nil =>
    obtain ⟨_, empty⟩ := enum
    rw [frames_loop1] at run
    simp only [empty, bind_ok, uncurry, ok.injEq, Prod.mk.injEq, true_and] at run
    subst t
    exact ⟨_, present, le_rfl, by simp⟩
  | cons e tail ih =>
    obtain ⟨f, g, n⟩ := e
    obtain ⟨rest, head, more⟩ := enum
    rw [frames_loop1] at run
    simp only [head, bind_ok, uncurry, PacketPosition.Insts.CoreDefaultDefault.default,
      bne_iff_ne] at run
    obtain ⟨⟨data, reply⟩, measure, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨mid, flow⟩, change, run⟩ := bound run
    have forward : Placed ops s mid f.route.deref f.priority data ∧ f = flow := by
      split at change
      · obtain ⟨state, includeData, done⟩ := bound change
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp done
        exact ⟨.inr includeData, rfl⟩
      · rename_i skipped
        simp only [ok.injEq, Prod.mk.injEq] at change
        exact ⟨.inl ⟨of_not_not skipped, change.1⟩, change.2⟩
    obtain ⟨placedData, rfl⟩ := forward
    obtain ⟨row, atMid, grows, forData⟩ := placed db hp present placedData
    have reverse : ∃ both, Placed ops mid both f.reverse_route.deref f.feedback_priority reply ∧
        frames_loop1 ops transport next both ctx rest = ok (.Ok (), t) := by
      simp only [uncurry] at run
      split at run
      · obtain ⟨state, includeReply, done⟩ := bound run
        exact ⟨state, .inr includeReply, done⟩
      · rename_i skipped
        exact ⟨mid, .inl ⟨of_not_not skipped, rfl⟩, run⟩
    obtain ⟨both, placedReply, later⟩ := reverse
    obtain ⟨row', atBoth, grows', forReply⟩ := placed db hp atMid placedReply
    obtain ⟨after, final, large, tailCover⟩ := ih atBoth more later
    refine ⟨after, final, grows.trans (grows'.trans large), ?_⟩
    intro entry member size on
    rcases List.mem_cons.mp member with rfl | there
    · obtain ⟨suffix, answer, valid, offered, prio, crossing⟩ := on
      have limit := sizes_cover supply measure valid offered
      simp only [alloc.vec.Vec.deref, Slice.from_val] at forData forReply
      cases answer
      · exact limit.trans ((forData crossing prio).trans (grows'.trans large))
      · exact limit.trans ((forReply crossing prio).trans large)
    · exact tailCover _ there _ on

/-- All remaining crossings, in each class at each controlled link.
The input iterators expose ordinary state, not a list of chosen frame
sizes or of admitted priorities. -/
theorem frames_cover {nextR : Residents R} {itR : R} {resident : List ResidentEntry}
    {nextS : Sources S E} {itS : S} {staged : List GeneratorEntry}
    (supply : Supply packets transport ctx v) (hp : p < 8)
    (present : db.row s link = some before)
    (residents : Enumerates nextR itR resident)
    (sources : Enumerates nextS itS (staged.map core.result.Result.Ok))
    (run : frames ops transport nextR nextS s ctx itR itS = ok (.Ok (), t)) :
    ∃ after, db.row t link = some after ∧
      ∀ size, Possible v resident staged link p size → size ≤ word after p := by
  unfold frames at run
  obtain ⟨mid, first, second⟩ := bound run
  obtain ⟨row, atMid, _, actual⟩ := scan_residents db hp present residents first
  obtain ⟨after, final, grows, future⟩ := scan_generators db supply hp atMid sources second
  refine ⟨after, final, ?_⟩
  rintro size (⟨entry, member, on⟩ | ⟨entry, member, on⟩)
  · exact (actual _ member size on).trans grows
  · exact future _ member size on

end PfcControl.Validated.Forecast
