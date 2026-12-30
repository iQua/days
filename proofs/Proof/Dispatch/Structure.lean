import Proof.Dispatch.ChannelTable
import Proof.Dispatch.Pinned

/-! # Admission from the shipped structural validators: specification

`validate_node_ids` and the header checks of `validate_events` run the
extracted `validate.structure.node_ids` and `validate.structure.initial_events`
(`executor/src/validate/structure.rs`). The scan's per-event body is the rest
of `validate_events` and stays abstract here: a successful return of the scan
means every header check passed, whatever the body did.

`Validated` records the two successful returns on the driver's node slice and
the loader's event slice. `Headers` is what they establish, stated on D1c's
projections. `Residual` names the conjuncts of `StaticImageWellFormed` that
these two validators and the table checks do not establish.

`Tables` records the successful returns on the image's link and channel tables.
`validate_link_ids` and `validate_links` run the extracted
`validate.structure.link_ids` and `validate.structure.links`, and `ChannelTable`
lists the checks of the channels. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {A X Y : Type} {S : StateFamily}

/-- A successful return of the extracted header scan, for some per-event body
    and its closure state. -/
structure Scanned (nodes : Slice Descriptor) (events : Slice Raw) : Type 1 where
  E : Type
  T : Type
  body : core.ops.function.FnMut T (Usize × Raw × Descriptor × Descriptor) (core.result.Result Unit E)
  visit : T
  after : T
  ran : validate.structure.initial_events body nodes events visit = ok (.Ok (), after)

/-- The shipped validators accepted the node table the driver dispatches on and
    the event slice the loader reads. -/
structure Validated (d : Driver A X Y) (events : Slice Raw) : Type 1 where
  ids : validate.structure.node_ids d.nodes = ok (.Ok ())
  scan : Scanned d.nodes events

/-- The shipped validators accepted the link and channel tables that the image decodes. -/
structure Tables (d : Driver A X Y) (image : SimulationImage S) : Type 1 where
  links : Slice RustTime.image.LinkDescriptor
  linked : links.val.map TimeProof.link = image.links
  ids : validate.structure.link_ids links = ok (.Ok ())
  ends : validate.structure.links d.nodes links = ok (.Ok ())
  channels : ChannelTable d image links

/-- What `Validated` establishes about the image. -/
structure Headers (image : SimulationImage S) : Prop where
  nodes : UniqueNodeIds image
  unique : UniqueEventKeys image.initialEvents
  ordered : InitialEventsOrdered image
  targets : InitialTargetsDeclared image
  canonical : InitialKeysCanonical image
  roles : InitialEventsRoleCorrect image

/-- The remaining conjuncts of `StaticImageWellFormed`. `ExactStateOwnership`
    is not listed: `Binding.slots` already carries it. -/
structure Residual (image : SimulationImage S) : Prop where
  services : InitialCommittedServicesNodup image
  oracle : DescriptorOracleWellFormed image
  stores : InitialPacketStoresWellFormed image
  reserved : InitialOriginSequencesReserved image
  marks : InitialMarksValid image
  copies : InitialCopiesValid image

end DispatchProof
