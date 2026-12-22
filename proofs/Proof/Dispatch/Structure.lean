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
these two validators do not establish. -/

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
  links : UniqueLinkIds image
  routes : UniqueChannelRoutes image
  oracle : DescriptorOracleWellFormed image
  stores : InitialPacketStoresWellFormed image
  reserved : InitialOriginSequencesReserved image
  rates : PositiveLinkRates image
  endpoints : DeclaredLinkEndpoints image
  bounds : PositiveChannelBounds image
  channels : DeclaredChannelEndpoints image
  directed : ChannelsReferenceDirectedLinks image
  marks : InitialMarksValid image

end DispatchProof
