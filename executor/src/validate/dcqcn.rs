use crate::DcqcnController;

/// Range checks of a Mellanox-form controller held in an image: `DcqcnController::
/// validate_state`, and both rates within `[dcqcn_rate_floor_bps(minimum), maximum]`, the range
/// the controller's transitions keep.
pub(super) fn controller_state(controller: DcqcnController) -> Result<(), &'static str> {
    controller.validate_state()?;
    let floor = crate::dcqcn::dcqcn_rate_floor_bps(controller.config.minimum_rate_bps);
    let maximum = controller.config.maximum_rate_bps;
    if controller.current_rate_bps < floor
        || controller.current_rate_bps > maximum
        || controller.target_rate_bps < floor
        || controller.target_rate_bps > maximum
    {
        return Err("has a DCQCN rate outside the controller's reachable range");
    }
    Ok(())
}
