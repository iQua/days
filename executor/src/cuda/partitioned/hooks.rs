//! Production partition exchange uses no visit counters.

use super::*;

pub(super) const CONTROL_WORDS: usize = 0;

#[derive(Default)]
pub(super) struct ExchangeVisits;

impl ExchangeVisits {
    pub(super) fn reset(&mut self, _control: &mut [u64], _inbound: &[Frame]) {}
}

impl DeviceRunner<'_, '_> {
    pub(super) fn audit_exchange_visits(
        &self,
        _partition: &DevicePartition,
        _frames: &[FrameRecord],
    ) -> Result<(), Failure> {
        Ok(())
    }
}
