//! The key `ecn_mark` of `[switch]`: where a switch sets the ECN mark.

use days_executor::mark_point::{MarkPoint, MarkRefusal, refusal};

use super::CompileError;

/// The value of the key, the arrival by default. `ramp`: the switches have `ecn` or `ecn_by_rate`.
/// `credits`: the links have credits.
pub(super) fn parse_ecn_mark(
    value: Option<&str>,
    ramp: bool,
    credits: bool,
) -> Result<MarkPoint, CompileError> {
    let point = match value {
        None | Some("arrival") => MarkPoint::Arrival,
        Some("departure") => MarkPoint::Departure,
        Some(other) => {
            return Err(CompileError::Invalid(format!(
                "`switch.ecn_mark` must be \"arrival\" or \"departure\", got `{other}`"
            )));
        }
    };
    match refusal(point, ramp, credits) {
        None => Ok(point),
        Some(MarkRefusal::NoRamp) => Err(CompileError::Invalid(
            "`switch.ecn_mark = \"departure\"` needs `switch.ecn` or `switch.ecn_by_rate`".into(),
        )),
        Some(MarkRefusal::LinkCredits) => Err(CompileError::Invalid(
            "`switch.ecn_mark = \"departure\"` does not work with link credits".into(),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_values_of_the_key() {
        for credits in [false, true] {
            for ramp in [false, true] {
                for value in [None, Some("arrival")] {
                    assert_eq!(
                        parse_ecn_mark(value, ramp, credits).unwrap(),
                        MarkPoint::Arrival
                    );
                }
            }
        }
        assert_eq!(
            parse_ecn_mark(Some("departure"), true, false).unwrap(),
            MarkPoint::Departure
        );
    }

    #[test]
    fn refusals_name_the_key() {
        for (value, ramp, credits, name) in [
            ("departure", false, false, "`switch.ecn`"),
            ("departure", true, true, "credits"),
            ("Departure", true, false, "got `Departure`"),
        ] {
            let error = parse_ecn_mark(Some(value), ramp, credits)
                .unwrap_err()
                .to_string();
            assert!(
                error.contains("switch.ecn_mark") && error.contains(name),
                "{error}"
            );
        }
    }
}
