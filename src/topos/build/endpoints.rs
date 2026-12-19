//! Sampling at the random workload boundary.

use rand::rngs::SmallRng;
use rand::seq::{SliceRandom, index};
use thiserror::Error;

/// The rand boundary. Each call uses the same generator and returns
/// a permutation or two distinct positions in the host list.
pub(super) trait Draws {
    fn shuffle_hosts(&mut self, hosts: &mut [usize]);
    fn sample_pair(&mut self, hosts: usize) -> (usize, usize);
}

impl Draws for SmallRng {
    fn shuffle_hosts(&mut self, hosts: &mut [usize]) {
        hosts.shuffle(self);
    }

    fn sample_pair(&mut self, hosts: usize) -> (usize, usize) {
        let pair = index::sample(self, hosts, 2);
        (pair.index(0), pair.index(1))
    }
}

#[derive(Debug, Error)]
pub(super) enum SampleError {
    #[error("flow sets require at least two configured host attachments")]
    TooFewHosts,
    #[error("flow count {count} exceeds the {hosts} distinct source hosts available")]
    TooManySources { count: usize, hosts: usize },
}

pub(super) fn sample(
    host_ids: &[usize],
    distinct_sources: bool,
    rng: &mut impl Draws,
    count: usize,
) -> Result<Vec<(usize, usize)>, SampleError> {
    let hosts = host_ids.len();
    if hosts < 2 {
        return Err(SampleError::TooFewHosts);
    }

    if distinct_sources {
        if count > hosts {
            return Err(SampleError::TooManySources { count, hosts });
        }
        // Even an empty prefix consumes one shuffle of the full population.
        let mut order = host_ids.to_vec();
        rng.shuffle_hosts(&mut order);
        let mut pairs = Vec::with_capacity(count);
        let mut target = hosts / 2;
        while pairs.len() < count {
            pairs.push((order[pairs.len()], order[target]));
            target += 1;
            if target == hosts {
                target = 0;
            }
        }
        return Ok(pairs);
    }

    let mut pairs = Vec::with_capacity(count);
    while pairs.len() < count {
        let (source, target) = rng.sample_pair(hosts);
        pairs.push((host_ids[source], host_ids[target]));
    }
    Ok(pairs)
}
