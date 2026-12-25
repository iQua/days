//! Run the Lean models of library types (`proofs/Proof/Time/FunsExternal.lean`) against the real
//! types on random operation sequences.
//!
//! Each sequence starts empty. A step is an operation with what the real type returned, and
//! `proofs/CheckLibrary.lean` replays it through the model. The proofs trust that the models match
//! the library, so this test samples that trust. It does not prove it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::process::Command;

use days_executor::ExactRational;
use num_bigint::BigUint;
use serde_json::{Value, json};

const SEQUENCES: u64 = 64;
const STEPS: u64 = 200;

/// SplitMix64, so that every run checks the same sequences.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

fn deque(random: &mut Random) -> Value {
    let mut queue = VecDeque::new();
    let steps = (0..STEPS).map(|_| match random.below(10) {
        0..=2 => {
            let x = random.next();
            queue.push_back(x);
            json!(["push_back", x, null])
        }
        3 => {
            let x = random.next();
            queue.push_front(x);
            json!(["push_front", x, null])
        }
        4 | 5 => json!(["pop_front", 0, queue.pop_front()]),
        6 => {
            let i = random.below(queue.len() as u64 + 2);
            json!(["remove", i, queue.remove(i as usize)])
        }
        7 => {
            let (i, x) = (random.below(queue.len() as u64 + 1), random.next());
            queue.insert(i as usize, x);
            json!(["insert", i, x])
        }
        _ => {
            let (left, right) = queue.as_slices();
            let contents = [left, right].concat();
            json!(["contents", queue.len(), [queue.front()], contents])
        }
    });
    steps.collect()
}

fn map(random: &mut Random) -> Value {
    // Lexicographic keys, as `PfcClassOrders` uses. A small range makes keys collide.
    let mut map = BTreeMap::<(usize, usize), u64>::new();
    let rows = |map: &BTreeMap<(usize, usize), u64>| {
        let rows = map.iter().map(|((a, b), v)| json!([a, b, v]));
        rows.collect::<Value>()
    };
    let steps = (0..STEPS).map(|_| {
        let key = (random.below(6) as usize, random.below(4) as usize);
        let value = random.next();
        let mut cut = BTreeMap::new();
        let (name, result) = match random.below(28) {
            24 | 25 => {
                *map.entry(key).or_default() ^= value;
                ("or_default", None)
            }
            26 | 27 => ("range", map.range(key..).next().map(|(_, v)| *v)),
            0..=8 => ("insert", map.insert(key, value)),
            9..=13 => ("remove", map.remove(&key)),
            14..=16 => ("get", map.get(&key).copied()),
            17 => ("pop_last", map.pop_last().map(|(_, last)| last)),
            18 => {
                cut = map.split_off(&key);
                ("split_off", None)
            }
            _ => (
                "get_mut",
                map.get_mut(&key).map(|slot| std::mem::replace(slot, value)),
            ),
        };
        let (kept, cut) = (rows(&map.clone()), rows(&cut));
        json!([
            name,
            [key.0, key.1],
            value,
            result,
            kept,
            cut,
            map.is_empty(),
            map.len(),
            map.clone().into_values().next()
        ])
    });
    steps.collect()
}

fn set(random: &mut Random) -> Value {
    let mut set = BTreeSet::<u64>::new();
    let steps = (0..STEPS).map(|_| {
        let (x, y) = (random.below(24), random.below(24));
        let (name, changed) = if random.below(5) < 3 {
            ("insert", set.insert(x))
        } else {
            ("remove", set.remove(&x))
        };
        let copy = set.clone();
        let mut range = set.range(y..);
        let from = [(); 3].map(|()| range.next());
        json!([name, x, changed, set.len(), copy, y, set.contains(&y), from])
    });
    steps.collect()
}

fn slice(random: &mut Random) -> Value {
    let steps = (0..STEPS).map(|_| {
        let len = random.below(12);
        let words = (0..len).map(|_| random.below(16)).collect::<Vec<_>>();
        let mut sorted = words.clone().into_boxed_slice();
        sorted.sort_unstable();
        let (mut joined, mut rest) = (words.clone(), sorted.to_vec());
        joined.append(&mut rest);
        let mut first = words.first().copied();
        if let Some(word) = first.as_mut() {
            *word += 1;
        }
        let (mut left, wide) = (words.clone(), usize::MAX - random.below(4) as usize);
        let last = left.pop();
        // The index makes each key unique, because the model leaves the order of equal keys open.
        let mut heaviest = words.iter().copied().enumerate().collect::<Vec<_>>();
        heaviest.sort_unstable_by_key(|(i, word)| (u64::MAX - *word, *i));
        heaviest.truncate(5);
        let [a, b] = [0, 1].map(|_| [random.below(3), random.below(3)]);
        // A shift by 64 gives zero, which has no lowest one bit.
        let bits = random.next().checked_shl(random.below(65) as u32);
        let bits = bits.unwrap_or(0);
        let core = json!([
            [words.first(), last, left],
            [wide, wide.saturating_mul(1), wide.saturating_mul(2)],
            [a, b, (a[0], a[1]) >= (b[0], b[1])],
            heaviest,
            [bits, bits.trailing_zeros(), std::slice::from_ref(&bits)]
        ]);
        json!([words, sorted, joined, rest, first, core])
    });
    steps.collect()
}

fn natural(random: &mut Random) -> Value {
    let number = |random: &mut Random| {
        let digits = random.below(4);
        (0..digits).fold(BigUint::from(random.below(3)), |n, _| {
            (n << 64_u32) + random.next()
        })
    };
    let steps = (0..STEPS).map(|_| {
        let (mut a, b) = (number(random), number(random) + 1_u8);
        let word = random.next();
        if a < b && random.below(2) == 0 {
            a += &b;
        }
        // The numerator of a reduced fraction gives the greatest common divisor.
        let gcd = if a == BigUint::ZERO {
            b.clone()
        } else {
            &a / ExactRational::new(a.clone(), b.clone()).numer()
        };
        let results = [
            &a + &b,
            &a * &b,
            &a / &b,
            &a % &b,
            gcd,
            a.clone() + word,
            if a >= b { &a - &b } else { BigUint::ZERO },
            BigUint::from(word),
        ];
        json!([
            [a.to_string(), b.to_string(), word.to_string()],
            results.map(|n| n.to_string()),
            [a < b, a == b]
        ])
    });
    steps.collect()
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn models_match_the_library() {
    let mut random = Random(20_261_221);
    let mut sequences = |sample: fn(&mut Random) -> Value| {
        (0..SEQUENCES)
            .map(|_| sample(&mut random))
            .collect::<Value>()
    };
    let capture = json!({
        "deque": sequences(deque),
        "map": sequences(map),
        "set": sequences(set),
        "slice": sequences(slice),
        "natural": sequences(natural),
    });
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &capture).unwrap();
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckLibrary.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    print!("{stdout}");
}
