//! What BBR remembers of each packet, and the store of these records.

const APP_LIMITED: u64 = 1;
const DELIVERED: u64 = 2;
const LOST: u64 = 4;
const AGAIN: u64 = 8;
const FLAG_BITS: u32 = 4;

const FEWEST_SLOTS: usize = 8;

/// A packet as it was last sent: the counters of the connection at that time (§4.1.2.1.2), and
/// what has become of it since.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Packet {
    pub send_time: u64,
    pub first_send_time: u64,
    pub delivered_time: u64,
    pub delivered: u64,
    pub lost: u64,
    /// The octets in flight with this packet, above the four flags.
    pub(super) word: u64,
}

impl Packet {
    /// The last word of a packet that leaves now.
    pub(super) const fn word(tx_in_flight: u64, app_limited: bool, again: bool) -> u64 {
        tx_in_flight << FLAG_BITS
            | if app_limited { APP_LIMITED } else { 0 }
            | if again { AGAIN } else { 0 }
    }

    /// The six words of a record on a device.
    pub(crate) const fn words(&self) -> [u64; 6] {
        [
            self.send_time,
            self.first_send_time,
            self.delivered_time,
            self.delivered,
            self.lost,
            self.word,
        ]
    }

    pub(crate) const fn of_words(words: [u64; 6]) -> Self {
        let [
            send_time,
            first_send_time,
            delivered_time,
            delivered,
            lost,
            word,
        ] = words;
        Self {
            send_time,
            first_send_time,
            delivered_time,
            delivered,
            lost,
            word,
        }
    }

    pub const fn tx_in_flight(&self) -> u64 {
        self.word >> FLAG_BITS
    }

    /// The flow was application-limited when the packet left.
    pub const fn app_limited(&self) -> bool {
        self.word & APP_LIMITED != 0
    }

    /// An ACK has covered it.
    pub const fn is_delivered(&self) -> bool {
        self.word & DELIVERED != 0
    }

    /// Its last transmission is taken as lost.
    pub const fn is_lost(&self) -> bool {
        self.word & LOST != 0
    }

    /// It was sent more than once.
    pub const fn again(&self) -> bool {
        self.word & AGAIN != 0
    }

    pub const fn in_flight(&self) -> bool {
        self.word & (DELIVERED | LOST) == 0
    }
}

/// The packets from SND.UNA to SND.NXT. Packet `n` has the octets from `n * SMSS` on, and lies in
/// slot `n` modulo the number of slots, a power of two.
///
/// The window does not limit how many there are: SND.UNA stands still for a second at a packet
/// that is lost twice, and the flow goes on.
#[derive(Clone, Debug, Default)]
pub struct Packets {
    slots: Vec<Packet>,
}

impl Packets {
    pub const fn new() -> Self {
        Self { slots: Vec::new() }
    }

    fn slot(&self, index: u64) -> usize {
        (index & (self.slots.len() as u64 - 1)) as usize
    }

    pub fn get(&self, index: u64) -> Packet {
        self.slots[self.slot(index)]
    }

    pub fn set(&mut self, index: u64, packet: Packet) {
        let slot = self.slot(index);
        self.slots[slot] = packet;
    }

    pub(super) fn set_delivered(&mut self, index: u64) {
        let slot = self.slot(index);
        self.slots[slot].word |= DELIVERED;
    }

    pub(super) fn set_lost(&mut self, index: u64) {
        let slot = self.slot(index);
        self.slots[slot].word |= LOST;
    }

    /// Make room for `count` packets in a row. Each packet stays where [`Self::get`] finds it.
    pub fn reserve(&mut self, count: u64) {
        if count > self.slots.len() as u64 {
            self.grow(count);
        }
    }

    /// Append a copy of all slots until there are enough. The number doubles each time, so slot
    /// `n` modulo the new number is a copy of slot `n` modulo the old one.
    #[cold]
    fn grow(&mut self, count: u64) {
        while self.slots.len() < FEWEST_SLOTS {
            self.slots.push(Packet::default());
        }
        while (self.slots.len() as u64) < count {
            self.double();
        }
    }

    fn double(&mut self) {
        let end = self.slots.len();
        let mut index = 0;
        while index < end {
            let packet = self.slots[index];
            self.slots.push(packet);
            index += 1;
        }
    }

    /// Packets for which there is memory.
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }
}
