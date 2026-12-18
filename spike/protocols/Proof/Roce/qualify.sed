# Aeneas gives the Rust argument and its module the same name.
# Qualify global references only. Leave projections such as roce.window_bytes intact.
s/(roce\.(window_bytes_at_rate|window_bytes|window_bound|armed_status) roce)/RustRoce.\1/g
s/^( +)(roce\.(window_bound|armed_status)\.closure\.Insts\.[A-Za-z0-9]+ o)/\1RustRoce.\2/
s/^( +.*[ (]| +)(roce\.(RoceSenderView$|RocePacerState\.(Armed|Stopped|Parked|Insts\.[A-Za-z0-9]+ pacer)))/\1RustRoce.\2/
s/(roce\.settled_status roce)/RustRoce.\1/
s/(roce\.(window_bound|restart_time_ns) \{ roce with)/RustRoce.\1/
s/^( +)(roce\.can_reach_acks\.closure\.Insts\.[A-Za-z0-9]+)$/\1RustRoce.\2/
/^def scalar\.roce_sender_record$/,/^end RustRoce$/s/(roce\.(TickPark\.|RoceEmission|RoceSenderView|RoceTransitionRecord\.Sender))/RustRoce.\1/g
