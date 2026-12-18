# The generated image and roce parameters shadow Rust modules of those names.
# Qualification is checked reversible by extract.sh.
/^def validate[.]flow$/,/^$/s/([ (])image[.]([A-Z])/\1RustQueuePark.image.\2/g
/^def validate[.]expected_pause_parked/,$s/([ (])image[.]([A-Z])/\1RustQueuePark.image.\2/g
/^def validate[.]expected_pause_parked/,$s/← roce[.]packet_size /← RustQueuePark.roce.packet_size /
