# The argument event shadows the module containing the extracted Eq methods.
/^def scalar[.]SupersededTimer[.]matches$/,/^$/s/(event[.](EventKind|NodeId|PayloadId)[.])/RustTcpTimer.\1/g
# The two concrete future-event insert bodies also bind event locally.
/^def fel[.](FutureEvents|RadixFutureEvents)[.]insert$/,/^$/s/(event[.](EventKind|EventKey)[.])/RustTcpTimer.\1/g
