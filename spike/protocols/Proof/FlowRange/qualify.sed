# The sampler's rng argument shadows the module containing RngExt.
/^ +rng[.]RngExt[.]random[.]default [(]rng[.]RngExt[.]Blanket rand_coreRngInst[)]/s/rng[.]RngExt[.]/RustFlowRange.rng.RngExt./g
