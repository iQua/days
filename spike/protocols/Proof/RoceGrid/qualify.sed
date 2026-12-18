# The generated argument image shadows the module of the same name.
# Qualify type and enum names in this function only.
/^def validate\.roce_grid_ticks$/,/^$/s/(image\.(FlowGeneratorState|RoceGenerator|GeneratorStatus\.(Blocked|Insts\.[A-Za-z0-9]+\.eq)))/RustRoceGrid.\1/g
