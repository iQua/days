"""Blender entry point. Optional trailing arguments select individual assets."""

import sys
from pathlib import Path

import bpy
from io_scene_gltf2.io.exp import meshopt

sys.path.insert(0, str(Path(__file__).parent))
from appliances import CHASSIS, appliance, rack
from cards import accelerator, gpu, nic
from geometry import Geometry

OUT = Path(__file__).resolve().parents[1] / 'out'
PARTS = {'gpu': gpu, 'nic': nic, 'accelerator': accelerator, 'rack': rack}
MODELS = [*CHASSIS, *PARTS]


def assemble(name, lod):
    bpy.ops.wm.read_factory_settings(use_empty=True)
    g = Geometry(lod)
    if name in CHASSIS:
        appliance(g, name)
    else:
        PARTS[name](g)
    return g.build(name)


def export(names):
    OUT.mkdir(exist_ok=True)
    # The exporter's 12-bit default can collapse sub-mm details on long chassis.
    meshopt.EXP_FILTER_BITS = 24
    for name in names:
        for lod in range(3):
            assemble(name, lod)
            bpy.ops.export_scene.gltf(
                filepath=str(OUT / f'{name}-lod{lod}.glb'),
                export_format='GLB', export_yup=True, export_animations=False,
                export_texcoords=False, export_normals=True, export_image_format='NONE',
                export_meshopt_compression_enable=True,
                export_meshopt_extension='EXT_meshopt_compression',
            )


if __name__ == '__main__':
    args = sys.argv[sys.argv.index('--') + 1:] if '--' in sys.argv else []
    export(args or MODELS)
