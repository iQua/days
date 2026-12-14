"""Studio renders from the actual distributed GLBs, including the meshopt round trip."""

import argparse
import json
import math
import sys
from pathlib import Path

import bpy
from mathutils import Vector

OUT = Path(__file__).resolve().parents[1] / 'out'
# Front-right hero elevation in degrees, macro focus in mm, macro frame width
# in mm and elevation. These are camera settings, never part of the asset.
SHOTS = {
    'gpu-server': (24, (125, -368, -48), 42, 12),
    'leaf': (22, (86, -175, 8), 24, 12),
    'spine': (23, (73.5, -249, 10), 51, 9),
    'host': (23, (-153, -304, 1), 76, 15),
    'wan-router': (26, (-87, -154, 4), 128, 17),
    'gpu': (40, (74, -10, 19), 44, 43),
    'accelerator': (45, (15, -15, 6), 27, 45),
    'nic': (35, (17, -82, 1), 31, 10),
    'rack': (12, (260, -499, 937), 185, 18),
}


# Fasteners, bevels and contact clearances. Zoom relative to the far
# orthographic view, with a new point of interest on the detailed mesh.
MICRO = {
    'gpu-server': (140, -368.7, 17),
    'leaf': (94.4, -177.4, 12.7),
    'spine': (85.5, -246.8, 5.2),
    'host': (-123, -304.6, -.8),
    'wan-router': (-66, -152.2, 19.5),
    'gpu': (78.7, -6, 20.1),
    'accelerator': (12.7, -13.2, 7.05),
    'nic': (17, -82.5, -4.56),
    'rack': (268, -500.2, 966),
}


def studio(name, lod, video, cpu):
    bpy.ops.wm.read_factory_settings(use_empty=True)
    bpy.ops.import_scene.gltf(filepath=str(OUT / f'{name}-lod{lod}.glb'))
    scene = bpy.context.scene
    model = next(o for o in scene.objects if o.type == 'MESH')
    scale = max(model.dimensions)

    scene.render.engine = 'BLENDER_EEVEE' if video else 'CYCLES'
    cycles = bpy.context.preferences.addons['cycles'].preferences
    if not video and not cpu and any(d.type == 'METAL' for d in cycles.get_devices_for_type('METAL')):
        cycles.compute_device_type = 'METAL'
        for device in cycles.devices:
            device.use = device.type == 'METAL'
        scene.cycles.device = 'GPU'
    scene.cycles.max_bounces = 4
    scene.cycles.use_denoising = True
    scene.cycles.denoising_use_gpu = True
    scene.cycles.seed = 9
    scene.render.use_persistent_data = True
    scene.view_settings.look = 'AgX - Medium High Contrast'
    scene.world = bpy.data.worlds.new('Dusk')
    scene.world.color = (.09, .13, .23)

    bpy.ops.mesh.primitive_plane_add(size=100 * scale, location=(0, 0, model.bound_box[0][2] - scale * .028))
    ground = bpy.data.materials.new('Stage')
    bsdf = ground.node_tree.nodes.get('Principled BSDF')
    bsdf.inputs['Base Color'].default_value = (.006, .012, .028, 1)
    bsdf.inputs['Roughness'].default_value = .79 if lod else .43
    bsdf.inputs['Metallic'].default_value = .15 if lod else .64
    bsdf.inputs['Specular IOR Level'].default_value = .12
    bpy.context.object.data.materials.append(ground)

    def softbox(position, size, watts, color):
        bpy.ops.object.light_add(type='AREA', location=Vector(position) * scale)
        lamp = bpy.context.object
        lamp.rotation_euler = (-lamp.location).to_track_quat('-Z', 'Y').to_euler()
        lamp.data.shape = 'RECTANGLE'
        lamp.data.size = size[0] * scale
        lamp.data.size_y = size[1] * scale
        lamp.data.energy = watts * scale ** 2
        lamp.data.color = color

    softbox((-1, -1.1, 1.9), (2, 1.4), 80, (.82, .92, 1))
    softbox((1.4, .45, .83), (.37, 1.6), 55, (.28, .53, 1))
    softbox((.1, -1.8, .42), (1.4, .82), 27, (1, .83, .68))
    softbox((-1.6, .4, .52), (.36, 1.1), 56, (.28, .63, 1))
    softbox((-.5, 1.5, 1.2), (1.65, .22), 15, (.64, .76, 1))
    bpy.ops.object.camera_add()
    scene.camera = bpy.context.object
    return scene, model


def frame(scene, model, name, shot):
    elevation, focus, width, close_angle = SHOTS[name]
    macro = shot in ('close', '1000x')
    a = math.radians(21 if macro else 32)
    e = math.radians(close_angle if macro else elevation)
    direction = Vector((math.sin(a) * math.cos(e), -math.cos(a) * math.cos(e), math.sin(e)))
    camera = scene.camera
    camera.data.type = 'ORTHO'
    camera.data.clip_start = .0001
    camera.rotation_euler = (-direction).to_track_quat('-Z', 'Y').to_euler()
    # At shallow elevation the far shot can see the ground behind a near camera.
    distance = 26 if shot in ('far', 'medium-lod') else 3
    # Keep the depth buffer precise enough for the thin chip markings.
    camera.data.clip_end = (distance + 28) * max(model.dimensions)
    camera.location = direction * (distance * max(model.dimensions))
    if shot == 'close':
        camera.location += Vector(focus) / 1000
        camera.data.ortho_scale = width / 1000
        return
    w, d, h = model.dimensions
    if shot == '1000x':
        camera.location += Vector(MICRO[name]) / 1000
        manifest = json.loads((OUT / 'manifest.json').read_text())
        bounds = manifest['models'][name]['lods'][2]['bounds']
        w, h, d = Vector(bounds['max']) - Vector(bounds['min'])
        a, e = math.radians(32), math.radians(elevation)
    across = w * math.cos(a) + d * math.sin(a)
    rise = w * math.sin(a) + d * math.cos(a)
    if shot == 'turn':
        across = rise = math.hypot(w, d)
    aspect = scene.render.resolution_x / scene.render.resolution_y
    fill = {'far': .15, '1000x': 150, 'medium-lod': .42, 'mid': .82, 'turn': .81}[shot]
    camera.data.ortho_scale = max(across, aspect * (rise * math.sin(e) + h * math.cos(e))) / fill


def render(args, name, shot):
    lod = {'far': 2, 'medium-lod': 1}.get(shot, 0)
    video = shot == 'turn'
    scene, model = studio(name, lod, video, args.cpu)
    width = args.width or (960 if video else 1440)
    scene.render.resolution_x = width
    scene.render.resolution_y = width * 3 // 4
    scene.render.resolution_percentage = 100
    scene.cycles.samples = args.samples or 32
    frame(scene, model, name, shot)
    if video:
        scene.render.image_settings.media_type = 'VIDEO'
        scene.render.ffmpeg.format = 'MPEG4'
        scene.render.ffmpeg.codec = 'H264'
        scene.render.ffmpeg.constant_rate_factor = 'PERC_LOSSLESS'
        scene.render.fps = 24
        scene.frame_start, scene.frame_end = 1, args.frames
        scene.eevee.taa_render_samples = args.samples or 20
        model.rotation_mode = 'XYZ'
        driver = model.driver_add('rotation_euler', 2).driver
        driver.expression = f'2 * pi * (frame - 1) / {args.frames}'
        scene.render.filepath = str(args.directory / f'{name}.mp4')
        scene.render.use_file_extension = False
        bpy.ops.render.render(animation=True)
    else:
        scene.render.filepath = str(args.directory / f'{name}-{shot}.png')
        bpy.ops.render.render(write_still=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('--models', nargs='+', choices=SHOTS, default=SHOTS)
    shots = ['far', 'medium-lod', 'mid', 'close', '1000x', 'turn']
    parser.add_argument('--shots', nargs='+', choices=shots, default=shots)
    parser.add_argument('--cpu', action='store_true')
    parser.add_argument('--width', type=int)
    parser.add_argument('--samples', type=int)
    parser.add_argument('--frames', type=int, default=144)
    args = parser.parse_args(sys.argv[sys.argv.index('--') + 1:])
    args.directory.mkdir(exist_ok=True, parents=True)
    for name in args.models:
        for shot in args.shots:
            render(args, name, shot)
