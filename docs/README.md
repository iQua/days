# Days documentation site

This is the documentation website for **Days**, a Rust-powered discrete-event network simulator.

- Docs content lives under `content/docs/` (MDX).
- The site is built with **Fumadocs** on **TanStack Start** and served under `/docs`.

## Development

```bash
bun install
bun run dev
```

Then open:

- http://localhost:3000/ (home)
- http://localhost:3000/docs (docs)

## Build

```bash
bun run build
```

## Figures

The diagrams are drawn by [`figures/figures.py`](figures/figures.py) with the
[Excalidraw skill](https://github.com/baochunli/excalidraw):

```bash
git clone https://github.com/baochunli/excalidraw /tmp/excalidraw
EXCALIDRAW_SKILL=/tmp/excalidraw python3 figures/figures.py
```

It writes an `.excalidraw` file for each figure, and from that two SVG files in
`public/figures/`, for the light and the dark theme. You can also open an
`.excalidraw` file on [excalidraw.com](https://excalidraw.com), change it, and run the
same command with `--svg`, which draws the files as they are. A page shows a figure with
`<Figure src="/figures/NAME.svg" height={...} alt="..." />`. `figures/style.py` is
the same file in Days and in ns.py.
