# Days documentation site

This folder has the book about **Days** and the site that shows it.

- The pages are in `content/docs/`, and `meta.json` in each folder has the order of the menu.
- Each chapter is a folder. The title of its `index.mdx` has the number of the chapter and is its name in the menu, so its `meta.json` has no `title` and does not list `index`.
- `src/lib/moved.ts` leads old addresses to new ones. Add a line when you move a page.
- The site is built with Fumadocs on TanStack Start.
- Measured numbers have a folder of their own, [`data/`](#measured-numbers).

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

## Measured numbers

Every measured number in the book and on the website days.sh comes from `data/numbers.json`, which has a note about the
source of each. The website copies the whole folder. To change a number:

```bash
bun run numbers        # writes speed/results.mdx, speed/method.mdx, and the tables of the plots in figures/data/
bun run numbers:check  # tells what does not agree with the numbers yet
```

- The text of `speed/results.mdx` and `speed/method.mdx` is in `data/pages.ts`. Do not change the two pages themselves.
- All other pages and the README of the repository have their numbers in the text. `data/typed.ts` lists each such
  sentence, with the number computed. If the check says that a page does not say something, change the page. If you
  have changed the sentence, change the list too, and add a line when you write a new measured number.
- A plot has the hash of its table in a comment, so the check also finds a plot that is not drawn again.

Numbers that a reader gets by running an example are not in this file.

## Figures

There are two kinds. Both have a light and a dark SVG file in `public/figures/`, and a page
shows one with `<Figure src="/figures/NAME.svg" height={...} alt="..." />`.

**Plots** show data. R draws them from a table in `figures/data/`, with
[`figures/plots.R`](figures/plots.R) and the look in [`figures/theme.R`](figures/theme.R).
It needs the packages `ggplot2`, `ggpattern`, `patchwork` and `svglite`:

```bash
Rscript docs/figures/plots.R              # all plots, or the names of some
```

The table comes from one of two programs:

- Measured times: `bun run numbers`, from `data/numbers.json`.
- A run that a page describes: [`figures/plots.py`](figures/plots.py). It takes the scenario
  from the page itself, runs `days` with `--observe full`, and writes the table.

```bash
cargo build --release --bin days
python3 docs/figures/plots.py             # all, or the names of some
```

`DAYS` names another program, and `RUNS` the folder in which the results are kept. To start
afresh, delete that folder.

`plots.py` also draws five figures itself, because they need a run but have no curves:
`transfers`, `routing`, `spraying-paths`, `credits` and `pairing`.

**Drawings** are made by [`figures/figures.py`](figures/figures.py) with the
[Excalidraw skill](https://github.com/baochunli/excalidraw):

```bash
git clone https://github.com/baochunli/excalidraw /tmp/excalidraw
EXCALIDRAW_SKILL=/tmp/excalidraw python3 docs/figures/figures.py
```

This also writes an `.excalidraw` file for each drawing. You can open it on
[excalidraw.com](https://excalidraw.com), change it, and run the same command with `--svg`,
which draws the files as they are.

`figures/colours.py` has the few colours of all figures and says what each means: a flow, a
queue, a marked packet, an engine. `figures/theme.R` has the same values. Do not add others.
`colours.py`, `style.py` and the colours in `theme.R` are the same in Days and in ns.py.
