"""Drawings that plots.py computes from a run, written as SVG in two themes with plain Python.

They have the letters, the sizes and the colours of the other drawings. Each is
700 wide, and about 340 wide on a phone, so no text is smaller than 20.
"""

from html import escape
from pathlib import Path

from colours import CURVES, palette

FOLDER = Path(__file__).resolve().parent.parent / "public/nspy-figures"
FONT = "Helvetica, Arial, Liberation Sans, sans-serif"
SIZE = 20


class Canvas:
    """A colour in it is a name, such as "flow1" for a line, or "flow1.fill" for a surface."""

    def __init__(self, height):
        self.height = height
        self.parts = []

    def add(self, tag, text=None, **options):
        names = {key.replace("_", "-"): value for key, value in options.items()}
        shown = " ".join(
            f'{key}="{round(value, 2) if isinstance(value, float) else value}"'
            for key, value in names.items()
            if value is not None
        )
        self.parts.append(f"<{tag} {shown}/>" if text is None else f"<{tag} {shown}>{text}</{tag}>")

    def text(self, x, y, s, colour="ink", align="middle"):
        """Text with its middle at the height y."""
        for i, line in enumerate(s.split("\n")):
            self.add(
                "text",
                escape(line),
                x=x,
                y=y + 7 + i * 23 - (s.count("\n") * 23) / 2,
                text_anchor=align,
                fill=f"[{colour}]",
            )

    def rect(self, x, y, w, h, role):
        self.add(
            "rect",
            x=x,
            y=y,
            width=w,
            height=h,
            fill=f"[{role}.fill]",
            stroke=f"[{role}.line]",
            stroke_width=1,
        )

    def save(self, name):
        for theme, ending in enumerate(("", "-dark")):
            roles, tokens = palette(theme)
            colours = {"bg": tokens["bg"], "grid": roles["link"][2]}
            colours |= {key: pair[theme] for key, pair in CURVES.items()}
            for role, (line, pale, fill) in roles.items():
                colours |= {f"{role}.line": line, f"{role}.pale": pale, f"{role}.fill": fill}

            body = "\n".join(self.parts)
            for key, colour in colours.items():
                body = body.replace(f'"[{key}]"', f'"{colour}"')
            (FOLDER / f"{name}{ending}.svg").write_text(
                f'<svg xmlns="http://www.w3.org/2000/svg" width="700" height="{self.height}" '
                f'viewBox="0 0 700 {self.height}" font-family="{FONT}" font-size="{SIZE}">\n'
                f"{body}\n</svg>\n"
            )
