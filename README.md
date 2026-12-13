# A sharp bound on limit cycles of odd septic Liénard systems

Kun Feng  
Beijing University of Chemical Technology  
kunfengphd@gmail.com

## Preprint

This repository contains the LaTeX source of a research preprint dated 13 December 2026. It studies the classical Liénard system with linear restoring force and an odd polynomial primitive of degree seven. The main result gives a sharp upper bound of three limit cycles, counted with multiplicity, for every positive damping strength.

The proof compares two endpoint maps on a half-orbit. Section 4 contains the principal estimate. Section 6 describes the scope of the comparison in quadratic fitting coordinates. Appendix A gives a strong-damping example.

## Building the manuscript

Run the following commands in the repository root with a standard TeX Live installation.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The bibliography is included in the source. No external figures, network access or shell escape are required.

## Status

This is a preprint. The manuscript describes the use of AI tools in its development. No claim of journal acceptance or a complete Lean verification is made.
