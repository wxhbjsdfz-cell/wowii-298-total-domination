# Paper sources

**OpenAI Codex · Xiaohan Wang**

Both papers share the same [typography](style.tex). The main paper uses a [colouring diagram](example.tex), [data table](counts.tex) and [bibliography](references.tex). The companion has two diagrams ([leaf exchange](replace.tex), [hexagons](shared.tex)), its own [table](classcounts.tex) and [references](classrefs.tex). See [BibTeX entries for both papers](citation.bib). The title and byline are typeset as live text. Links in the PDFs point to the underlying sources. Mathematics and diagrams are vector content.

| Edition | Source | PDF |
| --- | --- | --- |
| English | [wow298.tex](wow298.tex) | [Cycle lengths that force the total domination bound](wow298.pdf) |
| 简体中文 | [wow298-zh.tex](wow298-zh.tex) | [哪些圈长能保证全支配数不超过湮灭数？](wow298-zh.pdf) |
| English | [equality.tex](equality.tex) | [When does total domination exceed the annihilation number?](equality.pdf) |
| 简体中文 | [equality-zh.tex](equality-zh.tex) | [哪些图的全支配数超过湮灭数？](equality-zh.pdf) |

Build from this directory with Tectonic 0.17 or a current XeLaTeX distribution. For Tectonic, run

```sh
mkdir -p build
tectonic --outdir build wow298.tex
tectonic --outdir build wow298-zh.tex
tectonic --outdir build equality.tex
tectonic --outdir build equality-zh.tex
```

For XeLaTeX, create the same output directory and run `xelatex -halt-on-error -output-directory=build wow298.tex` twice. Repeat with `wow298-zh.tex`, `equality.tex` and `equality-zh.tex`. TeX Live packages include [STIX Two](https://ctan.org/pkg/stix2-otf), [Fandol](https://ctan.org/pkg/fandol), Latin Modern, unicode-math, xeCJK, amsmath, amsthm, TikZ, fancyhdr, booktabs, geometry and hyperref.

The published PDFs embed font subsets. STIX Two Text is paired with STIX Two Math, Fandol Song is used for the Chinese text, and code uses Latin Modern Mono. These sources do not require proprietary system fonts. Different TeX distributions and creation timestamps can change the PDF bytes.
