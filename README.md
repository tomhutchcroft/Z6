# Six-dimensional percolation in Lean

[![Build](https://github.com/tomhutchcroft/Z6/actions/workflows/build.yml/badge.svg)](https://github.com/tomhutchcroft/Z6/actions/workflows/build.yml)

This library proves three results for spread-out Bernoulli bond percolation on the six-dimensional integer lattice for sufficiently large range.

* `Z6.logarithmic_corrections` proves the asymptotics of the susceptibility χ = E|K|, the typical cluster volume E|K|²/E|K| and the correlation length of order two, as the intensity approaches criticality from below. The logarithmic exponents for susceptibility and correlation length are 2/7 and 5/42. It also proves the amplitude relation.
* `Z6.critical_window` identifies the scaling limit of the rescaled cluster measures at criticality, and in the critical window below it, in terms of integrated super-Brownian excursion (ISE). It also gives the tail of |K| at criticality and the limit conditional on |K| ≥ n. The law of ISE is characterized by its tree moment measures.
* `Z6.two_point_function` gives the asymptotics of the two-point function τ_β(x), the probability that 0 and x are connected, at every distant site x. At criticality, τ(x) is asymptotic to a constant times |x|⁻⁴ (log |x|)^(1/21), and the constant is explicit in terms of the amplitude of the correlation length. Below criticality, the theorem gives the limiting profile as a function of |x|/ξ, uniformly over 0 < β < β_c, and an upper bound with exponential decay beyond the correlation length ξ.

A further theorem, `Z6.ise_existsUnique`, shows that exactly one law has these moment measures. **The construction of ISE from the Brownian excursion, and its equivalence with this characterization, are not formalized.**

**All text in this repository, including this README, the documentation and the comments in the code, is AI-generated, except the licence texts and what belongs to the adapted code. Human-written expositions will be written later.** The Lean code was also written by AI assistants, at the direction of Tom Hutchcroft, apart from the adapted code listed in [NOTICE](NOTICE).

## Background

The library formalizes the paper *Large percolation clusters in six dimensions* ([PDF](paper/percolation-six-dimensions.pdf), [LaTeX source](paper)), which was based in part on research notes by Tom Hutchcroft and Yujin H. Kim. The paper builds on the methods of Tom Hutchcroft's series on critical long-range percolation:

* *Critical long-range percolation I: High effective dimension*, [arXiv:2508.18807](https://arxiv.org/abs/2508.18807)
* *Critical long-range percolation II: Low effective dimension*, [arXiv:2508.18808](https://arxiv.org/abs/2508.18808)
* *Critical long-range percolation III: The upper critical dimension*, [arXiv:2508.18809](https://arxiv.org/abs/2508.18809)
* an unfinished paper by Tom Hutchcroft and Lily Reeves

The paper is AI-generated too. Its appendix records the formalization status of every theorem, proposition, lemma, corollary and definition, including differences between the mathematical exposition and the Lean statements. The Lean proof is what has been formally verified, not the text of the paper line by line.

## Build

Install Git and [elan](https://github.com/leanprover/elan), which downloads Lean 4.36.0 as given in `lean-toolchain`. The lockfile `lake-manifest.json` pins Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, PercLib at `dbf2ec8321f159c5ec5afe7679307a933a1e318b` and Tau Ceti at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. Keep it in place. In the root directory of the repository, run

```sh
lake exe cache get
lake build Z6
```

The first command needs a network connection. The build needs about 30 GB of disk space, including Mathlib. From scratch, with the Mathlib cache, it takes just under three hours on a GitHub Actions runner with 8 GB of memory.

## Check the result

1. Read the statements and definitions in `Z6/Statements`, together with [Formal choices](docs/FORMAL-CHOICES.md). To trust the main theorems, these are the only files of this library you need to read.
2. Build the library as above. Lean checks every proof.
3. In the root directory of the repository, save the following as `Axioms.lean` and run `lake env lean Axioms.lean`.

```lean
import Z6
#print axioms Z6.logarithmic_corrections
#print axioms Z6.critical_window
#print axioms Z6.ise_existsUnique
#print axioms Z6.two_point_function
#print axioms Z6.two_point_function_relative
```

Each theorem should depend only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. The [build workflow](.github/workflows/build.yml) makes the same check.

## Layout

* `Z6/Statements` contains the definitions needed to read the main theorems, and the theorems themselves. Start here.
* `Z6/MainResults` assembles the proofs of those theorems.
* `Z6/Defs` contains the definitions used in the proofs.
* `Z6/Foundations`, `Z6/Combinatorics`, `Z6/External`, `Z6/Analysis`, `Z6/Bridge` and `Z6/Model` contain general tools and basic properties of the model.
* `Z6/TwoPoint` contains the proof of the theorem on the two-point function, which uses the rest of the library. Its file `Corollaries.lean` records some consequences, such as the critical asymptotics written as a limit, and exponential decay on the scale of the correlation length.
* `Z6/Proofs`, `Z6/Evolution`, `Z6/Spatial`, `Z6/ISE` and the remaining directories contain the intermediate results.
* `Z6/Assembly` combines the intermediate results. A theorem whose name contains `_of_inputs` takes earlier results as hypotheses. They are supplied in a corresponding theorem without this part of the name, or where the theorem is applied. Other parts of names, such as `V2`, `Alt`, `DS` or `Auxiliary77`, only tell versions and files apart and have no mathematical meaning.
* `paper` contains the paper, and `docs` contains the dependency graph and notes on the formal statements.

Most comments of the form `base:moments` or `cyc:open-path` are labels of statements in the LaTeX source of the paper. A suffix, as in `cyc:comparison#error-terms`, names a part of the statement or a step of the proof.

## Structure of the proof

[![Dependency graph of the proof](docs/dependency-graph.png)](docs/dependency-graph.png)

The graph shows how the 196 numbered results and definitions in the paper depend on each other, according to the citations in their proofs and statements. Some citations of results proved later are left out, such as those in the definition of the entry history, which lists as assumptions estimates that Section 8 proves. A result that is used without being cited by number may also be missing. The graph follows the paper, not the Lean imports. For the interactive version, download [docs/dependency-graph.html](docs/dependency-graph.html) and open it in a browser.

## Contributors and acknowledgements

Tom Hutchcroft, Yujin H. Kim and Tejas Oke contributed to the Lean formalization.

The proofs build on [Mathlib](https://github.com/leanprover-community/mathlib4), [PercLib](https://github.com/tomhutchcroft/perclib) (percolation) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (analysis and measure theory).

Some files adapt code from PercLib, Tau Ceti and earlier research code for this project. That research code includes work by Yujin H. Kim on the stopped exploration score and by Tejas Oke on lattice Fourier series, tree norms and the Hausdorff–Young inequality. [NOTICE](NOTICE) lists every such file with its source and author.

[Formal choices](docs/FORMAL-CHOICES.md) explains how the main statements are formulated.

## License

Everything except the paper is under the Apache License 2.0. See [LICENSE](LICENSE), and [NOTICE](NOTICE) for adapted code.

The paper, meaning everything in the `paper` directory, is under the [Creative Commons Attribution-NonCommercial-NoDerivatives 4.0 International License](https://creativecommons.org/licenses/by-nc-nd/4.0/) instead. You may share it unchanged, with credit, for noncommercial purposes. See [paper/LICENSE](paper/LICENSE).
