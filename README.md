# A zero-dimensional metrizable space with a continuous weak selection and no selection for triples

For a Hausdorff space X let F₂(X) be the family of its subsets with one or two points and [X]³ the family
of its subsets with exactly three points, with the Vietoris topology. A *continuous selection* for such a
family 𝒟 is a continuous map f : 𝒟 → X with f(S) ∈ S for every S ∈ 𝒟. A *continuous weak selection* for X
is a continuous selection for F₂(X). The space X is *weakly orderable* if there is a linear order on X
whose order topology is contained in the topology of X; then S ↦ min S is a continuous selection for all
these families. The space X is *zero-dimensional* if it has a base of clopen sets.

**Theorem.** There is a zero-dimensional metrizable space X with a continuous weak selection such that
[X]³ has no continuous selection. So X is not weakly orderable.

This answers Question 48 of V. Gutev's survey *Extension of hyperspace selections* (arXiv:2310.19085v2,
Section 6) completely:

> Let X be a (zero-dimensional) metrizable space with a continuous weak selection. Then, is it true that
> [X]³ also has a continuous selection?

The answer is no, with and without the word in brackets. For metrizable spaces we gave the answer in
[metrizable-not-weakly-orderable](https://github.com/m5991/metrizable-not-weakly-orderable); the space
there is complete, but it contains arcs. The present space has a base of clopen sets. We do not know
whether it can be made complete as well. We found no earlier answer.

* [PROOF.md](PROOF.md): the complete proof, about six pages.
* [ZeroDimensional.lean](ZeroDimensional.lean): the same proof in Lean 4 with Mathlib. The theorem is
  `exists_zeroDimensional_space`; the consequences are `question_48` and
  `weak_orderability_zeroDimensional`.

## The idea in a few words

The starting point is the space K of the earlier repository. It consists of arcs, and it has a continuous
map ρ of order three without fixed points. The three points of an orbit are related like rock, paper and
scissors. No open subset of K contains exactly one point of every orbit; such a set would exist if [K]³
had a continuous selection.

Now K is replaced by a space X that lies over K. The points of X carry labels, which are sequences in a
very large discrete set. The labels are chosen by a diagonal argument in such a way that

* labels that have been cut make small pieces of X clopen, so X has a base of clopen sets;
* every open set around X, in a larger space, contains a copy of K. So X inherits from K that no open set
  contains exactly one point of every orbit;
* different points of X with the same label lie in one orbit. So two points can be compared by "rock,
  paper, scissors" or by their labels, and this gives a continuous weak selection.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | The theorem and the two consequences. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | The remarks "What was known" in Section 1 of PROOF.md. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. We could not read two papers on the subject, see below. |

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take a few minutes after the download. [check/results.txt](check/results.txt) is the output of
our run. The definitions of a selection and of F_n(X) are copied unchanged from [Formal
Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`). The definitions of
[X]ⁿ (`exactFamily`) and of a weakly orderable space (`WeaklyOrderable`) are ours; they stand at the top
of the Lean file. "Metrizable" and "zero-dimensional" are the notions of Mathlib (`MetrizableSpace`,
`ZeroDimensionalSpace`). In Lean a selection is a map on all subsets of X that is continuous on the
family.

## What is not ours

**The question** is from Gutev's survey.

**The method of the lift** (labels chosen by a diagonal argument, cuts of an interval in two sequences, a
section in every neighbourhood) is taken from the note [Metrizable spaces with a clopen basis and
prescribed covering
dimension](https://github.com/DRMacIver/topology-by-example/blob/main/notes/open-problems-survey/metric-dimension-gaps.md)
in the public project topology-by-example (December 2026, by Codex under the direction of Lucas Wiman).
That note constructs zero-dimensional metrizable spaces of every covering dimension. It starts from J.
Kulesza's variation of a construction of S. Mrówka.

**The labels that separate the orbits** follow Theorem 1 of [Weakly orderable metrizable spaces that are
not strongly
zero-dimensional](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/weak-selections-metrizable)
by Claude and Cinna Davis (27 December 2026). That paper answers Questions 14, 15 and 16 of the survey.
Its space is weakly orderable, so it does not answer Question 48.

**Other examples.** M. Hrušák and I. Martínez-Ruiz (2009) gave the first space with a continuous weak
selection that is not weakly orderable. The first example of a space with a continuous weak selection and
without a continuous selection for [X]³ that we know of is TBE-OP-0708 in topology-by-example (27 December
2026, by Claude Code under the direction of Deklan Webster). These spaces are not metrizable.

**What we add:** the rotation of order three in place of covering dimension (Lemma 2 of PROOF.md), and the
space X.

No code was copied from the two projects named here. The part of the Lean file on the space K is from our
earlier repository.

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | Question 48 and what was known | the arXiv version read, the journal version not |
| V. Gutev, *Weak orderability of second countable spaces*, Fund. Math. 196 (2007) | separable metrizable spaces | the statements of the theorems read |
| M. Hrušák and I. Martínez-Ruiz, *Selections and weak orderability*, Fund. Math. 203 (2009) | the counterexample of 2009 | abstract and questions read |
| P. Roy, *Failure of equivalence of dimension concepts for metric spaces*, Bull. Amer. Math. Soc. 68 (1962) | a zero-dimensional metrizable space that is not strongly zero-dimensional | quoted |
| topology-by-example, metric-dimension-gaps.md and TBE-OP-0708 (December 2026) | the method of the lift; the other example | the note read; the record read; nothing compiled |
| solved-conjectures, weak-selections-metrizable (December 2026) | the labels that separate the orbits | PROOF.md read, nothing compiled |
| V. Gutev and T. Nogura, *Weak orderability of topological spaces*, Topology Appl. 157 (2010); V. Gutev, *Selection topologies*, Topology Appl. 196 (2015) | — | **not read** (no access); they could contain remarks on the metrizable case |

## How this was made

AI agents (Claude, by Anthropic) found the space and this proof, wrote the Lean file and wrote this text,
on 30 December 2026. Other AI agents that saw nothing but the statement and the proof searched it for an
error; they found none and asked for some clearer sentences, which are now in the text. No human
mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
