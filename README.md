# Circular-arc graphs are chromatic-choosable: a Lean 4 proof of Tao's Theorem 1.1

This repository has a machine-checked proof, in Lean 4 with Mathlib, of

> **Theorem 1.1** (R. Tao, *List colouring of circular-arc graphs*, arXiv:2611.20947v1, 16 Nov 2026).
> For every circular-arc graph `G`, `χ_L(G) = χ(G)`.

(Circular-arc graphs here are finite, as in the paper.)

This answers MathOverflow question [456166](https://mathoverflow.net/questions/456166), asked by
CTVK in 2023: "Is the choosability/list chromatic number of a circular arc graph equal to its
chromatic number?" Prowse and Woodall (Graphs Combin. 2003) proved the equality for powers of
cycles and conjectured it for all circular-arc graphs.

**The mathematics is Tao's.** This repository contributes only the Lean formalization. As far as
we searched (GitHub code search, the Mathlib PR queue, LeanPool, formal-conjectures, atlas-lean;
28 Nov 2026), it is the first formalization of the theorem. We found no Lean formalization of
the Alon–Tarsi or Schauz coefficient method, of list colouring beyond definitions, or of
circular-arc graphs.

Status: version 1.0.2 (v1.0.2: `Check.lean` requires distinct arcs, as in the paper; README
clarifications; the proof is unchanged). The proof compiles on Lean v4.33.1 with Mathlib `0df444a` and uses only
the standard axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no
`native_decide`). See `BUILD-LOG.txt` for a fresh-clone build.

## The statement (`lean/TaoCA/Defs.lean`, `lean/TaoCA/Main.lean`)

```lean
def OnArc (a ℓ x : ℝ) : Prop := Int.fract (x - a) ≤ ℓ

def IsCircularArcGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a ℓ : V → ℝ, (∀ v, 0 ≤ ℓ v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ x, OnArc (a u) (ℓ u) x ∧ OnArc (a v) (ℓ v) x)

def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

theorem OMA.S_mo_456166.main : ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
    IsCircularArcGraph G → ∀ k : ℕ, G.Colorable k → IsKChoosable G k
```

How the statement was translated:
- The circle is `ℝ / ℤ`, with real numbers read modulo 1 through `Int.fract`.
- A closed arc has a start `a` and a length `ℓ ≥ 0`. The point `x` lies on it when
  `Int.fract (x - a) ≤ ℓ`, that is, when `x` is reached from `a` by moving forward at most `ℓ`.
  A length `ℓ ≥ 1` gives the whole circle and `ℓ = 0` a single point. Every nonempty closed arc
  of `ℝ / ℤ` arises this way.
- Distinct vertices are adjacent exactly when their arcs meet. `V` is finite.
- Tao's graphs come from a *set* of arcs, so distinct vertices carry distinct arcs. `main` takes
  an indexed family instead, in which two vertices may carry the same arc. This is slightly more
  general: it adds instances and excludes none, so it implies Tao's statement.
- `IsKChoosable` is the Erdős–Rubin–Taylor definition, the same as `SimpleGraph.IsKChoosable` in
  formal-conjectures. Every `k`-choosable graph is `k`-colourable, so `main` gives `χ_L = χ`.

`lean/Check.lean` restates the theorem independently, from the paper's wording:
- arcs are images of `[a, a + ℓ]` in `AddCircle (1 : ℝ)`;
- distinct vertices carry distinct arcs (`Function.Injective`), as in the paper's set of arcs;
- colourings are plain functions;
- `χ_L` is the least `k` that works.

It then proves `G.chromaticNumber = χ_L(G)` (in `ℕ∞`) from `main`, dropping the injectivity
hypothesis.

## The route of the Lean proof

The proof follows Tao's proof in four steps:
1. the coefficient formula (Lemma 3.1, a case of Schauz's formula), derived from Mathlib's
   `Lagrange.coeff_eq_sum`;
2. the graph polynomial `∏_v ∏_{w ∈ Q_v ∖ {v}} (x_v − x_w)`, whose coefficient at
   `∏ x_v^{k−1}` counts proper colourings;
3. Mathlib's Combinatorial Nullstellensatz
   (`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`);
4. Tao's arc-extension step.

The formalization differs from the paper in three ways:
- **Extended arcs without sets.** Tao extends each arc `X_w` to the half-open arc `T_w`, which
  runs from its start to the next start in its colour class. We never build `T_w` or the
  intersection graph `H`. Instead, a point `x` lies on `T_w` when `w` is the strict minimiser of
  `Int.fract (x − a_z)` over its colour class. With this definition, the circle geometry
  reduces to two identities about `Int.fract`. Then `Q_v = {w | a_v ∈ T_w}`, and the lemmas are:
  - `X_w ⊆ T_w`;
  - two `T`'s through a common point: one contains the other's start;
  - each colour class has exactly one `T_w` through each point.
- **A minimal colouring.** For `|Q_v| = k` every colour class must be nonempty. So we first pass
  to the least `k₀ ≤ k` for which `G` is `k₀`-colourable (every such colouring is surjective),
  and shrink the lists to `k₀` elements.
- **One fixed colour set.** The coefficient is computed with `B_v = {0, …, k₀ − 1}` for every
  `v`. The lists only enter through the Nullstellensatz.

| File | Content | Lines |
|---|---|---|
| `lean/TaoCA/Defs.lean` | definitions (arcs, circular-arc graphs, choosability) | 45 |
| `lean/TaoCA/Coefficient.lean` | Lemma 3.1 | 80 |
| `lean/TaoCA/GraphPoly.lean` | graph polynomial, its coefficient, Nullstellensatz step | 123 |
| `lean/TaoCA/ArcExtension.lean` | extended arcs via strict `fract`-minimisers | 106 |
| `lean/TaoCA/Main.lean` | minimal colouring, assembly, `OMA.S_mo_456166.main` | 107 |
| `lean/Check.lean` | independent restatement `χ(G) = χ_L(G)` | 84 |
| `lean/TaoCircularArc.lean` | all of the above (except `Check`) in one file; not in the Lake library | 462 |
| `lean/Statement.lean.txt` | the statement as a Left to Solve statement file (`by sorry`) | 48 |

## Building

```
cd lean
lake exe cache get   # Mathlib oleans for 0df444a
lake build           # builds TaoCA.* and Check, and prints the axioms
lake env lean TaoCircularArc.lean   # optional: the single-file version
```

## Credits and licence

- The theorem and its proof are due to R. Tao (arXiv:2611.20947).
- The Lean formalization was written by Claude Code agents (Anthropic's Claude) and directed by
  the author, who is responsible for the work.
- The definition of `IsKChoosable` follows formal-conjectures (Apache-2.0); see `NOTICE`.
- Licence: Apache-2.0 (`LICENSE`). Please cite Tao's paper for the mathematics, and this
  repository (`CITATION.cff`) for the formalization.
