import InteractingSLE.Foundations.Loewner.YuanTrace

/-!
# External results: Yuan, *Topological characterisations of Loewner traces*

Source: Y. Yuan, *Topological characterisations of Loewner traces*, arXiv:2003.05535v4
(Indiana Univ. Math. J. 71 (2022)). Page numbers are those printed in the arXiv file.

Correspondence of objects (Yuan §2, pp. 4–5) with Leo's objects (`QuantumZipper`,
`InteractingSLE`):
* Yuan's half-plane `H` with its closure is Leo's `H` (`0 < im`) and `Hbar` (`0 ≤ im`).
* A chordal Loewner chain parametrised by half-plane capacity (`hcap(K_t) = 2t`) with driving
  function `ξ` is Leo's `fwdHull ξ t` (the hulls of the chordal Loewner equation
  `∂_t g_t(z) = 2 / (g_t(z) − ξ(t))`, identified by their intersection with `H`, as in Yuan §2).
* "`γ` is a chordal Loewner trace parametrised by half-plane capacity with driving function `ξ`"
  (Yuan §2, p. 5: `fill(γ[0, t])` is the hull at time `t`) is Leo's
  `InteractingSLE.IsLoewnerTrace ξ γ` (`γ 0 = 0`, `γ` continuous on `[0, ∞)`,
  `fwdHull ξ t = fillH (γ '' Icc 0 t)` for `t ≥ 0`), together with `γ` taking values in `Hbar`.
  Leo's convention fixes the starting point `γ(0) = ξ(0) = 0`; general starting points reduce to it
  by a real translation.
* Locally uniform convergence on `[0, ∞)` is uniform convergence on every `[0, S]`.

Not restated here, because Leo proves them:
* Thm 1.1 (ii) ⇒ (i), with Rem. 1.2 (lifts chosen continuous) and Rem. 1.4 (any parametrisation),
  in the form used by IG nodes 1.1, 4.1, 45.1, 64.8: Leo's
  `InteractingSLE.YuanCharacterisation.exists_loewner_of_hasContinuousOwnFuture`
  (`Foundations/Loewner/YuanCharacterisationMarkov.lean`; continuous own futures plus strictly
  increasing fillings give a continuous driver `W` and a continuous strictly increasing time change
  `σ` with `fwdHull W (σ t) = fill(η[0, t])`).
* Thm 1.1 (i) ⇒ (iii), as used at IG node 18.1 ("by strict capacity growth and continuous
  driving"): Leo's `InteractingSLE.IsLoewnerTrace.hasSimpleApproxOn` and
  `InteractingSLE.IsLoewnerTraceLT.hasSimpleApproxOn` (`Foundations/Loewner/YuanSimpleApprox.lean`).
  Thm 1.1 (ii) ⇒ (iii) is the composition of these two.
-/

noncomputable section

open Set Filter Topology
open QuantumZipper (H Hbar fwdHull)

namespace IGBlueprint.External.Yuan

/-- **Yuan Theorem 1.8**, arXiv:2003.05535v4, p. 4. "Let `γⁿ ∈ C([0, ∞[; H̄)` be a sequence of
chordal Loewner traces parametrised by half-plane capacity, with driving functions
`ξⁿ ∈ C([0, ∞[; ℝ)`. If `γⁿ → γ` locally uniformly, then `ξⁿ → ξ` locally uniformly, where `ξ` is
the driving function of `γ`."
* Objects: `γⁿ = η n` with `IsLoewnerTrace (W n) (η n)`, `ξⁿ = W n`.
* The limit `γ = η₀` is a trace parametrised by half-plane capacity with driving function `ξ = W₀`.
  The paper's phrase "the driving function of `γ`" presupposes this; it holds automatically by
  Yuan Cor. 1.5 (p. 3), which is not used here, so it is a hypothesis.
* Drivers are continuous on `ℝ` (Leo's convention; only their values on `[0, ∞)` enter).
* Starting points are normalised to `0` (see the module docstring).
* "Locally uniformly" on `[0, ∞)` is uniform convergence on each `[0, S]`. -/
theorem driver_tendsto_of_trace_tendsto {W : ℕ → ℝ → ℝ} {η : ℕ → ℝ → ℂ} {W₀ : ℝ → ℝ}
    {η₀ : ℝ → ℂ} (hW : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0)
    (hη : ∀ n, InteractingSLE.IsLoewnerTrace (W n) (η n)) (hηH : ∀ n, MapsTo (η n) (Ici 0) Hbar)
    (hW₀ : Continuous W₀) (hW₀0 : W₀ 0 = 0) (hη₀ : InteractingSLE.IsLoewnerTrace W₀ η₀)
    (hη₀H : MapsTo η₀ (Ici 0) Hbar)
    (hconv : ∀ S : ℝ, TendstoUniformlyOn η η₀ atTop (Icc 0 S)) :
    ∀ S : ℝ, TendstoUniformlyOn W W₀ atTop (Icc 0 S) := by
  sorry

end IGBlueprint.External.Yuan
