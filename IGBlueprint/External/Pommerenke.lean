import IGBlueprint.Lib.MathlibAll

/-!
# External results: Pommerenke, *Boundary Behaviour of Conformal Maps*

Source: Pommerenke, Boundary Behaviour of Conformal Maps (1992), Corollary 2.4, as quoted in
math/0604487, Theorem 8 with Definition A.2 (Appendix A, p. 39 of the quoting paper).

The quotation, verbatim:

* "To proceed, we need the next definition, in which a continuum denotes a compact connected set
  with more than one point."
* "Definition A.2. (Sect. 2.2 of [24]) The closed sets An ⊂ C are uniformly locally connected
  if, for every ε > 0, there exists δ > 0 independent of n such that any two points an , bn ∈ An
  with |an − bn | < δ can be joined by continua Bn ⊂ An of diameter smaller than ε."
* "Theorem 8. (Corollary 2.4 of [24]) Let {Gn } be a sequence of bounded domains such that, for
  some 0 < r < R < ∞, B(0, r) ⊂ Gn ⊂ B(0, R) for all n and such that {C \ Gn } is uniformly
  locally connected. Let φn map D conformally onto Gn with φn (0) = 0. If φn (z) → φ(z) as
  n → ∞ for each z ∈ D, then the convergence is uniform in D."

Here [24] is Pommerenke's book.

Correspondence with the statement below:
* A domain is an open connected set. "Bounded" is `Bornology.IsBounded`.
* `B(0, r)` is `Metric.ball 0 r`, and `D` is `Metric.ball 0 1`.
* "Uniformly locally connected" (Definition A.2) is written out inline for the closed sets
  `(G n)ᶜ`. A continuum is a compact connected set with more than one point
  (`IsCompact`, `IsConnected`, `Set.Nontrivial`), and its diameter is `Metric.diam`.
* "`φn` maps `D` conformally onto `Gn`" means `φ n` is holomorphic and injective on `D`, with
  image `G n`.
* "Uniform in `D`" is `TendstoUniformlyOn` on `Metric.ball 0 1`.

Leo's library has Pommerenke's Theorem 1.8 (`QuantumZipper.CA.Kernel.caratheodory_kernel_theorem`)
but not Corollary 2.4. The package does not prove this theorem.
-/

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.External.Pommerenke

/-- **Pommerenke, Boundary Behaviour of Conformal Maps (1992), Corollary 2.4, as quoted in
math/0604487, Theorem 8 with Definition A.2.**

"Theorem 8. (Corollary 2.4 of [24]) Let {Gn } be a sequence of bounded domains such that, for
some 0 < r < R < ∞, B(0, r) ⊂ Gn ⊂ B(0, R) for all n and such that {C \ Gn } is uniformly
locally connected. Let φn map D conformally onto Gn with φn (0) = 0. If φn (z) → φ(z) as n → ∞
for each z ∈ D, then the convergence is uniform in D."

"Definition A.2. (Sect. 2.2 of [24]) The closed sets An ⊂ C are uniformly locally connected if,
for every ε > 0, there exists δ > 0 independent of n such that any two points an , bn ∈ An with
|an − bn | < δ can be joined by continua Bn ⊂ An of diameter smaller than ε."

"To proceed, we need the next definition, in which a continuum denotes a compact connected set
with more than one point."

The definition is written out inline for `A n = (G n)ᶜ`, with each continuum compact, connected
and with more than one point. -/
theorem cor_2_4 (G : ℕ → Set ℂ) (φn : ℕ → ℂ → ℂ) (φ : ℂ → ℂ) (r R : ℝ) (hr : 0 < r)
    (hrR : r < R) (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n) ∧ Bornology.IsBounded (G n))
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε)
    (hφ : ∀ n, DifferentiableOn ℂ (φn n) (ball 0 1) ∧ InjOn (φn n) (ball 0 1) ∧
      φn n '' ball 0 1 = G n ∧ φn n 0 = 0)
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n => φn n z) atTop (𝓝 (φ z))) :
    TendstoUniformlyOn φn φ atTop (ball 0 1) := by
  sorry

end IGBlueprint.External.Pommerenke
