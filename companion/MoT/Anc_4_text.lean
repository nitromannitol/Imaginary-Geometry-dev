import MoT.Sk04Join

/-!
# Section 4, the running text, part 1: charts of wedge and cone, decay, insertions (`06-levels.tex` lines 110 to 243)

Lemma 4.1 itself is `Lev.lemma_4_1_last`, `Lev.lemma_4_1_zero` (`LevDrift.lean`), the kernels and the Markov property of `R^{v,d}` are in `S04L1.lean`.
Not repeated here, because they are in `SrfOpen.lean`: `GEN.ae_wedge_area_length`, `GEN.ae_cone_area`, `GEN.ae_thick_bank` (left tails finite, right side
infinite), `GEN.wedge_shift`, `GEN.cone_shift` ("adding any deterministic constant to the field does not change these surface laws").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Level invariance of the first-hit chart**, `d ≥ 0`: "Recenter at the first hit of any real level `b` and subtract `b`. The law is unchanged."
For the radial path and the lateral field together ( (a)). -/
theorem anc_4_text_level {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {d : ℝ} (hd : 0 ≤ d) (a : ℝ) :
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = a}.Nonempty ∧ BddBelow {x | firstHit v d p.1 x = a}) ∧
    HasLawOn (fieldSample U G) (fun p => seenFrom (firstHit v d p.1) p.2 (firstTime (firstHit v d p.1) a) a)
      ((fieldSample U G).map fun p => (toR (firstHit v d p.1), p.2)) :=
  MoT.Sk04.level hv hd a

/-- **The last-zero chart**, `d > 0` ( (b)): the first-hit chart seen from its last zero. This is the circle average embedding of
DMS 4.5 and 4.10; for the wedge see `Sk11.n10_S1` in `SrfOpen`. -/
theorem anc_4_text_lastZero {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {d : ℝ} (hd : 0 < d) :
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = 0}.Nonempty ∧ BddAbove {x | firstHit v d p.1 x = 0}) ∧
    HasLawOn (fieldSample U G) (fun p => seenFrom (firstHit v d p.1) p.2 (lastTime (firstHit v d p.1) 0) 0)
      ((fieldSample U G).map fun p => (toR (lastZero v d p.1), p.2)) :=
  MoT.Sk04.lastZero hv hd

/-- **The last-zero chart as a pinned free field with an insertion** (`23-clock.tex`, `eq:gammaambient`): the field with drift `d = Q - α > 0` in the
last-zero chart is `G - α log|z| + F`, `G` free on `ℂ` (`ℍ`) with the unit (semi)circle pin, `F` radial, continuous, and zero in the closed unit disk.
For the cone of weight `4 - k` one has `α = γ`. -/
theorem anc_4_text_ambient (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}
    (hK : (U = ⊤ ∧ K = S03F1.kerC ∧ σ = S03F1.circ) ∨ (U = hWin ∧ K = S03F1.kerH ∧ σ = S03F1.semi)) {α : ℝ} (hα : α < Q γ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → Fld U) (F : Ω → ℂ → ℝ),
      HasLawOn P H (gaussField U (S03F1.pinKer K σ)) ∧
      (∀ ω, Continuous (F ω) ∧ (∀ z, F ω z = F ω ‖z‖) ∧ ∀ z, ‖z‖ ≤ 1 → F ω z = 0) ∧
      HasLawOn P (fun ω => H ω + regular U fun z => -α * Real.log ‖z‖ + F ω z)
        ((fieldSample U G).map fun p => radField γ (lastZero v (Q γ - α) p.1) p.2) :=
  MoT.Sk04.ambient γ hv hK hα

/-- **Decay of the conditioned motion**, (4.3) `eq:Rdecay`: uniformly for drifts in `[0,D]` the rate `(1+j)^{-3/2}`; for a fixed positive drift an
exponential rate (used for the disks). -/
theorem anc_4_text_decay {v lam : ℝ} (hv : 0 < v) (hl : 0 < lam) :
    (∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, ∀ d ∈ Icc 0 D, ∀ j : ℕ,
      ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-lam * condPos v d b t))) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
        ENNReal.ofReal (C * (1 + (j : ℝ)) ^ (-(3 / 2) : ℝ))) ∧
    ∀ d : ℝ, 0 < d → ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-lam * condPos v d b t))) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) :=
  MoT.S04L5A.decay hv hl

/-- **Logarithmic insertions**, (4.4) `eq:radialmoment`: `G - α log|z|`, `α < Q`, `G` pinned on the unit (semi)circle (`modelH`, `modelC` of Anc11Def).
The `p`-moment of the band `-j-1 ≤ log|z| ≤ -j` is at most `C exp {[-pλ(Q-α) + p²λ²v/2] j}` for all `p` for which the lateral moments of 3.1 are
finite; areas and lengths of bounded neighbourhoods of the insertion are finite. The mass at `0` is zero by definition; and "this length
convention agrees with regularization through a free-edge insertion": no mass of the approximations concentrates at `0`. -/
theorem anc_4_text_insertion {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {α : ℝ} (hα : α < Q γ) :
    (∀ p : ℝ, 0 < p → p < min 1 (2 / γ ^ 2) → ∃ C : ℝ, ∀ j : ℕ, ∫⁻ h, qArea γ h (band (-(j + 1))) ^ p ∂modelH α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2) * j))) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∃ C : ℝ, ∀ (s : Side) (j : ℕ),
      ∫⁻ h, bankLen γ h s (Icc (Real.exp (-(j + 1))) (Real.exp (-j))) ^ p ∂modelH α ≤
        ENNReal.ofReal (C * Real.exp ((-(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2) * j))) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∃ C : ℝ, ∀ j : ℕ, ∫⁻ h, planeArea γ h (band (-(j + 1))) ^ p ∂modelC α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2 / 2) * j))) ∧
    (∀ᵐ h ∂modelH α, ∀ R : ℝ, qArea γ h (Metric.ball 0 R) < ⊤ ∧ ∀ s, bankLen γ h s (Ioc 0 R) < ⊤) ∧
    (∀ᵐ h ∂modelC α, ∀ R : ℝ, planeArea γ h (Metric.ball 0 R) < ⊤) ∧
    ∀ η : ℝ, 0 < η → ∃ δ > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀,
      modelH α {h | ENNReal.ofReal η ≤ ∫⁻ x in Ioo (-δ) δ, ENNReal.ofReal (lenDens γ h s x)} ≤ ENNReal.ofReal η :=
  MoT.Sk04.insertion hγ hα

end MoT.Anc
