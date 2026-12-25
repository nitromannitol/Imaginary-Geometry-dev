import MoT.LevRegenDef

/-! # Definitions and lemmas for `LevCone` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## The whitened quadrant and its kernels -/

/-- The angle: `cos θ = -ρ`. -/
def angle (ρ : ℝ) : ℝ := Real.arccos (-ρ)

/-- The exponent `p = π/θ`. -/
def expo (ρ : ℝ) : ℝ := π / angle ρ

/-- The linear map `A` which whitens the covariance and takes the open positive quadrant to the sector `0 < arg < θ`, orientation
preserved: `A(x,y) = (x + y cos θ + i y sin θ) / (σ sin θ)`. -/
def whiten (σ ρ : ℝ) (z : ℝ × ℝ) : ℂ :=
  (((z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) : ℝ) : ℂ) + ((z.2 / σ : ℝ) : ℂ) * Complex.I

/-- The open sector `G = {r e^{iφ} : 0 < φ < θ}`. -/
def sector (θ : ℝ) : Set ℂ := {y | 0 < y.arg ∧ y.arg < θ}

/-- The open positive quadrant. -/
def quadrant : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}

/-- `h(r e^{iφ}) = r^p sin(pφ)`. -/
def harm (p : ℝ) (y : ℂ) : ℝ := ‖y‖ ^ p * Real.sin (p * y.arg)

/-- `b_p = 2 / (θ 2^p Γ(p+1))` with `θ = π/p`, formula (vertex). -/
def bConst (p : ℝ) : ℝ := 2 * p / (π * 2 ^ p * Real.Gamma (p + 1))

/-- The entrance density from the vertex: `f_t(y) = b_p t^{-p-1} h(y) e^{-|y|²/(2t)}`. -/
def entrance (p t : ℝ) (y : ℂ) : ℝ := bConst p * t ^ (-p - 1) * harm p y * Real.exp (-‖y‖ ^ 2 / (2 * t))

/-- The exit density at the boundary point `ξ ≠ 0` of the sector, per length on the ray:
`J_ξ(y) = (p r^{p-1}/π) h(y) / |y^p - ξ^p|²`, `r = |ξ|` (`ξ^p = ± r^p`). -/
def exitDens (p : ℝ) (ξ y : ℂ) : ℝ := p * ‖ξ‖ ^ (p - 1) / π * harm p y / ‖y ^ (p : ℂ) - ξ ^ (p : ℂ)‖ ^ 2

/-- `j(r) = (p/π) r^{-p-1}`, the limit of `J_ξ(y)/h(y)` at the vertex. -/
def exitVertex (p r : ℝ) : ℝ := p / π * r ^ (-p - 1)

/-- Integral of `Φ` over the Brownian path from `y` killed on leaving the sector, on survival to age `t` and stopped there:
the finite-dimensional laws are the killed kernels `P_t` of (sector). -/
def killedInt (θ : ℝ) (t : ℝ≥0) (y : ℂ) (Φ : C(ℝ≥0, ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, {w : C(ℝ≥0, ℂ) | ∀ u ≤ t, y + w u ∈ sector θ}.indicator (fun w => Φ (toC fun u => y + w (min u t))) w ∂wienerC

/-- The path `x` seen from age `s` to age `s + t`, constant afterwards. -/
def window {E : Type*} [TopologicalSpace E] [Zero E] (x : ℝ≥0 → E) (s t : ℝ≥0) : C(ℝ≥0, E) := toC fun u => x (s + min u t)

/-! ## Excursions of the quadrant from the vertex to a given boundary point -/

/-- `μ` is the law (path stopped at its end, lifetime) of the normalized Brownian excursion of covariance `(σ,ρ)` in the quadrant from
the vertex to the boundary point `w ≠ 0`. Text, proof of Lemma 2.6: in whitened coordinates the path at positive ages before death has
the entrance density `f_s(y)/j(r)`, then the killed Brownian kernels, then the factor `J_ξ` at the last age, `ξ = A w`.
This is Definition 4.1 of Ang and Gwynne (limit of interior starts, conformal image): see `S02CL.coneExc_limit`. -/
structure IsConeExc (σ ρ : ℝ) (w : ℝ × ℝ) (μ : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) : Prop where
  prob : IsProbabilityMeasure μ
  start : ∀ᵐ q ∂μ, q.1 0 = 0
  life : ∀ᵐ q ∂μ, 0 < q.2
  inside : ∀ᵐ q ∂μ, ∀ u, 0 < u → u < q.2 → q.1 u ∈ quadrant
  stop : ∀ᵐ q ∂μ, ∀ u, q.2 ≤ u → q.1 u = w
  markov : ∀ (s t : ℝ≥0), 0 < s → ∀ Φ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
    ∫⁻ q, {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | s + t < q.2}.indicator (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂μ =
      ∫⁻ y in sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y / exitVertex (expo ρ) ‖whiten σ ρ w‖) *
        killedInt (angle ρ) t y (fun x => Φ x * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ w) (x t)))

/-- The boundary of the quadrant without the vertex. -/
def axes : Set (ℝ × ℝ) := {w | (0 < w.1 ∧ w.2 = 0) ∨ (w.1 = 0 ∧ 0 < w.2)}

/-- The law of the normalized excursion of the quadrant from the vertex to `w`; junk `0` for `w` not on an open axis. -/
def coneExc (σ ρ : ℝ) (w : ℝ × ℝ) : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) :=
  if h : ∃ μ, IsConeExc σ ρ w μ then h.choose else 0

/-! ## Ancestors -/

/-- Paper §1.4.2: `s ≺ t` if `L_r > L_s` and `R_r > R_s` for all `r ∈ (s,t]`, `s < t`. -/
def IsAnc (z : ℝ≥0 → ℝ × ℝ) (s t : ℝ≥0) : Prop := s < t ∧ ∀ r ∈ Ioc s t, (z s).1 < (z r).1 ∧ (z s).2 < (z r).2

/-- "A point `t ≥ 0` is ancestor free if there is no `s ∈ (0,t)` that is an ancestor of `t`". The time `0` is not counted. -/
def ancFree (z : ℝ≥0 → ℝ × ℝ) : Set ℝ≥0 := {t | ∀ s, 0 < s → ¬ IsAnc z s t}

/-- `t` is a simultaneous running minimum of both coordinates ("cut times"; text §24: `D^L_t = D^R_t = 0`). -/
def simMin (z : ℝ≥0 → ℝ × ℝ) : Set ℝ≥0 := {t | ∀ s ≤ t, (z t).1 ≤ (z s).1 ∧ (z t).2 ≤ (z s).2}

section Statements

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- "In particular for `ρ = -cos(πk/4)`, `2 < k < 4`, the index is `4/k`." -/
theorem expo_eq {k : ℝ} (hk : 0 < k ∧ k ≤ 4) : expo (-Real.cos (π * k / 4)) = 4 / k := by
  have h : angle (-Real.cos (π * k / 4)) = π * k / 4 := by
    rw [angle, neg_neg, Real.arccos_cos] <;> nlinarith [Real.pi_pos, hk.1, hk.2]
  rw [expo, h]
  have := Real.pi_pos.ne'
  have := hk.1.ne'
  field_simp

/-- The displacement `Z_{T_v} - Z_{T_{v-}}` of the sampled process at the label `v`. -/
def sampledJump (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (v : ℝ≥0) : ℝ × ℝ := z (invR ℓ v) - z (invL ℓ v)

end Statements

end MoT.Lev
