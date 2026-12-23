import IGBlueprint.Lib.N27_3FinField
import IGBlueprint.Lib.N27_3FinTipP

/-!
# Node 27.5: the additive terms at the tip for an arbitrary good seed

`chartTerm_all`: the correction of the exterior chart of a ray, for a seed with an insertion: the turn, and
the coefficients of the insertion times the logarithm of the physical chart and of the disk coordinate.
`Tip.term_all`: the additive term of the interior test at the tip is `-χ` times the argument of the
derivative of the physical chart, minus the insertion in the logarithm at the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

theorem flat_σ {k : ℝ} : (Seed.flow k 0 0).σ = chi k := rfl

/-- The logarithm of the exterior chart in the angular coordinate. -/
theorem extLog_eq {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) {ζ : ℂ} (hζ : ζ ∈ H) :
    e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (F (e.trace s) (E ζ)) =
      cor (capOf (e.trace s)) (mapOf (e.trace s)) ζ := by
  have h := hull_trace hg hs
  set K := e.trace s with hK
  obtain ⟨-, h2, h3⟩ := ray_trace hg hs
  obtain ⟨hQ1, hQ2, hQ3⟩ := N21_3.extLog_Q_spec (ray_spec hg hs)
  rw [h2] at hQ1 hQ3
  have hcap : capOf K = s := capOf_trace hg hs
  obtain ⟨b1, b2, b3⟩ := logAt_diskB (f := mapOf K) (t := capOf K) h.spec h.zero
  have hz : F K (E ζ) ∈ ext K := h.F_mem (E_mem_punc hζ)
  have key := h.log_unique hQ1.continuousOn hQ2 (ℓ := fun w => -logAt D (diskB (capOf K) (mapOf K)) 0 0 w)
    b1.neg (by rw [b2, neg_zero]) (fun x hx => by
      have hw := h.J_mem hx
      rw [hQ3 x hx, Complex.exp_neg, b3 _ (mem_ball_zero_iff.2 (by simpa using hw.1)), diskB_of_ne hw.2, h3, ← hK]
      have hF : localCoord (mapOf K) (J K x) = x := h.F_J hx
      rw [hF, hcap, Real.exp_neg, Complex.ofReal_inv]
      have h1 : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      have h2 : x ≠ 0 := by rw [← h.F_J hx]; exact h.F_ne hw
      have h3 : J K x ≠ 0 := hw.2
      field_simp) _ hz
  rw [key, neg_neg, h.J_F (E_mem_punc hζ)]
  rfl

/-- **The correction for a seed with an insertion.** -/
theorem chartTerm_all {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) {p : Seed} (hp : p.good)
    {ζ : ℂ} (hζ : ζ ∈ H) :
    e.chartTerm p s (F (e.trace s) (E ζ)) =
      p.σ * turn (e.trace s) (F (e.trace s) (E ζ)) - π * p.σ +
        p.A * ((Lg (capOf (e.trace s)) (mapOf (e.trace s)) ζ).im + ζ.re) +
        p.b * ((Lg (capOf (e.trace s)) (mapOf (e.trace s)) ζ).re - ζ.im) := by
  have h := hull_trace hg hs
  have hz : F (e.trace s) (E ζ) ∈ ext (e.trace s) := h.F_mem (E_mem_punc hζ)
  have h1 := N24_3Fin.chartTerm_eq hg hs (N24_3Fin.flat_flow hp.1) hz
  have hcap : capOf (e.trace s) = s := capOf_trace hg hs
  have hL := Lg_eq h.spec h.zero hζ
  have e1 := congrArg Complex.re hL
  have e2 := congrArg Complex.im hL
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, zero_add,
    hcap] at e1 e2
  have ha := (N24_3Fin.flat_flow hp.1).a
  unfold PlaneRay.chartTerm at h1 ⊢
  simp only at h1 ⊢
  rw [extLog_eq hg hs hζ] at h1 ⊢
  rw [ha] at h1
  have hb : (Seed.flow p.q 0 0).b = 0 := rfl
  have hσ : (Seed.flow p.q 0 0).σ = p.σ := rfl
  rw [hb, hσ] at h1
  rw [hcap] at h1 ⊢
  rw [e1, e2]
  unfold Seed.a
  linear_combination h1

theorem strength_lifted {e : PlaneRay} {p : Seed} (s : ℝ) : (e.lifted p.ρ s).strength p.q = 2 * p.σ + p.A := by
  unfold CircleWord.strength PlaneRay.lifted Seed.A Seed.r Seed.σ
  have h1 : (CircleWord.reciprocal (-e.U s) (-e.V s) p.ρ).total = p.ρ := by
    exact Fin.sum_univ_one (fun _ : Fin 1 => p.ρ)
  rw [h1, show lam p.q = π / Real.sqrt p.q from rfl]
  have hπ := Real.pi_ne_zero
  unfold fullTurn
  by_cases h : Real.sqrt p.q = 0
  · simp [h]; ring
  · field_simp; ring

section Tip

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {g k : ℂ → ℂ} {δ' a D : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

/-- The argument of the derivative of the physical chart, read in the opening. -/
def aP (K : Set ℂ) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (w : ℂ) : ℝ :=
  aC K ℓ₁ ℓ₂ ℓ₃ (back G k₀ δ w) + (lch default G k₀ δ ℓ₃).arg w

/-- The logarithm of the physical chart, read in the opening. -/
def lP (K : Set ℂ) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ : ℂ → ℂ) (w : ℂ) : ℂ := phiL K ℓ₁ (back G k₀ δ w)

/-- **The additive term at the tip, for every good seed.** -/
theorem Tip.term_all (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (n : Nst G k₀ δ g k δ' a D)
    {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (hK : e.trace τ = K)
    {p : Seed} (hp : p.good) (ho : o.a = e.lifted p.ρ τ) {u : ℂ} (hu : u ∈ H)
    (hu' : G u ∈ points (inest g k a D).outer.inside) :
    o.windowTerm (inest g k a D) p.q p.b (G u) - e.chartTerm p τ (phys K o (G u)) =
      -chi p.q * aP K G k₀ δ ℓ₁ ℓ₂ ℓ₃ (G u) - p.A * (lP K G k₀ δ ℓ₁ (G u)).im -
        p.b * (lP K G k₀ δ ℓ₁ (G u)).re := by
  have h1 := n.sameBranch (α := o.a.w) L.d1 L.e1 (by rw [L.n1]; simp) hu hu'
  have h2 := n.sameBranch L.d2 L.e2 L.n2 hu hu'
  have hζ := C.zet_mem L hu
  subst hK
  have hb : back G k₀ δ (G u) = u := by
    have := C.chart.back_hat (z := u) (Or.inl hu); rwa [hat_up hu] at this
  have hn : Real.log ‖o.f (G u)‖ = (ℓ₁ u).re := by
    have h3 := L.e1 u (Or.inl hu)
    rw [hat_up hu] at h3
    rw [← h3, Complex.norm_exp, Real.log_exp]
  unfold Opening.windowTerm aP lP
  rw [h1, h2, hn, C.phys_zet L hu, chartTerm_all hg hτ hp hζ, hb, ho, strength_lifted]
  show _ = -chi p.q * (_ + -(ℓ₃ (back G k₀ δ (G u))).im) - _ - _
  rw [hb, zet_re, zet_im]
  unfold aC turnArg phiL
  rw [zet_re]
  unfold Seed.σ
  ring

end Tip

end IGBlueprint.Lib.N27_5Fin
