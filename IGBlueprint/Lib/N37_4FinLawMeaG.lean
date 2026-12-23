import IGBlueprint.Lib.N37_4FinLawMeaB
import IGBlueprint.Lib.N37_4FinLawMeaF
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 37.4, bank heights: the boundary values of the field of a view

`stage_limits`: at a stage of a face there are branches of the logarithm and of the turning of a view for which the field of the view has the
boundary values `-λ + d` on the right bank and `λ - r + d` on the left bank, and is bounded near the opening.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Psi Psi_diff Lam Lam_spec Tp)
open IGBlueprint.Lib.N29_8Fin (reading mean_formula harmonic_lifted reading_left reading_right)

variable {e : PlaneRay} {q : ℚ} {v : SlitView} {U : Window} {a : Ray} {s₀ t₀ : ℝ} {d : SlitFace} {p : Seed}

theorem arg_mul {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  conv_lhs => rw [hz.2, hw.2]
  unfold cis
  rw [norm_mul]; push_cast
  rw [add_mul, Complex.exp_add]; ring

theorem arg_exp (z : ℂ) : ArgOf z.im (cexp z) := by
  refine ⟨Complex.exp_ne_zero z, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add, Complex.re_add_im]

/-- **The reading is bounded near each real point.** -/
theorem reading_bdd (hg : e.generated) (p : Seed) (s θ : ℝ) : ∃ B, ∀ᶠ y in 𝓝[H] (θ : ℂ), |reading e p s y| ≤ B := by
  set c₁ := p.C + (e.U s + p.ρ * e.V s / 2) / Real.sqrt p.q with h1
  set c₂ := 2 / Real.sqrt p.q with h2
  set c₃ := p.ρ / Real.sqrt p.q with h3
  refine ⟨|c₁| + |c₂| * π + |c₃| * π + |π * p.σ / 2| + |p.A + p.σ| * (|θ| + 1) + |p.b| * 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (θ : ℂ) one_pos)] with y hy hyb
  have hf : reading e p s y = c₁ - c₂ * (1 - cexp (I * (y + e.U s))).arg - c₃ * (1 - cexp (I * (y + e.V s))).arg - π * p.σ / 2 +
      (p.A + p.σ) * y.re - p.b * y.im := by
    unfold reading
    rw [mean_formula hg p s hy, harmonic_lifted]
  rw [mem_ball, dist_eq_norm] at hyb
  have h4 : |y.re| ≤ |θ| + 1 := by
    have := (Complex.abs_re_le_norm (y - θ)).trans hyb.le
    rw [Complex.sub_re, Complex.ofReal_re] at this
    have h5 := abs_sub_abs_le_abs_sub y.re θ
    linarith
  have h5 : |y.im| ≤ 1 := by
    have := (Complex.abs_im_le_norm (y - θ)).trans hyb.le
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  have b1 := abs_mul c₂ (1 - cexp (I * (y + e.U s))).arg
  have b2 := abs_mul c₃ (1 - cexp (I * (y + e.V s))).arg
  have b3 := abs_mul (p.A + p.σ) y.re
  have b4 := abs_mul p.b y.im
  have m1 := mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi (1 - cexp (I * (y + e.U s)))) (abs_nonneg c₂)
  have m2 := mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi (1 - cexp (I * (y + e.V s)))) (abs_nonneg c₃)
  have m3 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (p.A + p.σ))
  have m4 := mul_le_mul_of_nonneg_left h5 (abs_nonneg p.b)
  rw [← b1] at m1; rw [← b2] at m2; rw [← b3] at m3; rw [← b4] at m4
  rw [hf, abs_le]
  have a1 := abs_le.1 m1
  have a2 := abs_le.1 m2
  have a3 := abs_le.1 m3
  have a4 := abs_le.1 m4
  have a5 := abs_le.1 (le_refl |c₁|)
  have a6 := abs_le.1 (le_refl |π * p.σ / 2|)
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

theorem reading_turn (hg : e.generated) (p : Seed) (s : ℝ) {y : ℂ} (hy : y ∈ H) : reading e p s y = reading e p s (y + 2 * π) - p.r := by
  have him : (y + 2 * π).im = y.im := by simp
  have hre : (y + 2 * π).re = y.re + 2 * π := by simp
  have hy2 : 0 < (y + 2 * π).im := by rw [him]; exact hy
  unfold reading
  rw [mean_formula hg p s hy, mean_formula hg p s hy2, him, hre]
  have h1 : cexp (I * (y + 2 * π)) = cexp (I * y) := by
    have := N29_7Fin.exp_period y 1
    simpa using this
  rw [h1]
  have h2 : p.r = 2 * π * (p.A + p.σ) := by
    unfold Seed.A fullTurn; field_simp; ring
  rw [h2]; ring

/-- **The boundary values at a stage.** -/
theorem stage_limits (hp : p.good) (r : Rays U a) (hv : v.followsBanks d U a) (ho : d.opens = opn s₀ t₀)
    (S : Stg U a (points d.C) e q s₀ t₀) {x₁ x₂ A B : ℝ}
    (hx₁ : x₁ ∈ v.I) (hx₂ : x₂ ∈ v.I) (h₁ : x₁ < 0) (h₂ : 0 < x₂)
    (hA : A ∈ Alive U a) (hAo : ∀ u, d.opens.map (SlitFace.time .right) = some u → u < A) (hAq : A < q)
    (hAb : v.bank x₂ = Ray.betweenCuts U a (d.opens.map (SlitFace.time .right)) A)
    (hB : B ∈ Alive U a) (hBo : ∀ u, d.opens.map (SlitFace.time .left) = some u → u < B) (hBq : B < q)
    (hBb : v.bank x₁ = Ray.betweenCuts U a (d.opens.map (SlitFace.time .left)) B)
    {M : Fld d.C} {φ₀ : ℝ} (hM : MateVals p U a (points d.C) fun z => hvalue M z + φ₀ * p.σ) (φ : ℝ) :
    ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), v.lifts L α ∧
      (∀ x ∈ Ioo 0 x₂, Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) (𝓝[H] (x : ℂ)) (𝓝 (-lam p.q + (φ - φ₀) * p.σ))) ∧
      (∀ x ∈ Ioo x₁ 0, Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) (𝓝[H] (x : ℂ))
        (𝓝 (lam p.q - p.r + (φ - φ₀) * p.σ))) ∧
      ∃ K, ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), |hvalue M (localCoord v.f z) + viewShift p φ L α z| ≤ K := by
  have hF := S.m.ln.fine
  have hg := hF.gen
  obtain ⟨ψ, g, E, hψ, gm, gp, gw, g0⟩ := exists_trans r hv ho S hx₁ hx₂ h₁ h₂ hA hAo hAq hAb hB hBo hBq hBb
  have h0J : (0 : ℝ) ∈ Ioo x₁ x₂ := ⟨h₁, h₂⟩
  obtain ⟨ω, hω, hωa, hω0⟩ := E.exists_turn ⟨0, h0J⟩
  have hΛ := Lam_spec hg (q : ℝ)
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set L : ℂ → ℂ := fun z => Psi e q (ψ z) with hL
  set α : ℂ → ℝ := fun z => (L z).im + Lam e q (ψ z, ψ z) + ω z with hα
  have hPd := Psi_diff hg (q : ℝ)
  have hLd : DifferentiableOn ℂ L H := hPd.comp E.diff E.maps
  have hdiag : MapsTo (fun z => (ψ z, ψ z)) H (Tp e q) := fun z hz => Or.inl ⟨E.maps hz, E.maps hz⟩
  have hlift : v.lifts L α := by
    refine ⟨hLd, fun z hz => (hψ z hz).symm, ?_, fun z hz => ?_⟩
    · exact ((Complex.continuous_im.comp_continuousOn hLd.continuousOn).add
        (hΛ.cont.comp (E.diff.continuousOn.prodMk E.diff.continuousOn) hdiag)).add hω
    · have h1 : HasDerivAt ψ (deriv ψ z) z := (E.diff.differentiableAt (hHo.mem_nhds hz)).hasDerivAt
      have h2 : HasDerivAt (Psi e q) (deriv (Psi e q) (ψ z)) (ψ z) := (hPd.differentiableAt (hHo.mem_nhds (E.maps hz))).hasDerivAt
      have h3 : HasDerivAt (localCoord v.f) (cexp (L z) * (deriv (Psi e q) (ψ z) * deriv ψ z)) z := by
        refine (h2.comp z h1).cexp.congr_of_eventuallyEq ?_
        filter_upwards [hHo.mem_nhds hz] with w hw using hψ w hw
      have h4 := hΛ.arg _ (hdiag hz)
      rw [dslope_same] at h4
      rw [h3.deriv]
      have := arg_mul (arg_exp (L z)) (arg_mul h4 (hωa z hz))
      rwa [← add_assoc] at this
  -- the splitting of the field
  set u : ℂ → ℝ := fun z => hvalue M z + φ₀ * p.σ with hu
  have hsplit : ∀ z ∈ H, hvalue M (localCoord v.f z) + viewShift p φ L α z =
      (u (cexp (Psi e q (ψ z))) - e.extMean p q (cexp (Psi e q (ψ z)))) + reading e p q (ψ z) + (φ - φ₀) * p.σ - p.σ * ω z := fun z hz => by
    rw [← hψ z hz]
    unfold viewShift reading
    rw [← hψ z hz]
    simp only [hu, hα, hL]
    ring
  have hmaps : ∀ x ∈ Ioo x₁ x₂, ∃ δ > 0, MapsTo (fun y => cexp (Psi e q y)) (H ∩ ball (g x : ℂ) δ) (points d.C) := fun x hx => by
    obtain ⟨δ, hδ, h1⟩ := (gp x hx).2 1 one_pos
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := h1 ⟨hy.2, hy.1⟩
    show cexp (Psi e q (ψ z)) ∈ _
    rw [← hψ z hz.2]
    exact hv.1.1 ((view_conf hv.1).2.mapsTo hz.2)
  have hzero : ∀ x ∈ Ioo x₁ x₂, Tendsto (fun z => u (cexp (Psi e q (ψ z))) - e.extMean p q (cexp (Psi e q (ψ z)))) (𝓝[H] (x : ℂ)) (𝓝 0) :=
    fun x hx => by
      obtain ⟨δ, hδ, h1⟩ := hmaps x hx
      exact (hM q e S.m S.fresh (g x) δ hδ h1).comp (gp x hx).1
  have hall : ∀ x ∈ Ioo x₁ x₂, ∀ c : ℝ, Tendsto (reading e p q) (𝓝[H] (g x : ℂ)) (𝓝 c) →
      Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) (𝓝[H] (x : ℂ)) (𝓝 (c + (φ - φ₀) * p.σ)) := fun x hx c hc => by
    have h1 := (((hzero x hx).add (hc.comp (gp x hx).1)).add_const ((φ - φ₀) * p.σ)).sub ((hω0 x hx).const_mul p.σ)
    rw [zero_add, mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hsplit z hz).symm
  refine ⟨L, α, hlift, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hxJ : x ∈ Ioo x₁ x₂ := ⟨h₁.trans hx.1, hx.2⟩
    refine hall x hxJ _ (reading_left hg hp ⟨?_, (gw x hxJ).2⟩)
    have := gm h0J hxJ hx.1
    linarith
  · have hxJ : x ∈ Ioo x₁ x₂ := ⟨hx.1, hx.2.trans h₂⟩
    refine hall x hxJ _ ?_
    have h1 := gm hxJ h0J hx.2
    have h2 : Tendsto (reading e p q) (𝓝[H] ((g x + 2 * π : ℝ) : ℂ)) (𝓝 (lam p.q)) :=
      reading_right hg hp ⟨by linarith [(gw x hxJ).1], by linarith⟩
    have h3 : Tendsto (fun z : ℂ => z + 2 * π) (𝓝[H] (g x : ℂ)) (𝓝[H] ((g x + 2 * π : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · push_cast
        exact ((by fun_prop : Continuous fun z : ℂ => z + 2 * π).tendsto (g x : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        show 0 < (z + 2 * π).im
        have : (z + 2 * π).im = z.im := by simp
        rw [this]; exact hz
    refine ((h2.comp h3).sub_const p.r).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (reading_turn hg p q hz).symm
  · obtain ⟨K, hK⟩ := reading_bdd hg p q (g 0)
    have h1 := (hzero 0 h0J).eventually (ball_mem_nhds 0 one_pos)
    have h2 := (hω0 0 h0J).eventually (ball_mem_nhds 0 one_pos)
    have h3 := (gp 0 h0J).1.eventually hK
    refine ⟨1 + K + |(φ - φ₀) * p.σ| + |p.σ| * 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, h1, h2, h3] with z hz a1 a2 a3
    rw [Real.dist_eq, sub_zero] at a1 a2
    rw [hsplit z hz]
    have a4 := mul_le_mul_of_nonneg_left a2.le (abs_nonneg p.σ)
    rw [← abs_mul] at a4
    have b1 := abs_lt.1 a1
    have b3 := abs_le.1 a3
    have b4 := abs_le.1 a4
    have b5 := abs_le.1 (le_refl |(φ - φ₀) * p.σ|)
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

end IGBlueprint.Lib.N37_4Fin
