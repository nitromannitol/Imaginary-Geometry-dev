import IGBlueprint.Lib.N30_2FinReflect
import IGBlueprint.Lib.N30_2FinCell
import InteractingSLE.Foundations.Loewner.HullKernel

/-! Rational half-disc charts of the unit disc, and the boundary value of the change of chart
between a cell and a Jordan collar (Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped ComplexConjugate
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N30_2Fin

/-- The Cayley map of the upper half plane onto the disc, with `0 ↦ 1`. -/
def cay (w : ℂ) : ℂ := (1 + Complex.I * w) / (1 - Complex.I * w)

def cayInv (z : ℂ) : ℂ := Complex.I * (1 - z) / (1 + z)

theorem cay_den {w : ℂ} (hw : 0 ≤ w.im) : 1 - Complex.I * w ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith

theorem norm_cay_lt {w : ℂ} (hw : 0 < w.im) : ‖cay w‖ < 1 := by
  rw [cay, norm_div, div_lt_one (norm_pos_iff.2 (cay_den hw.le)), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem norm_cay_real (x : ℝ) : ‖cay x‖ = 1 := by
  have hne := cay_den (w := (x:ℂ)) (by simp)
  rw [cay, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp

theorem cay_zero : cay 0 = 1 := by simp [cay]

theorem differentiableAt_cay {w : ℂ} (hw : 0 ≤ w.im) : DifferentiableAt ℂ cay w := by
  unfold cay
  exact ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).div
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)) (cay_den hw)

theorem cay_ne {w : ℂ} (hw : 0 ≤ w.im) : 1 + cay w ≠ 0 := by
  have h := cay_den hw
  have : 1 + cay w = 2 / (1 - Complex.I * w) := by unfold cay; field_simp; ring
  rw [this]
  exact div_ne_zero two_ne_zero h

theorem cayInv_cay {w : ℂ} (hw : 0 ≤ w.im) : cayInv (cay w) = w := by
  have h := cay_den hw
  have h1 : 1 + cay w = 2 / (1 - Complex.I * w) := by unfold cay; field_simp; ring
  have h2 : 1 - cay w = -2 * Complex.I * w / (1 - Complex.I * w) := by unfold cay; field_simp; ring
  rw [cayInv, h1, h2]
  field_simp
  rw [Complex.I_sq]; ring

theorem cayInv_im {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cayInv z).im := by
  have hne : 1 + z ≠ 0 := fun h => by
    have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  have hsq : z.re * z.re + z.im * z.im < 1 := by
    have := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 hz
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at this
  have hN : 0 < Complex.normSq (1+z) := Complex.normSq_pos.2 hne
  have : (cayInv z).im = (1 - (z.re * z.re + z.im * z.im)) / Complex.normSq (1+z) := by
    rw [cayInv, Complex.div_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
  rw [this]
  exact div_pos (by linarith) hN

theorem cay_cayInv {z : ℂ} (hz : 1 + z ≠ 0) : cay (cayInv z) = z := by
  have h1 : 1 + Complex.I * cayInv z = 2 * z / (1+z) := by
    unfold cayInv; field_simp; rw [Complex.I_sq]; ring
  have h2 : 1 - Complex.I * cayInv z = 2 / (1+z) := by
    unfold cayInv; field_simp; rw [Complex.I_sq]; ring
  rw [cay, h1, h2]
  field_simp

theorem one_add_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := fun h => by
  have : z = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hz
  exact lt_irrefl _ hz

theorem injOn_cay : InjOn cay H := fun x hx y hy h => by
  rw [← cayInv_cay (le_of_lt (show 0 < x.im from hx)), h, cayInv_cay (le_of_lt (show 0 < y.im from hy))]

/-- The chart of the disc at the boundary point `cis a`. -/
def discChart (a : ℝ) (w : ℂ) : ℂ := cis a * cay w

theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem cis_ne_zero (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem mapsTo_discChart (a : ℝ) : MapsTo (discChart a) H (ball 0 1) := fun w hw => by
  rw [mem_ball, dist_zero_right, discChart, norm_mul, norm_cis, one_mul]
  exact norm_cay_lt hw

theorem differentiableOn_discChart (a : ℝ) : DifferentiableOn ℂ (discChart a) H := fun _ hw =>
  ((differentiableAt_const _).mul (differentiableAt_cay (le_of_lt hw))).differentiableWithinAt

theorem injOn_discChart (a : ℝ) : InjOn (discChart a) H := fun x hx y hy h =>
  injOn_cay hx hy (mul_left_cancel₀ (cis_ne_zero a) h)

/-- Rational charts are cofinal at every boundary point of the disc. -/
theorem exists_discChart {ω : ℂ} (hω : ‖ω‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a ρ : ℚ) (w₀ : ℝ), |w₀| < ρ ∧ discChart a w₀ = ω ∧
      MapsTo (discChart a) (halfDisk ρ) (ball ω δ ∩ ball 0 1) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, cis a₀ = ω := by
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ω).1 hω
    exact ⟨θ, hθ⟩
  have hc : ContinuousAt cay 0 := (differentiableAt_cay (by simp)).continuousAt
  obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.continuousAt_iff.1 hc (δ/2) (by positivity)
  obtain ⟨ρ, hρ, hρ'⟩ := exists_rat_btwn hρ₀
  -- the real parameter of `ω` in the chart at `a`
  have hcis : Continuous cis := by unfold cis; fun_prop
  let g : ℝ → ℂ := fun a => cayInv (ω * cis (-a))
  have hga : g a₀ = 0 := by
    have : ω * cis (-a₀) = 1 := by
      rw [← ha₀, cis, cis, ← Complex.exp_add]; simp
    simp [g, this, cayInv]
  have hgc : ContinuousAt g a₀ := by
    have h1 : ω * cis (-a₀) = 1 := by
      rw [← ha₀, cis, cis, ← Complex.exp_add]; simp
    have h2 : ContinuousAt cayInv (ω * cis (-a₀)) := by
      rw [h1]
      unfold cayInv
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    exact ContinuousAt.comp (f := fun a : ℝ => ω * cis (-a)) h2 (by fun_prop)
  have hev : ∀ᶠ a in 𝓝 a₀, ‖g a‖ < ρ ∧ ‖cis a - ω‖ < δ/2 ∧ 1 + ω * cis (-a) ≠ 0 := by
    have h1 : ∀ᶠ a in 𝓝 a₀, ‖g a‖ < ρ := by
      have h := hgc.norm
      refine h.eventually_lt continuousAt_const ?_
      rw [hga, norm_zero]; exact hρ
    have h2 : ∀ᶠ a in 𝓝 a₀, ‖cis a - ω‖ < δ/2 := by
      have h : ContinuousAt (fun a => ‖cis a - ω‖) a₀ := by fun_prop
      refine h.eventually_lt continuousAt_const ?_
      rw [ha₀, sub_self, norm_zero]; positivity
    have h3 : ∀ᶠ a in 𝓝 a₀, 1 + ω * cis (-a) ≠ 0 := by
      have h : ContinuousAt (fun a => 1 + ω * cis (-a)) a₀ := by fun_prop
      refine h.eventually_ne ?_
      rw [show ω * cis (-a₀) = 1 by rw [← ha₀, cis, cis, ← Complex.exp_add]; simp]
      norm_num
    filter_upwards [h1, h2, h3] with a x y z using ⟨x, y, z⟩
  obtain ⟨u, hu, hau, hbu⟩ := (mem_nhds_iff_exists_Ioo_subset.1 hev)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (hau.1.trans hau.2)
  obtain ⟨h1, h2, h3⟩ := hbu ⟨ha1, ha2⟩
  set z := ω * cis (-a) with hz
  have hzn : ‖z‖ = 1 := by rw [hz, norm_mul, hω, norm_cis, one_mul]
  have him : (cayInv z).im = 0 := by
    have hsq : z.re * z.re + z.im * z.im = 1 := by
      have := congrArg (· ^ 2) hzn
      simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using this
    have : (cayInv z).im = (1 - (z.re * z.re + z.im * z.im)) / Complex.normSq (1+z) := by
      have hN : Complex.normSq (1+z) ≠ 0 := (Complex.normSq_pos.2 h3).ne'
      rw [cayInv, Complex.div_im]
      simp [Complex.normSq_apply] at hN ⊢
      field_simp
      ring
    rw [this, hsq]; simp
  have hreal : ((cayInv z).re : ℂ) = cayInv z := Complex.ext (by simp) (by simp [him])
  refine ⟨a, ρ, (cayInv z).re, ?_, ?_, ?_⟩
  · have : ‖((cayInv z).re : ℂ)‖ < ρ := by rw [hreal]; exact h1
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  · rw [hreal, discChart, cay_cayInv h3, hz]
    rw [mul_left_comm, cis, cis, ← Complex.exp_add]; simp
  · intro w hw
    refine ⟨?_, mapsTo_discChart a hw.1⟩
    have hw2 := (mem_halfDisk.1 hw).2
    have h4 : ‖cay w - 1‖ < δ/2 := by
      have := hb (show dist w 0 < ρ₀ by rw [dist_zero_right]; exact hw2.trans hρ')
      rwa [cay_zero, dist_eq_norm] at this
    rw [mem_ball, dist_eq_norm]
    calc ‖discChart a w - ω‖ = ‖cis a * (cay w - 1) + (cis a - ω)‖ := by unfold discChart; ring_nf
      _ ≤ ‖cis a * (cay w - 1)‖ + ‖cis a - ω‖ := norm_add_le _ _
      _ < δ := by rw [norm_mul, norm_cis, one_mul]; linarith

/-- The inverse of a cell chart leaves compacts at the boundary. -/
theorem norm_inv_tendsto {V : Set ℂ} {G : ℂ → ℂ} (hG : IsConformalBijection G (ball 0 1) V)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ} (hzV : ∀ᶠ i in l, z i ∈ V) {p : ℂ} (hp : p ∉ V)
    (hz : Tendsto z l (𝓝 p)) : Tendsto (fun i => ‖invFunOn G (ball 0 1) (z i)‖) l (𝓝 1) := by
  have hinv : ∀ y ∈ V, invFunOn G (ball 0 1) y ∈ ball (0:ℂ) 1 ∧ G (invFunOn G (ball 0 1) y) = y :=
    fun y hy => ⟨invFunOn_mem (hG.2.surjOn hy), invFunOn_eq (hG.2.surjOn hy)⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hK : IsCompact (G '' closedBall 0 (max a 0)) := (isCompact_closedBall _ _).image_of_continuousOn
      (hG.1.continuousOn.mono (closedBall_subset_ball (max_lt ha one_pos)))
    have hpK : p ∉ G '' closedBall 0 (max a 0) := by
      rintro ⟨w, hw, rfl⟩
      exact hp (hG.2.mapsTo (closedBall_subset_ball (max_lt ha one_pos) hw))
    filter_upwards [hz.eventually (hK.isClosed.isOpen_compl.mem_nhds hpK), hzV] with i hi hiV
    obtain ⟨h1, h2⟩ := hinv _ hiV
    by_contra hcon
    exact hi ⟨_, by rw [mem_closedBall, dist_zero_right]; exact (not_lt.1 hcon).trans (le_max_left _ _), h2⟩
  · filter_upwards [hzV] with i hiV
    have := (hinv _ hiV).1
    rw [mem_ball, dist_zero_right] at this
    linarith

/-- **Change of chart at a boundary point.** `f₀` is a disc chart of a subdomain `J` of the cell
`V` and `x₀` a boundary point near which `f₀` has its boundary values off `V`. -/
theorem access_value {V J : Set ℂ} {G f₀ : ℂ → ℂ} (hVo : IsOpen V)
    (hG : IsConformalBijection G (ball 0 1) V) (hJV : J ⊆ V)
    (hfc : ContinuousOn f₀ (closedBall 0 1)) (hfb : BijOn f₀ (ball 0 1) J)
    (hfd : DifferentiableOn ℂ f₀ (ball 0 1)) {x₀ : ℂ} (hx₀ : ‖x₀‖ = 1)
    (hout : ∀ᶠ x in 𝓝 x₀, ‖x‖ = 1 → f₀ x ∉ V) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ Tendsto (fun x => invFunOn G (ball 0 1) (f₀ x)) (𝓝[ball 0 1] x₀) (𝓝 ω) ∧
      ∃ δ > 0, G '' (ball ω δ ∩ ball 0 1) ⊆ J := by
  have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  have hx0 : x₀ ≠ 0 := fun h => by rw [h, norm_zero] at hx₀; exact zero_ne_one hx₀
  let c : ℂ → ℂ := fun w => x₀ * cay w
  have hcd : ∀ w : ℂ, 0 ≤ w.im → DifferentiableAt ℂ c w := fun w hw =>
    (differentiableAt_const _).mul (differentiableAt_cay hw)
  have hcm : ∀ w : ℂ, 0 < w.im → c w ∈ ball (0:ℂ) 1 := fun w hw => by
    rw [mem_ball, dist_zero_right, norm_mul, hx₀, one_mul]; exact norm_cay_lt hw
  have hc0 : c 0 = x₀ := by simp [c, cay_zero]
  have hcr : ∀ x : ℝ, ‖c x‖ = 1 := fun x => by rw [norm_mul, hx₀, one_mul, norm_cay_real]
  have hev : ∀ᶠ w in 𝓝 (0:ℂ), ‖c w‖ = 1 → f₀ (c w) ∉ V := by
    have := (hcd 0 (by simp)).continuousAt.tendsto
    rw [hc0] at this
    exact this.eventually hout
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hev
  let Θ : ℂ → ℂ := fun w => invFunOn G (ball 0 1) (f₀ (c w))
  have hΘd : DifferentiableOn ℂ Θ (halfDisk r) := by
    refine hinv.1.comp (hfd.comp (fun w hw => (hcd w (le_of_lt hw.1)).differentiableWithinAt)
      (fun w hw => hcm w hw.1)) (fun w hw => hJV (hfb.mapsTo (hcm w hw.1)))
  have hΘm : MapsTo Θ (halfDisk r) (ball 0 1) := fun w hw =>
    hinv.2.mapsTo (hJV (hfb.mapsTo (hcm w hw.1)))
  have hΘ1 : ∀ x ∈ Ioo (-r) r, Tendsto (fun z => ‖Θ z‖) (𝓝[H] (x:ℂ)) (𝓝 1) := fun x hx => by
    refine norm_inv_tendsto hG (z := fun w => f₀ (c w)) (p := f₀ (c x)) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using hJV (hfb.mapsTo (hcm w hw))
    · refine hrb ?_ (hcr x)
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
    · have h1 : ContinuousWithinAt f₀ (closedBall 0 1) (c x) := hfc _ (by
        rw [mem_closedBall, dist_zero_right, hcr])
      have h2 : Tendsto c (𝓝[H] (x:ℂ)) (𝓝[closedBall 0 1] (c x)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hcd x (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with w hw using ball_subset_closedBall (hcm w hw)⟩
      exact h1.tendsto.comp h2
  obtain ⟨ω, hω, hT, hcov⟩ := boundary_value hr hΘd hΘm hΘ1
  refine ⟨ω, hω, ?_, ?_⟩
  · have hb : Tendsto (fun x => cayInv (x / x₀)) (𝓝[ball 0 1] x₀) (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : ContinuousAt (fun x => cayInv (x / x₀)) x₀ := by
          unfold cayInv
          refine (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.div_const _))).div
            (continuousAt_const.add (continuousAt_id.div_const _)) ?_
          show 1 + x₀ / x₀ ≠ 0
          rw [div_self hx0]; norm_num
        have h2 : cayInv (x₀ / x₀) = 0 := by rw [div_self hx0]; simp [cayInv]
        have h3 := h1.tendsto
        rw [h2] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have : ‖x / x₀‖ < 1 := by rw [norm_div, hx₀, div_one]; simpa using hx
        exact cayInv_im this
    refine (hT.comp hb).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h1 : ‖x / x₀‖ < 1 := by rw [norm_div, hx₀, div_one]; simpa using hx
    change invFunOn G (ball 0 1) (f₀ (x₀ * cay (cayInv (x/x₀)))) = _
    rw [cay_cayInv (one_add_ne h1), mul_div_cancel₀ _ hx0]
  · obtain ⟨δ, hδ, hsub⟩ := hcov r hr
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsub hy
    have h1 : f₀ (c w) ∈ J := hfb.mapsTo (hcm w hw.1.1)
    rw [show G (Θ w) = f₀ (c w) from invFunOn_eq (hG.2.surjOn (hJV h1))]
    exact h1

end IGBlueprint.Lib.N30_2Fin
