import IGBlueprint.Lib.N65_1FinGeoCha

/-!
# Node 65.1, `GeoStep`: the coordinate change between the cell and the first line (`chart_core`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg pt_zip zip_plate trace_eta)
open IGBlueprint.Lib.N42_1Fin (Reg Geo)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later Sample)
open IGBlueprint.Lib.N63_6Fin (Sym)
open IGBlueprint.Lib.N59_1Fin (Flow real_mem inv inv_mem collar later_tip)
open IGBlueprint.Lib.N59_2Fin (RH)
open QuantumZipper (Hbar)

variable {k : ℝ} {C : Set Sample} {b : Steps} {i : BoundaryTurn} {r : ℝ} {g : HField} {S A : Curve} {T₁ : ℝ} {F : SphereMap}
  {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {fA : ℂ → ℂ} {τ : ℝ → ℝ} {y₀ ρ₀ : ℝ}

/-- The real part of a symmetric function with positive derivative is increasing. -/
theorem rh_mono {G : ℂ → ℂ} {p δ : ℝ} (hR : RH G p δ) (hd : ∀ z ∈ ball (p:ℂ) δ, 0 < (deriv G z).re) :
    StrictMonoOn (fun t : ℝ => (G t).re) (Ioo (p - δ) (p + δ)) ∧ ContinuousOn (fun t : ℝ => (G t).re) (Ioo (p - δ) (p + δ)) := by
  have hm : ∀ t ∈ Ioo (p - δ) (p + δ), (t:ℂ) ∈ ball (p:ℂ) δ := fun t ht => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have h1 : ∀ t ∈ Ioo (p - δ) (p + δ), HasDerivAt (fun t : ℝ => (G t).re) (deriv G t).re t := fun t ht =>
    (hR.diff.differentiableAt (isOpen_ball.mem_nhds (hm t ht))).hasDerivAt.real_of_complex
  have hc : ContinuousOn (fun t : ℝ => (G t).re) (Ioo (p - δ) (p + δ)) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc fun t ht => ?_, hc⟩
  rw [interior_Ioo] at ht
  rw [(h1 t ht).deriv]; exact hd _ (hm t ht)

/-- **The chart of the cell next to the first line.** -/
theorem chart_core (h : Flow k C b i r g S A 0 T₁ F q w l f θ X κ) (hT₁ : T₁ ≤ 1) (hF : Face A fA σ τ y₀ ρ₀ T₁) {t₃ : ℝ≥0} (ht₃ : κ (τ y₀) < t₃) :
    ∃ t₁ : ℝ≥0, κ (τ y₀) < t₁ ∧ t₁ < t₃ ∧ (t₁ : ℝ≥0∞) < X.life ∧ ∃ p₀ ρ₁ : ℝ, ∃ E θ₀ : ℂ → ℂ, 0 < ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ Sym E θ₀ ∧ p₀ ∈ σ.ray ∧
      (∀ x ∈ Ioo (-1:ℝ) 1, zipMap X t₁ (p₀ + E x) = X.η (κ (τ (y₀ + ρ₁ * x)))) ∧
      Over X t₁ ((fun s : ℝ => p₀ + (E s).re) '' Ioo (-1) 1) ∧
      ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → fA (y₀ + ρ₁ * z) = f (zipMap X t₁ (p₀ + E z)) := by
  obtain ⟨t₁, e1, e2, hl, t, ht, ht₀t, hκt, ρ, hρ, hρ₀, hin⟩ := half_into h hT₁ hF ht₃
  have hX := h.ok.reg
  have hy₀ : |y₀ - y₀| < ρ₀ := by rw [sub_self, abs_zero]; exact hF.rho
  obtain ⟨⟨a0, a1⟩, a2⟩ := hF.time y₀ hy₀
  have hlt1 : ∀ {t}, t < T₁ → t < 1 := fun h => h.trans_le hT₁
  have ht₁0 : 0 < t₁ := pos_of_gt e1
  have hP := h.at_ ⟨ht.1, ht.2.le⟩ (hlt1 ht.2)
  rw [hκt] at hP
  have hsl := hP.slit
  have hzp := zip_plate hX ht₁0 hl.le
  -- the times near `y₀` are before `t`
  obtain ⟨ρ', hρ', hρt⟩ : ∃ ρ' > 0, ∀ y : ℝ, |y - y₀| < ρ' → τ y < t := by
    have hc : ContinuousAt τ y₀ := hF.tcont.continuousAt (Ioo_mem_nhds (by linarith [hF.rho]) (by linarith [hF.rho]))
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds ht₀t))
    exact ⟨ε, hε, fun y hy => h1 (by rw [Real.dist_eq]; exact hy)⟩
  set ρ₂ := min ρ ρ' with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min hρ hρ'
  have habs : ∀ {y δ : ℝ}, (y:ℂ) ∈ ball (y₀:ℂ) δ ↔ |y - y₀| < δ := fun {y δ} => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have htm : ∀ y : ℝ, |y - y₀| < ρ₂ → |y - y₀| < ρ₀ ∧ τ y < t := fun y hy =>
    ⟨hy.trans_le ((min_le_left _ _).trans hρ₀), hρt y (hy.trans_le (min_le_right _ _))⟩
  have hseen : ∀ y : ℝ, |y - y₀| < ρ₂ → fA y ∈ N59_1Fin.seen S A t := fun y hy => by
    obtain ⟨h1, h2⟩ := htm y hy
    obtain ⟨h3, h4⟩ := hF.time y h1
    refine Or.inr ?_
    show pt (fA y) ∈ _
    rw [N15_1.trace_part A le_rfl ht.1.le (hlt1 ht.2).le, ← h4]
    exact ⟨_, ⟨h3.1.le, h2.le⟩, rfl⟩
  obtain ⟨G, δ, hδ, hδr, hR, g1, g2, g3, g4, g5⟩ := collar hsl.plate (ψ := fA) (p := y₀) hρ₂0 (hF.cont.mono inter_subset_right)
    (hF.hol.mono inter_subset_right) (fun z hz => hin z (ball_subset_ball (min_le_left _ _) hz.1) hz.2) (hF.inj.mono inter_subset_right)
    fun y hy => by
      rintro ⟨z, hz, e⟩
      exact hsl.disj z hz (e ▸ hseen y (habs.1 hy))
  have hGup : ∀ z ∈ ball (y₀:ℂ) δ, 0 < z.im → 0 < (G z).im := fun z hz h1 => by
    rw [g1 z hz h1]
    exact inv_mem (hin z (ball_subset_ball (hδr.trans (min_le_left _ _)) hz) h1)
  have hGr : ∀ y : ℝ, |y - y₀| < δ → G y = ((G y).re : ℂ) := fun y hy => Complex.ext (by simp) (by simp [hR.real y (habs.2 hy)])
  -- the points of the line
  have hpt : ∀ y : ℝ, |y - y₀| < δ → zipMap X t₁ (G y) = X.η (κ (τ y)) := fun y hy => by
    obtain ⟨h1, h2⟩ := htm y (hy.trans_le hδr)
    obtain ⟨h3, h4⟩ := hF.time y h1
    have h5 : zipMap X t₁ (G y) ∈ Hbar := hzp.maps (by rw [hGr y hy]; exact real_mem _)
    refine flow_unique h ⟨h3.1, h3.2.le⟩ (hlt1 h3.2) h5 (h4.trans ?_)
    exact congrArg pt (g3 y (habs.2 hy) (by simp)).symm
  have hκle : ∀ y : ℝ, |y - y₀| < δ → κ (τ y) ≤ t₁ ∧ τ y ∈ Icc 0 T₁ ∧ τ y < 1 := fun y hy => by
    obtain ⟨h1, h2⟩ := htm y (hy.trans_le hδr)
    obtain ⟨h3, -⟩ := hF.time y h1
    refine ⟨?_, ⟨h3.1.le, h3.2.le⟩, hlt1 h3.2⟩
    rw [← hκt]
    exact (h.clk.mono _ ⟨h3.1.le, h3.2.le⟩ _ ⟨ht.1.le, ht.2.le⟩ h2 (hlt1 ht.2)).le
  have hηi : ∀ {s s' : ℝ≥0}, s ≤ t₁ → s' ≤ t₁ → X.η s = X.η s' → s = s' := fun hs hs' e =>
    hX.inj ((ENNReal.coe_le_coe.2 hs).trans hl.le) ((ENNReal.coe_le_coe.2 hs').trans hl.le) e
  have hσi : ∀ {y y' : ℝ}, |y - y₀| < δ → |y' - y₀| < δ → κ (τ y) = κ (τ y') → y = y' := fun {y y'} hy hy' e => by
    obtain ⟨-, u1, u2⟩ := hκle y hy
    obtain ⟨-, u3, u4⟩ := hκle y' hy'
    have h1 := h.clk.inj u1 u3 u2 u4 e
    by_contra hne
    have h2 : σ.sign * y ≠ σ.sign * y' := fun e => hne (mul_left_cancel₀ (N7_3Fin.sign_ne σ) e)
    rcases h2.lt_or_gt with h3 | h3
    · have := hF.anti y y' (htm y (hy.trans_le hδr)).1 (htm y' (hy'.trans_le hδr)).1 h3; linarith
    · have := hF.anti y' y (htm y' (hy'.trans_le hδr)).1 (htm y (hy.trans_le hδr)).1 h3; linarith
  have hGi : InjOn G (ball (y₀:ℂ) δ) := by
    refine sym_inj hR hGup g2 (fun z hz z' hz' h0 h0' hiff e => ?_) fun z hz h1 => ?_
    · have h1 : fA z = fA z' := by rw [← g3 z hz h0, ← g3 z' hz' h0', e]
      rcases h0.eq_or_lt with h2 | h2
      · have h3 : z'.im = 0 := le_antisymm (not_lt.1 fun h => lt_irrefl _ (h2 ▸ hiff.2 h)) h0'
        have hz1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
        have hz1' : z' = (z'.re : ℂ) := Complex.ext (by simp) (by simp [h3])
        rw [hz1] at hz e; rw [hz1'] at hz' e
        rw [hz1, hz1', hσi (habs.1 hz) (habs.1 hz') (hηi (hκle _ (habs.1 hz)).1 (hκle _ (habs.1 hz')).1 (by
          rw [← hpt _ (habs.1 hz), ← hpt _ (habs.1 hz'), e]))]
      · exact hF.inj h2 (hiff.1 h2) h1
    · have h2 : conj z ∈ ball (y₀:ℂ) δ := by
        rw [mem_ball, Complex.dist_eq] at hz ⊢
        rw [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]; exact hz
      rw [g5 z hz h1, g1 _ h2 (by rw [Complex.conj_im]; linarith)]
  obtain ⟨θ₀, hS⟩ := sym_scale hδ hR hGi hGup
  set p₀ := (G y₀).re with hp₀
  have hy0 : |y₀ - y₀| < δ := by rw [sub_self, abs_zero]; exact hδ
  have hE : ∀ z : ℂ, (p₀:ℂ) + (G (y₀ + δ * z) - (p₀:ℂ)) = G (y₀ + δ * z) := fun z => by ring
  have hxy : ∀ x ∈ Ioo (-1:ℝ) 1, |y₀ + δ * x - y₀| < δ := fun x hx => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]; nlinarith [abs_lt.2 hx, abs_nonneg x]
  have hcast : ∀ x : ℝ, (y₀:ℂ) + δ * x = ((y₀ + δ * x : ℝ) : ℂ) := fun x => by push_cast; ring
  obtain ⟨m1, m2⟩ := rh_mono hR g4
  have hO : ∀ J : Set ℝ, J ⊆ (fun y : ℝ => (G y).re) '' Ioo (y₀ - δ) (y₀ + δ) → Over X t₁ J := fun J hJ => by
    have hy' : ∀ y ∈ Ioo (y₀ - δ) (y₀ + δ), |y - y₀| < δ := fun y hy => abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨fun x hx x' hx' e => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hJ hx
      obtain ⟨y', hy1, rfl⟩ := hJ hx'
      have h1 : zipMap X t₁ (G y) = zipMap X t₁ (G y') := by rw [hGr y (hy' y hy), hGr y' (hy' y' hy1)]; exact e
      rw [hpt y (hy' y hy), hpt y' (hy' y' hy1)] at h1
      simp only [hσi (hy' y hy) (hy' y' hy1) (hηi (hκle _ (hy' y hy)).1 (hκle _ (hy' y' hy1)).1 h1)]
    · obtain ⟨y, hy, rfl⟩ := hJ hx
      refine ⟨κ (τ y), ⟨zero_le, (hκle y (hy' y hy)).1⟩, ?_⟩
      rw [← hpt y (hy' y hy)]
      exact congrArg _ (hGr y (hy' y hy))
  refine ⟨t₁, e1, e2, hl, p₀, δ, _, θ₀, hδ, hδr.trans ((min_le_left _ _).trans hρ₀), hS, ?_, fun x hx => ?_, hO _ ?_, fun z hz h0 => ?_⟩
  · -- the side of `p₀`
    have hT : κ (τ y₀) < t₁ := e1
    have he₀ : zipMap X t₁ p₀ = X.η (κ (τ y₀)) := by rw [← hpt y₀ hy0, hGr y₀ hy0]
    have hp0 : p₀ ≠ 0 := fun e => by
      have h1 := (hX.geo ht₁0 hl.le).tip
      rw [N40_1Fin.seg_finish hX, ← Complex.ofReal_zero, ← pt_zip (hX.geo ht₁0 hl.le) (real_mem 0), ← e, he₀] at h1
      exact hT.ne (hηi hT.le le_rfl (OnePoint.coe_injective h1))
    obtain ⟨e, he⟩ := N42_1Fin.exists_side hp0
    by_contra hcon
    have hes : e.sign = -σ.sign := by
      cases e <;> cases σ <;> first | exact absurd he hcon | simp [Side.sign]
    have hlo : y₀ - δ / 2 ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
    have hhi : y₀ + δ / 2 ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
    have hmi : y₀ ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
    have h1 : (G (y₀ - δ / 2 : ℝ)).re < p₀ := m1 hlo hmi (by linarith)
    have h2 : p₀ < (G (y₀ + δ / 2 : ℝ)).re := m1 hmi hhi (by linarith)
    set r' := min (p₀ - (G (y₀ - δ / 2 : ℝ)).re) ((G (y₀ + δ / 2 : ℝ)).re - p₀) with hr'
    have hr0 : 0 < r' := lt_min (by linarith) (by linarith)
    have hsub : Ioo (p₀ - r') (p₀ + r') ⊆ (fun y : ℝ => (G y).re) '' Ioo (y₀ - δ) (y₀ + δ) := fun x hx => by
      have hI : Icc (y₀ - δ / 2) (y₀ + δ / 2) ⊆ Ioo (y₀ - δ) (y₀ + δ) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h3 := intermediate_value_Icc (show y₀ - δ / 2 ≤ y₀ + δ / 2 by linarith) (m2.mono hI)
      obtain ⟨y, hy, e⟩ := h3 (show x ∈ _ from ⟨by linarith [hx.1, min_le_left (p₀ - (G (y₀ - δ / 2 : ℝ)).re) ((G (y₀ + δ / 2 : ℝ)).re - p₀)],
        by linarith [hx.2, min_le_right (p₀ - (G (y₀ - δ / 2 : ℝ)).re) ((G (y₀ + δ / 2 : ℝ)).re - p₀)]⟩)
      exact ⟨y, hI hy, e⟩
    have hx₂ : p₀ - σ.sign * (r' / 2) ∈ Ioo (p₀ - r') (p₀ + r') := by cases σ <;> simp only [Side.sign] <;> constructor <;> linarith
    obtain ⟨y₂, hy₂, ey⟩ := hsub hx₂
    have hy₂δ : |y₂ - y₀| < δ := abs_lt.2 ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    have hσy : σ.sign * y₂ < σ.sign * y₀ := by
      have h3 := m1.lt_iff_lt hy₂ hmi
      have h4 := m1.lt_iff_lt hmi hy₂
      simp only at h3 h4 ey
      rw [ey] at h3 h4
      cases σ <;> simp only [Side.sign] at h3 h4 ⊢
      · linarith [h4.1 (by linarith)]
      · linarith [h3.1 (by linarith)]
    have h5 := hF.anti y₂ y₀ (htm y₂ (hy₂δ.trans_le hδr)).1 hy₀ hσy
    obtain ⟨u1, u2, u3⟩ := hκle y₂ hy₂δ
    have h6 := h.clk.mono _ ⟨a0.le, a1.le⟩ _ u2 h5 u3
    have h7 := time_dir hX hT hl he₀ he hr0 (hO _ hsub) (fun t₂ ht₂ => ?_) (q := (G y₂).re) (by rw [show (G y₂).re = _ from ey]; exact hx₂)
      (by rw [show (G y₂).re = _ from ey, hes, mul_sub]
          have : -σ.sign * (σ.sign * (r' / 2)) = -(r' / 2) := by cases σ <;> simp [Side.sign]
          linarith) u1 (by rw [← hGr y₂ hy₂δ]; exact hpt y₂ hy₂δ)
    · exact lt_asymm h6 h7
    · obtain ⟨j, hj1, hj2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 ht₂)
      have hj : (((j:ℝ).toNNReal : ℝ≥0) : ℝ) = j := Real.coe_toNNReal _ ((NNReal.coe_nonneg _).trans hj1.le)
      have k1 : t₂ < (j:ℝ).toNNReal := NNReal.coe_lt_coe.1 (by rw [hj]; exact hj1)
      have k2 : (j:ℝ).toNNReal < κ (τ y₀) := NNReal.coe_lt_coe.1 (by rw [hj]; exact hj2)
      obtain ⟨R, -, hb, -⟩ := h.test.rat j (pos_of_gt k1) ((ENNReal.coe_lt_coe.2 (k2.trans hT)).trans hl)
      exact ⟨_, k1, k2, R, hb⟩
  · rw [hE, hcast]; exact hpt _ (hxy x hx)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := abs_lt.1 (hxy x hx)
    refine ⟨y₀ + δ * x, ⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
    simp only [Complex.sub_re, Complex.ofReal_re, ← hcast]; ring
  · rw [hE]
    have h1 : (y₀:ℂ) + δ * z ∈ ball (y₀:ℂ) δ := by
      rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      rw [mem_ball_zero_iff] at hz; nlinarith
    refine (g3 _ h1 ?_).symm
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_nonneg hδ.le h0

end IGBlueprint.Lib.N65_1Fin
