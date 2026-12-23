import IGBlueprint.Lib.N65_1FinGeoStr
import IGBlueprint.Lib.N65_1FinGeoDir
import IGBlueprint.Lib.N63_6FinSlt

/-!
# Node 65.1, `GeoStep`: the chart of the cell next to the first line (`chart_core`)

`fA` is the chart of the cell, `f` the chart of the tip of the stem, `X` the first line. The boundary values of `fA` near `y₀` run along the walk `A` (`Face`).
Shortly after the time `T` of the image of `y₀` the image of a small half-disk at `y₀` is in the domain which the line leaves, because this image is off the
line and off the stem, and contains points close to later points of the line. The coordinate change is extended by reflection (`collar`).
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

/-- **The boundary values of the chart `fA` near `y₀` run along `A`**, in the clock `τ`, before the time `T₁`. -/
structure Face (A : Curve) (fA : ℂ → ℂ) (σ : Side) (τ : ℝ → ℝ) (y₀ ρ₀ T₁ : ℝ) : Prop where
  rho : 0 < ρ₀
  cont : ContinuousOn fA Hbar
  hol : DifferentiableOn ℂ fA H
  inj : InjOn fA H
  up : MapsTo fA H H
  off : ∀ z ∈ H, pt (fA z) ∉ A.trace
  time : ∀ y, |y - y₀| < ρ₀ → τ y ∈ Ioo 0 T₁ ∧ A.run (τ y) = pt (fA y)
  tcont : ContinuousOn τ (Ioo (y₀ - ρ₀) (y₀ + ρ₀))
  anti : ∀ y y', |y - y₀| < ρ₀ → |y' - y₀| < ρ₀ → σ.sign * y < σ.sign * y' → τ y' < τ y

variable {k : ℝ} {C : Set Sample} {b : Steps} {i : BoundaryTurn} {r : ℝ} {g : HField} {S A : Curve} {T₁ : ℝ} {F : SphereMap}
  {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {fA : ℂ → ℂ} {τ : ℝ → ℝ} {y₀ ρ₀ : ℝ}

/-- The walk is the image of the line. -/
theorem flow_run (h : Flow k C b i r g S A 0 T₁ F q w l f θ X κ) {t : ℝ} (ht : t ∈ Icc 0 T₁) (ht1 : t < 1) : A.run t = pt (f (X.η (κ t))) := by
  rw [h.clk.run t ht ht1, h.pos.eq _ (N63_6Fin.eta_bar h.ok.reg _)]; rfl

/-- The points of the line after its start are off the stem. -/
theorem flow_free (h : Flow k C b i r g S A 0 T₁ F q w l f θ X κ) {t : ℝ} (ht : t ∈ Ioc 0 T₁) (ht1 : t < 1) : f (X.η (κ t)) ∉ N59_1Fin.seen S A 0 := by
  rcases (show (0:ℝ) ≤ (X.η (κ t)).im from N63_6Fin.eta_bar h.ok.reg _).eq_or_lt with h1 | h1
  · obtain ⟨s, x, hx, y, e, -, -, -, h2⟩ := h.hit_real ht ht1 h1.symm
    rw [e, h.pos.mem_iff (real_mem x)]; exact h2
  · exact h.pos.slit.disj _ h1

/-- **A point over the line is the point of the line.** -/
theorem flow_unique (h : Flow k C b i r g S A 0 T₁ F q w l f θ X κ) {t : ℝ} (ht : t ∈ Ioc 0 T₁) (ht1 : t < 1) {z : ℂ} (hz : z ∈ Hbar)
    (he : A.run t = pt (f z)) : z = X.η (κ t) := by
  have h1 : f z = f (X.η (κ t)) := OnePoint.coe_injective (he.symm.trans (flow_run h ⟨ht.1.le, ht.2⟩ ht1))
  exact h.pos.slit.single hz (N63_6Fin.eta_bar h.ok.reg _) h1 (h1 ▸ flow_free h ht ht1)

/-- A function which is real on the real line and maps up to up, and is injective there, is injective. -/
theorem sym_inj {G : ℂ → ℂ} {p δ : ℝ} (hR : RH G p δ) (h1 : ∀ z ∈ ball (p:ℂ) δ, 0 < z.im → 0 < (G z).im) (h2 : ∀ z ∈ ball (p:ℂ) δ, z.im < 0 → (G z).im < 0)
    (h3 : ∀ z ∈ ball (p:ℂ) δ, ∀ z' ∈ ball (p:ℂ) δ, 0 ≤ z.im → 0 ≤ z'.im → (0 < z.im ↔ 0 < z'.im) → G z = G z' → z = z')
    (h4 : ∀ z ∈ ball (p:ℂ) δ, z.im < 0 → G z = conj (G (conj z))) : InjOn G (ball (p:ℂ) δ) := by
  have hc : ∀ z ∈ ball (p:ℂ) δ, conj z ∈ ball (p:ℂ) δ := fun z hz => by
    rw [mem_ball, Complex.dist_eq] at hz ⊢
    rw [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]; exact hz
  have h0 : ∀ z ∈ ball (p:ℂ) δ, z.im = 0 → (G z).im = 0 := fun z hz e => by
    have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [e])
    rw [this] at hz ⊢; exact hR.real _ hz
  intro z hz z' hz' e
  rcases lt_trichotomy z.im 0 with a | a | a <;> rcases lt_trichotomy z'.im 0 with c | c | c
  · have := h3 _ (hc z hz) _ (hc z' hz') (by rw [Complex.conj_im]; linarith) (by rw [Complex.conj_im]; linarith)
      (by rw [Complex.conj_im, Complex.conj_im]; constructor <;> intro <;> linarith) (by
        rw [h4 z hz a, h4 z' hz' c] at e; exact (starRingEnd ℂ).injective e)
    exact (starRingEnd ℂ).injective this
  · have := h2 z hz a; rw [e, h0 z' hz' c] at this; exact absurd this (lt_irrefl _)
  · have := h2 z hz a; rw [e] at this; linarith [h1 z' hz' c]
  · have := h2 z' hz' c; rw [← e, h0 z hz a] at this; exact absurd this (lt_irrefl _)
  · exact h3 z hz z' hz' a.ge c.ge (by rw [a, c]) e
  · have := h1 z' hz' c; rw [← e, h0 z hz a] at this; exact absurd this (lt_irrefl _)
  · have := h1 z hz a; rw [e] at this; linarith [h2 z' hz' c]
  · have := h1 z hz a; rw [e, h0 z' hz' c] at this; exact absurd this (lt_irrefl _)
  · exact h3 z hz z' hz' a.le c.le (by simp [a, c]) e

/-- The affine image of a symmetric chart. -/
theorem sym_scale {G : ℂ → ℂ} {p δ : ℝ} (hδ : 0 < δ) (hR : RH G p δ) (hi : InjOn G (ball (p:ℂ) δ)) (h1 : ∀ z ∈ ball (p:ℂ) δ, 0 < z.im → 0 < (G z).im) :
    ∃ θ₀, Sym (fun z => G (p + δ * z) - ((G p).re : ℂ)) θ₀ := by
  have hb : ∀ z ∈ ball (0:ℂ) 1, (p:ℂ) + δ * z ∈ ball (p:ℂ) δ := fun z hz => by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    rw [mem_ball_zero_iff] at hz; nlinarith
  have hp : G p = ((G p).re : ℂ) := Complex.ext (by simp) (by simp [hR.real p (mem_ball_self hδ)])
  refine N63_6Fin.to_sym ⟨one_pos, ?_, fun z hz w hw e => ?_, fun x hx => ?_, fun z hz h => ?_, by simp only [mul_zero, add_zero]; rw [← hp, sub_self]⟩
  · exact (hR.diff.comp (by fun_prop) hb).sub_const _
  · have h2 := hi (hb z hz) (hb w hw) (sub_left_injective e)
    have h3 : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    exact mul_left_cancel₀ h3 (add_left_cancel h2)
  · have h2 : (p:ℂ) + δ * x = ((p + δ * x : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, h2]
    exact hR.real _ (h2 ▸ hb x (by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx))
  · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    refine h1 _ (hb z hz) ?_
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos hδ h

/-- **The image of a half-disk at `y₀` leaves the hull at the time `t₁`.** -/
theorem half_into (h : Flow k C b i r g S A 0 T₁ F q w l f θ X κ) (hT₁ : T₁ ≤ 1) (hF : Face A fA σ τ y₀ ρ₀ T₁) {t₃ : ℝ≥0} (ht₃ : κ (τ y₀) < t₃) :
    ∃ t₁ : ℝ≥0, κ (τ y₀) < t₁ ∧ t₁ < t₃ ∧ (t₁ : ℝ≥0∞) < X.life ∧ ∃ t ∈ Ioo 0 T₁, τ y₀ < t ∧ κ t = t₁ ∧ ∃ ρ > 0, ρ ≤ ρ₀ ∧
      ∀ z ∈ ball (y₀:ℂ) ρ, z ∈ H → fA z ∈ (f ∘ zipMap X t₁) '' H := by
  have hy₀ : |y₀ - y₀| < ρ₀ := by rw [sub_self, abs_zero]; exact hF.rho
  obtain ⟨⟨a0, a1⟩, a2⟩ := hF.time y₀ hy₀
  set t₀ := τ y₀ with ht₀
  have hlt1 : ∀ {t}, t < T₁ → t < 1 := fun h => h.trans_le hT₁
  have hX := h.ok.reg
  have hS0 : pt (fA y₀) ∉ S.trace := fun hm => by
    refine flow_free h ⟨a0, a1.le⟩ (hlt1 a1) (Or.inl ?_)
    show pt (f _) ∈ S.trace
    rw [← flow_run h ⟨a0.le, a1.le⟩ (hlt1 a1), a2]; exact hm
  -- a disk away from the stem
  obtain ⟨ρ, hρ, hρS⟩ : ∃ ρ > 0, ∀ z ∈ Hbar, dist z y₀ < ρ → pt (fA z) ∉ S.trace := by
    have h1 : ContinuousWithinAt (fun z => pt (fA z)) Hbar (y₀:ℂ) := OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hF.cont _ (real_mem y₀))
    have h2 := h1 ((N19_1Rep.trace_closed S).isOpen_compl.mem_nhds hS0)
    obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    exact ⟨ρ, hρ, fun z hz hd => h3 ⟨hd, hz⟩⟩
  set ρ' := min ρ ρ₀ with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ hF.rho
  -- a later point of the line
  have hσ2 : σ.sign * σ.sign = 1 := by cases σ <;> norm_num [Side.sign]
  have hσa : |σ.sign| = 1 := by cases σ <;> norm_num [Side.sign]
  set y₁ := y₀ - σ.sign * (ρ' / 2) with hy₁
  have hy₁0 : |y₁ - y₀| = ρ' / 2 := by
    rw [hy₁, sub_sub_cancel_left, abs_neg, abs_mul, hσa, one_mul, abs_of_pos (half_pos hρ'0)]
  have hy₁ρ : |y₁ - y₀| < ρ₀ := by rw [hy₁0]; linarith [min_le_right ρ ρ₀]
  have hσy : σ.sign * y₁ < σ.sign * y₀ := by rw [hy₁, mul_sub, ← mul_assoc, hσ2]; linarith
  have h01 : t₀ < τ y₁ := hF.anti y₁ y₀ hy₁ρ hy₀ hσy
  obtain ⟨⟨c0, c1⟩, c2⟩ := hF.time y₁ hy₁ρ
  have hκ : κ t₀ < κ (τ y₁) := h.clk.mono _ ⟨a0.le, a1.le⟩ _ ⟨c0.le, c1.le⟩ h01 (hlt1 c1)
  have hl1 : (κ (τ y₁) : ℝ≥0∞) < X.life := h.clk.lt _ ⟨c0.le, c1⟩
  -- a rational time
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn (show ((κ t₀ : ℝ≥0) : ℝ) < (min t₃ (κ (τ y₁)) : ℝ≥0) from NNReal.coe_lt_coe.2 (lt_min ht₃ hκ))
  have hq0 : 0 ≤ (q' : ℝ) := (NNReal.coe_nonneg _).trans hq1.le
  set t₁ : ℝ≥0 := (q' : ℝ).toNNReal with ht₁
  have hc₁ : (t₁ : ℝ) = q' := Real.coe_toNNReal _ hq0
  have e1 : κ t₀ < t₁ := NNReal.coe_lt_coe.1 (by rw [hc₁]; exact hq1)
  have e2 : t₁ < min t₃ (κ (τ y₁)) := NNReal.coe_lt_coe.1 (by rw [hc₁]; exact hq2)
  have e3 := e2.trans_le (min_le_right _ _)
  have hl : (t₁ : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 e3).trans hl1
  obtain ⟨R, -, hb, -⟩ := h.test.rat q' (pos_of_gt e1) hl
  set v₁ : Word := N42_1Fin.turnW k w (i.θ - l) with hv₁
  change Rst X (later X v₁ t₁) t₁ at R
  change Reg (X.reword v₁ t₁) (later X v₁ t₁) at hb
  obtain ⟨t, ht, hκt⟩ := h.clk.surj t₁ hl
  have hI : ∀ {s}, 0 ≤ s → s < T₁ → s ∈ Icc 0 T₁ := fun h h' => ⟨h, h'.le⟩
  have ht₀t : t₀ < t := h.clk.inv (hI a0.le a1) (hI ht.1 ht.2) (hlt1 a1) (by rw [hκt]; exact e1)
  have ht0 : 0 < t := a0.trans ht₀t
  refine ⟨t₁, e1, e2.trans_le (min_le_left _ _), hl, t, ⟨ht0, ht.2⟩, ht₀t, hκt, ρ', hρ'0, min_le_right _ _, ?_⟩
  have hP := h.at_ ⟨ht0, ht.2.le⟩ (hlt1 ht.2)
  rw [hκt] at hP
  have hsl := hP.slit
  -- a point of the line between, in the open half-plane
  obtain ⟨u, hu1, hu2, huH⟩ := h.test.leaves _ _ e3 hl1
  obtain ⟨s, hs, hκs⟩ := h.clk.surj u ((ENNReal.coe_lt_coe.2 hu2).trans hl1)
  have hts : t < s := h.clk.inv (hI ht.1 ht.2) (hI hs.1 hs.2) (hlt1 ht.2) (by rw [hκt, hκs]; exact hu1)
  have hs1 : s < τ y₁ := h.clk.inv (hI hs.1 hs.2) (hI c0.le c1) (hlt1 hs.2) (by rw [hκs]; exact hu2)
  have hseg : ∀ y ∈ uIcc y₀ y₁, |y - y₀| ≤ ρ' / 2 := fun y hy => by rw [← hy₁0]; exact abs_sub_left_of_mem_uIcc hy
  obtain ⟨y, hy, hys⟩ : ∃ y ∈ uIcc y₀ y₁, τ y = s := by
    have hc : ContinuousOn τ (uIcc y₀ y₁) := hF.tcont.mono fun y hy => by
      have := abs_lt.1 ((hseg y hy).trans_lt (show ρ' / 2 < ρ₀ by linarith [min_le_right ρ ρ₀]))
      constructor <;> linarith
    exact intermediate_value_uIcc hc (by rw [uIcc_of_le h01.le]; exact ⟨(ht₀t.trans hts).le, hs1.le⟩)
  have hyρ : |y - y₀| < ρ' := (hseg y hy).trans_lt (by linarith)
  have hfy : fA y = f (X.η u) := OnePoint.coe_injective (by
    have h5 := (hF.time y (hyρ.trans_le (min_le_right _ _))).2
    have h6 := flow_run h (hI hs.1 hs.2) (hlt1 hs.2)
    rw [hys] at h5; rw [hκs] at h6
    exact h5.symm.trans h6)
  -- it is in the domain at the time `t₁`
  have hadd : t₁ + (u - t₁) = u := add_tsub_cancel_of_le hu1.le
  have hzv : zipMap X t₁ ((later X v₁ t₁).η (u - t₁)) = X.η u := by rw [later_tip R, hadd]
  set v := (later X v₁ t₁).η (u - t₁) with hv
  have hvb : v ∈ Hbar := N63_6Fin.eta_bar hb _
  have ht₁0 : 0 < t₁ := pos_of_gt e1
  have hg := hX.geo ht₁0 hl.le
  have hin : ∀ {s s' : ℝ≥0}, s < u → X.η s = X.η u → False := fun hs e =>
    hs.ne (hX.inj ((ENNReal.coe_le_coe.2 (hs.trans hu2).le).trans hl1.le) ((ENNReal.coe_le_coe.2 hu2.le).trans hl1.le) e)
  have hvH : v ∈ H := by
    by_contra hn
    have hv0 : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by
      rw [Complex.ofReal_im]; exact le_antisymm (not_lt.1 hn) hvb)
    have hnt : pt (X.η u) ∉ (X.segment t₁).trace := fun hm => by
      obtain ⟨s', hs', e⟩ := (trace_eta hX ht₁0).1 hm
      exact hin (s' := 0) (hs'.2.trans_lt hu1) e
    rcases eq_or_ne v.re 0 with e0 | e0
    · rw [e0] at hv0
      have h5 := later_tip R 0
      rw [hb.gen.1.1, add_zero] at h5
      rw [hv0, Complex.ofReal_zero, h5] at hzv
      exact hin (s' := 0) hu1 hzv
    · obtain ⟨e, he⟩ := N42_1Fin.exists_side e0
      rcases hg.bd e _ he with h5 | ⟨x, -, h5⟩ <;>
        rw [show realPt v.re = pt ((v.re : ℝ) : ℂ) from rfl, ← hv0, ← pt_zip hg hvb, hzv] at h5
      · exact hnt h5
      · have h6 : 0 < (X.η u).im := huH
        rw [OnePoint.coe_injective h5, Complex.ofReal_im] at h6; exact lt_irrefl _ h6
  have hmem : fA y ∈ (f ∘ zipMap X t₁) '' H := ⟨v, hvH, by show f (zipMap X t₁ v) = _; rw [hzv, hfy]⟩
  -- the whole half-disk
  have hsub : fA '' (ball (y₀:ℂ) ρ' ∩ H) ⊆ (f ∘ zipMap X t₁) '' H := by
    refine hsl.grab ((((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _
      (hF.cont.mono fun z hz => N59_1Fin.H_sub hz.2)) (image_subset_iff.2 fun z hz => hF.up hz.2) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩ (hm | hm)
      · exact hρS z (N59_1Fin.H_sub hz.2) (lt_of_lt_of_le hz.1 (min_le_left _ _)) hm
      · refine hF.off z hz.2 ?_
        rw [N15_1.trace_part A le_rfl ht.1 (hlt1 ht.2).le] at hm
        exact image_mono (Icc_subset_Icc_right (hlt1 ht.2).le) hm
    · have h5 : Tendsto fA (𝓝[H] (y:ℂ)) (𝓝 (fA y)) := (hF.cont _ (real_mem y)).mono N59_1Fin.H_sub
      have hyb : (y:ℂ) ∈ ball (y₀:ℂ) ρ' := by
        rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hyρ
      have := N59_1Fin.neBot_real y
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((h5.eventually ((N59_1Fin.open_image hsl.plate).mem_nhds hmem)).and
        (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hyb))).and self_mem_nhdsWithin |>.exists
      exact ⟨fA z, ⟨z, ⟨hz2, hz3⟩, rfl⟩, hz1⟩
  exact fun z hz hzH => hsub ⟨z, ⟨hz, hzH⟩, rfl⟩

end IGBlueprint.Lib.N65_1Fin
