import IGBlueprint.Lib.N4_1ImageReal

/-!
# Node 4.1, the law of the image: `ImageChart` gives an `RChart`
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

/-- The derivative of a map that is real on the real line is real there. -/
theorem deriv_real {F : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hF : DifferentiableOn ℂ F O)
    (hr : ∀ x : ℝ, (x : ℂ) ∈ O → (F x).im = 0) {x : ℝ} (hx : (x : ℂ) ∈ O) :
    (deriv F x).im = 0 := by
  have h1 : HasDerivAt (fun y : ℝ => F y) (deriv F x) x :=
    ((hF.differentiableAt (hO.mem_nhds hx)).hasDerivAt).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (F y).im) (deriv F x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
  have h3 : HasDerivAt (fun y : ℝ => (F y).im) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(hO.preimage Complex.continuous_ofReal).mem_nhds hx] with y hy using hr y hy
  exact h2.unique h3

/-- The facts at one time. -/
theorem slice_facts (C : ImageChart N A B l r K a b S s f) (hK : 0 < K) (hW : Continuous a.W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    a.toDrive.realDriver t ∈ seen A l r a t.toNNReal ∧
    ∀ x ∈ seen A l r a t.toNNReal, f t.toNNReal x = (gR f t x : ℂ) ∧
      HasDerivAt (gR f t) (dR f t x) x ∧ HasDerivAt (dR f t) (hR f t x) x ∧
      HasDerivAt (hR f t) (jR f t x) x ∧
      (x ≠ a.toDrive.realDriver t → vR a f t x =
        2 * dR f t (a.toDrive.realDriver t) ^ 2 / (gR f t x - gR f t (a.toDrive.realDriver t)) -
          2 * dR f t x / (x - a.toDrive.realDriver t)) ∧
      vR a f t (a.toDrive.realDriver t) = -3 * hR f t (a.toDrive.realDriver t) ∧
      (0 < t → t < S → HasDerivAt (fun u => gR f u x) (vR a f t x) t) := by
  have hτ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hw : a.toDrive.realDriver t ∈ seen A l r a t.toNNReal := driver_seen C hK hτ
  obtain ⟨O, δ, hO, -, hδ, h1, -, -, -, -, h2⟩ := chart_local C hK hW hτ
  obtain ⟨hs, hd, hi, hre⟩ := h1 _ (⟨hτ, by simpa using hδ⟩ : t.toNNReal ∈ nearT S t.toNNReal δ)
  have hwO := hs _ hw
  have hd1 : DifferentiableOn ℂ (deriv (f t.toNNReal)) O := hd.deriv hO
  have hd2 : DifferentiableOn ℂ (deriv (deriv (f t.toNNReal))) O := hd1.deriv hO
  have hne := deriv_driver_ne C hK hτ
  have hval : ∀ y : ℝ, (y : ℂ) ∈ O → f t.toNNReal y = (gR f t y : ℂ) := fun y hy =>
    Complex.ext (by simp [gR]) (by simp [hre y hy])
  have hder : ∀ y : ℝ, (y : ℂ) ∈ O → deriv (f t.toNNReal) y = (dR f t y : ℂ) := fun y hy =>
    Complex.ext (by simp [dR]) (by simp [deriv_real hO hd hre hy])
  refine ⟨hw, fun x hx => ?_⟩
  have hxO := hs x hx
  refine ⟨hval x hxO, (hd.differentiableAt (hO.mem_nhds hxO)).hasDerivAt.real_of_complex,
    (hd1.differentiableAt (hO.mem_nhds hxO)).hasDerivAt.real_of_complex,
    (hd2.differentiableAt (hO.mem_nhds hxO)).hasDerivAt.real_of_complex, fun hxw => ?_, ?_,
    fun h0 hS => ?_⟩
  · have hc : ((a.toDrive.realDriver t : ℝ) : ℂ) ≠ (x : ℂ) :=
      fun h => hxw (Complex.ofReal_injective h).symm
    have hv := chartVelocity_off (f := f t.toNNReal) hc (fun h => hc (hi hwO hxO h))
    show (chartVelocity (f t.toNNReal) (a.toDrive.realDriver t) x).re = _
    rw [hv, hval x hxO, hval _ hwO, hder x hxO, hder _ hwO]
    have : (2 * (dR f t (a.toDrive.realDriver t) : ℂ) ^ 2 /
        ((gR f t x : ℂ) - gR f t (a.toDrive.realDriver t)) -
          2 * (dR f t x : ℂ) / ((x : ℂ) - a.toDrive.realDriver t)) =
        ((2 * dR f t (a.toDrive.realDriver t) ^ 2 / (gR f t x - gR f t (a.toDrive.realDriver t)) -
          2 * dR f t x / (x - a.toDrive.realDriver t) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hO _ hwO
    show (chartVelocity (f t.toNNReal) (a.toDrive.realDriver t) (a.toDrive.realDriver t)).re = _
    rw [chartVelocity_driver (hd.mono hb) hρ hne, hR]
    simp
  · have h0' : 0 < t.toNNReal := Real.toNNReal_pos.2 h0
    have hS' : t.toNNReal < S := by rw [← NNReal.coe_lt_coe, htc]; exact hS
    have := h2 h0' hS' _ hxO
    rw [htc] at this
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t this

theorem slope_of_deriv {lo up K : ℝ} {g d : ℝ → ℝ}
    (hg : ∀ x ∈ Icc lo up, HasDerivAt g (d x) x) (hd : ∀ x ∈ Icc lo up, K⁻¹ ≤ d x ∧ d x ≤ K)
    {x y : ℝ} (hx : x ∈ Icc lo up) (hy : y ∈ Icc lo up) (hxy : x ≤ y) :
    K⁻¹ * (y - x) ≤ g y - g x ∧ g y - g x ≤ K * (y - x) := by
  have hsub : Icc x y ⊆ Icc lo up := Icc_subset_Icc hx.1 hy.2
  have hc : ContinuousOn g (Icc x y) := fun z hz => (hg z (hsub hz)).continuousAt.continuousWithinAt
  have hdf : DifferentiableOn ℝ g (interior (Icc x y)) := fun z hz =>
    (hg z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt
  have hde : ∀ z ∈ interior (Icc x y), deriv g z = d z := fun z hz =>
    (hg z (hsub (interior_subset hz))).deriv
  constructor
  · exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hc hdf
      (fun z hz => by rw [hde z hz]; exact (hd z (hsub (interior_subset hz))).1)
      x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  · exact (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hc hdf
      (fun z hz => by rw [hde z hz]; exact (hd z (hsub (interior_subset hz))).2)
      x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy

/-- An image chart with continuous drivers started at the origin. -/
structure Setup (N : Nest) (A B : Launch) (l r K : ℝ) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0)
    (f : ℝ≥0 → ℂ → ℂ) : Prop where
  chart : ImageChart N A B l r K a b S s f
  cw : Continuous a.W
  w0 : a.W 0 = 0
  cW : Continuous b.W
  W0 : b.W 0 = 0
  Al : A.wall l < 0
  Ar : 0 < A.wall r
  Bl : B.wall l < 0
  Br : 0 < B.wall r

variable (H : Setup N A B l r K a b S s f)
include H

theorem Setup.one : 1 ≤ K := one_le_K H.chart H.cw H.w0 H.Al H.Ar

theorem Setup.clock_continuous : Continuous (clockAt s S) := by
  have h : Continuous fun u : ℝ => s (min u.toNNReal S) :=
    H.chart.cont.comp_continuous (by fun_prop) fun u => mem_Iic.2 (min_le_right _ _)
  exact NNReal.continuous_coe.comp h

theorem Setup.clock_zero : clockAt s S 0 = 0 := by
  rw [clockAt_eq ⟨le_rfl, S.2⟩, Real.toNNReal_zero, H.chart.zero]; rfl

omit H in
theorem clock_last : clockAt s S S = s S := by
  rw [clockAt, Real.toNNReal_coe, min_self]

/-- Every time of the image clock is reached. -/
theorem Setup.clock_onto {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (s S)) :
    ∃ t ∈ Icc (0 : ℝ) S, clockAt s S t = u ∧ s t.toNNReal = u.toNNReal := by
  have h := intermediate_value_Icc (NNReal.coe_nonneg S) H.clock_continuous.continuousOn
  rw [H.clock_zero, clock_last] at h
  obtain ⟨t, ht, he⟩ := h hu
  refine ⟨t, ht, he, ?_⟩
  rw [clockAt_eq ht] at he
  rw [← he, Real.toNNReal_coe]

theorem Setup.bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    ∀ x ∈ seen A l r a t.toNNReal, K⁻¹ ≤ dR f t x ∧ dR f t x ≤ K ∧ |hR f t x| ≤ K ∧
      |jR f t x| ≤ K ∧ |x| ≤ K := by
  intro x hx
  have hτ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  obtain ⟨h1, h2, h3, h4⟩ := H.chart.bound _ hτ x hx
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h3 h4
  exact ⟨h1, h2, (Complex.abs_re_le_norm _).trans h3, (Complex.abs_re_le_norm _).trans h4,
    H.chart.size.2 _ hτ x hx⟩

theorem Setup.slope {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) {x y : ℝ} (hx : x ∈ seen A l r a t.toNNReal)
    (hy : y ∈ seen A l r a t.toNNReal) (hxy : x ≤ y) :
    K⁻¹ * (y - x) ≤ gR f t y - gR f t x ∧ gR f t y - gR f t x ≤ K * (y - x) :=
  slope_of_deriv (fun x hx => ((slice_facts H.chart (by linarith [H.one]) H.cw ht).2 x hx).2.1)
    (fun x hx => ⟨(H.bounds ht x hx).1, (H.bounds ht x hx).2.1⟩) hx hy hxy

theorem Setup.driver {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    gR f t (a.toDrive.realDriver t) = b.toDrive.realDriver (clockAt s S t) := by
  have hτ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  show (f t.toNNReal (a.W t.toNNReal)).re = b.W (clockAt s S t).toNNReal
  rw [H.chart.driver _ hτ, clockAt_eq ht, Real.toNNReal_coe, Complex.ofReal_re]

theorem Setup.ends {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    gR f t (flow a t.toNNReal (A.wall l)).re = (flow b (s t.toNNReal) (B.wall l)).re ∧
    gR f t (flow a t.toNNReal (A.wall r)).re = (flow b (s t.toNNReal) (B.wall r)).re := by
  have hτ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  have h1 := (end_facts H.cw H.w0 H.Al.ne (H.chart.ends l (Or.inl rfl)).1).1 _ hτ
  have h2 := (end_facts H.cw H.w0 H.Ar.ne' (H.chart.ends r (Or.inr rfl)).1).1 _ hτ
  constructor
  · show (f t.toNNReal ((flow a t.toNNReal (A.wall l)).re : ℂ)).re = _
    rw [← h1, (H.chart.ends l (Or.inl rfl)).2.2 _ hτ]
  · show (f t.toNNReal ((flow a t.toNNReal (A.wall r)).re : ℂ)).re = _
    rw [← h2, (H.chart.ends r (Or.inr rfl)).2.2 _ hτ]

/-- The images of the ends stay away from the image driver. -/
theorem Setup.image_gap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (s S)) :
    K⁻¹ * K⁻¹ ≤ b.toDrive.realDriver u - (flow b u.toNNReal (B.wall l)).re ∧
      K⁻¹ * K⁻¹ ≤ (flow b u.toNNReal (B.wall r)).re - b.toDrive.realDriver u := by
  have hK0 : 0 < K := by linarith [H.one]
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  obtain ⟨t, ht, he', he⟩ := H.clock_onto hu
  have hτ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  have hw := (slice_facts H.chart hK0 H.cw ht).1
  have hgap := H.chart.gap _ hτ
  have hle : (flow a t.toNNReal (A.wall l)).re ≤ (flow a t.toNNReal (A.wall r)).re :=
    hw.1.trans hw.2
  have h1 := (H.slope ht (left_mem_Icc.2 hle) hw hw.1).1
  have h2 := (H.slope ht hw (right_mem_Icc.2 hle) hw.2).1
  have he1 := H.ends ht
  rw [he] at he1
  rw [H.driver ht, he', he1.1] at h1
  rw [H.driver ht, he', he1.2] at h2
  exact ⟨(mul_le_mul_of_nonneg_left hgap.1 hKi.le).trans h1,
    (mul_le_mul_of_nonneg_left hgap.2 hKi.le).trans h2⟩

theorem Setup.speed_cont :
    ContinuousOn (fun t => dR f t (a.toDrive.realDriver t)) (Icc (0 : ℝ) S) := by
  have hK0 : 0 < K := by linarith [H.one]
  have h := contOn_seen (G := fun t => deriv (f t)) (S := S) (A := A) (l := l) (r := r) (a := a)
    fun t₀ ht₀ => by
      obtain ⟨O, δ, hO, -, hδ, h1, -, h2, -⟩ := chart_local H.chart hK0 H.cw ht₀
      exact ⟨O, δ, hO, hδ, (h1 t₀ ⟨ht₀, by simpa using hδ⟩).1, h2⟩
  have hw : Continuous a.toDrive.realDriver := H.cw.comp continuous_real_toNNReal
  exact h.comp (continuous_id.prodMk hw).continuousOn fun t ht =>
    ⟨ht, (slice_facts H.chart hK0 H.cw ht).1⟩

theorem Setup.clock_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    clockAt s S t = ∫ u in (0 : ℝ)..t, dR f u (a.toDrive.realDriver u) ^ 2 := by
  have hτ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  have h := H.chart.clock _ hτ
  rw [clockAt_eq ht, h, Real.coe_toNNReal _ ht.1]
  rfl

theorem Setup.clock_deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) S) :
    HasDerivAt (clockAt s S) (dR f t (a.toDrive.realDriver t) ^ 2) t :=
  hasDerivAt_prim (φ := fun t => dR f t (a.toDrive.realDriver t) ^ 2) (T := S) (c := 0)
    (H.speed_cont.pow 2) (fun t ht => by rw [H.clock_eq ht, zero_add]) ht

theorem Setup.clock_le : (s S : ℝ) ≤ K ^ 3 := by
  have hK0 : 0 < K := by linarith [H.one]
  have hSS : (S : ℝ) ∈ Icc (0 : ℝ) S := ⟨S.2, le_rfl⟩
  have h := H.clock_eq hSS
  rw [clock_last] at h
  have h1 : ‖∫ u in (0 : ℝ)..S, dR f u (a.toDrive.realDriver u) ^ 2‖ ≤ K ^ 2 * |(S : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le S.coe_nonneg] at hu
    have hu' : u ∈ Icc (0 : ℝ) S := ⟨hu.1.le, hu.2⟩
    have h2 := H.bounds hu' _ (slice_facts H.chart hK0 H.cw hu').1
    have h3 : 0 < K⁻¹ := inv_pos.2 hK0
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h3.le.trans h2.1) h2.2.1 2
  rw [← h, sub_zero, abs_of_nonneg S.coe_nonneg, Real.norm_eq_abs] at h1
  calc (s S : ℝ) ≤ K ^ 2 * S := (le_abs_self _).trans h1
    _ ≤ K ^ 2 * K := mul_le_mul_of_nonneg_left H.chart.size.1 (by positivity)
    _ = K ^ 3 := by ring

end IGBlueprint.Lib.N4_1Image
