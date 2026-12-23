import IGBlueprint.Lib.N23_1FinExclude

/-!
# Node 64.7: the label of a boundary point

`label`: let `V = W + X` be the force of a radial path. At each time `t` a real point between `V t - 2π` and `V t` is an access to the lifted path
up to `t`, or to the real segment between `V 0 - 2π` and `V 0`; with no translate by a full turn. The proof follows the point backward in time: its
distance to the nearer end of the interval can only grow, so the first visit of the driver is a visit of the right copy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin RadSew

/-- Going backward from `t`: `D` does not drop below `D t` as long as all conditions hold, and `J = 0` persists. -/
theorem back_track {t : ℝ} (ht : 0 ≤ t) {J D N : ℝ → ℝ} (hJ : ContinuousOn J (Icc 0 t)) (hD : ContinuousOn D (Icc 0 t)) (hN : ContinuousOn N (Icc 0 t))
    (j0 : J t = 0) (d0 : 0 < D t) (n0 : 0 < N t) (hm : ∀ a ∈ Icc 0 t, (∀ u ∈ Icc a t, J u = 0 ∧ 0 < D u ∧ 0 < N u) → D t ≤ D a)
    (he : ∀ a ∈ Ioc 0 t, J a = 0 → 0 < D a → 0 < N a → ∀ᶠ u in 𝓝[Iic a] a, J u = 0) :
    ∃ a ∈ Icc 0 t, J a = 0 ∧ 0 < D a ∧ (N a = 0 ∨ a = 0 ∧ 0 < N a) := by
  let P : ℝ → Prop := fun u => J u = 0 ∧ 0 < D u ∧ 0 < N u
  let S : Set ℝ := {a ∈ Icc 0 t | ∀ u ∈ Icc a t, P u}
  have htS : t ∈ S := ⟨⟨ht, le_rfl⟩, fun u hu => by rw [le_antisymm hu.2 hu.1]; exact ⟨j0, d0, n0⟩⟩
  have hb : BddBelow S := ⟨0, fun a ha => ha.1.1⟩
  set c := sInf S with hc
  have hct : c ≤ t := csInf_le hb htS
  have hc0 : 0 ≤ c := le_csInf ⟨t, htS⟩ fun a ha => ha.1.1
  have hcI : c ∈ Icc 0 t := ⟨hc0, hct⟩
  have hIoc : ∀ u ∈ Ioc c t, u ∈ S := fun u hu => by
    obtain ⟨a, ha, hau⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hu.1
    exact ⟨⟨hc0.trans hu.1.le, hu.2⟩, fun v hv => ha.2 v ⟨hau.le.trans hv.1, hv.2⟩⟩
  have hlim : J c = 0 ∧ D t ≤ D c ∧ 0 ≤ N c := by
    rcases hct.eq_or_lt with h | h
    · rw [h]; exact ⟨j0, le_rfl, n0.le⟩
    have hne : (𝓝[Ioc c t] c).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT h]; infer_instance
    have hs : Ioc c t ⊆ Icc 0 t := fun u hu => ⟨hc0.trans hu.1.le, hu.2⟩
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique ((hJ c hcI).mono_left (nhdsWithin_mono _ hs)) (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu using (((hIoc u hu).2 u ⟨le_rfl, hu.2⟩).1).symm))
    · exact ge_of_tendsto ((hD c hcI).mono_left (nhdsWithin_mono _ hs)) (by
        filter_upwards [self_mem_nhdsWithin] with u hu using hm u (hs hu) (hIoc u hu).2)
    · exact ge_of_tendsto ((hN c hcI).mono_left (nhdsWithin_mono _ hs)) (by
        filter_upwards [self_mem_nhdsWithin] with u hu using ((hIoc u hu).2 u ⟨le_rfl, hu.2⟩).2.2.le)
  obtain ⟨h1, h2, h3⟩ := hlim
  have h2' := d0.trans_le h2
  rcases h3.eq_or_lt with h | h
  · exact ⟨c, hcI, h1, h2', Or.inl h.symm⟩
  rcases hc0.eq_or_lt with h0 | h0
  · exact ⟨c, hcI, h1, h2', Or.inr ⟨h0.symm, h⟩⟩
  exfalso
  have hsub : 𝓝[Icc 0 c] c ≤ 𝓝[Icc 0 t] c := nhdsWithin_mono _ (Icc_subset_Icc_right hct)
  have hsub' : 𝓝[Icc 0 c] c ≤ 𝓝[Iic c] c := nhdsWithin_mono _ fun u hu => hu.2
  have hev : ∀ᶠ u in 𝓝[Icc 0 c] c, P u := by
    filter_upwards [hsub' (he c ⟨h0, hct⟩ h1 h2' h), hsub ((hD c hcI).eventually (lt_mem_nhds h2')), hsub ((hN c hcI).eventually (lt_mem_nhds h))]
      with u a1 a2 a3 using ⟨a1, a2, a3⟩
  rw [nhdsWithin_Icc_eq_nhdsLE h0] at hev
  obtain ⟨l, hl, hlP⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h0).1 hev
  obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hl h0)
  have hmS : m ∈ S := by
    refine ⟨⟨(le_max_right _ _).trans hm1.le, hm2.le.trans hct⟩, fun u hu => ?_⟩
    rcases le_or_gt u c with h4 | h4
    · exact hlP ⟨(le_max_left _ _).trans_lt (hm1.trans_le hu.1), h4⟩
    · exact (hIoc u ⟨h4, hu.2⟩).2 u ⟨le_rfl, hu.2⟩
  exact absurd (csInf_le hb hmS) (not_le.2 hm2)

variable {W X : Angle}

theorem continuousOn_backim (hA : AllGen W) (T : ℝ≥0) (y : ℝ) {a b : ℝ} (hbT : b ≤ T) :
    ContinuousOn (fun u : ℝ => (coverStep W u.toNNReal T y).im) (Icc a b) :=
  Complex.continuous_im.comp_continuousOn ((continuousOn_coverStep hA T (z := (y : ℂ)) (by simp)).comp
    continuous_real_toNNReal.continuousOn fun _ hu => Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hbT))

/-- A real image off the driver stays real for a while. -/
theorem real_ext (hA : AllGen W) (T : ℝ≥0) (y : ℝ) {a : ℝ} (ha : a ∈ Ioc 0 (T : ℝ)) (h1 : (coverStep W a.toNNReal T y).im = 0)
    (h2 : (coverStep W a.toNNReal T y).re - W a.toNNReal ∈ Ioo 0 (2 * π)) : ∀ᶠ u in 𝓝[Iic a] a, (coverStep W u.toNNReal T y).im = 0 := by
  have ha' : (a.toNNReal : ℝ) = a := Real.coe_toNNReal _ ha.1.le
  have haT : a.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ha.2
  obtain ⟨Θ, -, -, h3⟩ := coverStep_back hA (Real.toNNReal_pos.2 ha.1) (c := (coverStep W a.toNNReal T y).re)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1]) (by linarith [h2.2])).ne'
  rw [ha'] at h3
  filter_upwards [h3, self_mem_nhdsWithin] with u hu hua
  rw [coverStep_comp hA (Real.toNNReal_le_toNNReal hua) haT (by simp)]
  rw [show coverStep W a.toNNReal T y = ((coverStep W a.toNNReal T y).re : ℂ) from Complex.ext (by simp) (by simpa using h1), hu]
  simp

theorem step_self (hA : AllGen W) (T : ℝ≥0) (y : ℝ) : coverStep W T T y = y := coverStep_self hA T (by simp)

/-- The value of the image at the time `a`. -/
theorem value_at (hA : AllGen W) {T : ℝ≥0} {y a : ℝ} (ha : a ≤ T) (h1 : (coverStep W a.toNNReal T y).im = 0) :
    radialCoverInv W T y = radialCoverInv W a.toNNReal ((coverStep W a.toNNReal T y).re : ℂ) := by
  rw [coverInv_step hA (Real.toNNReal_le_iff_le_coe.2 ha) (by simp)]
  congr 1
  exact Complex.ext (by simp) (by simpa using h1)

theorem value_zero (hA : AllGen W) (z : ℝ) : radialCoverInv W 0 z = z := by
  have h := coverStep_self hA 0 (z := (z : ℂ)) (by simp)
  rwa [coverStep, N23_1Fin.shiftW_zero, tsub_self] at h

/-- **A point between the driver and the force.** -/
theorem label_left (hA : AllGen W) (hF : ForceEq W X) {t : ℝ≥0} {y : ℝ} (h1 : W t < y) (h2 : y < W t + X t) :
    (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u) ∨ ∃ x : ℝ, W 0 < x ∧ x < W 0 + X 0 ∧ radialCoverInv W t y = x := by
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  have hp := continuousOn_backre hA t y (a := 0) (b := t) le_rfl
  have et := step_self hA t y
  obtain ⟨a, ha, a1, a2, a3⟩ := back_track (t := t) t.2 (J := fun u => (coverStep W u.toNNReal t y).im)
    (D := fun u => X u.toNNReal - ((coverStep W u.toNNReal t y).re - W u.toNNReal)) (N := fun u => (coverStep W u.toNNReal t y).re - W u.toNNReal)
    (continuousOn_backim hA t y le_rfl) (hXc.continuousOn.sub (hp.sub hWc.continuousOn)) (hp.sub hWc.continuousOn)
    (by simp only [Real.toNNReal_coe, et, Complex.ofReal_im]) (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith) (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith)
    (fun a ha h => gap_mono_left hA hF t y ha.1 ha.2 le_rfl (fun u hu => (h u hu).1) fun u hu => ⟨(h u hu).2.2, by linarith [(h u hu).2.1]⟩)
    (fun a ha b1 b2 b3 => real_ext hA t y ha b1 ⟨b3, by linarith [(hF.mem a.toNNReal).2]⟩)
  have hv := value_at hA ha.2 a1
  rcases a3 with a3 | ⟨rfl, a3⟩
  · refine Or.inl ⟨a.toNNReal, Real.toNNReal_le_iff_le_coe.2 ha.2, ?_⟩
    rw [hv, sub_eq_zero.1 a3]; rfl
  · rw [Real.toNNReal_zero] at hv a2 a3
    refine Or.inr ⟨(coverStep W 0 t y).re, by linarith, by linarith, ?_⟩
    rw [hv, value_zero hA]

/-- **A point beyond the force.** -/
theorem label_right (hA : AllGen W) (hF : ForceEq W X) {t : ℝ≥0} {y : ℝ} (h1 : W t + X t < y) (h2 : y < W t + 2 * π) :
    (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u + 2 * π) ∨ ∃ x : ℝ, W 0 + X 0 < x ∧ x < W 0 + 2 * π ∧ radialCoverInv W t y = x := by
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  have hp := continuousOn_backre hA t y (a := 0) (b := t) le_rfl
  have et := step_self hA t y
  obtain ⟨a, ha, a1, a2, a3⟩ := back_track (t := t) t.2 (J := fun u => (coverStep W u.toNNReal t y).im)
    (D := fun u => (coverStep W u.toNNReal t y).re - W u.toNNReal - X u.toNNReal) (N := fun u => 2 * π - ((coverStep W u.toNNReal t y).re - W u.toNNReal))
    (continuousOn_backim hA t y le_rfl) ((hp.sub hWc.continuousOn).sub hXc.continuousOn) (continuousOn_const.sub (hp.sub hWc.continuousOn))
    (by simp only [Real.toNNReal_coe, et, Complex.ofReal_im]) (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith) (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; linarith)
    (fun a ha h => gap_mono_right hA hF t y ha.1 ha.2 le_rfl (fun u hu => (h u hu).1) fun u hu => ⟨by linarith [(h u hu).2.1], by linarith [(h u hu).2.2]⟩)
    (fun a ha b1 b2 b3 => real_ext hA t y ha b1 ⟨by linarith [(hF.mem a.toNNReal).1], by linarith⟩)
  have hv := value_at hA ha.2 a1
  rcases a3 with a3 | ⟨rfl, a3⟩
  · refine Or.inl ⟨a.toNNReal, Real.toNNReal_le_iff_le_coe.2 ha.2, ?_⟩
    have h3 := (radialCoverInv_spec hA.cont (hA.gen0 a.toNNReal)).2.2.2.2.2.2 (W a.toNNReal : ℂ) 1
    rw [hv, show (coverStep W a.toNNReal t y).re = W a.toNNReal + 2 * π by linarith]
    push_cast at h3 ⊢
    rw [mul_one] at h3
    exact h3
  · rw [Real.toNNReal_zero] at hv a2 a3
    refine Or.inr ⟨(coverStep W 0 t y).re, by linarith, by linarith, ?_⟩
    rw [hv, value_zero hA]

/-- **The label of a boundary point.** -/
theorem label (hA : AllGen W) (hF : ForceEq W X) {t : ℝ≥0} {y : ℝ} (h1 : W t + X t - 2 * π < y) (h2 : y < W t + X t) :
    (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u) ∨
      ∃ x : ℝ, x ∈ Icc (W 0 + X 0 - 2 * π) (W 0 + X 0) ∧ radialCoverInv W t y = x := by
  have hX := hF.mem 0
  rcases lt_trichotomy y (W t) with h | h | h
  · have hd := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2 (y : ℂ) 1
    have hy : (((y + 2 * π : ℝ)) : ℂ) = (y : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
    rw [← hy] at hd
    rcases label_right hA hF (y := y + 2 * π) (by linarith) (by linarith) with ⟨u, hu, e⟩ | ⟨x, x1, x2, e⟩
    · refine Or.inl ⟨u, hu, ?_⟩
      rw [hd] at e; push_cast at e; linear_combination e
    · refine Or.inr ⟨x - 2 * π, ⟨by linarith, by linarith [hX.1]⟩, ?_⟩
      rw [hd] at e; push_cast at e ⊢; linear_combination e
  · exact Or.inl ⟨t, le_rfl, by rw [h]; rfl⟩
  · rcases label_left hA hF h h2 with h3 | ⟨x, x1, x2, e⟩
    · exact Or.inl h3
    · exact Or.inr ⟨x, ⟨by linarith [hX.2], x2.le⟩, e⟩

end IGBlueprint.Lib.N64_7Fin
