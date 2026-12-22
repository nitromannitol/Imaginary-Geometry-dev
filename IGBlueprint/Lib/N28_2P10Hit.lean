import IGBlueprint.Lib.N28_1FinClose

/-!
# Node 28.2, piece P10: a collision of the force is a contact

`N28_1FinClose` shows that a contact of the ray with its past is a collision of the force with the driver. Here the
converse: if the gap is inside at time `r` and closed at time `v`, and the ray is simple on `[r,v]`, then the ray meets
its past up to `r` during `(r,v]`. Otherwise the point of the circle at the force would stay on the boundary of the
domain up to time `v`; its backward image follows the equation of the force, so the gap could not close.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_2P10
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_1Fin

variable {W X : Angle}

/-- An access with a real value is real. -/
theorem real_of_value (hA : AllGen W) {s : ℝ≥0} {z : ℂ} (hz : 0 ≤ z.im) {c : ℝ}
    (he : radialCoverInv W s z = c) : z.im = 0 := by
  by_contra hne
  have hpos : z ∈ H := lt_of_le_of_ne hz (Ne.symm hne)
  have h := (radialCoverInv_bijOn hA.cont (hA.gen0 s)).mapsTo hpos
  change Complex.exp (Complex.I * radialCoverInv W s z) ∈ radialDomain W s at h
  rw [he, ← N23_1Fin.cis_eq_exp] at h
  exact traceSet_disjoint (hA.gen0 s) (Or.inl (cis_mem_circle c)) h

/-- A point of the circle on the boundary of the domain has a real access. -/
theorem exists_access (hA : AllGen W) {d : ℝ≥0} {c : ℝ} (hc : cis c ∈ closure (radialDomain W d)) :
    ∃ y : ℝ, radialCoverInv W d y = c := by
  have hg := hA.gen0 d
  have hK : IsCompact (closure D) := by rw [D, closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
  have h1 : closure (radialDomain W d) ⊆ radialInv W d '' closure D := by
    refine closure_minimal (fun x hx => ?_) (hK.image_of_continuousOn hg.1).isClosed
    obtain ⟨z, hz, h⟩ := hg.2.2.1.surjOn hx
    exact ⟨z, subset_closure hz, h⟩
  obtain ⟨z, hz, h2⟩ := h1 hc
  have hzc : z ∈ circle := (closure_D_cases hz).resolve_left fun h3 => by
    have h4 := hg.2.2.1.mapsTo h3
    rw [h2] at h4
    exact traceSet_disjoint hg (Or.inl (cis_mem_circle c)) h4
  obtain ⟨θ, -, rfl⟩ := exists_angle 0 hzc
  have hs := radialCoverInv_spec hA.cont hg
  have h5 := hs.2.2.2.2.2.1 (θ : ℂ) (by simp)
  rw [← N23_1Fin.cis_eq_exp, h2, N23_1Fin.cis_eq_exp] at h5
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
  have h6 : radialCoverInv W d θ = c + 2 * π * m := by
    refine mul_left_cancel₀ Complex.I_ne_zero (hm.trans ?_)
    ring
  refine ⟨θ - 2 * π * m, ?_⟩
  have h7 := hs.2.2.2.2.2.2 (θ : ℂ) (-m)
  push_cast at h7 ⊢
  rw [sub_eq_add_neg, ← mul_neg, h7, h6]
  ring

/-- **A force which starts inside and collides has made a contact.** -/
theorem contact_of_collision (hA : AllGen W) (hF : ForceEq W X) {d : ℝ≥0} (hd : 0 < d)
    (hi : InjOn (radialTip W) (Icc 0 d)) (h0 : X 0 ∈ Ioo 0 (2 * π)) (hX : X d = 0 ∨ X d = 2 * π) :
    ∃ t ∈ Ioc 0 d, radialTip W t ∈ circle := by
  by_contra! hno
  have hpi := Real.pi_pos
  have hW0 : radialCoverTip W 0 = (W 0 : ℂ) := radialCoverTip_zero hA.cont (hA.gen0 0)
  have hfree := radial_free_arc hA hd hi (α := W 0) (β := W 0) (θ₀ := W 0 + X 0) le_rfl (fun t ht hc => by
    rcases eq_or_ne t 0 with rfl | h
    · exact ⟨W 0, ⟨le_rfl, le_rfl⟩, hW0⟩
    · exact absurd hc (hno t ⟨pos_iff_ne_zero.2 h, ht⟩)) ⟨by linarith [h0.1], by linarith [h0.2]⟩
  obtain ⟨y, hy⟩ := exists_access hA hfree
  -- the backward image of this access
  let g : ℝ → ℝ := fun s => (coverStep W s.toNNReal d y).re - W s.toNNReal
  have hle : ∀ s ∈ Icc (0 : ℝ) d, s.toNNReal ≤ d := fun s hs => Real.toNNReal_le_iff_le_coe.2 hs.2
  have hval : ∀ s ∈ Icc (0 : ℝ) d, radialCoverInv W s.toNNReal (coverStep W s.toNNReal d y) = ((W 0 + X 0 : ℝ) : ℂ) :=
    fun s hs => by rw [← coverInv_step hA (hle s hs) (by simp), hy]
  have hreal : ∀ s ∈ Icc (0 : ℝ) d, (coverStep W s.toNNReal d y).im = 0 := fun s hs =>
    real_of_value hA (coverStep_im hA (by simp)) (hval s hs)
  have hcoe : ∀ s ∈ Icc (0 : ℝ) d, coverStep W s.toNNReal d y = ((coverStep W s.toNNReal d y).re : ℂ) :=
    fun s hs => Complex.ext (by simp) (by simpa using hreal s hs)
  have hgc : ContinuousOn g (Icc 0 (d : ℝ)) :=
    (continuousOn_backre hA d y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  have hne : ∀ s ∈ Ioc (0 : ℝ) d, ∀ k : ℤ, g s ≠ 2 * π * k := by
    intro s hs k h
    have hs' : s ∈ Icc (0 : ℝ) d := ⟨hs.1.le, hs.2⟩
    have h1 := hval s hs'
    rw [hcoe s hs', show (coverStep W s.toNNReal d y).re = W s.toNNReal + 2 * π * k by
      simp only [g] at h; linarith] at h1
    have h2 := (radialCoverInv_spec hA.cont (hA.gen0 s.toNNReal)).2.2.2.2.2.2 (W s.toNNReal : ℂ) k
    push_cast at h1
    rw [h2] at h1
    change radialCoverTip W s.toNNReal + 2 * π * k = _ at h1
    refine hno s.toNNReal ⟨Real.toNNReal_pos.2 hs.1, hle s hs'⟩ ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 _), show radialCoverTip W s.toNNReal =
      ((W 0 + X 0 - 2 * π * k : ℝ) : ℂ) by push_cast; linear_combination h1, ← N23_1Fin.cis_eq_exp]
    exact cis_mem_circle _
  have hdR : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have hd0 : (0 : ℝ) ∈ Icc (0 : ℝ) d := ⟨le_rfl, hdR.le⟩
  have hdd : (d : ℝ) ∈ Icc (0 : ℝ) d := ⟨hdR.le, le_rfl⟩
  have hg0 : g 0 = X 0 := by
    have h2 : coverStep W (0 : ℝ).toNNReal d y = ((W 0 + X 0 : ℝ) : ℂ) := by
      rw [← hy]; unfold coverStep; rw [Real.toNNReal_zero, N23_1Fin.shiftW_zero, tsub_zero]
    show (coverStep W (0 : ℝ).toNNReal d y).re - W (0 : ℝ).toNNReal = X 0
    rw [h2, Complex.ofReal_re, Real.toNNReal_zero, add_sub_cancel_left]
  have hin : ∀ s ∈ Icc (0 : ℝ) d, g s ∈ Ioo 0 (2 * π) := by
    intro s hs
    have hiv := intermediate_value_Icc hs.1 (hgc.mono (Icc_subset_Icc_right hs.2))
    have hiv' := intermediate_value_Icc' hs.1 (hgc.mono (Icc_subset_Icc_right hs.2))
    have key : ∀ (k : ℤ) (x : ℝ), x ∈ Icc (0 : ℝ) s → g x = 2 * π * k → g 0 ≠ 2 * π * k → False := fun k x hx h1 h2 => by
      rcases hx.1.eq_or_lt with h3 | h3
      · exact h2 (h3 ▸ h1)
      · exact hne x ⟨h3, hx.2.trans hs.2⟩ k h1
    constructor
    · by_contra! h
      obtain ⟨x, hx, he⟩ := hiv' ⟨h, by rw [hg0]; exact h0.1.le⟩
      exact key 0 x hx (by simpa using he) (by rw [hg0]; simpa using h0.1.ne')
    · by_contra! h
      obtain ⟨x, hx, he⟩ := hiv ⟨by rw [hg0]; exact h0.2.le, h⟩
      exact key 1 x hx (by simpa using he) (by rw [hg0]; simpa using h0.2.ne)
  have hXc : ContinuousOn (fun s : ℝ => X s.toNNReal) (Icc 0 (d : ℝ)) :=
    (hF.cont.comp continuous_real_toNNReal).continuousOn
  have hX0 : X (0 : ℝ).toNNReal = X 0 := by rw [Real.toNNReal_zero]
  have h1 := no_separation (f := fun s => g s - X s.toNNReal) hdR.le (hgc.sub hXc)
    (by show g 0 - _ ≤ 0; rw [hg0, hX0, sub_self]) (fun a ha hpos =>
      gap_mono_right hA hF d y ha.1 ha.2 le_rfl (fun u hu => hreal u ⟨ha.1.trans hu.1, hu.2⟩) (fun u hu =>
        ⟨by have := hpos u hu; simp only [g] at this; linarith, (hin u ⟨ha.1.trans hu.1, hu.2⟩).2⟩))
  have h2 := no_separation (f := fun s => X s.toNNReal - g s) hdR.le (hXc.sub hgc)
    (by show _ - g 0 ≤ 0; rw [hg0, hX0, sub_self]) (fun a ha hpos =>
      gap_mono_left hA hF d y ha.1 ha.2 le_rfl (fun u hu => hreal u ⟨ha.1.trans hu.1, hu.2⟩) (fun u hu =>
        ⟨(hin u ⟨ha.1.trans hu.1, hu.2⟩).1, by have := hpos u hu; simp only [g] at this; linarith⟩))
  have h3 := hin d hdd
  simp only [Real.toNNReal_coe] at h1 h2
  rcases hX with h | h <;> rw [h] at h1 h2
  · linarith [h3.1]
  · linarith [h3.2]

variable {e : PlaneRay}

/-- **A collision of the plane ray is a contact**, seen from an earlier time without collision. -/
theorem contact_of_zero (h : GoodPlane e) {r v : ℝ} (hrv : r < v) (hr : e.X r ∈ Ioo 0 (2 * π))
    (hv : e.X v = 0 ∨ e.X v = 2 * π) (hi : InjOn e.η (Icc r v)) : ∃ t ∈ Ioc r v, e.η t ∈ e.trace r := by
  have hd : ((v - r).toNNReal : ℝ) = v - r := Real.coe_toNNReal _ (sub_pos.2 hrv).le
  have hg0 : gapOf e r 0 = 2 * π - e.X r := by unfold gapOf; rw [NNReal.coe_zero, add_zero]
  have hgd : gapOf e r (v - r).toNNReal = 2 * π - e.X v := by unfold gapOf; rw [hd, add_sub_cancel]
  obtain ⟨t, ht, hc⟩ := contact_of_collision (inward_allGen h.gen r) (inward_forceEq (h.passive r))
    (Real.toNNReal_pos.2 (sub_pos.2 hrv)) (inward_tip_injOn h.gen hrv hi)
    (by rw [hg0]; constructor <;> linarith [hr.1, hr.2])
    (by rw [hgd]; rcases hv with h1 | h1 <;> rw [h1]
        · exact Or.inr (sub_zero _)
        · exact Or.inl (sub_self _))
  have h1 := NNReal.coe_pos.2 ht.1
  have h2 := NNReal.coe_le_coe.2 ht.2
  rw [hd] at h2
  exact ⟨r + t, ⟨by linarith, by linarith⟩, trace_of_tip_circle h.gen hc⟩

end IGBlueprint.Lib.N28_2P10
