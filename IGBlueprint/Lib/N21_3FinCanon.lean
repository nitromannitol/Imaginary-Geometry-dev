import IGBlueprint.Lib.N21_3FinPath
import IGBlueprint.Lib.N21_3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: a canonical separator is the passive one

`passiveTo` prescribes the separator at a collision only through the image of the old boundary.
Compared with a separator `Y` solving the passive equation from every cut, the difference
contracts, also across collisions, hence it vanishes. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 GapPath GapContraction

/-- The passive equation on a window. -/
def WP (U Z : ℝ → ℝ) (s t : ℝ) : Prop :=
  IntervalIntegrable (fun u => Real.cot (Z u / 2)) volume s t ∧
  (∀ᵐ u ∂volume, u ∈ Icc s t → Z u ∈ Ioo 0 (2 * π)) ∧
  ∀ u ∈ Icc s t, Z u = Z s - (U u - U s) + ∫ v in s..u, Real.cot (Z v / 2)

/-- An absolutely continuous difference with contracting drift decays. -/
theorem decay {D f : ℝ → ℝ} {u t : ℝ} (hut : u ≤ t) (hf : IntervalIntegrable f volume u t)
    (hD : ∀ v ∈ Icc u t, D v = D u + ∫ r in u..v, f r)
    (hs : ∀ᵐ v ∂volume, v ∈ Icc u t → f v ≤ -(D v) / 2) :
    Real.exp (t / 2) * D t ≤ Real.exp (u / 2) * D u := by
  let D' : ℝ → ℝ := fun v => D u + ∫ r in u..v, f r
  have h0 : u ∈ uIcc u t := left_mem_uIcc
  have hA : AbsolutelyContinuousOnInterval D' u t :=
    ((LipschitzWith.const (D u)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hexp : AbsolutelyContinuousOnInterval (fun v : ℝ => Real.exp (v / 2)) u t :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).contDiffOn)
  have hE := (hexp.mul hA).integral_deriv_eq_sub
  have hneg : ∀ᵐ v ∂volume.restrict (Icc u t),
      deriv ((fun v : ℝ => Real.exp (v / 2)) * D') v ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hs, hf.ae_hasDerivAt_integral] with v hv hd hvI
    have hd1 : HasDerivAt D' (f v) v :=
      (hd (by rwa [uIcc_of_le hut]) u h0).const_add (D u)
    have hd2 : HasDerivAt (fun v : ℝ => Real.exp (v / 2)) (Real.exp (v / 2) * (1 / 2)) v :=
      ((hasDerivAt_id v).div_const 2).exp
    rw [(hd2.mul hd1).deriv]
    have h1 := hv hvI
    have h2 : D' v = D v := (hD v hvI).symm
    rw [h2]
    have h3 := Real.exp_pos (v / 2)
    nlinarith
  have hint : ∫ v in u..t, deriv ((fun v : ℝ => Real.exp (v / 2)) * D') v ≤ 0 := by
    rw [intervalIntegral.integral_of_le hut]
    refine integral_nonpos_of_ae ?_
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hneg
  rw [hE] at hint
  simp only [Pi.mul_apply] at hint
  have e1 : D' t = D t := (hD t ⟨hut, le_rfl⟩).symm
  have e2 : D' u = D u := by simp [D']
  rw [e1, e2] at hint
  linarith

/-- One-sided comparison on a window. -/
theorem WP.le {U Y Z : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hZ : WP U Z s t) (hY : WP U Y s t)
    (hZc : ContinuousOn Z (Icc s t)) (hYc : ContinuousOn Y (Icc s t)) :
    Real.exp (t / 2) * (Z t - Y t) ≤ max 0 (Real.exp (s / 2) * (Z s - Y s)) := by
  -- decay from any time after which the difference is nonnegative
  have key : ∀ u ∈ Icc s t, (∀ v ∈ Ioc u t, 0 < Z v - Y v) →
      Real.exp (t / 2) * (Z t - Y t) ≤ Real.exp (u / 2) * (Z u - Y u) := by
    intro u hu hpos
    have hsub : uIcc u t ⊆ uIcc s t := by
      rw [uIcc_of_le hu.2, uIcc_of_le hst]; exact Icc_subset_Icc hu.1 le_rfl
    have hsu : uIcc s u ⊆ uIcc s t := by
      rw [uIcc_of_le hu.1, uIcc_of_le hst]; exact Icc_subset_Icc le_rfl hu.2
    have hIZ := hZ.1.mono_set hsub
    have hIY := hY.1.mono_set hsub
    refine decay (D := fun v => Z v - Y v)
      (f := fun v => Real.cot (Z v / 2) - Real.cot (Y v / 2)) hu.2 (hIZ.sub hIY) ?_ ?_
    · intro v hv
      have hv' : v ∈ Icc s t := ⟨hu.1.trans hv.1, hv.2⟩
      have huv : uIcc u v ⊆ uIcc u t := by
        rw [uIcc_of_le hv.1, uIcc_of_le hu.2]; exact Icc_subset_Icc le_rfl hv.2
      have a1 := hZ.2.2 v hv'
      have a2 := hZ.2.2 u hu
      have b1 := hY.2.2 v hv'
      have b2 := hY.2.2 u hu
      have c1 := intervalIntegral.integral_add_adjacent_intervals (hZ.1.mono_set hsu)
        (hIZ.mono_set huv)
      have c2 := intervalIntegral.integral_add_adjacent_intervals (hY.1.mono_set hsu)
        (hIY.mono_set huv)
      rw [intervalIntegral.integral_sub (hIZ.mono_set huv) (hIY.mono_set huv)]
      linarith
    · have hne : ∀ᵐ v ∂volume, v ≠ u := by simp [ae_iff]
      filter_upwards [hZ.2.1, hY.2.1, hne] with v h1 h2 h3 hv
      have hv' : v ∈ Icc s t := ⟨hu.1.trans hv.1, hv.2⟩
      have hp := hpos v ⟨lt_of_le_of_ne hv.1 (Ne.symm h3), hv.2⟩
      have h4 := antitoneOn_cot_half (h2 hv') (h1 hv') (by linarith : Y v ≤ Z v)
      simp only at h4 ⊢
      linarith
  by_cases hall : ∀ v ∈ Ioc s t, 0 < Z v - Y v
  · exact (key s ⟨le_rfl, hst⟩ hall).trans (le_max_right _ _)
  push Not at hall
  obtain ⟨v0, hv0, hv0'⟩ := hall
  have hc : ContinuousOn (fun v => Z v - Y v) (Icc s t) := hZc.sub hYc
  have hcl : IsClosed (Icc s t ∩ (fun v => Z v - Y v) ⁻¹' Iic 0) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hK : IsCompact (Icc s t ∩ (fun v => Z v - Y v) ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨u, hu, hmax⟩ := hK.exists_isGreatest ⟨v0, Ioc_subset_Icc_self hv0, hv0'⟩
  have h := key u hu.1 fun v hv => by
    by_contra hh
    have := hmax ⟨⟨hu.1.1.trans hv.1.le, hv.2⟩, not_lt.1 hh⟩
    exact absurd hv.1 (not_lt.2 this)
  refine (h.trans ?_).trans (le_max_left _ _)
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hu.2

/-- Passivity from a cut gives the window equation. -/
theorem WP_of_passive {U X : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (h : PassiveFrom U X s) :
    WP U X s t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := passive_window h (sub_nonneg.2 hst)
  refine ⟨?_, ?_, ?_⟩
  · have h6 := h3.comp_sub_right s
    simpa using h6
  · have h6 := (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae h4
    filter_upwards [h6] with u hu huI
    have h7 := hu ⟨sub_nonneg.2 huI.1, sub_le_sub_right huI.2 s⟩
    rwa [add_sub_cancel] at h7
  · intro u hu
    have h6 := h5 (u - s) ⟨sub_nonneg.2 hu.1, sub_le_sub_right hu.2 s⟩
    rw [add_sub_cancel, intervalIntegral.integral_comp_add_left (fun v => Real.cot (X v / 2)),
      add_zero, add_sub_cancel] at h6
    linarith

/-- The reflected path solves the reflected equation. -/
theorem WP.reflect {U Z : ℝ → ℝ} {s t : ℝ} (h : WP U Z s t) :
    WP (fun u => -U u) (fun u => 2 * π - Z u) s t := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : ∀ u, Real.cot ((2 * π - Z u) / 2) = -Real.cot (Z u / 2) := fun u => cot_two_pi_sub _
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · simp only [e]; exact h1.neg
  · filter_upwards [h2] with u hu huI
    have := hu huI
    constructor <;> linarith [this.1, this.2]
  · simp only [e]
    rw [intervalIntegral.integral_neg]
    linarith [h3 u hu]

/-- An old point is a solution on its window (in the coordinate of the separator). -/
theorem WP_of_old {e : PlaneRay} (hU : Continuous e.U) {s t x y : ℝ} (hst : s ≤ t)
    (h : e.oldPoint s t x y) : ∃ Z : ℝ → ℝ, WP e.U Z s t ∧ ContinuousOn Z (Icc s t) ∧
      Z s = 2 * π - x ∧ Z t = 2 * π - y ∧ 0 < x ∧ y ≤ 2 * π := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have hgc : ContinuousOn g (Icc s t) := fun u hu => (h3 u hu).2.continuousWithinAt
  have hs := (h3 s ⟨le_rfl, hst⟩).1
  have ht := (h3 t ⟨hst, le_rfl⟩).1
  rw [fullTurn_eq] at hs ht
  have hW : WP (fun u => -e.U u) (fun u => g u + e.U u) s t := by
    have hc : ContinuousOn (fun u => g u + e.U u) (Icc s t) := hgc.add hU.continuousOn
    have hcot : ContinuousOn (fun u => Real.cot ((g u + e.U u) / 2)) (Icc s t) := by
      have hs' : ∀ u ∈ Icc s t, Real.sin ((g u + e.U u) / 2) ≠ 0 := fun u hu => by
        have := (h3 u hu).1
        rw [fullTurn_eq] at this
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [this.1]) (by linarith [this.2])).ne'
      simp only [Real.cot_eq_cos_div_sin]
      exact ContinuousOn.div (Real.continuous_cos.comp_continuousOn (hc.div_const 2))
        (Real.continuous_sin.comp_continuousOn (hc.div_const 2)) hs'
    refine ⟨hcot.intervalIntegrable_of_Icc hst, Eventually.of_forall fun u hu => (h3 u hu).1,
      fun u hu => ?_⟩
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
      (hgc.mono (Icc_subset_Icc le_rfl hu.2)) (fun v hv => (h3 v ⟨hv.1.le, hv.2.le.trans hu.2⟩).2.hasDerivAt
        (Icc_mem_nhds hv.1 (hv.2.trans_le hu.2)))
      ((hcot.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1)
    rw [h4]; ring
  have hW' := hW.reflect
  simp only [neg_neg] at hW'
  refine ⟨_, hW', continuousOn_const.sub (hgc.add hU.continuousOn), ?_, ?_, ?_, ?_⟩
  · simp only [h1]
  · simp only [h2]
  · rw [← h1]; exact hs.1
  · rw [← h2]; exact ht.2.le

/-- Reflection of the angles. -/
def refl (e : PlaneRay) : PlaneRay := ⟨fun t => -e.U t, fun t => fullTurn - e.X t, e.η⟩

theorem oldPoint_refl {e : PlaneRay} {s t x y : ℝ} :
    (refl e).oldPoint s t x y ↔ e.oldPoint s t (fullTurn - x) (fullTurn - y) := by
  have aux : ∀ {U U' : ℝ → ℝ} (_ : ∀ u, U' u = -U u) {x y : ℝ},
      (∃ g : ℝ → ℝ, g s + U s = x ∧ g t + U t = y ∧ ∀ u ∈ Icc s t, g u + U u ∈ Ioo 0 fullTurn ∧
        HasDerivWithinAt g (Real.cot ((g u + U u) / 2)) (Icc s t) u) →
      ∃ g : ℝ → ℝ, g s + U' s = fullTurn - x ∧ g t + U' t = fullTurn - y ∧
        ∀ u ∈ Icc s t, g u + U' u ∈ Ioo 0 fullTurn ∧
          HasDerivWithinAt g (Real.cot ((g u + U' u) / 2)) (Icc s t) u := by
    rintro U U' hU' x y ⟨g, h1, h2, h3⟩
    refine ⟨fun u => fullTurn - g u, ?_, ?_, fun u hu => ⟨?_, ?_⟩⟩
    · simp only [hU']; linarith
    · simp only [hU']; linarith
    · have := (h3 u hu).1
      simp only [hU']
      constructor <;> linarith [this.1, this.2]
    · have h4 := (h3 u hu).2.const_sub fullTurn
      have h5 : -Real.cot ((g u + U u) / 2) = Real.cot ((fullTurn - g u + U' u) / 2) := by
        rw [hU', show fullTurn - g u + -U u = 2 * π - (g u + U u) by rw [fullTurn_eq]; ring,
          cot_two_pi_sub]
      rwa [h5] at h4
  constructor
  · intro h
    exact aux (U := (refl e).U) (U' := e.U) (fun u => by simp [refl]) h
  · intro h
    have := aux (U := e.U) (U' := (refl e).U) (fun u => rfl) h
    simpa [PlaneRay.oldPoint] using this

theorem cut_refl (e : PlaneRay) (s : ℝ) : (refl e).cut s = fullTurn - e.cut s := by
  simp [refl, PlaneRay.cut]

/-- Passivity is invariant under reflection. -/
theorem passiveTo_refl {e : PlaneRay} {T : ℝ} (h : e.passiveTo T) : (refl e).passiveTo T := by
  refine ⟨fun s t hst htT x y hxy => ?_, fun s t hst htT => ?_⟩
  · have h1 := h.1 s t hst htT _ _ (oldPoint_refl.1 hxy)
    rw [cut_refl, cut_refl]
    exact ⟨fun hx => by linarith [h1.2 (by linarith)], fun hx => by linarith [h1.1 (by linarith)]⟩
  · intro S hS
    have h1 := h.2 s t hst htT
    set S' := {y | ∃ x, e.oldPoint s t x y} with hS'
    have hSS : S = (fun y => fullTurn - y) '' S' := by
      ext y
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨fullTurn - y, ⟨fullTurn - x, oldPoint_refl.1 hx⟩, by ring⟩
      · rintro ⟨y', ⟨x, hx⟩, rfl⟩
        exact ⟨fullTurn - x, oldPoint_refl.2 (by simpa using hx)⟩
    have hne : S'.Nonempty := by rw [hSS] at hS; exact hS.of_image
    obtain ⟨h2, h3⟩ := h1 hne
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hSS, cut_refl]
      exact image_closure_subset_closure_image (continuous_const.sub continuous_id) ⟨_, h2, rfl⟩
    · have h4 := oldPoint_refl.1 hy
      rw [cut_refl, sub_sub_cancel] at h4
      have := h3 _ h4
      rw [cut_refl, this]; ring

section Main

variable {e : PlaneRay} (hU : Continuous e.U) (hX : ∀ t, e.X t ∈ Icc 0 fullTurn)
  (hp : ∀ T, e.passiveTo T) {Y : ℝ → ℝ} (hYc : Continuous Y) (hYI : ∀ t, Y t ∈ Icc 0 (2 * π))
  (hY : ∀ s t, s ≤ t → WP e.U Y s t)
include hU hX hp hYc hYI hY

/-- While the separator is ahead, the weighted difference does not increase. -/
theorem canon_step {s : ℝ} (hs : 0 < e.X s - Y s) : ∀ᶠ t in 𝓝[>] s,
    Real.exp (t / 2) * (e.X t - Y t) ≤ Real.exp (s / 2) * (e.X s - Y s) := by
  have hco : ∀ T, e.coherentTo T := fun T => (hp T).1
  have hXc := continuous_X hU hX hco
  have hhs : 0 < Real.exp (s / 2) * (e.X s - Y s) := mul_pos (Real.exp_pos _) hs
  have hXs := hX s
  rw [fullTurn_eq] at hXs
  rcases hXs.2.eq_or_lt with h2 | h2
  · -- the cut sits at the colliding end
    obtain ⟨δ, hδ, hold⟩ := old_near hU (ε := π / 5) (by positivity)
      (by linarith [Real.pi_pos]) s
    filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with t ht
    have hst := ht.1
    have hne : {y | ∃ x, e.oldPoint s t x y}.Nonempty := by
      have h := ((hold s ⟨by linarith, by linarith⟩ t ⟨by linarith, ht.2.le⟩ hst.le).1 π
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).1
      exact ⟨_, _, h⟩
    have hcl := ((hp t).2 s t hst le_rfl hne).1
    have hsub : {y | ∃ x, e.oldPoint s t x y} ⊆
        {y | Real.exp (t / 2) * (2 * π - y - Y t) ≤ Real.exp (s / 2) * (e.X s - Y s)} := by
      rintro y ⟨x, hxy⟩
      obtain ⟨Z, hZ, hZc, hZs, hZt, hx0, -⟩ := WP_of_old hU hst.le hxy
      have h := WP.le hst.le hZ (hY s t hst.le) hZc hYc.continuousOn
      rw [hZs, hZt] at h
      refine h.trans (max_le hhs.le ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have hclosed : IsClosed
        {y | Real.exp (t / 2) * (2 * π - y - Y t) ≤ Real.exp (s / 2) * (e.X s - Y s)} :=
      isClosed_le (by fun_prop) continuous_const
    have h := closure_minimal hsub hclosed hcl
    simp only [mem_ofPred_eq, PlaneRay.cut, fullTurn_eq, sub_sub_cancel] at h
    exact h
  · have h0 : 0 < e.X s := by linarith [(hYI s).1]
    have hn : ∀ᶠ t in 𝓝 s, e.X t ∈ Ioo 0 (2 * π) := hXc.continuousAt (Ioo_mem_nhds h0 h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hn
    filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with t ht
    have hst := ht.1
    have hin : ∀ u ∈ Icc s t, e.X u ∈ Ioo 0 (2 * π) := fun u hu => hball (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, ht.2])
    have hcot : ContinuousOn (fun u => Real.cot (e.X u / 2)) (Icc s t) := by
      have hs' : ∀ u ∈ Icc s t, Real.sin (e.X u / 2) ≠ 0 := fun u hu =>
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hin u hu).1]) (by linarith [(hin u hu).2])).ne'
      simp only [Real.cot_eq_cos_div_sin]
      exact ContinuousOn.div (Real.continuous_cos.comp (hXc.div_const 2)).continuousOn
        (Real.continuous_sin.comp (hXc.div_const 2)).continuousOn hs'
    have hW : WP e.U e.X s t := ⟨hcot.intervalIntegrable_of_Icc hst.le,
      Eventually.of_forall hin, fun u hu => by
        have := passive_off hU hX hco hu.1 fun v hv => hin v ⟨hv.1, hv.2.trans hu.2⟩
        linarith⟩
    exact (WP.le hst.le hW (hY s t hst.le) hXc.continuousOn hYc.continuousOn).trans
      (max_le hhs.le le_rfl)

theorem canon_le (t0 : ℝ) : e.X t0 ≤ Y t0 := by
  have hXc := continuous_X hU hX fun T => (hp T).1
  by_contra hcon
  have h0 : 0 < e.X t0 - Y t0 := by linarith [not_le.1 hcon]
  let h : ℝ → ℝ := fun t => Real.exp (t / 2) * (e.X t - Y t)
  have hh : Continuous h := by fun_prop
  have hh0 : 0 < h t0 := mul_pos (Real.exp_pos _) h0
  have key : ∀ s ≤ t0, (∀ v ∈ Icc s t0, 0 < e.X v - Y v) → h t0 ≤ h s := fun s hs hpos => by
    have hcl : IsClosed ({v | h v ≤ h s} ∩ Icc s t0) :=
      (isClosed_le hh continuous_const).inter isClosed_Icc
    have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin (show h s ≤ h s from le_rfl)
      fun v hv => by
        have h1 := canon_step hU hX hp hYc hYI hY (hpos v ⟨hv.2.1, hv.2.2.le⟩)
        filter_upwards [h1] with t ht
        exact le_trans ht hv.1
    exact hsub ⟨hs, le_rfl⟩
  by_cases hex : ∃ v ≤ t0, e.X v - Y v ≤ 0
  · set K : Set ℝ := {v | v ≤ t0 ∧ e.X v - Y v ≤ 0}
    have hKc : IsClosed K := isClosed_Iic.inter (isClosed_le (hXc.sub hYc) continuous_const)
    have hKb : BddAbove K := ⟨t0, fun v hv => hv.1⟩
    have hu : sSup K ∈ K := hKc.csSup_mem hex hKb
    have hlt : sSup K < t0 := lt_of_le_of_ne hu.1 fun he => by
      have := hu.2; rw [he] at this; linarith
    have hlim : Tendsto h (𝓝[>] sSup K) (𝓝 (h (sSup K))) := hh.continuousAt.continuousWithinAt
    have h1 : h t0 ≤ h (sSup K) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      refine key s hs.2.le fun v hv => ?_
      by_contra hc
      exact absurd (le_csSup hKb ⟨hv.2, not_lt.1 hc⟩) (not_le.2 (hs.1.trans_le hv.1))
    have h2 : h (sSup K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hu.2
    linarith
  · push Not at hex
    have h1 : ∀ s ≤ t0, h t0 ≤ Real.exp (s / 2) * (2 * π) := fun s hs =>
      (key s hs fun v hv => hex v hv.2).trans (mul_le_mul_of_nonneg_left (by
        have a := (hX s).2
        rw [fullTurn_eq] at a
        linarith [(hYI s).1]) (Real.exp_pos _).le)
    have h2 : Tendsto (fun s : ℝ => Real.exp (s / 2) * (2 * π)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.atBot_div_const (show (0 : ℝ) < 2 by norm_num))).mul_const (2 * π)
      simpa using this
    have h3 : h t0 ≤ 0 := ge_of_tendsto h2 (by
      filter_upwards [Iic_mem_atBot t0] with s hs
      exact h1 s hs)
    linarith

/-- **A canonical separator is the passive one.** -/
theorem canon_eq : e.X = Y := by
  funext t
  refine le_antisymm (canon_le hU hX hp hYc hYI hY t) ?_
  have hYr : ∀ s t, s ≤ t → WP (refl e).U (fun u => 2 * π - Y u) s t := fun s t hst =>
    (hY s t hst).reflect
  have h := canon_le (e := refl e) (Y := fun u => 2 * π - Y u) hU.neg (fun t => by
    have := hX t
    constructor <;> simp only [refl] <;> linarith [this.1, this.2]) (fun T => passiveTo_refl (hp T))
    (continuous_const.sub hYc) (fun t => by
    have := hYI t
    constructor <;> linarith [this.1, this.2]) hYr t
  simp only [refl, fullTurn_eq] at h
  linarith

end Main

end IGBlueprint.Lib.N21_3Fin
