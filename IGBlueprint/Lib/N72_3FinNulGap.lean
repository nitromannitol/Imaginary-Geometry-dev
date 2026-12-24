import IGBlueprint.Lib.N72_3FinNulCelb

/-!
# Node 72.3, `NullStep`: a gap which opens from zero

`Gz w s τ g`: `g` is the gap of a curve which leaves the driver at the time `s` and does not meet it again up to the time `τ`, with the noise `w`.
`gz_up`: the gap is small a short time after `s`. `gz_ys`, `gz_co`: from a later time on, the gap and its complement are the tamed paths. `stay_of`: two
gaps on the two sides, which do not meet up to `τ`, are in the event `Stay` of the estimate, also when the second one is started at a larger value.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {ε η M s τ : ℝ} {w w' g h : ℝ → ℝ}

/-- **Order of the tamed paths.** -/
theorem Ys_mono (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) {x y : ℝ} (hxy : x ≤ y) {t : ℝ} (ht : 0 ≤ t) : Ys ε x w t ≤ Ys ε y w t := by
  have hb := adm1 hε hεπ
  by_contra hlt
  rw [not_le] at hlt
  have hc : ContinuousOn (fun r => Ys ε x w r - Ys ε y w r) (Icc 0 t) :=
    ((Ys_cont hε hεπ x hw).sub (Ys_cont hε hεπ y hw)).mono fun r hr => hr.1
  have h0 : ∀ z, Ys ε z w 0 = z + w 0 := fun z => by
    have := pathSol_eq (x := z) hb hw le_rfl
    simpa [Ys] using this
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc ht hc (show (0 : ℝ) ∈ _ from ⟨by simp only [h0]; linarith, by linarith⟩)
  have hr0 : Ys ε x w r = Ys ε y w r := by simp only at hr0; linarith
  have e : ∀ z, Ys ε z w t = Ys ε (Ys ε z w r) (fun u => w (r + u) - w r) (t - r) := fun z => by
    have := RMk.pathSol_add hb hw z hr.1 (sub_nonneg.2 hr.2)
    rwa [add_sub_cancel] at this
  rw [e x, e y, hr0] at hlt
  exact lt_irrefl _ hlt

/-- **A gap which follows the flow** after the time `s`, with the noise `w`. -/
def Gu (w : ℝ → ℝ) (s τ : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc s τ) ∧ (∀ u ∈ Ioc s τ, g u ∈ Ioo 0 (2 * π)) ∧
    ∀ a ∈ Ioo s τ, ∀ t ∈ Icc a τ, g t = g a + (w t - w a) + ∫ r in a..t, Real.cot (g r / 2)

/-- **A gap which opens from zero at the time `s`**, with the noise `w`. -/
def Gz (w : ℝ → ℝ) (s τ : ℝ) (g : ℝ → ℝ) : Prop := Gu w s τ g ∧ g s = 0

theorem Gz.nonneg (hg : Gz w s τ g) {u : ℝ} (hu : u ∈ Icc s τ) : 0 ≤ g u := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h, hg.2]
  · exact (hg.1.2.1 u ⟨h, hu.2⟩).1.le

theorem cot_cont' {I : Set ℝ} (hc : ContinuousOn g I) (hin : ∀ r ∈ I, g r ∈ Ioo 0 (2 * π)) : ContinuousOn (fun r => Real.cot (g r / 2)) I := by
  have h1 : ContinuousOn (fun r => g r / 2) I := hc.div_const 2
  have h2 : ∀ r ∈ I, Real.sin (g r / 2) ≠ 0 := fun r hr =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hin r hr).1]) (by linarith [(hin r hr).2])).ne'
  simp only [Real.cot_eq_cos_div_sin]
  exact (Real.continuous_cos.comp_continuousOn h1).div (Real.continuous_sin.comp_continuousOn h1) h2

theorem Gu.cot_cont (hg : Gu w s τ g) {a : ℝ} (ha : s < a) : ContinuousOn (fun r => Real.cot (g r / 2)) (Icc a τ) :=
  cot_cont' (hg.1.mono (Icc_subset_Icc_left ha.le)) fun r hr => hg.2.1 r ⟨ha.trans_le hr.1, hr.2⟩

/-- **The gap is small a short time after it opens.** -/
theorem gz_up (hg : Gz w s τ g) {u m δ : ℝ} (hu : u ∈ Ioc s τ) (hδ : 0 < δ) (hsu : u - s ≤ δ)
    (hm : ∀ a ∈ Icc s u, w u - w a ≤ m) : g u ≤ m + 3 * √δ := by
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have hm0 : 0 ≤ m := by simpa using hm u ⟨hu.1.le, le_rfl⟩
  have hcu : ContinuousOn g (Icc s u) := hg.1.1.mono (Icc_subset_Icc_right hu.2)
  set A : Set ℝ := Icc s u ∩ g ⁻¹' Iic √δ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset (hcu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hAn : A.Nonempty := ⟨s, ⟨le_rfl, hu.1.le⟩, by rw [mem_preimage, hg.2]; exact hq.le⟩
  obtain ⟨a, ⟨ha, hga⟩, hmax⟩ := hAc.exists_isGreatest hAn
  rw [mem_preimage, mem_Iic] at hga
  rcases ha.2.eq_or_lt with hau | hau
  · rw [← hau]; linarith
  have hbig : ∀ r ∈ Ioc a u, √δ < g r := fun r hr => by
    by_contra hle
    exact absurd (hmax ⟨⟨ha.1.trans hr.1.le, hr.2⟩, not_lt.1 hle⟩) (not_le.2 hr.1)
  have hstep : ∀ b ∈ Ioo a u, g u ≤ g b + m + 2 * √δ := fun b hb => by
    have hsb : s < b := ha.1.trans_lt hb.1
    have hbu : b ≤ u := hb.2.le
    rw [hg.1.2.2 b ⟨hsb, hb.2.trans_le hu.2⟩ u ⟨hbu, hu.2⟩]
    have h1 := hm b ⟨hsb.le, hbu⟩
    have h2 : ∫ r in b..u, Real.cot (g r / 2) ≤ ∫ _ in b..u, 2 / √δ := by
      refine intervalIntegral.integral_mono_on (μ := volume) hbu ?_ intervalIntegrable_const fun r hr => ?_
      · refine ((hg.1.cot_cont hsb).mono ?_).intervalIntegrable
        rw [uIcc_of_le hbu]; exact Icc_subset_Icc_right hu.2
      · have h3 := hbig r ⟨hb.1.trans_le hr.1, hr.2⟩
        have h4 := (hg.1.2.1 r ⟨hsb.trans_le hr.1, hr.2.trans hu.2⟩).2
        have h5 := GapContraction.cot_le_inv (y := g r / 2) (by linarith) (by linarith)
        refine h5.trans ?_
        rw [one_div_div]
        exact div_le_div_of_nonneg_left (by norm_num) hq h3.le
    have h3 : ∫ _ in b..u, 2 / √δ = (u - b) * (2 / √δ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have h4 : (u - b) * (2 / √δ) ≤ 2 * √δ := by
      have : δ * (2 / √δ) = 2 * √δ := by
        rw [mul_div_assoc', div_eq_iff hq.ne', mul_assoc, Real.mul_self_sqrt hδ.le]; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlim : Tendsto (fun b => g b + m + 2 * √δ) (𝓝[Ioo a u] a) (𝓝 (g a + m + 2 * √δ)) :=
    (((hcu a ha).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha.1))).tendsto.add_const m).add_const _
  have : (𝓝[Ioo a u] a).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hau]; infer_instance
  have := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hstep)
  linarith

/-- **A gap which keeps away from the ends is the tamed path.** -/
theorem eq_ys (hε : 0 < ε) (hεπ : ε < π) {a : ℝ} (ha : a ≤ τ) (hc : ContinuousOn g (Icc a τ)) (hE : ∀ u ∈ Icc a τ, g u ∈ Icc ε (2 * π - ε))
    (he : ∀ t ∈ Icc a τ, g t = g a + (w t - w a) + ∫ r in a..t, Real.cot (g r / 2))
    (hw' : Continuous w') (hww : ∀ u, 0 ≤ u → w' u = w (a + u) - w a) : ∀ t ∈ Icc 0 (τ - a), g (a + t) = Ys ε (g a) w' t := by
  refine eq_pathSol (adm1 hε hεπ) hw' (sub_nonneg.2 ha) (X := fun t => g (a + t)) ?_ fun t ht => ?_
  · refine hc.comp (continuous_const.add continuous_id).continuousOn fun t ht => ⟨?_, ?_⟩
    · show a ≤ a + t; linarith [ht.1]
    · show a + t ≤ τ; linarith [ht.2]
  · rw [he (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, hww t ht.1]
    have h1 : ∫ r in (0 : ℝ)..t, gDrift 1 0 ε (g (a + r)) = ∫ r in a..(a + t), Real.cot (g r / 2) := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := t) (fun r => gDrift 1 0 ε (g r)) a
      rw [this, add_zero]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (by linarith [ht.1])] at hr
      rw [gDrift_of_mem (hE r ⟨hr.1, by linarith [hr.2, ht.2]⟩), one_mul, sub_zero]
    rw [h1]

theorem cot_co (v : ℝ) : Real.cot ((2 * π - v) / 2) = -Real.cot (v / 2) := by
  rw [show (2 * π - v) / 2 = π - v / 2 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- **The complement of the gap** is a gap with the opposite noise. -/
theorem Gu.co (hg : Gu w s τ g) : Gu (fun r => -w r) s τ fun u => 2 * π - g u := by
  refine ⟨continuousOn_const.sub hg.1, fun u hu => ⟨by linarith [(hg.2.1 u hu).2], by linarith [(hg.2.1 u hu).1]⟩, fun a ha t ht => ?_⟩
  simp only [cot_co]
  rw [hg.2.2 a ha t ht, intervalIntegral.integral_neg]
  ring

/-- From a later time on, the gap is the tamed path. -/
theorem gz_ys (hg : Gu w s τ g) (hε : 0 < ε) (hεπ : ε < π) {a : ℝ} (ha : a ∈ Ioo s τ) (hE : ∀ u ∈ Icc a τ, g u ∈ Icc ε (2 * π - ε))
    (hw' : Continuous w') (hww : ∀ u, 0 ≤ u → w' u = w (a + u) - w a) : ∀ t ∈ Icc 0 (τ - a), g (a + t) = Ys ε (g a) w' t :=
  eq_ys hε hεπ ha.2.le (hg.1.mono (Icc_subset_Icc_left ha.1.le)) hE (hg.2.2 a ha) hw' hww

/-- The same for the complement of the gap. -/
theorem gz_co (hg : Gu w s τ g) (hε : 0 < ε) (hεπ : ε < π) {a : ℝ} (ha : a ∈ Ioo s τ) (hE : ∀ u ∈ Icc a τ, g u ∈ Icc ε (2 * π - ε))
    (hw' : Continuous w') (hww : ∀ u, 0 ≤ u → w' u = -(w (a + u) - w a)) : ∀ t ∈ Icc 0 (τ - a), 2 * π - g (a + t) = Ys ε (2 * π - g a) w' t :=
  gz_ys hg.co hε hεπ ha (fun u hu => ⟨by linarith [(hE u hu).2], by linarith [(hE u hu).1]⟩) hw' fun u hu => by rw [hww u hu]; ring

/-- **Two gaps on the two sides are in the event of the estimate.** -/
theorem stay_of (hw : Continuous w) (hg : Gz w s τ g) (hh : Gz (fun r => -w r) s τ h) (hs : ∀ u ∈ Ioc s τ, g u + h u < 2 * π) (hη : 0 < η) (hgη : η ≤ g τ)
    (hhη : η ≤ h τ) (hsη : g τ + h τ ≤ 2 * π - 2 * η) {a : ℝ} (ha : a ∈ Ioo s τ) (hgM : g a ≤ M) (hhM : h a ≤ M) (hMη : M ≤ η) {w1 w2 : ℝ → ℝ}
    (h1c : Continuous w1) (h2c : Continuous w2) (h1 : ∀ u, 0 ≤ u → w1 u = w (a + u) - w a) (h2 : ∀ u, 0 ≤ u → w2 u = -(w (a + u) - w a)) :
    ∃ e > 0, ∀ ε ∈ Ioo 0 e, g a ∈ Sx ε η M w1 w2 (τ - a) ∧ Ys ε (g a) w1 (τ - a) = g τ := by
  have hsub : Icc a τ ⊆ Icc s τ := Icc_subset_Icc_left ha.1.le
  have hin : ∀ u ∈ Icc a τ, u ∈ Ioc s τ := fun u hu => ⟨ha.1.trans_le hu.1, hu.2⟩
  have hgc := hg.1.1.mono hsub
  have hhc := hh.1.1.mono hsub
  obtain ⟨k, hk⟩ := low_nat (isCompact_Icc (a := a) (b := τ)) (f := fun u => min (min (g u) (2 * π - g u)) (min (h u) (2 * π - h u)))
    ((ContinuousOn.inf hgc (continuousOn_const.sub hgc)).inf (ContinuousOn.inf hhc (continuousOn_const.sub hhc))) fun u hu => by
      have h3 := hg.1.2.1 u (hin u hu)
      have h4 := hh.1.2.1 u (hin u hu)
      exact lt_min (lt_min h3.1 (by linarith [h3.2])) (lt_min h4.1 (by linarith [h4.2]))
  refine ⟨min (min π η) (1 / ((k : ℝ) + 1)), lt_min (lt_min Real.pi_pos hη) (by positivity), fun ε hε => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  rw [lt_min_iff, lt_min_iff] at hε1
  obtain ⟨⟨hεπ, hεη⟩, hεk⟩ := hε1
  have hE : ∀ u ∈ Icc a τ, (ε < g u ∧ ε < 2 * π - g u) ∧ ε < h u ∧ ε < 2 * π - h u := fun u hu => by
    have h3 := hεk.trans_le (hk k le_rfl u hu)
    rwa [lt_min_iff, lt_min_iff, lt_min_iff] at h3
  have hEg : ∀ u ∈ Icc a τ, g u ∈ Icc ε (2 * π - ε) := fun u hu => ⟨(hE u hu).1.1.le, by linarith [(hE u hu).1.2]⟩
  have hEh : ∀ u ∈ Icc a τ, h u ∈ Icc ε (2 * π - ε) := fun u hu => ⟨(hE u hu).2.1.le, by linarith [(hE u hu).2.2]⟩
  have hT : τ - a ∈ Icc 0 (τ - a) := ⟨sub_nonneg.2 ha.2.le, le_rfl⟩
  have eg := gz_ys hg.1 hε0 hεπ ha hEg h1c h1
  have eh := gz_ys hh.1 hε0 hεπ ha hEh h2c fun u hu => by rw [h2 u hu]; ring
  have hgap : ∀ u ∈ Icc a τ, 2 * η ≤ 2 * π - g u - h u := fun u hu => by
    rcases hu.2.eq_or_lt with he | he
    · rw [he]; linarith
    have hu' : u ∈ Ioo s τ := ⟨ha.1.trans_le hu.1, he⟩
    have hr : ∀ r ∈ Icc u τ, r ∈ Icc a τ := fun r hr => ⟨hu.1.trans hr.1, hr.2⟩
    have hwc : Continuous fun r => -(w (u + r) - w u) := by fun_prop
    have e1 := gz_co hg.1 hε0 hεπ hu' (fun r h => hEg r (hr r h)) hwc (fun r _ => rfl) (τ - u) ⟨by linarith, le_rfl⟩
    have e2 := gz_ys hh.1 hε0 hεπ hu' (fun r h => hEh r (hr r h)) hwc (fun r _ => by ring) (τ - u) ⟨by linarith, le_rfl⟩
    have h3 := Ys_contr hε0 hεπ hwc (2 * π - g u) (h u) (t := τ - u) (by linarith)
    rw [← e1, ← e2, add_sub_cancel, abs_of_pos (show 0 < 2 * π - g u - h u by linarith [hs u (hin u hu)])] at h3
    linarith [le_abs_self (2 * π - g τ - h τ)]
  have hH : ∀ t ∈ Icc 0 (τ - a), h (a + t) ≤ Ys ε M w2 t ∧ Ys ε M w2 t ≤ h (a + t) + M := fun t ht => by
    have h3 := Ys_mono hε0 hεπ h2c hhM ht.1
    have h4 := Ys_contr hε0 hεπ h2c M (h a) ht.1
    rw [← eh t ht] at h3 h4
    rw [abs_of_nonneg (sub_nonneg.2 h3), abs_of_nonneg (sub_nonneg.2 hhM)] at h4
    exact ⟨h3, by linarith [hh.nonneg (hsub ⟨le_rfl, ha.2.le⟩)]⟩
  have hat : ∀ t ∈ Icc 0 (τ - a), a + t ∈ Icc a τ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have eT : a + (τ - a) = τ := by ring
  have hHT := hH _ hT
  have egT := eg _ hT
  rw [eT] at hHT egT
  refine ⟨⟨⟨(hg.1.2.1 a ⟨ha.1, ha.2.le⟩).1, hgM⟩, fun t ht => ?_, ?_, ?_, ?_⟩, egT.symm⟩
  · have h3 := hE _ (hat t ht)
    have h4 := hH t ht
    have h5 := hgap _ (hat t ht)
    simp only [nuC, nuU, mem_ofPred_eq, not_or, not_le, ← eg t ht]
    exact ⟨h3.1.1, h3.2.1.trans_le h4.1, by linarith⟩
  · rw [← egT]; exact hgη
  · exact hhη.trans hHT.1
  · rw [← egT]; linarith

end IGBlueprint.Lib.N72_3Fin
