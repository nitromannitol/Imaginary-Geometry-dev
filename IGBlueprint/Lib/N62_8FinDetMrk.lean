import IGBlueprint.Lib.N62_8FinDetAsmE
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N4_6PostPhys

/-!
# Node 62.8: the marks of the restarted word at a landing

Deterministic forms, from `Drive.transports`, of the facts which `N4_6TipClass` has for the paths of the equation.
`cum_landing`: the word of the restart at a landing opens with the weight of the landing on its side and with `0` on the other.
`site_landing`: the zipping chart takes a nonzero site of this word to a mark of `w` or to a point of the other side.
`bank_landing`: beyond the landing the real points are alive, and their images tend to the opening.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open InteractingSLE InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.N15_1M
open QuantumZipper (Hbar fwdMapInv fwdMap)
open InteractingSLE.Certify2426 (isRightForceImage_iff isLeftForceImage_iff)

local notation "HH" => QuantumZipper.H

variable {a : Stage} {w : Word} {t : ℝ≥0}

/-- The recorded marks are the images of the marks. -/
theorem force_real (hW : Continuous a.W) (htr : a.toDrive.transports w) (ht : (t : ℝ≥0∞) < a.life) :
    (∀ j, a.toDrive.right w j t = rightImg a.toDrive.realDriver (w.xR j) t) ∧
    ∀ i, a.toDrive.left w i t = -rightImg (-a.toDrive.realDriver) (-w.xL i) t := by
  have hag : EqOn (fun s : ℝ => a.stopW t s.toNNReal) a.toDrive.realDriver (Icc 0 (t : ℝ)) := fun s hs => by
    show a.W (min t s.toNNReal) = a.W s.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  refine ⟨fun j => ?_, fun i => ?_⟩
  · obtain ⟨v, hv, he⟩ := (htr t ht).2 j
    rw [he ⟨zero_le, le_rfl⟩, (isRightForceImage_iff.1 hv).2.2.2]
    exact Sec7.Lemma71B.rightImg_congr hc t.coe_nonneg hag _
  · obtain ⟨v, hv, he⟩ := (htr t ht).1 i
    rw [he ⟨zero_le, le_rfl⟩, (isLeftForceImage_iff.1 hv).2.2.2]
    congr 1
    exact Sec7.Lemma71B.rightImg_congr hc.neg t.coe_nonneg (fun s hs => congrArg Neg.neg (hag hs)) _

/-- The driver up to a time after `t`, with the trace, the marks and the zipping chart at `t`. -/
theorem tip_data (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (htr : a.toDrive.transports w)
    (ht : (t : ℝ≥0∞) < a.life) :
    ∃ (T : ℝ) (U : ℝ → ℝ), (t : ℝ) < T ∧ Continuous U ∧ U 0 = 0 ∧ U t = a.W t ∧
      IsLoewnerTraceLT U T (fun s => a.η s.toNNReal) ∧ EqOn U a.toDrive.realDriver (Icc 0 T) ∧
      (∀ j, a.toDrive.right w j t = rightImg U (w.xR j) t) ∧
      (∀ i, a.toDrive.left w i t = -rightImg (-U) (-w.xL i) t) ∧
      (0 < t → ∀ z ∈ Hbar, a.zipChart t (pt z) = pt (extendFrom HH (fwdMapInv U t) z)) := by
  obtain ⟨T, U, γ, hT, hU, hU0, hγ, hUE, hγE⟩ := N4_6Zip.exists_global_prefix hg hW h0 ht
  obtain ⟨hR, hL⟩ := force_real hW htr ht
  have hsub : Icc 0 (t : ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right hT.le
  refine ⟨T, U, hT, hU, hU0, ?_, ⟨?_, ?_, fun s hs hsT => ?_⟩, hUE, fun j => ?_, fun i => ?_, fun h z hz => ?_⟩
  · rw [hUE ⟨t.coe_nonneg, hT.le⟩]
    show a.W (t : ℝ).toNNReal = _
    rw [Real.toNNReal_coe]
  · rw [← hγE ⟨le_rfl, t.coe_nonneg.trans hT.le⟩]; exact hγ.1
  · exact (hγ.2.1.mono Ico_subset_Ici_self).congr fun s hs => (hγE ⟨hs.1, hs.2.le⟩).symm
  · rw [hγ.2.2 s hs]
    exact congrArg _ (image_congr fun r hr => hγE ⟨hr.1, hr.2.trans hsT.le⟩)
  · rw [hR j]
    exact Sec7.Lemma71B.rightImg_congr hU t.coe_nonneg (fun s hs => (hUE (hsub hs)).symm) _
  · rw [hL i]
    congr 1
    exact Sec7.Lemma71B.rightImg_congr hU.neg t.coe_nonneg (fun s hs => congrArg Neg.neg (hUE (hsub hs)).symm) _
  · rw [(N4_6Zip.zipChart_of_global h hγ hU hU0 hT hUE).2 (IGBlueprint.Lib.N1_1.pt_mem_cl hz), N4_6Zip.uzChart_coe_of_mem hz]

/-- The image of the right mark `x` is zipped to a real point which is not left of `x`. -/
theorem back_right {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hB : HasBdryLimits (fwdMapInv W t)) (x : ℝ) :
    ∃ y ≥ x, extendFrom HH (fwdMapInv W t) ((rightImg W x t - W t : ℝ) : ℂ) = (y : ℂ) := by
  set F : ℝ → ℂ := fun u => extendFrom HH (fwdMapInv W t) ((u - W t : ℝ) : ℂ) with hF
  have hc : Continuous F := hB.continuousOn.comp_continuous (by fun_prop) fun u =>
    show 0 ≤ (((u - W t : ℝ) : ℂ)).im by rw [Complex.ofReal_im]
  have hC : IsClosed {u | (F u).im = 0 ∧ x ≤ (F u).re} :=
    (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hc))
  have hsub : imgSet W x t ⊆ {u | (F u).im = 0 ∧ x ≤ (F u).re} := by
    rintro _ ⟨y, hy, ha, rfl⟩
    have hsol := WangWu.isForwardSol_of_alive hW ha
    have he : F (gImg W y t) = (y : ℂ) := by
      have h1 := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hW hW0 ht (by simp [Hbar] : (y : ℂ) ∈ Hbar) hsol
      rw [hF]; simpa only [gImg, add_sub_cancel_left] using h1
    exact ⟨by rw [he, Complex.ofReal_im], by rw [he, Complex.ofReal_re]; exact hy.le⟩
  obtain ⟨h1, h2⟩ := closure_minimal hsub hC (csInf_mem_closure (imgSet_nonempty hW x ht) (imgSet_bddBelow hW x ht))
  exact ⟨_, h2, Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1)⟩

/-- The same on the left. -/
theorem back_left {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hB : HasBdryLimits (fwdMapInv W t)) (x : ℝ) :
    ∃ y ≤ x, extendFrom HH (fwdMapInv W t) ((-rightImg (-W) (-x) t - W t : ℝ) : ℂ) = (y : ℂ) := by
  set F : ℝ → ℂ := fun u => extendFrom HH (fwdMapInv W t) ((-u - W t : ℝ) : ℂ) with hF
  have hc : Continuous F := hB.continuousOn.comp_continuous (by fun_prop) fun u =>
    show 0 ≤ (((-u - W t : ℝ) : ℂ)).im by rw [Complex.ofReal_im]
  have hC : IsClosed {u | (F u).im = 0 ∧ (F u).re ≤ x} :=
    (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
      (isClosed_le (Complex.continuous_re.comp hc) continuous_const)
  have hsub : imgSet (-W) (-x) t ⊆ {u | (F u).im = 0 ∧ (F u).re ≤ x} := by
    rintro _ ⟨y, hy, ha, rfl⟩
    have he : F (gImg (-W) y t) = ((-y : ℝ) : ℂ) := by
      have h1 := Sec5.Prop51H.extendFrom_eq_of_alive_neg hW hW0 ht hB (a := -y) (by rw [neg_neg]; exact ha)
      rw [neg_neg] at h1
      rw [← rightImg_eq_gImg hW.neg ht ha]; exact h1
    exact ⟨by rw [he, Complex.ofReal_im], by rw [he, Complex.ofReal_re]; linarith⟩
  obtain ⟨h1, h2⟩ := closure_minimal hsub hC
    (csInf_mem_closure (imgSet_nonempty hW.neg (-x) ht) (imgSet_bddBelow hW.neg (-x) ht))
  exact ⟨_, h2, Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1)⟩

/-- A new record is not visited before. -/
theorem first_record (hrec : NewRecord a .right t ∨ NewRecord a .left t) :
    ∀ r ∈ Ico 0 (t : ℝ), a.η r.toNNReal ≠ ((a.η t).re : ℂ) := fun r hr hh => by
  have hrt : r.toNNReal < t := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1]; exact hr.2
  rcases hrec with h | h
  all_goals
    have he := h.2.2 _ hrt (by rw [hh, Complex.ofReal_im])
    rw [hh, Complex.ofReal_re] at he
    exact lt_irrefl _ he

/-- **At a landing**: the opening of the restarted word, its nonzero sites, and the bank beyond the landing. -/
theorem landing_right {v : ℝ} (hw : w.ordered) (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) (he : a.landingEnd w .right v t) :
    ((a.reword w t).cum .right 0 = v ∧ (a.reword w t).cum .left 0 = 0) ∧
    (∀ s, ∀ y ∈ (a.reword w t).sites s, y ≠ 0 → ∃ r : ℝ, a.zipChart t (realPt y) = realPt r ∧ (r ∈ w.marks ∨ r ≤ 0)) ∧
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[Ioi (a.η t).re] (a.η t).re) (𝓝 0) ∧
      ∀ y > (a.η t).re, a.zipChart t (realPt (p y)) = realPt y ∧
        ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t u := by
  classical
  obtain ⟨ht, hrec, -, hweight, -⟩ := he
  obtain ⟨T, U, hT, hU, hU0, hUt, hη, hUE, hR, hL, hZ⟩ := tip_data hg hW h0 htr ht
  have hx : 0 < (a.η t).re := by simpa [Side.ray, Side.sign] using hrec.2.1
  have ht0 : t ≠ 0 := fun h => by rw [h, hg.1.1] at hx; simp at hx
  have ht0' : 0 < t := pos_iff_ne_zero.2 ht0
  have htr0 : 0 < (t : ℝ) := NNReal.coe_pos.2 ht0'
  have htip : a.η (t : ℝ).toNNReal = ((a.η t).re : ℂ) := by
    rw [Real.toNNReal_coe]; exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact hrec.1)
  have hmin := first_record (Or.inl hrec)
  have hB := hη.hasBdryLimits hU hU0 t.coe_nonneg hT
  have hiff := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hU hU0 hη htr0 hT hx htip hmin
  obtain ⟨hlim, hacc⟩ := N4_6ForwardBank.right_record_access hU hU0 hη htr0 hT hx htip hmin
  have hcolR : ∀ j, a.toDrive.right w j t = a.W t ↔ w.xR j ≤ (a.η t).re := fun j => by rw [hR j, ← hUt]; exact hiff _
  have hback : ∀ i, ∃ r ≤ 0, a.zipChart t (realPt (a.toDrive.left w i t - a.W t)) = realPt r := fun i => by
    obtain ⟨y, hy, h1⟩ := back_left hU hU0 t.coe_nonneg hB (w.xL i)
    refine ⟨y, hy.trans (hw.2.1 i), ?_⟩
    rw [hL i, ← hUt]
    exact (hZ ht0' _ (by simp [Hbar])).trans (congrArg pt h1)
  have hcolL : ∀ i, a.toDrive.left w i t ≠ a.W t := fun i h => by
    obtain ⟨r, hr, h1⟩ := hback i
    rw [h, sub_self] at h1
    have h2 := (N4_6PostPhys.zipChart_geom hg hW h0 ht0' ht).2.2.2
    have h3 : a.η t = (r : ℂ) := OnePoint.coe_injective (h2.symm.trans (by rwa [realPt, Complex.ofReal_zero] at h1))
    rw [h3, Complex.ofReal_re] at hx
    linarith
  refine ⟨⟨?_, ?_⟩, fun s y hy hy0 => ?_, fun y => rightImg U y t - U t, hlim, fun y hy => ⟨?_, ?_⟩⟩
  · rw [N4_6TipClass.cum_right_open, ← hweight]
    show (∑ j : Fin w.right.length, if a.toDrive.right w j t = a.W t then w.ρR j else 0) =
      ∑ j : Fin w.right.length, if |w.xR j| ≤ |(a.η t).re| then w.ρR j else 0
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hcolR j, abs_of_nonneg (hw.2.2.2 j), abs_of_pos hx]
  · rw [N4_6TipClass.cum_left_open]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (hcolL i)
  · obtain ⟨b, hb⟩ := hy
    cases s
    · have hb' : (y, b) ∈ List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i) := by
        simpa [Word.atSide, Side.select, Stage.reword] using hb
      obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 hb'
      obtain ⟨r, hr, h1⟩ := hback i
      rw [show a.toDrive.left w i t - a.W t = y from congrArg Prod.fst hi] at h1
      exact ⟨r, h1, Or.inr hr⟩
    · have hb' : (y, b) ∈ List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i) := by
        simpa [Word.atSide, Side.select, Stage.reword] using hb
      obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 hb'
      have hj' : a.toDrive.right w j t - a.W t = y := congrArg Prod.fst hj
      have h2 : (a.η t).re < w.xR j := by
        by_contra! h
        exact hy0 (by rw [← hj', (hcolR j).2 h, sub_self])
      refine ⟨w.xR j, ?_, Or.inl (Or.inr (Or.inr ⟨j, rfl⟩))⟩
      rw [← hj', hR j, ← hUt]
      exact (hZ ht0' _ (by simp [Hbar])).trans (congrArg pt (hacc _ h2).2)
  · exact (hZ ht0' _ (by simp [Hbar])).trans (congrArg pt (hacc y hy).2)
  · obtain ⟨u, hu⟩ := N4_6ForwardBank.right_record_live hU hU0 hη htr0 hT hx htip hmin hy
    exact ⟨u, (Ito.isForwardSol_iff_of_eqOn (hUE.mono (Icc_subset_Icc_right hT.le)) u).1 hu⟩

/-- The same at a landing on the left. -/
theorem landing_left {v : ℝ} (hw : w.ordered) (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) (he : a.landingEnd w .left v t) :
    ((a.reword w t).cum .left 0 = v ∧ (a.reword w t).cum .right 0 = 0) ∧
    (∀ s, ∀ y ∈ (a.reword w t).sites s, y ≠ 0 → ∃ r : ℝ, a.zipChart t (realPt y) = realPt r ∧ (r ∈ w.marks ∨ 0 ≤ r)) ∧
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[Iio (a.η t).re] (a.η t).re) (𝓝 0) ∧
      ∀ y < (a.η t).re, a.zipChart t (realPt (p y)) = realPt y ∧
        ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t u := by
  classical
  obtain ⟨ht, hrec, -, hweight, -⟩ := he
  obtain ⟨T, U, hT, hU, hU0, hUt, hη, hUE, hR, hL, hZ⟩ := tip_data hg hW h0 htr ht
  have hx : (a.η t).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
  have ht0 : t ≠ 0 := fun h => by rw [h, hg.1.1] at hx; simp at hx
  have ht0' : 0 < t := pos_iff_ne_zero.2 ht0
  have htr0 : 0 < (t : ℝ) := NNReal.coe_pos.2 ht0'
  have htip : a.η (t : ℝ).toNNReal = ((a.η t).re : ℂ) := by
    rw [Real.toNNReal_coe]; exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact hrec.1)
  have hmin := first_record (Or.inr hrec)
  have hB := hη.hasBdryLimits hU hU0 t.coe_nonneg hT
  obtain ⟨hlim, hacc⟩ := N4_6ForwardBank.left_record_access hU hU0 hη htr0 hT hx htip hmin
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have htip' : LP.reflectC (a.η (t : ℝ).toNNReal) = ((-(a.η t).re : ℝ) : ℂ) := by
    rw [htip]; apply Complex.ext <;> simp [LP.reflectC]
  have hmin' : ∀ r ∈ Ico 0 (t : ℝ), LP.reflectC (a.η r.toNNReal) ≠ ((-(a.η t).re : ℝ) : ℂ) := fun r hr hh => by
    refine hmin r hr ?_
    have h1 := congrArg Complex.re hh
    have h2 := congrArg Complex.im hh
    simp [LP.reflectC] at h1 h2
    exact Complex.ext h1 (by rw [Complex.ofReal_im]; exact h2)
  have hiff := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hU.neg (by simp [hU0]) hη' htr0 hT
    (neg_pos.2 hx) htip' hmin'
  have hcolL : ∀ i, a.toDrive.left w i t = a.W t ↔ (a.η t).re ≤ w.xL i := fun i => by
    have h := hiff (-w.xL i)
    rw [hL i, ← hUt, neg_eq_iff_eq_neg]
    simpa using h
  have hback : ∀ j, ∃ r ≥ 0, a.zipChart t (realPt (a.toDrive.right w j t - a.W t)) = realPt r := fun j => by
    obtain ⟨y, hy, h1⟩ := back_right hU hU0 t.coe_nonneg hB (w.xR j)
    refine ⟨y, (hw.2.2.2 j).trans hy, ?_⟩
    rw [hR j, ← hUt]
    exact (hZ ht0' _ (by simp [Hbar])).trans (congrArg pt h1)
  have hcolR : ∀ j, a.toDrive.right w j t ≠ a.W t := fun j h => by
    obtain ⟨r, hr, h1⟩ := hback j
    rw [h, sub_self] at h1
    have h2 := (N4_6PostPhys.zipChart_geom hg hW h0 ht0' ht).2.2.2
    have h3 : a.η t = (r : ℂ) := OnePoint.coe_injective (h2.symm.trans (by rwa [realPt, Complex.ofReal_zero] at h1))
    rw [h3, Complex.ofReal_re] at hx
    exact absurd hr (not_le.2 hx)
  refine ⟨⟨?_, ?_⟩, fun s y hy hy0 => ?_, fun y => -rightImg (-U) (-y) t - U t, hlim, fun y hy => ⟨?_, ?_⟩⟩
  · rw [N4_6TipClass.cum_left_open, ← hweight]
    show (∑ i : Fin w.left.length, if a.toDrive.left w i t = a.W t then w.ρL i else 0) =
      ∑ i : Fin w.left.length, if |w.xL i| ≤ |(a.η t).re| then w.ρL i else 0
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hcolL i, abs_of_nonpos (hw.2.1 i), abs_of_neg hx, neg_le_neg_iff]
  · rw [N4_6TipClass.cum_right_open]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (hcolR j)
  · obtain ⟨b, hb⟩ := hy
    cases s
    · have hb' : (y, b) ∈ List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i) := by
        simpa [Word.atSide, Side.select, Stage.reword] using hb
      obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 hb'
      have hi' : a.toDrive.left w i t - a.W t = y := congrArg Prod.fst hi
      have h2 : w.xL i < (a.η t).re := by
        by_contra! h
        exact hy0 (by rw [← hi', (hcolL i).2 h, sub_self])
      refine ⟨w.xL i, ?_, Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))⟩
      rw [← hi', hL i, ← hUt]
      exact (hZ ht0' _ (by simp [Hbar])).trans (congrArg pt (hacc _ h2).2)
    · have hb' : (y, b) ∈ List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i) := by
        simpa [Word.atSide, Side.select, Stage.reword] using hb
      obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 hb'
      obtain ⟨r, hr, h1⟩ := hback j
      rw [show a.toDrive.right w j t - a.W t = y from congrArg Prod.fst hj] at h1
      exact ⟨r, h1, Or.inr hr⟩
  · exact (hZ ht0' _ (by simp [Hbar])).trans (congrArg pt (hacc y hy).2)
  · obtain ⟨u, hu⟩ := N4_6ForwardBank.left_record_live hU hU0 hη htr0 hT hx htip hmin hy
    exact ⟨u, (Ito.isForwardSol_iff_of_eqOn (hUE.mono (Icc_subset_Icc_right hT.le)) u).1 hu⟩

/-- **At a landing on the side `s`.** -/
theorem landing_facts {s : Side} {v : ℝ} (hw : w.ordered) (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) (he : a.landingEnd w s v t) :
    ((a.reword w t).cum s 0 = v ∧ (a.reword w t).cum s.opp 0 = 0) ∧
    (∀ s', ∀ y ∈ (a.reword w t).sites s', y ≠ 0 →
      ∃ r : ℝ, a.zipChart t (realPt y) = realPt r ∧ (r ∈ w.marks ∨ s.sign * r ≤ 0)) ∧
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[{y | s.sign * (a.η t).re < s.sign * y}] (a.η t).re) (𝓝 0) ∧
      ∀ y, s.sign * (a.η t).re < s.sign * y → a.zipChart t (realPt (p y)) = realPt y ∧
        ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t u := by
  cases s
  · have h1 : ∀ x y : ℝ, Side.left.sign * x < Side.left.sign * y ↔ y < x := fun x y => by simp [Side.sign]
    have h2 : ∀ x : ℝ, Side.left.sign * x ≤ 0 ↔ 0 ≤ x := fun x => by simp [Side.sign]
    simp only [h1, h2]
    exact landing_left hw hg hW h0 htr he
  · have h1 : ∀ x y : ℝ, Side.right.sign * x < Side.right.sign * y ↔ x < y := fun x y => by simp [Side.sign]
    have h2 : ∀ x : ℝ, Side.right.sign * x ≤ 0 ↔ x ≤ 0 := fun x => by simp [Side.sign]
    simp only [h1, h2]
    exact landing_right hw hg hW h0 htr he

end IGBlueprint.Lib.N62_8Fin
