import IGBlueprint.Lib.N4_1ImageSmp
import IGBlueprint.Lib.N4_1ItoImage

/-!
# Node 4.1, the law of the image: the change of drift is bounded

* `thD`: the change of drift `θ`; `bD`: what is left of the drift of the driver of `A`. They are
  chosen so that the driver of `B` in its own clock has the drift of the word of `B`.
* `Smp.thD_le`: `θ` is bounded by a constant that does not depend on the sample, at every time
  without collision.
* `Smp.bD_int`, `Smp.bD_le`: `bD` is integrable, with an integral bounded by such a constant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- The total weight of a word. -/
def tw (w : Word) : ℝ := tm w.left + tm w.right

theorem tw_nonneg (w : Word) : 0 ≤ tw w := add_nonneg (tm_nonneg _) (tm_nonneg _)

/-- The derivative of the chart at the driver. -/
def Dt (a : Stage) (f : ℝ≥0 → ℂ → ℂ) (u : ℝ) : ℝ := dR f u (a.toDrive.realDriver u)
/-- The second derivative of the chart at the driver. -/
def Ht (a : Stage) (f : ℝ≥0 → ℂ → ℂ) (u : ℝ) : ℝ := hR f u (a.toDrive.realDriver u)

/-- The drift of the driver of `A` after the change of law, over `√q`. -/
def bD (q : ℝ) (B : Launch) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) (u : ℝ) : ℝ :=
  (Dt a f u * wdrift B.word b.toDrive.realDriver (clockAt s S u) +
    (3 - q / 2) * (Ht a f u / Dt a f u)) / √q

/-- The change of drift. -/
def thD (q : ℝ) (A B : Launch) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) (u : ℝ) :
    ℝ := wdrift A.word a.toDrive.realDriver u / √q - bD q B a b S s f u

/-- The bound of the change of drift. -/
def cth (q K : ℝ) (A B : Launch) : ℝ :=
  (tw A.word * (2 * K ^ 2) + K * (tw B.word * K ^ 2) + |3 - q / 2| * K ^ 2) / √q

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ}

variable (H : Smp q N A B l r K a b S s f β)
include H

omit H in
theorem toNN {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    t.toNNReal ≤ S ∧ ((t.toNNReal : ℝ≥0) : ℝ) = t :=
  ⟨Real.toNNReal_le_iff_le_coe.2 ht.2, Real.coe_toNNReal _ ht.1⟩

theorem Smp.Dt_bd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    K⁻¹ ≤ Dt a f t ∧ Dt a f t ≤ K ∧ |Ht a f t| ≤ K := by
  obtain ⟨h1, h2, h3, -⟩ := H.real.bd t ht _ (H.real.driver_mem ht)
  exact ⟨h1, h2, h3⟩

theorem Smp.ratio_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) : |Ht a f t / Dt a f t| ≤ K ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := H.Dt_bd ht
  have hK := H.K_pos
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  rw [abs_div, abs_of_pos (hKi.trans_le h1)]
  calc |Ht a f t| / Dt a f t ≤ K / K⁻¹ := div_le_div₀ hK.le h3 hKi h1
    _ = K ^ 2 := by field_simp

/-- No mark of `A` is at the driver, at almost every time. -/
theorem Smp.ae_free : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) S →
    (∀ p ∈ A.word.right, rightImg a.toDrive.realDriver p.1 t ≠ a.toDrive.realDriver t) ∧
      ∀ p ∈ A.word.left, limg a.toDrive.realDriver p.1 t ≠ a.toDrive.realDriver t := by
  have hord := H.two.hA.1.1
  have h1 : ∀ᵐ t : ℝ, ∀ i : Fin A.word.right.length, t ∈ Icc (0 : ℝ) S →
      a.toDrive.realDriver t ≠ rightImg a.toDrive.realDriver (A.word.xR i) t :=
    ae_all_iff.2 fun i => (H.solR (hord.2.2.2 i)).ne
  have h2 : ∀ᵐ t : ℝ, ∀ i : Fin A.word.left.length, t ∈ Icc (0 : ℝ) S →
      a.toDrive.realDriver t ≠ limg a.toDrive.realDriver (A.word.xL i) t :=
    ae_all_iff.2 fun i => (H.solL (hord.2.1 i)).ne
  filter_upwards [h1, h2] with t h1 h2 ht
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨i, hi⟩ := mem_right hp
    rw [← hi]; exact (h1 i ht).symm
  · obtain ⟨i, hi⟩ := mem_left hp
    rw [← hi]; exact (h2 i ht).symm

/-- **The change of drift is bounded.** -/
theorem Smp.thD_le : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) S → |thD q A B a b S s f t| ≤ cth q K A B := by
  filter_upwards [H.ae_free] with t h ht
  obtain ⟨h1, h2⟩ := h ht
  obtain ⟨hS, he⟩ := toNN ht
  have hR := (H.side_right hS).drift (H.loc hS) (by rw [he]; exact h1)
  have hL := (H.side_left hS).drift (H.loc hS) (by rw [he]; exact h2)
  rw [← clock_coe hS] at hR hL
  simp only [he] at hR hL
  have hr := H.ratio_le ht
  have hsq : 0 ≤ √q := Real.sqrt_nonneg q
  unfold thD bD cth
  rw [← sub_div, abs_div, abs_of_nonneg hsq]
  refine div_le_div_of_nonneg_right ?_ hsq
  have hr' : |(3 - q / 2) * (Ht a f t / Dt a f t)| ≤ |3 - q / 2| * K ^ 2 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  unfold wdrift tw
  simp only [gapInv]
  set RA := msum A.word.right fun p => (a.toDrive.realDriver t - rightImg a.toDrive.realDriver p t)⁻¹
  set LA := msum A.word.left fun p => (a.toDrive.realDriver t - limg a.toDrive.realDriver p t)⁻¹
  set RB := msum B.word.right fun p => (b.toDrive.realDriver (clockAt s S t) -
    rightImg b.toDrive.realDriver p (clockAt s S t))⁻¹
  set LB := msum B.word.left fun p => (b.toDrive.realDriver (clockAt s S t) -
    limg b.toDrive.realDriver p (clockAt s S t))⁻¹
  have e : LA + RA - (Dt a f t * (LB + RB) + (3 - q / 2) * (Ht a f t / Dt a f t)) =
      (RA - Dt a f t * RB) + (LA - Dt a f t * LB) - (3 - q / 2) * (Ht a f t / Dt a f t) := by ring
  rw [e]
  have hR' : |RA - Dt a f t * RB| ≤ _ := hR
  have hL' : |LA - Dt a f t * LB| ≤ _ := hL
  calc _ ≤ |(RA - Dt a f t * RB) + (LA - Dt a f t * LB)| +
        |(3 - q / 2) * (Ht a f t / Dt a f t)| := abs_sub _ _
    _ ≤ (|RA - Dt a f t * RB| + |LA - Dt a f t * LB|) + |3 - q / 2| * K ^ 2 :=
        add_le_add (abs_add_le _ _) hr'
    _ ≤ _ := by linarith

/-! ### The integral of the drift of `B` -/

theorem Smp.wdB_int : IntervalIntegrable (wdrift B.word b.toDrive.realDriver) volume 0 (s S) :=
  intervalIntegrable_wdrift H.two.wb B.word (s S)

/-- The seed images of the image driver are bounded. -/
theorem Smp.seed_le : |rightImg b.toDrive.realDriver 0 (s S)| ≤ bigM K (B.wall l) ∧
    |limg b.toDrive.realDriver 0 (s S)| ≤ bigM K (B.wall l) := by
  have hS : (S : ℝ≥0) ≤ S := le_rfl
  have h1 := H.corr_right (x := 0) ⟨le_rfl, H.two.zero_mem.2⟩ hS
  have h2 := H.corr_left (x := 0) ⟨H.two.zero_mem.1, le_rfl⟩ hS
  rw [wall_origin H.two.hA, wall_origin H.two.hB] at h1 h2
  rw [← h1, ← h2]
  exact ⟨(H.real.jet.bd S (coe_mem hS) _ (H.inside_right le_rfl H.two.setup.Ar hS)).1,
    (H.real.jet.bd S (coe_mem hS) _ (H.inside_left le_rfl H.two.setup.Al hS)).1⟩

theorem Smp.wdB_le : ∫ u in (0 : ℝ)..s S, |wdrift B.word b.toDrive.realDriver u| ≤
    tw B.word * bigM K (B.wall l) := by
  have hord := H.two.hB.1.1
  have h0 : (0 : ℝ) ≤ s S := NNReal.coe_nonneg _
  have sR := H.solBR (p := 0) le_rfl
  have sL := H.solBL (p := 0) le_rfl
  have eR := sR.eq (s S) ⟨h0, le_rfl⟩
  have eL := sL.eq (s S) ⟨h0, le_rfl⟩
  rw [zero_add] at eR eL
  have hb := H.seed_le
  set g := b.toDrive.realDriver with hgdef
  have hgc : Continuous g := H.two.wb
  have hpt : ∀ᵐ u : ℝ, u ∈ Ioc (0 : ℝ) (s S) → |wdrift B.word g u| ≤
      tm B.word.left * -(2 / (limg g 0 u - g u)) + tm B.word.right * (2 / (rightImg g 0 u - g u)) := by
    filter_upwards [sR.ne, sL.ne] with u h1 h2 hu
    have hu' : u ∈ Icc (0 : ℝ) (s S) := Ioc_subset_Icc_self hu
    have g1 : 0 < rightImg g 0 u - g u :=
      sub_pos.2 (lt_of_le_of_ne (le_rightImg hgc 0 hu'.1) (h1 hu'))
    have g2 : 0 < g u - limg g 0 u := by
      refine sub_pos.2 (lt_of_le_of_ne ?_ (h2 hu').symm)
      have : -g u ≤ rightImg (fun s => -g s) (-0) u := le_rightImg H.wbn (-0) hu'.1
      unfold limg
      linarith
    have k2 : -(2 / (limg g 0 u - g u)) = 2 / (g u - limg g 0 u) := by
      rw [show limg g 0 u - g u = -(g u - limg g 0 u) by ring, div_neg, neg_neg]
    unfold wdrift
    refine (abs_add_le _ _).trans (add_le_add (abs_msum_le fun p hp => ?_)
      (abs_msum_le fun p hp => ?_))
    · obtain ⟨i, hi⟩ := mem_left hp
      have hp0 : p.1 ≤ 0 := hi ▸ hord.2.1 i
      have h3 : limg g p.1 u ≤ limg g 0 u :=
        neg_le_neg (rightImg_mono_index H.wbn hu'.1 (neg_le_neg hp0))
      rw [k2, abs_of_pos (inv_pos.2 (by linarith)), inv_eq_one_div]
      exact div_le_div₀ zero_le_two one_le_two g2 (by linarith)
    · obtain ⟨i, hi⟩ := mem_right hp
      have hp0 : 0 ≤ p.1 := hi ▸ hord.2.2.2 i
      have h3 := rightImg_mono_index hgc hu'.1 hp0
      rw [gapInv, abs_inv, abs_sub_comm, abs_of_pos (by linarith), inv_eq_one_div]
      exact div_le_div₀ zero_le_two one_le_two g1 (by linarith)
  have hi1 := (sL.int.neg.const_mul (tm B.word.left)).add (sR.int.const_mul (tm B.word.right))
  have hmono := intervalIntegral.integral_mono_ae_restrict h0 H.wdB_int.abs hi1 (by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioc).2 hpt)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add (sL.int.neg.const_mul _) (sR.int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have e1 : (∫ u in (0 : ℝ)..s S, (-fun u => 2 / (limg g 0 u - g u)) u) = -limg g 0 (s S) := by
    rw [eL]; exact intervalIntegral.integral_neg
  rw [e1, ← eR, tw, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb.2) (tm_nonneg _))
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb.1) (tm_nonneg _))

/-! ### The drift read in the clock of `A` -/

/-- Integrability in the image clock gives integrability in the clock of `A`. -/
theorem Smp.pull_int {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 (s S)) :
    IntervalIntegrable (fun u => Dt a f u ^ 2 * φ (clockAt s S u)) volume 0 S := by
  have R := H.real
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le S.coe_nonneg]
  refine (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g := φ) R.cs.continuousOn R.ds
    (fun t _ => sq_nonneg _) S.coe_nonneg).mpr ?_
  rw [R.s0, clock_last]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg _)).1 hφ

theorem Smp.pull_eq (φ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    ∫ u in (0 : ℝ)..t, Dt a f u ^ 2 * φ (clockAt s S u) = ∫ u in (0 : ℝ)..clockAt s S t, φ u :=
  integral_on_image H.real.cs.continuousOn H.real.s0 H.real.ds
    (Eventually.of_forall fun _ _ => rfl) ht

theorem Smp.Dt_cont : ContinuousOn (Dt a f) (Icc (0 : ℝ) S) := H.two.setup.speed_cont

theorem Smp.Ht_cont : ContinuousOn (Ht a f) (Icc (0 : ℝ) S) := by
  have R := H.real
  refine R.jet.ch.comp (continuous_id.prodMk R.cw).continuousOn fun t ht => ⟨⟨ht, mem_univ _⟩, ?_⟩
  have hKi : 0 < K⁻¹ := inv_pos.2 H.K_pos
  exact ⟨by have := R.gL t ht; show endAt a S (A.wall l) t < a.toDrive.realDriver t; linarith,
    by have := R.gU t ht; show a.toDrive.realDriver t < endAt a S (A.wall r) t; linarith⟩

theorem Smp.wdB_pull : IntervalIntegrable
    (fun u => wdrift B.word b.toDrive.realDriver (clockAt s S u)) volume 0 S := by
  have hKi : 0 < K⁻¹ := inv_pos.2 H.K_pos
  have hne : ∀ t ∈ Icc (0 : ℝ) S, Dt a f t ≠ 0 := fun t ht => (hKi.trans_le (H.Dt_bd ht).1).ne'
  have h := (H.pull_int H.wdB_int).mul_continuousOn (g := fun u => (Dt a f u ^ 2)⁻¹) (by
    rw [uIcc_of_le S.coe_nonneg]
    exact (H.Dt_cont.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hne t ht))
  refine h.congr fun u hu => ?_
  rw [uIoc_of_le S.coe_nonneg] at hu
  have := hne u (Ioc_subset_Icc_self hu)
  field_simp

theorem Smp.bD_int : IntervalIntegrable (bD q B a b S s f) volume 0 S := by
  have hKi : 0 < K⁻¹ := inv_pos.2 H.K_pos
  have h1 := H.wdB_pull.continuousOn_mul (g := Dt a f) (by
    rw [uIcc_of_le S.coe_nonneg]; exact H.Dt_cont)
  have h2 : IntervalIntegrable (fun u => (3 - q / 2) * (Ht a f u / Dt a f u)) volume 0 S := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le S.coe_nonneg]
    exact continuousOn_const.mul (H.Ht_cont.div H.Dt_cont fun t ht =>
      (hKi.trans_le (H.Dt_bd ht).1).ne')
  exact (h1.add h2).div_const _

/-- The bound of the integral of the remaining drift. -/
def cb (q K : ℝ) (B : Launch) (l : ℝ) : ℝ :=
  (K ^ 3 * (tw B.word * bigM K (B.wall l)) + |3 - q / 2| * K ^ 3) / √q

/-- **The remaining drift has a bounded integral.** -/
theorem Smp.bD_le : ∫ u in (0 : ℝ)..S, |bD q B a b S s f u| ≤ cb q K B l := by
  have hK := H.K_pos
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  have hsq : 0 ≤ √q := Real.sqrt_nonneg q
  set φ : ℝ → ℝ := fun u => |wdrift B.word b.toDrive.realDriver u|
  have hφ := H.pull_int (φ := φ) H.wdB_int.abs
  have hi := ((hφ.const_mul (K ^ 3)).add
    (intervalIntegrable_const (c := |3 - q / 2| * K ^ 2))).div_const √q
  have hmono := intervalIntegral.integral_mono_on S.coe_nonneg H.bD_int.abs hi (fun u hu => ?_)
  · refine hmono.trans ?_
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hφ.const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, H.pull_eq φ (coe_mem le_rfl),
      clock_last, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold cb
    refine div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left H.wdB_le (by positivity)) ?_) hsq
    calc (S : ℝ) * (|3 - q / 2| * K ^ 2) ≤ K * (|3 - q / 2| * K ^ 2) :=
          mul_le_mul_of_nonneg_right H.real.TK (by positivity)
      _ = _ := by ring
  · obtain ⟨h1, h2, h3⟩ := H.Dt_bd hu
    have hD : 0 < Dt a f u := hKi.trans_le h1
    show |bD q B a b S s f u| ≤ (K ^ 3 * (Dt a f u ^ 2 * φ (clockAt s S u)) + _) / √q
    unfold bD
    rw [abs_div, abs_of_nonneg hsq]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hsq
    · rw [abs_mul, abs_of_pos hD, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc Dt a f u ≤ K := h2
        _ = K ^ 3 * (K⁻¹) ^ 2 := by field_simp
        _ ≤ K ^ 3 * Dt a f u ^ 2 := by gcongr
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (H.ratio_le hu) (abs_nonneg _)

end IGBlueprint.Lib.N4_1Image
