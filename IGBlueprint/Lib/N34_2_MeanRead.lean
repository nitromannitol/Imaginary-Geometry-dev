import IGBlueprint.Lib.N34_2_PastRead
import IGBlueprint.Lib.N21_1DiskCoordRead
import IGBlueprint.Lib.N21_1DiskMeanExpr
import IGBlueprint.Lib.N21_1DiskMean
import IGBlueprint.Lib.N21_2ReciprocalRead

/-!
A Borel read of the mean of the surviving field, paired with a test, from the code of the
radial path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

open IGBlueprint IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

def meanPt (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) (p : RadialCode × ℂ) : ℝ :=
  let X := diskCoordRead a q p.2 ((p.1, t), 0)
  C + (diskAngleTerm q 2 X.1 X.2.2.1 + ∑ i : a.Idx, diskAngleTerm q (a.ρ i) (X.2.1 i) X.2.2.1 +
    ((a.strength q : ℂ) + (b : ℂ) * I) * X.2.2.2.1 - (chi q : ℂ) * X.2.2.2.2).im

theorem measurable_meanPt (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) :
    Measurable (meanPt a q b C t) := by
  have hcis : Measurable cis :=
    Complex.continuous_exp.measurable.comp (Complex.measurable_ofReal.mul_const Complex.I)
  have hA : ∀ ρ : ℝ, Measurable (fun y : ℝ × ℂ => diskAngleTerm q ρ y.1 y.2) := by
    intro ρ
    unfold diskAngleTerm
    have h1 : Measurable (fun y : ℝ × ℂ => cis (-y.1)) := hcis.comp measurable_fst.neg
    exact (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)).sub
      (measurable_const.mul (Complex.measurable_log.comp
        (measurable_const.sub (measurable_snd.mul h1))))
  have hQ : Measurable radQ := by
    unfold radQ
    exact (measurable_const.add measurable_id).div (measurable_const.sub measurable_id)
  have hD : Measurable radialDerivFactor := by
    unfold radialDerivFactor
    exact (measurable_const.div ((measurable_const.sub measurable_id).pow_const _)).sub_const _
  have hW : Measurable (fun p : RadialCode × ℂ => (decodeRadial p.1).W t) :=
    measurable_decodeRadial_W.comp (measurable_fst.prodMk measurable_const)
  have hV : ∀ i : ℕ, Measurable (fun p : RadialCode × ℂ => (decodeRadial p.1).V i t) :=
    fun i => (measurable_decodeRadial_V i).comp (measurable_fst.prodMk measurable_const)
  have hg : Measurable (fun p : RadialCode × ℂ => diskMapRead (p.1.1, t, p.2)) :=
    measurable_diskMapRead.comp (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_snd))
  have hI : Measurable (fun y : (RadialCode × ℂ) × ℝ =>
      diskImageRead y.1.2 (y.1.1, y.2.toNNReal)) := by
    unfold diskImageRead
    have hu : Measurable (fun y : (RadialCode × ℂ) × ℝ => y.2.toNNReal) :=
      continuous_real_toNNReal.measurable.comp measurable_snd
    exact (measurable_diskMapRead.comp
        (measurable_fst.fst.fst.prodMk (hu.prodMk measurable_fst.snd))).mul
      (hcis.comp (measurable_decodeRadial_W.comp (measurable_fst.fst.prodMk hu)).neg)
  have hL : Measurable (fun p : RadialCode × ℂ =>
      ∫ u in (0:ℝ)..(t:ℝ), radQ (diskImageRead p.2 (p.1, u.toNNReal))) :=
    measurable_complex_primitive (g := fun (p : RadialCode × ℂ) u =>
      radQ (diskImageRead p.2 (p.1, u.toNNReal))) (hQ.comp hI) (T := fun _ => t) measurable_const
  have hM : Measurable (fun p : RadialCode × ℂ =>
      ∫ u in (0:ℝ)..(t:ℝ), radialDerivFactor (diskImageRead p.2 (p.1, u.toNNReal))) :=
    measurable_complex_primitive (g := fun (p : RadialCode × ℂ) u =>
      radialDerivFactor (diskImageRead p.2 (p.1, u.toNNReal))) (hD.comp hI) (T := fun _ => t)
      measurable_const
  have h2 : Measurable (fun p : RadialCode × ℂ =>
      diskAngleTerm q 2 ((decodeRadial p.1).W t - Real.sqrt q * 0) (diskMapRead (p.1.1, t, p.2))) :=
    (hA 2).comp ((hW.sub measurable_const).prodMk hg)
  have h3 : Measurable (fun p : RadialCode × ℂ =>
      ∑ i : a.Idx, diskAngleTerm q (a.ρ i) ((decodeRadial p.1).V i.val t)
        (diskMapRead (p.1.1, t, p.2))) :=
    Finset.measurable_sum _ fun i _ => (hA _).comp ((hV i.val).prodMk hg)
  exact measurable_const.add (Complex.measurable_im.comp
    (((h2.add h3).add (measurable_const.mul hL)).sub (measurable_const.mul hM)))

theorem meanPt_past (a : CircleWord) (q b C : ℝ) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) {z : ℂ} (hz : z ∈ r.dom t) :
    meanPt a q b C t (encodePast r t, z) = r.survivorMean a q b C t z := by
  have h : diskCoordRead a q z ((encodePast r t, t), 0) = diskCoordAt a q r 0 z t :=
    diskCoordRead_past a q hc 0 z t hz
  unfold meanPt
  simp only [h]
  rw [radial_survivorMean_complex]
  unfold diskCoordAt
  simp

theorem survivorMean_reciprocal (r : Radial) (w v ρ q b C : ℝ) (t : ℝ≥0) (z : ℂ) :
    r.survivorMean (CircleWord.reciprocal w v ρ) q b C t z =
      r.survivorMean (CircleWord.reciprocal 0 0 ρ) q b C t z := by
  rw [radial_survivorMean_complex, radial_survivorMean_complex]
  rfl

def meanRead (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) (φ : ℂ → ℝ) (c : RadialCode) : ℝ :=
  ∫ z, meanPt a q b C t (c, z) * φ z

theorem measurable_meanRead (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) {φ : ℂ → ℝ}
    (hφ : Measurable φ) : Measurable (meanRead a q b C t φ) := by
  have h : Measurable (fun p : RadialCode × ℂ => meanPt a q b C t p * φ p.2) :=
    (measurable_meanPt a q b C t).mul (hφ.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem meanRead_past (a : CircleWord) (q b C : ℝ) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) {φ : ℂ → ℝ}
    (hφ : tsupport φ ⊆ r.dom t) :
    meanRead a q b C t φ (encodePast r t) = against (r.survivorMean a q b C t) φ := by
  unfold meanRead against
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [meanPt_past a q b C hc t (hφ hz)]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem measurable_encodePast (t : ℝ≥0) : Measurable (fun r : Radial => encodePast r t) := by
  have h : Measurable (fun a : Angle × (ℕ → Angle) × ℝ≥0∞ =>
      ((enc a.1, (fun i => enc (a.2.1 i), a.2.2)) : RadialCode)) := by
    refine (IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => ?_).prodMk measurable_snd.snd)
    exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
      ((measurable_pi_apply i).comp measurable_snd.fst)
  exact h.comp (IGBlueprint.Lib.N21_2.measurable_radial_past t)

/-- The record of the past is the record. -/
theorem record_past (r : Radial) (a : CircleWord) (t : ℝ≥0) :
    Radial.record ⟨(r.past t).1, (r.past t).2.1, (r.past t).2.2⟩ a t = r.record a t := by
  unfold Radial.record Radial.past Radial.atCut
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_)
  · funext s
    simp [← min_assoc]
  · funext i s
    simp [← min_assoc]
  · by_cases h : r.life ≤ (t : ℝ≥0∞)
    · simp [h]
    · simp [h]
  · simp

end IGBlueprint.Lib.N34_2
