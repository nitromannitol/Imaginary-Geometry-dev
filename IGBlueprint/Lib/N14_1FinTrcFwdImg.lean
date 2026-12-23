import IGBlueprint.Lib.N11_3FinAft
import IGBlueprint.Lib.N14_2Mark
import IGBlueprint.Lib.N62_8FinDetMrk

/-!
# The images of the marks behind a slit

`img_real`: the image of a mark is taken by the chart of the slit to a real point. `img_between`: a point between the images of two marks `m`, `m'` is taken
to a real point between `m` and `m'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.StrongMarkov
open QuantumZipper (Hbar fwdMapInv)

local notation "HH" => QuantumZipper.H

/-- A value between the images of two force points. -/
theorem val_between {W : ℝ → ℝ} (hW : Continuous W) {t m m' c : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (h1 : rightImg W m t < c) (h2 : c < rightImg W m' t) :
    ∃ z, m < z ∧ z ≤ m' ∧ Alive W z t ∧ gImg W z t = c := by
  obtain ⟨z, z0, za, zc⟩ := Restart.FCAux79.exists_alive_gImg_eq hW ht ((rightImg_mono_index hW ht hm).trans_lt h1)
  have key : ∀ q, q ≠ z → (rightImg W q t ≤ c ↔ q < z) := fun q hq => zc ▸ Restart.FCAux79.rightImg_le_gImg_iff hW ht za hq
  refine ⟨z, ?_, ?_, za, zc⟩
  · rcases eq_or_ne m z with e | e
    · rw [e, rightImg_eq_gImg hW ht za, zc] at h1; exact absurd h1 (lt_irrefl _)
    · exact (key m e).1 h1.le
  · by_contra h
    rw [not_le] at h
    exact absurd ((key m' h.ne).2 h) (not_le.2 h2)

variable {a : Stage} {t : ℝ≥0}

/-- The image of a point of the side `i`. -/
def img (a : Stage) (t : ℝ≥0) (i : Side) (m : ℝ) : ℝ := a.imageOf i m t - a.W t

theorem bdry (ha : a ∈ GoodSt) : HasBdryLimits (fwdMapInv a.toDrive.realDriver t) := by
  have hγ : IsGeneratingTrace a.W ⊤ a.η := ha.2.1 ▸ ha.1.1
  exact (isLoewnerTrace_of_isGeneratingTrace hγ).hasBdryLimits (continuous_realDriver ha) (realDriver_zero ha) t.coe_nonneg

theorem zip_ext (ha : a ∈ GoodSt) (ht : 0 < t) (u : ℝ) : a.zipChart t (realPt u) = pt (extendFrom HH (fwdMapInv a.toDrive.realDriver t) (u : ℂ)) := by
  rw [LiftedFuture.zipChart_eq_uz ha ht (N2_9.realPt_mem_closure_half u)]
  exact N6_3Rest.uz_pt (u := (u : ℂ)) (by show 0 ≤ (u : ℂ).im; simp)

theorem img_right (ha : a ∈ GoodSt) {m : ℝ} (hm : 0 ≤ m) : img a t .right m = rightImg a.toDrive.realDriver m t - a.toDrive.realDriver t := by
  unfold img; rw [N11_3Fin.image_right ha hm]; simp [Drive.realDriver]; rfl

theorem img_left (ha : a ∈ GoodSt) {m : ℝ} (hm : m ≤ 0) :
    img a t .left m = -rightImg (fun s => -a.toDrive.realDriver s) (-m) t - a.toDrive.realDriver t := by
  unfold img; rw [N11_3Fin.image_left ha hm]; simp [Drive.realDriver]

theorem img_real (ha : a ∈ GoodSt) (ht : 0 < t) (i : Side) {m : ℝ} (hm : 0 ≤ i.sign * m) :
    (∃ y, a.zipChart t (realPt (img a t i m)) = realPt y) ∧ 0 ≤ i.sign * img a t i m := by
  have hW := continuous_realDriver ha
  have h0 := realDriver_zero ha
  cases i <;> simp only [Side.sign] at hm ⊢
  · have hm' : m ≤ 0 := by linarith
    obtain ⟨y, -, h1⟩ := N62_8Fin.back_left hW h0 t.coe_nonneg (bdry ha) m
    refine ⟨⟨y, ?_⟩, ?_⟩
    · rw [zip_ext ha ht, img_left ha hm']; exact congrArg pt h1
    · rw [img_left ha hm']
      have := le_rightImg (w := fun s => -a.toDrive.realDriver s) hW.neg (-m) t.coe_nonneg
      linarith
  · have hm' : 0 ≤ m := by linarith
    obtain ⟨y, -, h1⟩ := N62_8Fin.back_right hW h0 t.coe_nonneg (bdry ha) m
    refine ⟨⟨y, ?_⟩, ?_⟩
    · rw [zip_ext ha ht, img_right ha hm']; exact congrArg pt h1
    · rw [img_right ha hm']
      have := le_rightImg hW m t.coe_nonneg
      linarith

theorem img_between (ha : a ∈ GoodSt) (ht : 0 < t) (i : Side) {m m' x : ℝ} (hm : 0 ≤ i.sign * m) (hm' : 0 ≤ i.sign * m')
    (h1 : i.sign * img a t i m < i.sign * x) (h2 : i.sign * x < i.sign * img a t i m') :
    ∃ z, i.sign * m < i.sign * z ∧ i.sign * z ≤ i.sign * m' ∧ a.zipChart t (realPt x) = realPt z := by
  have hW := continuous_realDriver ha
  have h0 := realDriver_zero ha
  cases i <;> simp only [Side.sign] at *
  · rw [img_left ha (by linarith)] at h1 h2
    obtain ⟨z, z1, z2, za, zc⟩ := val_between (W := fun s => -a.toDrive.realDriver s) hW.neg (c := -x - a.toDrive.realDriver t) t.coe_nonneg (m := -m) (m' := -m')
      (by linarith) (by linarith) (by linarith)
    refine ⟨-z, by linarith, by linarith, ?_⟩
    have h3 := Sec5.Prop51H.extendFrom_eq_of_alive_neg hW h0 t.coe_nonneg (bdry ha) (a := -z) (by rw [neg_neg]; exact za)
    rw [neg_neg, rightImg_eq_gImg (w := fun s => -a.toDrive.realDriver s) hW.neg t.coe_nonneg za, zc] at h3
    rw [zip_ext ha ht]
    refine congrArg pt (Eq.trans ?_ h3)
    congr 2; ring
  · rw [img_right ha (by linarith)] at h1 h2
    obtain ⟨z, z1, z2, za, zc⟩ := val_between hW (c := x + a.toDrive.realDriver t) t.coe_nonneg (m := m) (m' := m') (by linarith) (by linarith) (by linarith)
    refine ⟨z, by linarith, by linarith, ?_⟩
    have h3 := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' (bdry ha) hW h0 t.coe_nonneg (by simp [Hbar] : (z : ℂ) ∈ Hbar) (WangWu.isForwardSol_of_alive hW za)
    have h4 : cflow a.toDrive.realDriver z t = x := by
      have : a.toDrive.realDriver t + cflow a.toDrive.realDriver z t = x + a.toDrive.realDriver t := zc
      linarith
    rw [zip_ext ha ht, ← h4]
    exact congrArg pt h3

end IGBlueprint.Lib.N14_1FinTrcFwd
