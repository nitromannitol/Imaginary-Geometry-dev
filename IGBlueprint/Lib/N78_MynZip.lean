import IGBlueprint.Lib.N78_MxhTxt
import IGBlueprint.Lib.N18_1FinChrFacts
import IGBlueprint.Lib.N14_1FinTrcFwdImg
import IGBlueprint.Lib.N14_1FinTrcRomChr
import IGBlueprint.Lib.N11_4RnsTim

/-!
# Node 78.1, `MarkStep`: the chart of the slit and the marks of its word

`mks_zip`: for a word with its marks at `0` the mark of the slit is the image of `0`. `zip_in`: before the mark the chart has its values on the slit;
`zip_out`: beyond it the values are real points of the same side. `zip_two`: the chart is constant on no interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myn
open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N78_Mxh (mks)
open IGBlueprint.Lib.N14_1FinTrcFwd (img img_left img_right img_real zip_ext bdry)

attribute [-instance] IGBlueprint.curveTopology

variable {a : Stage} {t : ℝ≥0}

/-- The mark of the word of the slit. -/
theorem mks_zip (ha : a ∈ GoodSt) {l r : ℝ} (hm : a ∈ wordM (Word.adjacent l r)) (ht : 0 < t) (σ : Side) :
    mks (segWord (Word.adjacent l r) (a.segment t)) σ = img a t σ 0 := by
  rw [← StrongMarkov.reword_eq_segWord _ ha hm ht]
  obtain ⟨h1, h2⟩ := N18_1Fin.img_of_wordM ha hm t
  cases σ
  · have h3 := h1 ⟨0, by simp [Word.adjacent]⟩
    rw [img_left ha le_rfl, neg_zero, N6_4Fin.realDriver_coe]
    have h4 : (Word.adjacent l r).xL ⟨0, by simp [Word.adjacent]⟩ = 0 := rfl
    rw [h4, neg_zero] at h3
    exact congrArg (· - a.W t) h3
  · have h3 := h2 ⟨0, by simp [Word.adjacent]⟩
    rw [img_right ha le_rfl, N6_4Fin.realDriver_coe]
    have h4 : (Word.adjacent l r).xR ⟨0, by simp [Word.adjacent]⟩ = 0 := rfl
    rw [h4] at h3
    exact congrArg (· - a.W t) h3

/-- The image of `0` as a force point. -/
theorem img_loc (ha : a ∈ GoodSt) (σ : Side) : img a t σ 0 = N7_3Fin.loc σ a.toDrive.realDriver t 0 := by
  cases σ
  · rw [img_left ha le_rfl]; rfl
  · rw [img_right ha le_rfl]; rfl

/-- The images of the alive points are beyond the mark. -/
theorem loc_mono {W : ℝ → ℝ} {t : ℝ} (hW : N7_3Fin.Drv W t) {σ : Side} {y : ℝ} (hy : y ∈ σ.ray) :
    σ.sign * N7_3Fin.loc σ W t 0 ≤ σ.sign * N7_3Fin.loc σ W t y := by
  cases σ
  · have hy : y < 0 := by simpa [Side.ray, Side.sign] using hy
    have : rightImg (fun s => -W s) (-0) t ≤ rightImg (fun s => -W s) (-y) t :=
      rightImg_mono_index hW.cont.neg hW.pos.le (show -(0:ℝ) ≤ -y by linarith)
    show (-1 : ℝ) * (-rightImg (fun s => -W s) (-0) t - W t) ≤ -1 * (-rightImg (fun s => -W s) (-y) t - W t)
    linarith
  · have hy : 0 < y := by simpa [Side.ray, Side.sign] using hy
    have := rightImg_mono_index hW.cont hW.pos.le hy.le
    show (1 : ℝ) * (rightImg W 0 t - W t) ≤ 1 * (rightImg W y t - W t)
    linarith

/-- **Before the mark the values are on the slit.** -/
theorem zip_in (ha : a ∈ GoodSt) (ht : 0 < t) {σ : Side} {x : ℝ} (hx : x ∈ σ.ray) (h : σ.sign * x < σ.sign * img a t σ 0) :
    a.zipChart t (realPt x) ∈ (a.segment t).trace := by
  rcases N14_1FinTrcRom.ray_val ha ht hx with h1 | ⟨y, hy, -, al, e⟩
  · exact h1
  · have hW := N14_1FinTrcRom.drv_of ha ht
    have h2 := loc_mono hW hy
    rw [hW.loc_self (by simpa [Side.ray] using hy) al, e, ← img_loc ha] at h2
    exact absurd h (not_lt.2 h2)

/-- **Beyond the mark the values are real.** -/
theorem zip_out (ha : a ∈ GoodSt) (ht : 0 < t) {σ : Side} {x : ℝ} (h : σ.sign * img a t σ 0 < σ.sign * x) :
    ∃ y ∈ σ.ray, a.zipChart t (realPt x) = realPt y := by
  have hW := N14_1FinTrcRom.drv_of ha ht
  rw [img_loc ha] at h
  obtain ⟨z, hz, al, e⟩ := hW.surj (m := 0) (by simp) h
  have hzr : z ∈ σ.ray := by simpa [Side.ray] using hz
  exact ⟨z, hzr, e ▸ (N6_4Fin.cut_of ha ht).zip al⟩

theorem zip_cont (ha : a ∈ GoodSt) (ht : 0 < t) : Continuous fun x : ℝ => a.zipChart t (realPt x) := by
  obtain ⟨U, -, C⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  exact C.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N9_8.realPt_mem_closure_half x

theorem zip_mem (ha : a ∈ GoodSt) (ht : 0 < t) (x : ℝ) : a.zipChart t (realPt x) ∈ closure half :=
  (N10_7Fin.zp_stage (a := a) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)).1.maps (N9_8.realPt_mem_closure_half x)

/-- The chart is constant on no interval. -/
theorem zip_two (ha : a ∈ GoodSt) (ht : 0 < t) {x y : ℝ} (hxy : x < y) (c : Sph) : ¬ ∀ u ∈ Ioo x y, a.zipChart t (realPt u) = c := fun h => by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := ha.2.1 ▸ ha.1.1
  have hb := bdry (t := t) ha
  have h0 := h ((x + y) / 2) ⟨by linarith, by linarith⟩
  rw [zip_ext ha ht] at h0
  refine N11_4Rns.not_const (isLoewnerTrace_of_isGeneratingTrace hγ) (continuous_realDriver ha) (realDriver_zero ha) t.coe_nonneg hxy
    (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv a.toDrive.realDriver t) (((x + y) / 2 : ℝ) : ℂ)) fun u hu => ?_
  have h1 := h u hu
  rw [zip_ext ha ht, ← h0] at h1
  rw [← OnePoint.coe_injective h1]
  exact hb.tendsto (by simp [QuantumZipper.Hbar])

end IGBlueprint.Lib.N78_Myn
