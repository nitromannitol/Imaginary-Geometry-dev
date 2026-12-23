import IGBlueprint.Lib.N4_1ImageIto

/-!
# Node 4.1, the law of the image: the driver of `B` runs a local path of its word

`Smp.pathB`: if `γ` is the driver of `B` minus the drift of the word of `B`, over `√q`, then the
driver of `B` with the geometric images of its marks is a local path of the word of `B` with
Brownian path `γ` before the end of the common history.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ}

variable (H : Smp q N A B l r K a b S s f β)
include H

theorem Smp.geoA (hS : 0 < S) : IsSLEPathUpTo q A.word.xL A.word.xR A.word.ρL A.word.ρR a.W
    (imgL A.word a.toDrive.realDriver) (imgR A.word a.toDrive.realDriver) β S :=
  geom_path (H.path.isSLEPathUpTo H.two.chart.life) H.two.setup.cw (by exact_mod_cast hS)

/-- Every time of the image clock is reached. -/
theorem Smp.onto {u : ℝ≥0} (hu : u ≤ s S) : ∃ t ≤ S, s t = u := by
  obtain ⟨t, ht, h1, h2⟩ := H.two.setup.clock_onto (u := u) ⟨u.coe_nonneg, hu⟩
  exact ⟨t.toNNReal, (toNN ht).1, by rw [h2, Real.toNNReal_coe]⟩

/-- No threshold before the end, on the side of `A`. -/
theorem Smp.not_thrA (hS : 0 < S) {t : ℝ≥0} (ht : t < S) :
    ¬ ForceWord.ThresholdCondition A.word.ρL A.word.ρR (a.toDrive.realDriver t)
      (fun i => limg a.toDrive.realDriver (A.word.xL i) t)
      (fun i => rightImg a.toDrive.realDriver (A.word.xR i) t) := by
  have h := (H.geoA hS).not_threshold (t := t) (by exact_mod_cast ht)
  rw [← N6_1.realDriver_coe] at h
  exact h

theorem Smp.not_thrB (hS : 0 < S) {u : ℝ≥0} (hu : u < s S) :
    ¬ ForceWord.ThresholdCondition B.word.ρL B.word.ρR (b.toDrive.realDriver u)
      (fun i => limg b.toDrive.realDriver (B.word.xL i) u)
      (fun i => rightImg b.toDrive.realDriver (B.word.xR i) u) := by
  obtain ⟨t, ht, rfl⟩ := H.onto hu.le
  have hlt : t < S := lt_of_le_of_ne ht fun h => by rw [h] at hu; exact lt_irrefl _ hu
  rw [H.thr_iff ht]
  exact H.not_thrA hS hlt

/-- **The driver of `B` runs a local path of its word.** -/
theorem Smp.pathB (hS : 0 < S) {γ : ℝ≥0 → ℝ} (hγ : ∀ u ≤ s S, √q * γ u =
      b.toDrive.realDriver u - ∫ v in (0 : ℝ)..u, wdrift B.word b.toDrive.realDriver v) :
    IsSLEPathUpTo q B.word.xL B.word.xR B.word.ρL B.word.ρR b.W (imgL B.word b.toDrive.realDriver)
      (imgR B.word b.toDrive.realDriver) γ (s S) := by
  have hgc : Continuous b.toDrive.realDriver := H.two.wb
  have hg0 : b.toDrive.realDriver 0 = 0 := H.two.wb0
  have hdR := H.dfBR
  have hdL := H.dfBL
  have hnt := fun {u : ℝ≥0} (hu : u < s S) => H.not_thrB hS hu
  have hWc : Continuous b.W := H.two.setup.cW
  have hW0 : b.W 0 = 0 := H.two.setup.W0
  have hWg : ∀ t : ℝ≥0, b.W t = b.toDrive.realDriver t := fun t =>
    (N6_1.realDriver_coe b.toDrive t).symm
  have hWf : (fun t : ℝ≥0 => b.toDrive.realDriver t) = b.W := realDriver_fun b.toDrive
  set g := b.toDrive.realDriver with hgdef
  have hord := H.two.hB.1.1
  have hxL : ∀ i, B.word.xL i ≤ 0 := hord.2.1
  have hxR : ∀ j, 0 ≤ B.word.xR j := hord.2.2.2
  have hpR : ∀ y, IsForcePath b.W (fun t : ℝ≥0 => rightImg g y t) := fun y =>
    hWf ▸ isForcePath_rightImg hgc y
  have hpL : ∀ x, IsForcePath b.W (fun t : ℝ≥0 => limg g x t) := fun x =>
    hWf ▸ isForcePath_limg hgc x
  have hlt : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < (s S : ℝ≥0∞) → t < s S := fun h => by exact_mod_cast h
  have hgn : Continuous fun s => -g s := hgc.neg
  refine ⟨hW0, fun i => ?_, fun j => ?_, hWc.continuousOn,
    fun i => (hpL _).1.continuousOn, fun j => (hpR _).1.continuousOn, fun {t} _ i j hij => ?_,
    fun {t} _ i => ?_, fun {t} _ j => ?_, fun {t} _ i j hij => ?_, fun {t} _ i => ?_,
    fun {t} _ j => ?_, fun {t} ht => ?_, fun {t} ht i => ?_, fun {t} ht j => ?_, fun i => ?_,
    fun j => ?_, fun {t} ht => ?_⟩
  · show limg g (B.word.xL i) ((0 : ℝ≥0) : ℝ) = B.word.xL i
    rw [NNReal.coe_zero, limg, rightImg_zero (w := fun s => -g s) hgn (by simp [hg0])
      (neg_nonneg.2 (hxL i)), neg_neg]
  · show rightImg g (B.word.xR j) ((0 : ℝ≥0) : ℝ) = B.word.xR j
    rw [NNReal.coe_zero, rightImg_zero hgc hg0 (hxR j)]
  · show limg g (B.word.xL j) t ≤ limg g (B.word.xL i) t
    simp only [limg]
    exact neg_le_neg (rightImg_mono_index hgn t.2 (neg_le_neg (hord.1 hij)))
  · show limg g (B.word.xL i) t ≤ b.W t
    rw [hWg]; simp only [limg]
    have : -g t ≤ rightImg (fun s => -g s) (-B.word.xL i) t := le_rightImg hgn (-B.word.xL i) t.2
    linarith
  · show b.W t ≤ rightImg g (B.word.xR j) t
    rw [hWg]; exact le_rightImg hgc _ t.2
  · show rightImg g (B.word.xR i) t ≤ rightImg g (B.word.xR j) t
    exact rightImg_mono_index hgc t.2 (hord.2.2.1 hij)
  · exact (hpL _).intervalIntegrable_inv_sub t
  · exact (hpR _).intervalIntegrable_inv_sub t
  · have e2 := sum_integral_eq_wdrift hgc B.word hWg t
    rw [add_assoc, e2, hγ t (hlt ht).le, hWg]
    ring
  · have e := limg_eq hgc hg0 (hxL i) fun u hu => hdL u (hu.trans (hlt ht).le)
    show limg g (B.word.xL i) t = B.word.xL i + ∫ s in (0 : ℝ)..t,
      2 / (limg g (B.word.xL i) (s.toNNReal : ℝ) - b.W s.toNNReal)
    simp only [hWg]
    exact e
  · have e := img_eq hgc hg0 (hxR j) fun u hu => hdR u (hu.trans (hlt ht).le)
    show rightImg g (B.word.xR j) t = B.word.xR j + ∫ s in (0 : ℝ)..t,
      2 / (rightImg g (B.word.xR j) (s.toNNReal : ℝ) - b.W s.toNNReal)
    simp only [hWg]
    exact e
  · refine measure_mono_null ?_ (hpL (B.word.xL i)).2.2.2
    intro s hs
    exact ⟨hs.1, hs.2.2.symm⟩
  · refine measure_mono_null ?_ (hpR (B.word.xR j)).2.2.2
    intro s hs
    exact ⟨hs.1, hs.2.2.symm⟩
  · have h := hnt (hlt ht)
    rw [hWg]
    exact h

end IGBlueprint.Lib.N4_1Image
