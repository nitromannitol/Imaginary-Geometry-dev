import QuantumZipper.Proofs.Loewner.CaraRZ
import QuantumZipper.Proofs.Loewner.CaraR8
import InteractingSLE.Frozen.Spec.IsGeneratingTrace

/-!
# Hulls on the imaginary axis (node 1.2)

A continuous driver from `0` whose forward hulls are all segments of the imaginary axis is
identically zero. The hulls are invariant under `z ↦ -z̄`, which turns the driver into its
negative; equal simple hulls determine the driver (`ArcDriver.fwdHull_eq_imp`,
`ArcDriver.eqOn_of_fwdMap_rel`). A generating trace on the closed upper imaginary axis has
such hulls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped ComplexConjugate NNReal ENNReal

namespace IGBlueprint.Lib.N1_2

open QuantumZipper

/-- The segment `(0, i h]` of the imaginary axis. -/
def seg (h : ℝ) : Set ℂ := {z | z.re = 0 ∧ 0 < z.im ∧ z.im ≤ h}

theorem intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ s in a..b, conj (f s) = conj (∫ s in a..b, f s) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem isForwardSol_reflect {W : ℝ → ℝ} {z : ℂ} {T : ℝ} {u : ℝ → ℂ}
    (hu : IsForwardSol W z T u) :
    IsForwardSol (fun s => -W s) (-conj z) T (fun s => -conj (u s)) := by
  obtain ⟨hc, hs⟩ := hu
  refine ⟨(Complex.continuous_conj.comp_continuousOn hc).neg, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨hne, -⟩ := hs t ht
    simpa using hne
  · obtain ⟨-, heq⟩ := hs t ht
    have h2 : ∀ s, (2 : ℂ) / -conj (u s) = -conj (2 / u s) := by
      intro s
      rw [div_neg, map_div₀, map_ofNat]
    simp_rw [h2]
    rw [intervalIntegral.integral_neg, intervalIntegral_conj, heq]
    simp only [map_add, map_sub, Complex.conj_ofReal, Complex.ofReal_neg]
    ring

theorem swallowTime_reflect (W : ℝ → ℝ) (z : ℂ) :
    swallowTime (fun s => -W s) (-conj z) = swallowTime W z := by
  have hset : {T : ℝ | 0 ≤ T ∧ ∃ u, IsForwardSol (fun s => -W s) (-conj z) T u} =
      {T : ℝ | 0 ≤ T ∧ ∃ u, IsForwardSol W z T u} := by
    ext T
    refine and_congr_right fun _ => ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ⟨_, isForwardSol_reflect hu⟩⟩
    have := isForwardSol_reflect hu
    simp only [neg_neg, map_neg, Complex.conj_conj] at this
    exact ⟨_, this⟩
  simp only [swallowTime, hset]

theorem mem_fwdHull_reflect (W : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    z ∈ fwdHull (fun s => -W s) t ↔ -conj z ∈ fwdHull W t := by
  have h := swallowTime_reflect W (-conj z)
  simp only [map_neg, Complex.conj_conj, neg_neg] at h
  simp [fwdHull, H, h]

theorem re_param (h r : ℝ) : ((((h * r : ℝ) : ℂ) * I)).re = 0 := by simp

theorem im_param (h r : ℝ) : ((((h * r : ℝ) : ℂ) * I)).im = h * r := by simp

theorem isSimpleCurveHull_seg {h : ℝ} (hh : 0 < h) : IsSimpleCurveHull (seg h) := by
  refine ⟨fun r => ((h * r : ℝ) : ℂ) * I, by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro r _ s _ hrs
    have := congrArg Complex.im hrs
    simp only [im_param] at this
    exact mul_left_cancel₀ hh.ne' this
  · simp
  · intro r hr
    show (0 : ℝ) < _
    rw [im_param]
    exact mul_pos hh hr.1
  · ext z
    simp only [seg, mem_image, mem_Ioc]
    constructor
    · rintro ⟨hre, him, hle⟩
      refine ⟨z.im / h, ⟨div_pos him hh, (div_le_one hh).2 hle⟩, ?_⟩
      apply Complex.ext
      · rw [re_param]
        exact hre.symm
      · rw [im_param]
        field_simp
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      refine ⟨re_param h r, ?_, ?_⟩
      · rw [im_param]
        exact mul_pos hh hr0
      · rw [im_param]
        exact mul_le_of_le_one_right hh.le hr1

/-- **Driver zero.** A continuous driver from `0` whose forward hulls at positive times are
axis segments vanishes. -/
theorem eq_zero_of_fwdHull_seg {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : ∀ t : ℝ, 0 < t → ∃ h : ℝ, 0 < h ∧ fwdHull W t = seg h) (t : ℝ) (ht : 0 ≤ t) :
    W t = 0 := by
  have hW' : Continuous (fun s => -W s) := hW.neg
  have hW'0 : (fun s => -W s) 0 = 0 := by simp [hW0]
  have hsame : ∀ s : ℝ, 0 < s → fwdHull (fun s => -W s) s = fwdHull W s := by
    intro s hs
    obtain ⟨h, -, hKs⟩ := hK s hs
    ext z
    rw [mem_fwdHull_reflect, hKs]
    simp [seg]
  have hrel : ∀ T : ℝ, 0 < T → EqOn W (fun s => -W s) (Icc 0 T) := by
    intro T hT
    refine ArcDriver.eqOn_of_fwdMap_rel hW hW' hW0 hW'0 hT (hsame T hT) ?_
    intro s hs w hw
    obtain ⟨h, hh, hKs⟩ := hK s hs.1
    have hsimple : IsSimpleCurveHull (fwdHull W s) := by
      rw [hKs]
      exact isSimpleCurveHull_seg hh
    exact (ArcDriver.fwdHull_eq_imp CaraR.revMapCaratheodory hW hW' hW0 hW'0 hs.1 hs.1
      hsimple (hsame s hs.1)).2 w hw
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, hW0]
  · have h1 : W t = -W t := hrel t hpos ⟨ht, le_rfl⟩
    linarith

/-- The upper half-plane minus an axis segment is connected (star-shaped about `i(h+1)`). -/
theorem isPreconnected_H_diff_seg {h : ℝ} (hh : 0 ≤ h) : IsPreconnected (H \ seg h) := by
  have hx : ((((h + 1 : ℝ) : ℂ) * I)).im = h + 1 := by simp
  have hxr : ((((h + 1 : ℝ) : ℂ) * I)).re = 0 := by simp
  have hmem : (((h + 1 : ℝ) : ℂ) * I) ∈ H \ seg h := by
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) < _
      rw [hx]
      linarith
    · rintro ⟨-, -, hle⟩
      rw [hx] at hle
      linarith
  refine (StarConvex.isPathConnected ?_ hmem).isConnected.isPreconnected
  intro y hy a b ha hb hab
  obtain ⟨hyH, hys⟩ := hy
  have hyH' : 0 < y.im := hyH
  have hre : (a • (((h + 1 : ℝ) : ℂ) * I) + b • y).re = b * y.re := by
    simp
  have him : (a • (((h + 1 : ℝ) : ℂ) * I) + b • y).im = a * (h + 1) + b * y.im := by
    simp only [Complex.add_im, Complex.smul_im, hx, smul_eq_mul]
  have e1 : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_⟩
  · show (0 : ℝ) < _
    rw [him]
    rcases hb.eq_or_lt with hb0 | hb0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      linarith
    · nlinarith [mul_pos hb0 hyH']
  · rintro ⟨h1, -, h3⟩
    rw [hre] at h1
    rw [him] at h3
    rcases hb.eq_or_lt with hb0 | hb0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      linarith
    · have hyre : y.re = 0 := by
        rcases mul_eq_zero.1 h1 with h0 | h0
        · exact absurd h0 hb0.ne'
        · exact h0
      have hyh : h < y.im := by
        by_contra hc
        exact hys ⟨hyre, hyH', not_lt.1 hc⟩
      nlinarith [mul_pos hb0 (sub_pos.2 hyh)]

/-- A generating trace on the closed upper imaginary axis has axis segments as hulls. -/
theorem fwdHull_eq_seg_of_trace {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}
    (hg : InteractingSLE.IsGeneratingTrace w ⊤ η)
    (hax : ∀ s, (η s).re = 0 ∧ 0 ≤ (η s).im)
    (hw : Continuous (fun s : ℝ => w s.toNNReal)) (hw0 : w 0 = 0) {t : ℝ} (ht : 0 < t) :
    ∃ h : ℝ, 0 < h ∧ fwdHull (fun s : ℝ => w s.toNNReal) t = seg h := by
  obtain ⟨hη0, hηc, hfill⟩ := hg
  set tn : ℝ≥0 := t.toNNReal with htn_def
  have htn : (tn : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hF := hfill tn ENNReal.coe_lt_top
  rw [htn] at hF
  set A := η '' Icc 0 tn with hA_def
  set K := fwdHull (fun s : ℝ => w s.toNNReal) t with hK_def
  have hηcont : ContinuousOn η (Icc 0 tn) := hηc.mono fun s _ => show ((s : ℝ≥0∞)) ≤ ⊤ from le_top
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hηcont
  have himc : IsCompact (Complex.im '' A) := hAc.image Complex.continuous_im
  have h0A : η 0 ∈ A := mem_image_of_mem η ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ tn)⟩
  set h := sSup (Complex.im '' A) with hh_def
  have hbdd : BddAbove (Complex.im '' A) := himc.bddAbove
  have hmax : h ∈ Complex.im '' A := himc.sSup_mem ⟨_, mem_image_of_mem _ h0A⟩
  have hh0 : 0 ≤ h := by
    have := le_csSup hbdd (mem_image_of_mem Complex.im h0A)
    rw [hη0, Complex.zero_im] at this
    exact this
  obtain ⟨z₁, ⟨s₁, hs₁, rfl⟩, hz₁⟩ := hmax
  -- `A` and `seg h` agree inside `H`
  have hAseg : ∀ z ∈ H, z ∈ A ↔ z ∈ seg h := by
    intro z hz
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(hax s).1, hz, le_csSup hbdd (mem_image_of_mem _ (mem_image_of_mem η hs))⟩
    · rintro ⟨hre, -, hle⟩
      have hcont : ContinuousOn (fun s => (η s).im) (Icc 0 s₁) :=
        Complex.continuous_im.comp_continuousOn (hηcont.mono (Icc_subset_Icc_right hs₁.2))
      obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hs₁.1 hcont
        (show z.im ∈ Icc ((η 0).im) ((η s₁).im) by
          rw [hη0, Complex.zero_im, hz₁]
          exact ⟨le_of_lt hz, hle⟩)
      refine ⟨s, ⟨hs.1, hs.2.trans hs₁.2⟩, ?_⟩
      apply Complex.ext
      · rw [(hax s).1, hre]
      · exact hse
  have hdiff : H \ A = H \ seg h := by
    ext z
    constructor
    · rintro ⟨hz, hzA⟩
      exact ⟨hz, fun hs => hzA ((hAseg z hz).2 hs)⟩
    · rintro ⟨hz, hzs⟩
      exact ⟨hz, fun hA => hzs ((hAseg z hz).1 hA)⟩
  obtain ⟨⟨z, hz, hcomp⟩, -⟩ := hF
  have hzA : z ∈ H \ A := by
    by_contra hc
    rw [connectedComponentIn_eq_empty hc] at hcomp
    rw [← hcomp] at hz
    exact hz
  have hconn : IsPreconnected (H \ A) := by
    rw [hdiff]
    exact isPreconnected_H_diff_seg hh0
  rw [hconn.connectedComponentIn hzA, hdiff] at hcomp
  have hKH : K ⊆ H := fwdHull_mono.2 t
  have hKeq : K = seg h := by
    ext y
    constructor
    · intro hy
      have hyH := hKH hy
      by_contra hys
      have : y ∈ H \ K := by
        rw [← hcomp]
        exact ⟨hyH, hys⟩
      exact this.2 hy
    · intro hy
      have hyH : y ∈ H := hy.2.1
      by_contra hyK
      have : y ∈ H \ seg h := by
        rw [hcomp]
        exact ⟨hyH, hyK⟩
      exact this.2 hy
  refine ⟨h, ?_, hKeq⟩
  have hw0' : (fun s : ℝ => w s.toNNReal) 0 = 0 := by simp [hw0]
  obtain ⟨y, hy⟩ := CaraR.fwdHull_nonempty hw hw0' ht
  rw [← hK_def, hKeq] at hy
  exact lt_of_lt_of_le hy.2.1 hy.2.2

end IGBlueprint.Lib.N1_2
