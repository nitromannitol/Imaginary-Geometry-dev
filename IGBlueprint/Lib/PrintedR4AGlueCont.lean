import IGBlueprint.Lib.PrintedR4AResidual
import InteractingSLE.Spec.Sec2.T26PvCore

/-!
# Continuity of the mean of a singular line along its path

On a time interval `[0, T]` below the lifetime on which `z` and `w₀` are alive, the mean at `w₀`,
the clock and the drift are continuous in time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open QuantumZipper (fwdHull fwdMap logDerivFwd swallowTime)
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Sec2 InteractingSLE.Sec2.T26Pv

variable {nL nR : ℕ}

/-- A point of the half plane outside the hull at time `t` is not swallowed by time `t`. -/
theorem lt_swallowTime_of_notMem {V : ℝ → ℝ} {t : ℝ≥0} {y : ℂ} (hy : y ∈ QuantumZipper.H)
    (h : y ∉ fwdHull V t) : (t : ℝ≥0∞) < swallowTime V y := by
  by_contra hc
  exact h ⟨hy, by rw [ENNReal.ofReal_coe_nnreal]; exact not_lt.1 hc⟩

theorem notMem_fwdHull_mono {V : ℝ → ℝ} {s t : ℝ} {y : ℂ} (hst : s ≤ t)
    (h : y ∉ fwdHull V t) : y ∉ fwdHull V s :=
  fun hs => h ⟨hs.1, hs.2.trans (ENNReal.ofReal_le_ofReal hst)⟩

theorem rpath_eqOn_min (w : ℝ≥0 → ℝ) {s T : ℝ≥0} (hsT : s ≤ T) :
    ∀ r ∈ Icc (0 : ℝ) s, rpath w r = rpath (fun x => w (min x T)) r := by
  intro r hr
  have hr' : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hsT
  simp only [rpath, min_eq_left hr']

/-- **The clock.** -/
theorem clock_path {w : ℝ≥0 → ℝ} {T : ℝ≥0} (hwc : Continuous fun x => w (min x T)) {w₀ : ℂ}
    (hw₀ : w₀ ∈ QuantumZipper.H) (hb : w₀ ∉ fwdHull (rpath fun x => w (min x T)) T) :
    ContinuousOn (fun t : ℝ≥0 => ∫ s in (0 : ℝ)..t, (2 / fwdMap (rpath w) s w₀).im ^ 2) (Iic T) ∧
      ∀ t ≤ T, (∫ s in (0 : ℝ)..t, (2 / fwdMap (rpath w) s w₀).im ^ 2) =
        Aexp (fun x (_ : Unit) => w (min x T)) w₀ t () := by
  set V : ℝ → ℝ := rpath fun x => w (min x T) with hV
  have hVc : Continuous V := hwc.comp continuous_real_toNNReal
  have halive : w₀ ∈ QuantumZipper.H \ fwdHull V T := ⟨hw₀, hb⟩
  have heq : ∀ t ≤ T, (∫ s in (0 : ℝ)..t, (2 / fwdMap (rpath w) s w₀).im ^ 2) =
      ∫ s in (0 : ℝ)..t, (2 / fwdMap V s w₀).im ^ 2 := by
    intro t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hsn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (by exact_mod_cast ht))
    have := QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn (T := (s.toNNReal : ℝ))
      (rpath_eqOn_min w hsT)
    rw [hsn] at this
    simp only [this, ← hV]
  have hcont : ContinuousOn (fun s => (2 / fwdMap V s w₀).im ^ 2) (Icc 0 (T : ℝ)) := by
    have hf := QuantumZipper.FwdHolo.continuousOn_fwdMap_time hVc T.coe_nonneg halive
    exact (Complex.continuous_im.comp_continuousOn (continuousOn_const.div hf
      fun s hs => (fwdMap_integral_eq hVc T.coe_nonneg halive hs).1)).pow 2
  refine ⟨?_, fun t ht => ?_⟩
  · have hp : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, (2 / fwdMap V s w₀).im ^ 2)
        (uIcc 0 (T : ℝ)) := by
      refine intervalIntegral.continuousOn_primitive_interval ?_
      rw [uIcc_of_le T.coe_nonneg]
      exact hcont.integrableOn_compact isCompact_Icc
    rw [uIcc_of_le T.coe_nonneg] at hp
    exact (hp.comp NNReal.continuous_coe.continuousOn
      fun t ht => ⟨t.coe_nonneg, by exact_mod_cast ht⟩).congr fun t ht => heq t ht
  · rw [heq t ht]
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    have hat : w₀ ∈ QuantumZipper.H \ fwdHull V t := ⟨hw₀, notMem_fwdHull_mono htT hb⟩
    unfold Aexp
    rw [show (rpath fun s : ℝ≥0 => w (min s T)) = V from rfl,
      log_conformalRadius_eq_integral hVc t.coe_nonneg hat]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h2 : (2 / fwdMap V s w₀).im = -2 * (fwdMap V s w₀).im / normSq (fwdMap V s w₀) := by
      simp [Complex.div_im]
      ring
    simp only [h2, Complex.normSq_eq_norm_sq]
    ring

/-- **The mean at `w₀`** is continuous on `[0, T]`. -/
theorem continuousOn_singularMean_path (κ α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < ζ) (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ})
    (hvL : ∀ i, ContinuousOn (vL i) {t | (t : ℝ≥0∞) < ζ})
    (hvR : ∀ i, ContinuousOn (vR i) {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    (hordL : ∀ t ≤ T, ∀ i, vL i t ≤ w t) (hordR : ∀ t ≤ T, ∀ i, w t ≤ vR i t)
    {zs w₀ : ℂ} (hzs : zs ∈ QuantumZipper.H) (hw₀ : w₀ ∈ QuantumZipper.H)
    (ha : zs ∉ fwdHull (rpath fun x => w (min x T)) T)
    (hb : w₀ ∉ fwdHull (rpath fun x => w (min x T)) T) :
    ContinuousOn (fun t : ℝ≥0 => singularMean κ α β (rpath w) t
      (MartChar.meanExt κ ρL ρR (w t) (fun i => vL i t) (fun i => vR i t)) zs w₀) (Iic T) := by
  set wc : ℝ≥0 → ℝ := fun x => w (min x T) with hwcdef
  have hcl : ∀ f : ℝ≥0 → ℝ, ContinuousOn f {t | (t : ℝ≥0∞) < ζ} →
      Continuous fun x => f (min x T) := fun f hf =>
    hf.comp_continuous (continuous_id.min continuous_const) fun x =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right x T)) hT
  have hwc : Continuous wc := hcl w hw
  set V : ℝ → ℝ := rpath wc with hV
  have hVc : Continuous V := hwc.comp continuous_real_toNNReal
  have hV0 : V 0 = 0 := by simp [hV, rpath, hwcdef, hw0]
  set W' : ℝ≥0 → Unit → ℝ := fun t _ => wc t with hW'
  set VL' : Fin nL → ℝ≥0 → Unit → ℝ := fun i t _ => vL i (min t T) with hVL'
  set VR' : Fin nR → ℝ≥0 → Unit → ℝ := fun i t _ => vR i (min t T) with hVR'
  have hW'c : ∀ ω : Unit, Continuous (W' · ω) := fun _ => hwc
  have halive : ∀ y ∈ QuantumZipper.H, y ∉ fwdHull V T → ∀ t ≤ T, t ∈ befSw W' y () :=
    fun y hy h t ht => lt_swallowTime_of_notMem hy
      (notMem_fwdHull_mono (by exact_mod_cast ht) h)
  -- the coupling mean
  have hform : ContinuousOn (fun t : ℝ≥0 =>
      MartChar.coupProc κ ρL ρR W' VL' VR' w₀ t ()) (Iic T) := by
    have hVV : ∀ j, Continuous ((MartChar.jointV VL' VR') j · ()) := by
      rintro (i | i)
      · exact hcl _ (hvL i)
      · exact hcl _ (hvR i)
    have h1 := continuousOn_meanFormula (κ := κ) (c := π / 2 * (1 + ∑ i, ρR i))
      (ρ := MartChar.jointρ ρL ρR) (V := MartChar.jointV VL' VR') (ω := ()) (hW'c ()) hVV hw₀
    refine (h1.mono fun t ht => halive w₀ hw₀ hb t ht).congr fun t ht => ?_
    exact T26Pv.isMeanFormula_coupProc (κ := κ) (ρL := ρL) (ρR := ρR) (W := W') (VL := VL')
      (VR := VR') hW'c (fun _ s i => hordL _ (min_le_right s T) i)
      (fun _ s i => hordR _ (min_le_right s T) i) hw₀ (halive w₀ hw₀ hb t ht)
  -- the singular terms
  have hsing : ContinuousOn (fun t : ℝ≥0 => singExtra α β V t zs w₀) (Iic T) := by
    have hrate := (singExtra_eq_integral α β hVc hV0 T.coe_nonneg ⟨hzs, ha⟩ ⟨hw₀, hb⟩).2
    have hp : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, singRate α β V zs w₀ s)
        (uIcc 0 (T : ℝ)) := by
      refine intervalIntegral.continuousOn_primitive_interval ?_
      rw [uIcc_of_le T.coe_nonneg]
      exact hrate.integrableOn_compact isCompact_Icc
    rw [uIcc_of_le T.coe_nonneg] at hp
    refine ((continuousOn_const (c := mirrorPart α β zs w₀)).add
      (hp.comp NNReal.continuous_coe.continuousOn
        fun t ht => ⟨t.coe_nonneg, by exact_mod_cast ht⟩)).congr fun t ht => ?_
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    exact (singExtra_eq_integral α β hVc hV0 t.coe_nonneg ⟨hzs, notMem_fwdHull_mono htT ha⟩
      ⟨hw₀, notMem_fwdHull_mono htT hb⟩).1
  refine (hform.add hsing).congr fun t ht => ?_
  have htT : t ≤ T := ht
  have hmin : min t T = t := min_eq_left htT
  have heq := rpath_eqOn_min w htT
  have e1 : fwdMap (rpath w) t = fwdMap V t := QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn heq
  have e2 : logDerivFwd (rpath w) t = logDerivFwd V t :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn t.coe_nonneg heq
  have e3 : singExtra α β (rpath w) t zs w₀ = singExtra α β V t zs w₀ := by
    rw [singExtra_clamp α β hw htT hT, clampDrv_rpath]
  rw [singularMean_eq_add, e3]
  congr 1
  unfold MartChar.coupProc couplingMean
  rw [show MartChar.wpath W' () = V from rfl, e1, e2]
  simp only [hW', hVL', hVR', hwcdef, hmin]

end IGBlueprint.PrintedIV
