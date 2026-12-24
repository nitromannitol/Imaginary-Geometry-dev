import IGBlueprint.Lib.N78_MvaDef
import IGBlueprint.Lib.N78_MseEnd
import IGBlueprint.Lib.N78_MocEnd

/-!
# Node 78.1: local records whose harmonic part is a density

`rec_of_kern`: `N78_Mco.local_of_kernel`, with the harmonic part a density (`Rec`). The proof is the one of `local_of_kernel` (N78_McoLoc), which does not
state it. `rec_of_loc`: the same from `Loc`. `Rec.local`: back to `LocalLines`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N78_Mct (SetRec Loc)
open IGBlueprint.Lib.N43_5Fin (Kern)

variable {q : ℝ} {w : Word} {Y : Type} [MeasurableSpace Y] {L : HField → Y} {S : Y → Set ℂ} {M : HField → HField}

/-- **A thin attached set with a free kernel is a local record**, and its harmonic part is a density with the values of the word on the walls. -/
theorem rec_of_kern (hL : Measurable L) (hS : ∀ O : Set ℂ, IsOpen O → MeasurableSet {y | Disjoint (S y) O}) (ho : ∀ y, IsOpen (H \ S y))
    (k : Kern (w.field q) L S M) (ht : ∀ᵐ h ∂w.field q, ThinIn (S (L h)) ∧ Attached (S (L h))) :
    ∃ g : Y → ℂ → ℝ, Rec (w.field q) L S g ∧ ∀ᵐ h ∂w.field q, WallValues q w (S (L h)) (g (L h)) := by
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  have hm := N43_5Fin.mean_word q w
  have hG := k.green
  have hth : ∀ᵐ h ∂w.field q, ThinIn (S (L h)) := ht.mono fun _ h => h.1
  obtain ⟨N, hN, hNe⟩ := exists_factor hL hG.1 hG.2.1
  obtain ⟨v, hv, hve⟩ := N78_Kmn.exists_value
  have hval : ∀ᵐ h ∂w.field q, Harmonic (H \ S (L h)) (fun z => v (N (L h), z)) ∧ Represents (N (L h)) (H \ S (L h)) fun z => v (N (L h), z) := by
    filter_upwards [k.harm, hNe] with h h1 h2
    exact hve _ _ (ho _) sdiff_subset (h2 ▸ h1)
  have mo : MeanOff (w.field q) q w (fun h => S (L h)) (fun h => N (L h)) fun h z => v (N (L h), z) := by
    refine ⟨hP, fun c r => hL (hS _ Metric.isOpen_ball), fun h => ho _, hN.comp hL,
      hv.comp (((hN.comp hL).comp measurable_fst).prodMk measurable_snd), hval.mono fun _ h => h.1, hval.mono fun _ h => h.2, fun φ hφ => ?_, hth⟩
    have h1 : (fun h => N (L h) φ) =ᵐ[w.field q] (w.field q)[fun h : HField => h φ | readSigma (w.field q) L] := by
      filter_upwards [k.condExp_apply hgff φ, hNe] with h a b
      rw [a, b]
    have h2 : eLpNorm (fun h => N (L h) φ) 2 (w.field q) ≤ eLpNorm (fun h : HField => h φ) 2 (w.field q) :=
      (eLpNorm_congr_ae h1).trans_le (eLpNorm_condExp_le_eLpNorm _ (by norm_num))
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := fun h => N (L h) φ) (μ := w.field q) (p := 2) (by norm_num)
    have h4 := eLpNorm_nnreal_pow_eq_lintegral (f := fun h : HField => h φ) (μ := w.field q) (p := 2) (by norm_num)
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h3 h4
    rw [← h3, ofReal_integral_eq_lintegral_ofReal hφ.integrable_sq (Eventually.of_forall fun T => sq_nonneg _)]
    refine (pow_le_pow_left' h2 2).trans (le_of_eq (h4.trans (lintegral_congr fun p => ?_)))
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  refine ⟨fun y z => v (N y, z), ⟨hL, hS, ho, hval.mono fun _ h => h.1, mo.integrable, ?_, ht⟩, ?_⟩
  · have he : (fun h => regular hWin fun z => v (N (L h), z)) =ᵐ[w.field q] M := by
      refine N30_2AmbientMean.ae_eq_of_tests fun φ => ?_
      filter_upwards [mo.identity φ, mo.integrable, hNe] with h a b c
      rw [N25_2.regular_apply b, ← a, c]
    refine ⟨hG.1.congr he.symm, fun B hB => ⟨L ⁻¹' (N ⁻¹' B), ⟨_, hN hB, rfl⟩, ?_⟩, fun φ => ?_⟩
    · filter_upwards [he, hNe] with h a b
      show regular hWin (fun z => v (N (L h), z)) ∈ B ↔ N (L h) ∈ B
      rw [a, b]
    · refine (N42_1Fin.condExp_readSigma hL (N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).symm.trans ?_
      filter_upwards [hG.2.2 φ, he] with h a b
      show _ = charGaussian (regular hWin (fun z => v (N (L h), z)) φ) _
      rw [b]
      exact a
  · have hc : ∀ φ : Test hWin, ∫ h : HField, cis (h φ) ∂w.field q = charGaussian (∫ z, w.mean q z * φ z) (greenCov H φ φ) := fun φ => by
      have h1 := N42_1Fin.char_gff (N4_1.locInt_mean' q w) φ 1
      simp only [one_mul, one_pow] at h1
      exact h1
    have hodd := N43_5Fin.oddStep _ _ _ _ _ _ _ _ hm hgff (N43_5Fin.kern_triv hm hc) k
      (N30_2Ker.readSigma_mono (f := fun _ => ()) measurable_const (ae_of_all _ fun _ => rfl)) (ae_of_all _ fun h => ⟨empty_subset _, by
        rw [sdiff_empty]; show IsConnected halfᶜ; exact N15_3Acc.isConnected_compl_half⟩)
    filter_upwards [hodd, hval, hNe] with h a b c t ht
    rw [sdiff_empty, c] at a
    exact wall_of_inherits hm (ho _) b.1 b.2 a t ht

/-- The same from a local record with any harmonic part. -/
theorem rec_of_loc {S : Y → Set Sph} (hL : Measurable L) (hS : SetRec S) (h : Loc (w.mean q) L S)
    (ht : ∀ᵐ h ∂w.field q, ThinIn (pt ⁻¹' S (L h)) ∧ Attached (pt ⁻¹' S (L h))) :
    ∃ g : Y → ℂ → ℝ, Rec (w.field q) L (fun k => pt ⁻¹' S k) g ∧ ∀ᵐ h ∂w.field q, WallValues q w (pt ⁻¹' S (L h)) (g (L h)) := by
  obtain ⟨g, hg⟩ := h
  have hP : IsProbabilityMeasure (w.field q) := (gff_word q w).1
  obtain ⟨⟨-, -, c3, c4⟩, -⟩ := N78_Mli.chars_of_loc (N78_Msp.mean_harmonic q w) hL hS hg
  obtain ⟨M, -, k, -⟩ := N43_5Fin.kern_of_char (P := w.field q) (m := w.mean q) rfl (N43_5Fin.mean_word q w) c3 hL (F := L) hL.aemeasurable rfl
    (S := fun k => pt ⁻¹' S k) (fun O hO _ => N78_Mst.meas_disj hS hO) (A := fun h => H \ pt ⁻¹' S (L h))
    (ae_of_all _ fun h => ⟨N78_Mst.isOpen_off hS _, rfl⟩) c4
  exact rec_of_kern hL (fun O hO => N78_Mst.meas_disj hS hO) (N78_Mst.isOpen_off hS) k ht

/-- One seed line is such a record. -/
theorem ray_rec (hT : SeedThinStep) {z : ℂ} {θ : ℝ} (hq : flowing q) (hz : z ∈ H) :
    ∃ g : Ray → ℂ → ℝ, Rec (w.field q) (seedLine q w z θ) (fun γ => (N62_2Fin.curveOf z γ).finiteTrace) g := by
  obtain ⟨T, k⟩ := seed_kern (w := w) (θ := θ) hq hz
  obtain ⟨g, hg, -⟩ := rec_of_kern (N78_Msp.seedLine_all hq w hz θ).1 (fun O hO => trace_meas z hO)
    (fun y => QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)) k (by
      filter_upwards [seed_finish (w := w) (θ := θ) hq hz, seedCurve_eq (w := w) (θ := θ) hq hz, hT q hq w z hz θ] with h a b c
      rw [b]
      exact ⟨c, N43_5Fin.connected_off a⟩)
  exact ⟨g, hg⟩

theorem Rec.local {g : Y → ℂ → ℝ} (R : Rec (w.field q) L S g) : LocalLines (w.field q) id L S g := ⟨R.harm, L, R.meas, .rfl, R.green⟩

end IGBlueprint.Lib.N78_Mva
