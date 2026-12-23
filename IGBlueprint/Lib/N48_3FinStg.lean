import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N48_3FinKrs
import IGBlueprint.Lib.N48_3FinLbl
import IGBlueprint.Lib.N48_3FinShz
import IGBlueprint.Lib.N48_3FinPrj
import IGBlueprint.Lib.N44_2FinCpl
import IGBlueprint.Lib.N11_1FinCapGau
import IGBlueprint.Lib.N42_4FinChd

/-!
# Node 48.3, `StageStep` and `ChordStep`

The labels are observed times with the laws of 44.2 (`toLawN`, `toPrj`); the library of node 44.2 (`Law.stage`) gives the stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_1Fin (pairG)

variable {K : ℝ} {G : HGraph} {z : SeedList} {X : HField → HalfPath} {τ : HField → ℝ≥0 → ℝ} {T : ℕ → HField → ℝ≥0}
  {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace HField)} {W : ℕ → HField → ℝ} {n : ℕ → HField → ℤ}

open scoped Classical in
/-- The marks, off the good set at the left edge. -/
def Wg (S : Set HField) (X : HField → HalfPath) (g₀ : HField) (W : ℕ → HField → ℝ) (i : ℕ) (g : HField) : ℝ :=
  if g ∈ S then W i g else (X g₀).edge .left (rt i)

/-- The marks and turns may be taken measurable. -/
theorem Lab.meas (hG : Fill K G) (h : Lab K G z X T W n) : ∃ W' n', Lab K G z X T W' n' ∧ (∀ i, Measurable (W' i)) ∧ (∀ i, Measurable (n' i)) ∧
    ∀ᵐ g ∂JJ K, ∀ i, W' i g = W i g ∧ n' i g = n i g := by
  choose r hr hr' using fun i => (h.read i).2
  have hc : ∀ i, Measurable (cutAt K G z i) := fun i => meas_cutAt hG i
  have he : ∀ᵐ g ∂JJ K, ∀ i, (r i (cutAt K G z i g)).1 = W i g ∧ (r i (cutAt K G z i g)).2 = n i g := by
    filter_upwards [ae_all_iff.2 hr'] with g a i
    exact ⟨congrArg Prod.fst (a i), congrArg Prod.snd (a i)⟩
  refine ⟨fun i g => (r i (cutAt K G z i g)).1, fun i g => (r i (cutAt K G z i g)).2, ⟨fun i => ⟨(hc i).aemeasurable, r i, hr i, ae_of_all _ fun g => rfl⟩, ?_, ?_, h.proj, ?_⟩,
    fun i => measurable_fst.comp ((hr i).comp (hc i)), fun i => measurable_snd.comp ((hr i).comp (hc i)), he⟩
  · filter_upwards [he, h.mem] with g a b i
    rw [(a i).1]; exact b i
  · intro i φ
    filter_upwards [he, h.law i φ] with g a b
    rw [(a i).1, (a i).2]; exact b
  · filter_upwards [he, h.color] with g a b i s
    rw [(a i).1]; exact b i s

theorem toLawN {R : ℕ → Curve → ℝ≥0} {S : Set HField} (hG : Fill K G) (hz : inHalf z) (hO : Obs K G z X τ T F) (hL : Lab K G z X T W n)
    (hWm : ∀ i, Measurable (W i)) (hnm : ∀ i, Measurable (n i)) (hR : ∀ i, Measurable (R i))
    (hS : MeasurableSet S) (hS0 : JJ K Sᶜ = 0) (hg : ∀ g ∈ S, Good K G z X τ T R W g) {g₀ : HField} (h0 : g₀ ∈ S) :
    LawN (JJ K) (fun i => readSigma (JJ K) (cutAt K G z i)) (fun _ => univ) (Tg S T) (Xg S X g₀) K (criticalPair K) (bb K) (K-4) id
      (Wg S X g₀ W) n := by
  classical
  have hSae : ∀ᵐ g ∂JJ K, g ∈ S := by rw [ae_iff]; exact hS0
  refine ⟨toLab hG hz hO hR hS hS0 hg h0, ⟨_, IGBlueprint.Lib.N11_1FinCap.gff_field (criticalPair K) K⟩, fun i => ?_, fun i => ?_, fun i g _ => ?_, fun i φ => ?_⟩
  · rw [indicator_univ]
    obtain ⟨-, r, hr, h2⟩ := hL.read i
    refine N42_1Fin.measurable_readSigma_of (measurable_fst.comp hr) (Measurable.ite hS (hWm i) measurable_const) ?_
    filter_upwards [h2, hSae] with g a1 a2
    rw [show Wg S X g₀ W i g = W i g from ite_eq_left a2]
    exact congrArg Prod.fst a1.symm
  · rw [indicator_univ]
    obtain ⟨-, r, hr, h2⟩ := hL.read i
    have hc : Measurable fun m : ℤ => (m:ℝ) * (K-4) := measurable_from_top
    refine N42_1Fin.measurable_readSigma_of (hc.comp (measurable_snd.comp hr)) (hc.comp (hnm i)) ?_
    filter_upwards [h2] with g a1
    exact congrArg (fun p : ℝ × ℤ => (p.2:ℝ) * (K-4)) a1.symm
  · by_cases hs : g ∈ S
    · rw [show Wg S X g₀ W i g = W i g from ite_eq_left hs, show Xg S X g₀ g = X g from ite_eq_left hs, show Tg S T i g = T i g from ite_eq_left hs]
      exact (hg g hs).mem i
    · rw [show Wg S X g₀ W i g = (X g₀).edge .left (rt i) from ite_eq_right hs, show Xg S X g₀ g = X g₀ from ite_eq_right hs,
        show Tg S T i g = rt i from ite_eq_right hs]
      exact ⟨le_rfl, N29_4Fin.LR (hg g₀ h0).fol.valid _⟩
  · filter_upwards [hL.law i φ, hSae] with g a1 a2 _ a4
    rw [show Xg S X g₀ g = X g from ite_eq_left a2, show Tg S T i g = T i g from ite_eq_left a2] at a4 ⊢
    rw [show Wg S X g₀ W i g = W i g from ite_eq_left a2]
    exact a1 a4

theorem toPrj {S : Set HField} (hL : Lab K G z X T W n) (hS0 : JJ K Sᶜ = 0) (g₀ : HField) :
    N44_2Fin.Prj (JJ K) (fun i => readSigma (JJ K) (cutAt K G z i)) (fun _ => univ) (Tg S T) (Xg S X g₀) id := by
  have hSae : ∀ᵐ g ∂JJ K, g ∈ S := by rw [ae_iff]; exact hS0
  have : IsProbabilityMeasure (JJ K) := IGBlueprint.Lib.N11_1FinCap.isProb_field _ _
  intro i V hV f Ξ D hD h
  refine proj_half (N42_1Fin.readSigma_le _) measurable_id (IGBlueprint.Lib.N2_2Integrand.isHarmonicDistOn_regular_mean (criticalPair K) K) (hL.proj i) hV f Ξ
    (N21_3.readSigma_mono (JJ K) (fun s hs => ?_) _ hD) ?_
  · obtain ⟨C, hC, rfl⟩ := hs
    exact ⟨Prod.fst ⁻¹' C, measurable_fst hC, rfl⟩
  · filter_upwards [hSae] with g a1 a2
    have := (h g a2).2
    rwa [show Xg S X g₀ g = X g from ite_eq_left a1, show Tg S T i g = T i g from ite_eq_left a1] at this

theorem stageStep : StageStep := by
  intro K G z X τ T F W n hK hG hz hd hO hL₀ hD₀
  obtain ⟨W', n', hL, hWm, hnm, he⟩ := hL₀.meas hG
  have hD : Driven K X T W' := by
    filter_upwards [hD₀, he] with g ⟨Y, a1, a2⟩ a3
    exact ⟨Y, a1, fun i => (a2 i).trans (a3 i).1.symm⟩
  have : IsProbabilityMeasure (JJ K) := IGBlueprint.Lib.N11_1FinCap.isProb_field _ _
  obtain ⟨R, S, hR, hS, hS0, hg⟩ := exists_good hd hO hL.mem
  have hSae : ∀ᵐ g ∂JJ K, g ∈ S := by rw [ae_iff]; exact hS0
  obtain ⟨g₀, h0⟩ := hSae.exists
  have hK0 : 0 < K := by linarith [hK.1]
  have hw := N42_4Fin.crit_legal hK.1
  have h1 := toLawN hG hz hO hL hWm hnm hR hS hS0 hg h0
  have h2 := h1.toLaw hw hK0 (by linarith [hK.1]) (fun s => ?_) ?_
  · obtain ⟨Y, hY, hc⟩ := h2.stage (toPrj hL hS0 g₀) hw hK0 (IGBlueprint.Lib.N11_1FinCap.gff_field (criticalPair K) K)
    refine ⟨Y, hY, ?_⟩
    filter_upwards [hc, hSae] with g a1 a2
    rwa [show Xg S X g₀ g = X g from ite_eq_left a2] at a1
  · have e : (criticalPair K).cum s 0 = crit K := N5_3Fin.cum_adjacent _ _ s le_rfl |>.trans (by cases s <;> rfl)
    rw [e]; unfold crit
    constructor <;> linarith [hK.1]
  · filter_upwards [hD, hSae] with g ⟨Y, a1, a2⟩ a3
    refine ⟨Y, by rwa [show Xg S X g₀ g = X g from ite_eq_left a3], fun i _ => ?_⟩
    rw [show Wg S X g₀ W' i g = W' i g from ite_eq_left a3, show Tg S T i g = T i g from ite_eq_left a3]
    exact a2 i

theorem chordStep : ChordStep := chordStep_of pathStep kernStep driveStep stageStep curveStep

end IGBlueprint.Lib.N48_3Fin
