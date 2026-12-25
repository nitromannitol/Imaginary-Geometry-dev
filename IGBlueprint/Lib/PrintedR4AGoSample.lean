import IGBlueprint.Lib.PrintedR4AGoWinCover
import IGBlueprint.Lib.PrintedR4AGoCover
import IGBlueprint.Lib.PrintedR4AGoNull
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N11_4ScaKer
import IGBlueprint.Lib.N42_1RegularWord
import IGBlueprint.Lib.N37_3Opening

/-!
# The singular drive is the sampled drive of the corrected field

Almost surely, up to every time before the lifetime, the drive of the singular line and its force
points are those of the ordinary line sampled from the field with the window function subtracted.
Any almost sure property of the ordinary field holds for that corrected field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped Classical NNReal ENNReal
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint.Lib

/-- Dense times of `[0, r]`. -/
private theorem exists_times : ∃ d : ℕ → ℝ≥0, ∀ (r : ℝ≥0) (f g : ℝ≥0 → ℝ),
    Continuous f → Continuous g → (∀ j, d j ≤ r → f (d j) = g (d j)) → ∀ t ≤ r, f t = g t := by
  refine ⟨fun n => Nat.casesOn n 0 (denseSeq ℝ≥0), fun r f g hf hg h t ht => ?_⟩
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h0 | h0
  · rw [← h0] at ht ⊢
    exact h 0 ht
  · have hcl : t ∈ closure (Iio t ∩ range (denseSeq ℝ≥0)) := by
      have h1 : t ∈ closure (Iio t) := by
        rw [closure_Iio' (a := t) ⟨0, h0⟩]
        exact self_mem_Iic
      exact closure_minimal ((denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Iio)
        isClosed_closure h1
    refine closure_minimal (s := Iio t ∩ range (denseSeq ℝ≥0)) (t := {s | f s = g s}) ?_
      (isClosed_eq hf hg) hcl
    rintro s ⟨hs, n, rfl⟩
    exact h (n + 1) (le_trans (le_of_lt hs) ht)

/-- **The singular drive is the sampled ordinary drive of the corrected field.** -/
theorem exists_singular_sampled {k α β : ℝ} {w : Word} {z : ℂ} (hk : 0 < k) (hk4 : k ≤ 4)
    (hz : 0 < z.im) (hw : w.ready)
    (hadm : Sec4.HasAdmissiblePartialSums k w.ρL w.ρR w.xL w.xR) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (_ : IsProbabilityMeasure μ)
      (h' : Ω' → DistOn upperHalfPlaneOpens) (W : ℝ≥0 → Ω' → ℝ)
      (WL : Fin w.left.length → ℝ≥0 → Ω' → ℝ) (WR : Fin w.right.length → ℝ≥0 → Ω' → ℝ)
      (ζ' : Ω' → ℝ≥0∞),
      Measurable h' ∧
      IsZeroBoundaryGFF upperHalfPlaneOpens
        (fun ω => h' ω - smoothDist upperHalfPlaneOpens (qU₀ k α β w.ρL w.ρR z w.xL w.xR)) μ ∧
      (∀ᵐ ω ∂μ, SingularPath w.xL w.xR w.ρL w.ρR z (fun t => W t ω) (fun i t => WL i t ω)
          (fun i t => WR i t ω) (ζ' ω) ∧
        traceFn (fun t => W t ω) 0 = 0 ∧
        ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
          IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
            (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      ∀ G : HField → Prop, (∀ᵐ g ∂w.field k, G g) → ∀ᵐ p ∂μ, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' p →
        ∃ (l : List (ℚ × ℚ)) (m : ℕ) (K : ℂ → ℝ),
          CutWindow α β z (polyV z l) l.length K (winC z l m) ∧
          fwdHull (fun s : ℝ => W s.toNNReal p) t ⊆ winC z l m ∧
          G (h' p - smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y)) ∧
          ∀ X : Stage,
            X = sampleStage (k, w,
              h' p - smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y)) →
            N2_3.Regular w X ∧ (t : ℝ≥0∞) < X.life ∧ ∀ u ≤ t, W u p = X.W u ∧
              (∀ i, WL i u p = X.toDrive.left w i u) ∧ ∀ i, WR i u p = X.toDrive.right w i u := by
  have hμc : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk hw.1).exists
  obtain ⟨e, X0, h, F, B, hP, hXm, hC, hreg, hmap⟩ := N2_3.isCoupledLaw_data hμc
  have hS : Sampler sampleStage := N11_4Sca.sampler ⟨hk, hk4⟩ Side.left
  have hSm : Measurable fun g : HField => sampleStage (k, w, g) :=
    hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hsX : ∀ᵐ o ∂e.law, sampleStage (k, w, h o) = X0 o := by
    have h1 := hS.2 k ⟨hk, hk4⟩ w hw
    rw [hmap] at h1
    exact ae_of_ae_map (hXm.prodMk hC.2.1).aemeasurable h1
  obtain ⟨Ω', mΩ', μ, hμ, h', W, WL, WR, ζ', Z, c, Y, σ, hh', hgff, hD, hgood, hT⟩ :=
    exists_singular_transfer (α := α) (β := β) hk hk4 hz hw.1 hadm hw.2 hC
  refine ⟨Ω', mΩ', μ, hμ, h', W, WL, WR, ζ', hh', hgff, hgood, ?_⟩
  intro G0 hG0
  obtain ⟨N, hNm, hN, hNG⟩ : ∃ N : Set HField, MeasurableSet N ∧ w.field k N = 0 ∧
      ∀ g ∉ N, G0 g := by
    refine ⟨toMeasurable (w.field k) {g | ¬ G0 g}, measurableSet_toMeasurable _ _, ?_,
      fun g hg => ?_⟩
    · rw [measure_toMeasurable]
      exact ae_iff.1 hG0
    · by_contra hc
      exact hg (subset_toMeasurable _ _ hc)
  have hfield : e.law.map h = w.field k := by
    rw [← N37_3.coupled_snd hk hw.1, hmap, Measure.map_map measurable_snd (hXm.prodMk hC.2.1)]
    rfl
  have hsN : ∀ᵐ o ∂e.law, h o ∉ N := by
    rw [← hfield] at hN
    exact ae_of_ae_map (p := fun g => g ∉ N) hC.2.1.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN)
  obtain ⟨d, hd⟩ := exists_times
  have hwin : ∀ i : ℕ × List (ℚ × ℚ) × ℕ, ∀ᵐ p ∂μ, ∀ hok : WinOK z i.2.1 i.2.2,
      stHull i.1 (Z i.1 p, fun j => c (min j i.1) p) ⊆ winC z i.2.1 i.2.2 →
      z ∉ stHull i.1 (Z i.1 p, fun j => c (min j i.1) p) →
      h' p - smoothDist upperHalfPlaneOpens
          (fun y => mirrorPart α β z y - (exists_winK α β hok).choose y) ∉ N ∧
      ∀ X : Stage, X = sampleStage (k, w, h' p - smoothDist upperHalfPlaneOpens
          (fun y => mirrorPart α β z y - (exists_winK α β hok).choose y)) →
        N2_3.Regular w X ∧ (c i.1 p : ℝ≥0∞) < X.life ∧ ∀ u ≤ c i.1 p, W u p = X.W u ∧
          (∀ j, WL j u p = X.toDrive.left w j u) ∧ ∀ j, WR j u p = X.toDrive.right w j u := by
    rintro ⟨n, l, m⟩
    by_cases hok : WinOK z l m
    swap
    · exact Eventually.of_forall fun p hok' => absurd hok' hok
    set K := (exists_winK α β hok).choose with hKdef
    have hK := (exists_winK α β hok).choose_spec
    set f := smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y) with hf
    set G : DistOn upperHalfPlaneOpens × (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0))
        → Prop := fun q => q.1 ∉ N ∧
      N42_1RegularWord.regularCode w (sampleStage (k, w, q.1)) ∧
      (q.2.2 n : ℝ≥0∞) < (sampleStage (k, w, q.1)).life ∧
      ∀ j : ℕ, d j ≤ q.2.2 n →
        (q.2.1 (d j)).1 = (sampleStage (k, w, q.1)).W (d j) ∧
        (∀ i, (q.2.1 (d j)).2.1 i = (sampleStage (k, w, q.1)).toDrive.left w i (d j)) ∧
        ∀ i, (q.2.1 (d j)).2.2 i = (sampleStage (k, w, q.1)).toDrive.right w i (d j) with hGdef
    have hS2 : Measurable fun o => (Y n o, fun j => σ (min j n) o) :=
      (hD.mY n).prodMk (measurable_pi_iff.2 fun j => hD.mσ _)
    have hGm : MeasurableSet {q | G q} := by
      have hX : Measurable fun q : DistOn upperHalfPlaneOpens ×
          (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)) =>
          sampleStage (k, w, q.1) := hSm.comp measurable_fst
      have hs : Measurable fun q : DistOn upperHalfPlaneOpens ×
          (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)) => q.2.2 n :=
        (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
      have hy : ∀ t : ℝ≥0, Measurable fun q : DistOn upperHalfPlaneOpens ×
          (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)) => q.2.1 t := fun t =>
        (continuous_eval_const t).measurable.comp (measurable_fst.comp measurable_snd)
      have hV : ∀ (s : Side) (i : ℕ) (t : ℝ≥0), Measurable fun a : Stage => a.V s i t :=
        fun s i t => (N2_3.measurable_drive_V_at s i t).comp N2_3.measurable_toDrive
      refine MeasurableSet.inter (measurable_fst hNm).compl
        (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
      · exact N42_1RegularWord.measurableSet_regularCode.preimage (measurable_const.prodMk hX)
      · exact measurableSet_lt (measurable_coe_nnreal_ennreal.comp hs)
          (PathMeasurable.measurable_life.comp hX)
      · refine measurableSet_setOfPred.2 (Measurable.forall fun j => Measurable.imp
          (measurableSet_setOfPred.1 (measurableSet_le measurable_const hs))
          (Measurable.and ?_ (Measurable.and ?_ ?_)))
        · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_fst.comp (hy (d j)))
            ((N4_1Stage.measurable_W_at (d j)).comp hX))
        · exact Measurable.forall fun i => measurableSet_setOfPred.1 (measurableSet_eq_fun
            ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (hy (d j)))))
            ((hV Side.left i.val (d j)).comp hX))
        · exact Measurable.forall fun i => measurableSet_setOfPred.1 (measurableSet_eq_fun
            ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp (hy (d j)))))
            ((hV Side.right i.val (d j)).comp hX))
    have hG : ∀ᵐ q ∂e.law.map (fun o => (h o, (Y n o, fun j => σ (min j n) o))), G q := by
      refine (ae_map_iff (hC.2.1.prodMk hS2).aemeasurable hGm).2 ?_
      filter_upwards [hsX, hsN, hreg, hD.stopped n, hD.before] with o h1 h0 h2 h3 h4
      simp only [hGdef, min_self, h1]
      refine ⟨h0, N42_1RegularWord.code_of_regular h2, h4 n, fun j hj => ?_⟩
      rw [h3 (d j), min_eq_left hj]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    have htr := ae_shifted_of_transfer (P := e.law) (μ := μ) (h := h) (h' := h')
      (S2 := fun o => (Y n o, fun j => σ (min j n) o))
      (S1 := fun p => (Z n p, fun j => c (min j n) p)) f
      (fun S => stHull n S ⊆ winC z l m ∧ z ∉ stHull n S) hC.2.1 hS2
      (fun A hA hQA => by
        have := hT n l m K hK A hA (by filter_upwards [hQA] with o ho h1 h2 using ho ⟨h1, h2⟩)
        filter_upwards [this] with p hp hE using hp hE.1 hE.2) hG
    filter_upwards [htr, hD.eq] with p hp heq hok' h1 h2
    have hg := hp ⟨h1, h2⟩
    have hg1 : h' p - f ∉ N := by
      simp only [hGdef] at hg
      exact hg.1
    refine ⟨hg1, fun X hX => ?_⟩
    have hX' : X = sampleStage (k, w, h' p - f) := hX
    simp only [hGdef, min_self] at hg
    rw [← hX'] at hg
    obtain ⟨-, hr, hlife, hdense⟩ := hg
    have hreg' := N42_1RegularWord.regular_of_code hr
    have hcW : Continuous X.W := hreg'.1.1
    have hcV := hreg'.1.2.1
    refine ⟨hreg', hlife, fun u hu => ?_⟩
    have e1 : (Z n p u).1 = X.W u :=
      hd _ (fun t => (Z n p t).1) X.W (continuous_fst.comp (Z n p).continuous) hcW
        (fun j hj => (hdense j hj).1) u hu
    have e2 : ∀ i, (Z n p u).2.1 i = X.toDrive.left w i u := fun i =>
      hd _ (fun t => (Z n p t).2.1 i) (X.toDrive.left w i)
        ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp (Z n p).continuous)))
        (hcV _ _) (fun j hj => (hdense j hj).2.1 i) u hu
    have e3 : ∀ i, (Z n p u).2.2 i = X.toDrive.right w i u := fun i =>
      hd _ (fun t => (Z n p t).2.2 i) (X.toDrive.right w i)
        ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp (Z n p).continuous)))
        (hcV _ _) (fun j hj => (hdense j hj).2.2 i) u hu
    have h5 := heq n u hu
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · rw [← e1, ← h5]
    · rw [← e2, ← h5]
    · rw [← e3, ← h5]
  filter_upwards [ae_exists_window_of_lt hz hD (hgood.mono fun _ h => h.1), ae_all_iff.2 hwin,
    hD.eq, hgood, hD.lt] with p hcov hall heq hg hlt t ht
  obtain ⟨n, l, m, htn, hok, hsub, hzn⟩ := hcov t ht
  obtain ⟨hnN, hallX⟩ := hall (n, l, m) hok hsub hzn
  refine ⟨l, m, (exists_winK α β hok).choose, (exists_winK α β hok).choose_spec, ?_,
    hNG _ hnN, ?_⟩
  · have e1 : fwdHull (fun s : ℝ => W s.toNNReal p) (c n p)
        = fwdHull (drvC (Z n p) (c n p)) (c n p) :=
      fwdHull_eq_drvC_of_stopped (w := fun t => W t p) (ζ := ζ' p)
        (fun u hu => by rw [← heq n u hu]) hg.1.1 hg.1.2.2.2.1 (hlt n)
    have e2 : stHull n (Z n p, fun j => c (min j n) p) = fwdHull (drvC (Z n p) (c n p)) (c n p) := by
      simp only [stHull, min_self]
    rw [e2, ← e1] at hsub
    exact (QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 htn)).trans hsub
  · intro X hX
    obtain ⟨hr, hlife, heqX⟩ := hallX X hX
    exact ⟨hr, lt_of_le_of_lt (ENNReal.coe_le_coe.2 htn) hlife,
      fun u hu => heqX u (hu.trans htn)⟩

end IGBlueprint.PrintedIV.R4A
