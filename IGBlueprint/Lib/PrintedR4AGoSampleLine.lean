import IGBlueprint.Lib.PrintedR4AGoSample
import IGBlueprint.Lib.PrintedR4AGoTransferLine
import IGBlueprint.Lib.PrintedR4AGoFiber
import LQGMetric.Field.StandardBorelRange

/-!
# The singular line is locally a sampled ordinary line

For lines which touch the real line: after a rational time, on an open set away from the hull at that time, and up to
the next contact with the real line, the field of the singular line is the sum of a smooth function and of a field
which has the law of the ordinary field, whose sampled line has the same drive as the singular line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped Classical NNReal ENNReal
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric InteractingSLE.Dimension
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

namespace Before

open IGBlueprint.Lib

/-- Dense times of `[0, r]`. -/
private theorem exists_times_local : ∃ d : ℕ → ℝ≥0, ∀ (r : ℝ≥0) (f g : ℝ≥0 → ℝ),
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

/-- A path with no collision on `[q₀, t]` has gaps bounded below a little further. -/
theorem exists_gaps {nL nR : ℕ} (f : C(ℝ≥0, DState nL nR)) {q₀ t : ℝ≥0} (hq : q₀ ≤ t)
    (h : ∀ u, q₀ ≤ u → u ≤ t → (∀ i, (f u).1 ≠ (f u).2.1 i) ∧ ∀ i, (f u).1 ≠ (f u).2.2 i) :
    ∃ (q' : ℚ) (k : ℕ), t ≤ (q' : ℝ).toNNReal ∧ (q' : ℝ).toNNReal ≤ (k : ℝ≥0) ∧
      ∀ u, q₀ ≤ u → u ≤ (q' : ℝ).toNNReal →
        GapsGE (1 / ((k : ℝ) + 1)) (f u).1 (f u).2.1 (f u).2.2 := by
  have hc1 : Continuous fun u => (f u).1 := continuous_fst.comp f.continuous
  have hcL : ∀ i, Continuous fun u => (f u).2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp f.continuous))
  have hcR : ∀ i, Continuous fun u => (f u).2.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp f.continuous))
  set U : ℕ → Set ℝ≥0 := fun j => {u | (∀ i, 1 / ((j : ℝ) + 1) < |(f u).1 - (f u).2.1 i|) ∧
    ∀ i, 1 / ((j : ℝ) + 1) < |(f u).1 - (f u).2.2 i|} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j => by
    have e : U j = (⋂ i, {u | 1 / ((j : ℝ) + 1) < |(f u).1 - (f u).2.1 i|})
        ∩ ⋂ i, {u | 1 / ((j : ℝ) + 1) < |(f u).1 - (f u).2.2 i|} := by
      ext u
      simp only [hU, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc1.sub (hcL i)).abs).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc1.sub (hcR i)).abs)
  have hUm : Monotone U := fun a b hab u hu => by
    have h1 : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
        linarith)
    exact ⟨fun i => h1.trans_lt (hu.1 i), fun i => h1.trans_lt (hu.2 i)⟩
  have hpt : ∀ u, ((∀ i, (f u).1 ≠ (f u).2.1 i) ∧ ∀ i, (f u).1 ≠ (f u).2.2 i) → ∃ j, u ∈ U j := by
    intro u hu
    have hev : ∀ x : ℝ, x ≠ 0 → ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < |x| := fun x hx =>
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (abs_pos.2 hx)
    have h1 := eventually_all.2 fun i => hev _ (sub_ne_zero.2 (hu.1 i))
    have h2 := eventually_all.2 fun i => hev _ (sub_ne_zero.2 (hu.2 i))
    exact (h1.and h2).exists
  -- a little further than `t`
  obtain ⟨j₀, hj₀⟩ := hpt t (h t hq le_rfl)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hUo j₀) t hj₀
  obtain ⟨q', h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
  have hq'0 : (0 : ℝ) ≤ q' := t.coe_nonneg.trans h1.le
  have hq't : t ≤ (q' : ℝ).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq'0]
    exact h1.le
  have hcov : Icc q₀ (q' : ℝ).toNNReal ⊆ ⋃ j, U j := by
    intro u hu
    rcases le_or_gt u t with hut | hut
    · exact mem_iUnion.2 (hpt u (h u hu.1 hut))
    · refine mem_iUnion.2 ⟨j₀, hball ?_⟩
      have h3 : (u : ℝ) ≤ q' := by
        have := NNReal.coe_le_coe.2 hu.2
        rwa [Real.coe_toNNReal _ hq'0] at this
      have h4 : (t : ℝ) < u := NNReal.coe_lt_coe.2 hut
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (by linarith)]
      linarith
  obtain ⟨j, hj⟩ := isCompact_Icc.elim_directed_cover U hUo hcov hUm.directed_le
  obtain ⟨k, hk⟩ := exists_nat_ge (max (j : ℝ≥0) (q' : ℝ).toNNReal)
  refine ⟨q', k, hq't, (le_max_right _ _).trans hk, fun u hu1 hu2 => ?_⟩
  have hjk : j ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have h5 := hUm hjk (hj ⟨hu1, hu2⟩)
  exact ⟨fun i => (h5.1 i).le, fun i => (h5.2 i).le⟩

/-- **The singular line is locally a sampled ordinary line.** -/
theorem exists_singular_sampled_local {k α β : ℝ} {w : Word} {z : ℂ} (hk : 0 < k) (hk4 : k ≤ 4)
    (hz : 0 < z.im) (hw : w.ready) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (_ : IsProbabilityMeasure μ) (_ : StandardBorelSpace Ω')
      (h' : Ω' → DistOn upperHalfPlaneOpens) (W : ℝ≥0 → Ω' → ℝ)
      (WL : Fin w.left.length → ℝ≥0 → Ω' → ℝ) (WR : Fin w.right.length → ℝ≥0 → Ω' → ℝ)
      (ζ' : Ω' → ℝ≥0∞),
      Measurable h' ∧
      IsZeroBoundaryGFF upperHalfPlaneOpens
        (fun ω => h' ω - smoothDist upperHalfPlaneOpens (qU₀ k α β w.ρL w.ρR z w.xL w.xR)) μ ∧
      LineLocal k α β w.ρL w.ρR z μ h' W WL WR ζ' ∧
      (∀ᵐ ω ∂μ, SingularPath w.xL w.xR w.ρL w.ρR z (fun t => W t ω) (fun i t => WL i t ω)
          (fun i t => WR i t ω) (ζ' ω) ∧
        traceFn (fun t => W t ω) 0 = 0 ∧
        ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
          IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
            (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      ∀ G : HField → Prop, (∀ᵐ g ∂w.field k, G g) → ∀ O : Opens ℂ, O ≤ upperHalfPlaneOpens →
        IsCompact (closure (O : Set ℂ)) → ∀ᵐ p ∂μ, ∀ (q : ℚ) (t : ℝ≥0),
        (q : ℝ).toNNReal ≤ t → (t : ℝ≥0∞) < ζ' p →
        Disjoint (closure (O : Set ℂ))
          (fwdHull (fun s : ℝ => W s.toNNReal p) ((q : ℝ).toNNReal : ℝ)) →
        (∀ u, (q : ℝ).toNNReal ≤ u → u ≤ t →
          (∀ i, W u p ≠ WL i u p) ∧ ∀ i, W u p ≠ WR i u p) →
        ∃ (l : List (ℚ × ℚ)) (m : ℕ) (K : ℂ → ℝ) (g : HField),
          CutWindow α β z (polyV z l) l.length K (winC z l m) ∧
          fwdHull (fun s : ℝ => W s.toNNReal p) t ⊆ winC z l m ∧
          G g ∧
          restrictField O (g + smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y))
            = restrictField O (h' p) ∧
          ∀ X : Stage, X = sampleStage (k, w, g) →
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
  obtain ⟨Ω', mΩ', μ, hμ, hsb, h', W, WL, WR, ζ', Z, c, Y, σ, hh', hgff, hline, hD, hgood, hT⟩ :=
    exists_singular_transfer_local (α := α) (β := β) hk hk4 hz hw.1 hw.2 hC
  refine ⟨Ω', mΩ', μ, hμ, hsb, h', W, WL, WR, ζ', hh', hgff, hline, hgood, ?_⟩
  intro G0 hG0 O hOH hOc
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
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (DistOn O) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty HField := ⟨h' (Classical.choice (nonempty_of_isProbabilityMeasure μ))⟩
  have : IsProbabilityMeasure e.law := hC.1.1.isProbabilityMeasure'
  obtain ⟨d, hd⟩ := exists_times_local
  -- one window, one pair of times and one lower bound for the gaps
  have hwin : ∀ i : ℕ × List (ℚ × ℚ) × ℕ × ℚ × ℚ × ℕ, ∀ᵐ p ∂μ, ∀ hok : WinOK z i.2.1 i.2.2.1,
      (i.2.2.2.2.1 : ℝ).toNNReal ≤ (i.2.2.2.2.2 : ℝ≥0) →
      (capC (Z i.1 p) (i.2.2.2.2.1 : ℝ).toNNReal,
          fun j => min (c (min j i.1) p) (i.2.2.2.2.1 : ℝ).toNNReal)
        ∈ localD (i.2.2.2.1 : ℝ).toNNReal O (1 / ((i.2.2.2.2.2 : ℝ) + 1)) i.1 →
      stHull i.1 (capC (Z i.1 p) (i.2.2.2.2.1 : ℝ).toNNReal,
          fun j => min (c (min j i.1) p) (i.2.2.2.2.1 : ℝ).toNNReal) ⊆ winC z i.2.1 i.2.2.1 →
      z ∉ stHull i.1 (capC (Z i.1 p) (i.2.2.2.2.1 : ℝ).toNNReal,
          fun j => min (c (min j i.1) p) (i.2.2.2.2.1 : ℝ).toNNReal) →
      ∃ g : HField, g ∉ N ∧
        restrictField O (g + smoothDist upperHalfPlaneOpens
            (fun y => mirrorPart α β z y - (exists_winK α β hok).choose y))
          = restrictField O (h' p) ∧
        ∀ X : Stage, X = sampleStage (k, w, g) →
          N2_3.Regular w X ∧ (min (c i.1 p) (i.2.2.2.2.1 : ℝ).toNNReal : ℝ≥0∞) < X.life ∧
            ∀ u ≤ min (c i.1 p) (i.2.2.2.2.1 : ℝ).toNNReal,
              (Z i.1 p u).1 = X.W u ∧ (∀ j, (Z i.1 p u).2.1 j = X.toDrive.left w j u) ∧
                ∀ j, (Z i.1 p u).2.2 j = X.toDrive.right w j u := by
    rintro ⟨n, l, m, q, q', kk⟩
    dsimp only
    by_cases hok : WinOK z l m
    swap
    · exact Eventually.of_forall fun p hok' => absurd hok' hok
    by_cases hq' : (q' : ℝ).toNNReal ≤ (kk : ℝ≥0)
    swap
    · exact Eventually.of_forall fun p _ h => absurd h hq'
    set q₁ : ℝ≥0 := (q' : ℝ).toNNReal with hq₁
    set K := (exists_winK α β hok).choose with hKdef
    have hK := (exists_winK α β hok).choose_spec
    set f := smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y) with hf
    set S1 : Ω' → C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0) :=
      fun p => (capC (Z n p) q₁, fun j => min (c (min j n) p) q₁) with hS1
    set S2 := fun o => (capC (Y n o) q₁, fun j => min (σ (min j n) o) q₁) with hS2
    have mS1 : Measurable S1 :=
      ((measurable_capC q₁).comp (hD.mZ n)).prodMk
        (measurable_pi_iff.2 fun j => (hD.mc _).min measurable_const)
    have mS2 : Measurable S2 :=
      ((measurable_capC q₁).comp (hD.mY n)).prodMk
        (measurable_pi_iff.2 fun j => (hD.mσ _).min measurable_const)
    set M : Set (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)) :=
      localD (q : ℝ).toNNReal O (1 / ((kk : ℝ) + 1)) n ∩
        ({s | stHull n s ⊆ winC z l m} ∩ {s | z ∉ stHull n s}) with hM
    have hMm : MeasurableSet M :=
      (measurableSet_localD _ hOc _ n).inter
        ((measurableSet_stHull_subset hK.compact.isClosed n).inter
          (by
            have := measurableSet_disjoint_stHull (nL := w.left.length) (nR := w.right.length)
              (K := {z}) isCompact_singleton n
            simpa only [Set.disjoint_singleton_left] using this))
    set G : DistOn upperHalfPlaneOpens × (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0))
        → Prop := fun x => x.1 ∉ N ∧
      N42_1RegularWord.regularCode w (sampleStage (k, w, x.1)) ∧
      (x.2.2 n : ℝ≥0∞) < (sampleStage (k, w, x.1)).life ∧
      ∀ j : ℕ, d j ≤ x.2.2 n →
        (x.2.1 (d j)).1 = (sampleStage (k, w, x.1)).W (d j) ∧
        (∀ i, (x.2.1 (d j)).2.1 i = (sampleStage (k, w, x.1)).toDrive.left w i (d j)) ∧
        ∀ i, (x.2.1 (d j)).2.2 i = (sampleStage (k, w, x.1)).toDrive.right w i (d j) with hGdef
    have hGm : MeasurableSet {x | G x} := by
      have hX : Measurable fun x : DistOn upperHalfPlaneOpens ×
          (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)) =>
          sampleStage (k, w, x.1) := hSm.comp measurable_fst
      have hs : Measurable fun x : DistOn upperHalfPlaneOpens ×
          (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)) => x.2.2 n :=
        (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
      have hy : ∀ t : ℝ≥0, Measurable fun x : DistOn upperHalfPlaneOpens ×
          (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)) => x.2.1 t := fun t =>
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
    have mf : Measurable fun g : HField => restrictField O (g + f) := by
      have h1 : Measurable fun g : HField => g + f := by
        refine measurable_distOn_iff.2 fun φ => ?_
        exact (measurable_distOn_iff.1 measurable_id φ).add_const (f φ)
      exact (N2_3R.measurable_restrictField hOH).comp h1
    set π1 := fun p => (restrictField O (h' p), S1 p) with hπ1
    set π2 := fun o => (restrictField O (h o + f), S2 o) with hπ2
    have mπ1 : Measurable π1 := ((N2_3R.measurable_restrictField hOH).comp hh').prodMk mS1
    have mπ2 : Measurable π2 := (mf.comp hC.2.1).prodMk mS2
    set T : Set ((DistOn O × (C(ℝ≥0, DState w.left.length w.right.length) × (ℕ → ℝ≥0)))
        × HField) := {x | x.1.1 = restrictField O (x.2 + f) ∧ G (x.2, x.1.2)} with hTdef
    have hTm : MeasurableSet T := by
      refine MeasurableSet.inter (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (mf.comp measurable_snd)) ?_
      exact hGm.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hac : (μ.restrict (S1 ⁻¹' M)).map π1 ≪ (e.law.restrict (S2 ⁻¹' M)).map π2 := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      have h1 : ∀ᵐ o ∂e.law.restrict (S2 ⁻¹' M), π2 o ∉ A := by
        rw [Measure.map_apply mπ2 hA] at h0
        exact measure_eq_zero_iff_ae_notMem.1 h0
      rw [ae_restrict_iff' (mS2 hMm)] at h1
      have h2 := hT q q₁ kk hq' O hOH hOc n l m K hK Aᶜ hA.compl (by
        filter_upwards [h1] with o ho hDo hsub hzo using ho ⟨hDo, hsub, hzo⟩)
      rw [Measure.map_apply mπ1 hA, measure_eq_zero_iff_ae_notMem,
        ae_restrict_iff' (mS1 hMm)]
      filter_upwards [h2] with p hp hpM using hp hpM.1 hpM.2.1 hpM.2.2
    have hmem : ∀ᵐ o ∂e.law.restrict (S2 ⁻¹' M), (π2 o, h o) ∈ T := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hsX, hsN, hreg, hD.stopped n, hD.before] with o h1 h0 h2 h3 h4
      refine ⟨rfl, ?_⟩
      simp only [hGdef, hπ2, hS2, min_self, h1]
      refine ⟨h0, N42_1RegularWord.code_of_regular h2,
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) (h4 n), fun j hj => ?_⟩
      rw [capC_apply, min_eq_left (hj.trans (min_le_right _ _)), h3 (d j),
        min_eq_left (hj.trans (min_le_left _ _))]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    have hfib := ae_exists_of_map_ac mπ1 mπ2 hC.2.1 hac hTm hmem
    rw [ae_restrict_iff' (mS1 hMm)] at hfib
    filter_upwards [hfib] with p hp hok' _ h1 h2 h3
    obtain ⟨g, hg1, hg2⟩ := hp ⟨h1, h2, h3⟩
    simp only [hGdef, hπ1, hS1, min_self] at hg1 hg2
    obtain ⟨hgN, hr, hlife, hdense⟩ := hg2
    refine ⟨g, hgN, hg1.symm, fun X hX => ?_⟩
    rw [← hX] at hr hlife hdense
    have hreg' := N42_1RegularWord.regular_of_code hr
    have hcW : Continuous X.W := hreg'.1.1
    have hcV := hreg'.1.2.1
    refine ⟨hreg', by simpa only [ENNReal.coe_min] using hlife, fun u hu => ?_⟩
    have hcap : capC (Z n p) q₁ u = Z n p u := by
      rw [capC_apply, min_eq_left (hu.trans (min_le_right _ _))]
    rw [← hcap]
    have e1 : (capC (Z n p) q₁ u).1 = X.W u :=
      hd _ (fun t => (capC (Z n p) q₁ t).1) X.W (continuous_fst.comp (capC (Z n p) q₁).continuous)
        hcW (fun j hj => (hdense j hj).1) u hu
    have e2 : ∀ i, (capC (Z n p) q₁ u).2.1 i = X.toDrive.left w i u := fun i =>
      hd _ (fun t => (capC (Z n p) q₁ t).2.1 i) (X.toDrive.left w i)
        ((continuous_apply i).comp (continuous_fst.comp
          (continuous_snd.comp (capC (Z n p) q₁).continuous)))
        (hcV _ _) (fun j hj => (hdense j hj).2.1 i) u hu
    have e3 : ∀ i, (capC (Z n p) q₁ u).2.2 i = X.toDrive.right w i u := fun i =>
      hd _ (fun t => (capC (Z n p) q₁ t).2.2 i) (X.toDrive.right w i)
        ((continuous_apply i).comp (continuous_snd.comp
          (continuous_snd.comp (capC (Z n p) q₁).continuous)))
        (hcV _ _) (fun j hj => (hdense j hj).2.2 i) u hu
    exact ⟨e1, e2, e3⟩
  filter_upwards [ae_exists_window_of_lt hz hD (hgood.mono fun _ h => h.1), ae_all_iff.2 hwin,
    hD.eq, hgood, hD.lt] with p hcov hall heq hg hlt q t hqt ht hdis hgap
  obtain ⟨n, l, m, htn, hok, hsub, hzn⟩ := hcov t ht
  set q₀ : ℝ≥0 := (q : ℝ).toNNReal with hq₀
  obtain ⟨q', kk, htq, hqk, hgaps⟩ := exists_gaps (Z n p) hqt (fun u hu1 hu2 => by
    have h5 := heq n u (hu2.trans htn)
    rw [← h5]
    exact hgap u hu1 hu2)
  set q₁ : ℝ≥0 := (q' : ℝ).toNNReal with hq₁
  set s : ℝ≥0 := min (c n p) q₁ with hs
  have hts : t ≤ s := le_min htn htq
  have hsc : s ≤ c n p := min_le_left _ _
  have hsq : s ≤ q₁ := min_le_right _ _
  have hhull : ∀ r ≤ c n p, fwdHull (fun v : ℝ => W v.toNNReal p) r
      = fwdHull (drvC (Z n p) r) r := fun r hr =>
    fwdHull_eq_drvC_of_stopped (w := fun t => W t p) (ζ := ζ' p)
      (fun u hu => by rw [← heq n u (hu.trans hr)]) hg.1.1 hg.1.2.2.2.1
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) (hlt n))
  have hSn : min (c (min n n) p) q₁ = s := by rw [min_self]
  have hst : stHull n (capC (Z n p) q₁, fun j => min (c (min j n) p) q₁)
      = fwdHull (fun v : ℝ => W v.toNNReal p) s := by
    show fwdHull (drvC (capC (Z n p) q₁) (min (c (min n n) p) q₁)) (min (c (min n n) p) q₁ : ℝ≥0)
      = _
    rw [hSn, drvC_capC hsq, hhull s hsc]
  have hcn : stHull n (Z n p, fun j => c (min j n) p)
      = fwdHull (fun v : ℝ => W v.toNNReal p) (c n p) := by
    rw [hhull (c n p) le_rfl]
    simp only [stHull, min_self]
  have hmono : fwdHull (fun v : ℝ => W v.toNNReal p) s
      ⊆ fwdHull (fun v : ℝ => W v.toNNReal p) (c n p) :=
    QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 hsc)
  have hD1 : (capC (Z n p) q₁, fun j => min (c (min j n) p) q₁)
      ∈ localD q₀ O (1 / ((kk : ℝ) + 1)) n := by
    refine ⟨?_, ?_, fun u hu1 hu2 => ?_⟩
    · show q₀ ≤ min (c (min n n) p) q₁
      rw [hSn]
      exact hqt.trans hts
    · show Disjoint (closure (O : Set ℂ)) (fwdHull (drvC (capC (Z n p) q₁) q₀) q₀)
      rw [drvC_capC (hqt.trans htq), ← hhull q₀ (hqt.trans htn)]
      exact hdis
    · have hu : u ≤ s := hSn ▸ hu2
      show GapsGE _ (capC (Z n p) q₁ u).1 (capC (Z n p) q₁ u).2.1 (capC (Z n p) q₁ u).2.2
      rw [capC_apply, min_eq_left (hu.trans hsq)]
      exact hgaps u hu1 (hu.trans hsq)
  obtain ⟨g, hgN, hgr, hX⟩ := hall (n, l, m, q, q', kk) hok hqk hD1
    (by
      dsimp only
      rw [hst]
      exact hmono.trans (hcn ▸ hsub))
    (by
      dsimp only
      rw [hst]
      exact fun h => hzn (hcn ▸ hmono h))
  refine ⟨l, m, (exists_winK α β hok).choose, g, (exists_winK α β hok).choose_spec, ?_,
    hNG _ hgN, hgr, fun X hXe => ?_⟩
  · exact (QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 htn)).trans (hcn ▸ hsub)
  · obtain ⟨hr, hlife, heqX⟩ := hX X hXe
    refine ⟨hr, lt_of_le_of_lt (le_min (ENNReal.coe_le_coe.2 htn) (ENNReal.coe_le_coe.2 htq))
      hlife, fun u hu => ?_⟩
    have h5 := heq n u (hu.trans htn)
    have h6 := heqX u (hu.trans hts)
    rw [← h5] at h6
    exact h6

end Before

end IGBlueprint.PrintedIV.R4A
