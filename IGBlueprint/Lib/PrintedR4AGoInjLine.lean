import IGBlueprint.Lib.PrintedR4AGoSampleLine
import IGBlueprint.Lib.PrintedR4AGoSimple

/-!
# The singular line is simple as long as it lives

Collision times have measure zero, so every stretch of time contains a short interval without
collisions.  On it the sampled theorem reads the whole line up to its end off one ordinary line,
which is simple.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric InteractingSLE.Dimension
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

namespace Before

open IGBlueprint IGBlueprint.Lib

/-- Between any time and the lifetime there is a rational interval without collisions. -/
theorem exists_clean_interval {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞} (hP : SingularPath xL xR ρL ρR z w vL vR ζ)
    {a : ℝ≥0} (ha : (a : ℝ≥0∞) < ζ) :
    ∃ (q : ℚ) (t : ℝ≥0), a < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < t ∧ (t : ℝ≥0∞) < ζ ∧
      ∀ u, (q : ℝ).toNNReal ≤ u → u ≤ t →
        (∀ i, w u ≠ vL i u) ∧ ∀ i, w u ≠ vR i u := by
  obtain ⟨-, -, -, hwc, hLc, hRc, -, -, hL0, hR0, -⟩ := hP
  obtain ⟨b, hab, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
  have hab' : a < b := by exact_mod_cast hab
  set N : Set ℝ := (⋃ i, {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧
      w s.toNNReal = vL i s.toNNReal}) ∪
    ⋃ i, {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vR i s.toNNReal} with hN
  have hN0 : volume N = 0 :=
    measure_union_null (measure_iUnion_null hL0) (measure_iUnion_null hR0)
  have hne : ¬ Ioo (a : ℝ) b ⊆ N := by
    intro h
    have h1 := measure_mono_null h hN0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    have : (a : ℝ) < b := by exact_mod_cast hab'
    linarith
  obtain ⟨s, hs, hsN⟩ := not_subset.1 hne
  have hs0 : 0 ≤ s := a.2.trans hs.1.le
  set t := s.toNNReal with ht
  have hts : (t : ℝ) = s := Real.coe_toNNReal s hs0
  have htb : t < b := by rw [← NNReal.coe_lt_coe, hts]; exact hs.2
  have hat : a < t := by rw [← NNReal.coe_lt_coe, hts]; exact hs.1
  have htζ : (t : ℝ≥0∞) < ζ := lt_trans (by exact_mod_cast htb) hbζ
  have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < ζ} :=
    isOpen_lt ENNReal.continuous_coe continuous_const
  have hcat : ∀ {f : ℝ≥0 → ℝ}, ContinuousOn f {s : ℝ≥0 | (s : ℝ≥0∞) < ζ} → ContinuousAt f t :=
    fun hf => hf.continuousAt (hopen.mem_nhds htζ)
  have hev : ∀ᶠ u in 𝓝 t, (∀ i, w u ≠ vL i u) ∧ ∀ i, w u ≠ vR i u := by
    refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => ?_)
    · have h : w t - vL i t ≠ 0 := fun h => hsN (Or.inl (mem_iUnion.2
        ⟨i, hs0, htζ, sub_eq_zero.1 h⟩))
      exact (((hcat hwc).sub (hcat (hLc i))).eventually_ne h).mono fun u hu e =>
        hu (by simp [e])
    · have h : w t - vR i t ≠ 0 := fun h => hsN (Or.inr (mem_iUnion.2
        ⟨i, hs0, htζ, sub_eq_zero.1 h⟩))
      exact (((hcat hwc).sub (hcat (hRc i))).eventually_ne h).mono fun u hu e =>
        hu (by simp [e])
  obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset'
    (show ∃ l, l < t from ⟨a, hat⟩) (exists_gt t) |>.1 hev
  have h1 : ((max a l : ℝ≥0) : ℝ) < t := by exact_mod_cast max_lt hat hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
  have hq0 : (0 : ℝ) ≤ q := (max a l).2.trans hq1.le
  have hqv : ((q : ℝ).toNNReal : ℝ) = q := Real.coe_toNNReal _ hq0
  have hlq : max a l < (q : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe, hqv]; exact hq1
  have hqt : (q : ℝ).toNNReal < t := by rw [← NNReal.coe_lt_coe, hqv]; exact hq2
  refine ⟨q, t, (le_max_left _ _).trans_lt hlq, hqt, htζ, fun v hv hvt => ?_⟩
  exact hsub ⟨(le_max_right _ _).trans_lt (hlq.trans_le hv), hvt.trans_lt htu⟩

/-- **The singular line is simple.** -/
theorem exists_singular_sampled_simple {k α β : ℝ} {w : Word} {z : ℂ} (hk : 0 < k)
    (hk4 : k ≤ 4) (hz : 0 < z.im) (hw : w.ready) :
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
        (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
          IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
            (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
        InjOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω}) ∧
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
  obtain ⟨Ω', m', μ, hμ, hsb, h', W, WL, WR, ζ', hm, hg, hline, hpath, hloc⟩ :=
    exists_singular_sampled_local (α := α) (β := β) hk hk4 hz hw
  refine ⟨Ω', m', μ, hμ, hsb, h', W, WL, WR, ζ', hm, hg, hline, ?_, hloc⟩
  have hb : closure ((⊥ : Opens ℂ) : Set ℂ) = ∅ := by rw [Opens.coe_bot, closure_empty]
  have hsimp := hloc _ (ae_simple_word (show ordinary k from ⟨hk, hk4⟩) hw) ⊥ bot_le
    (by rw [hb]; exact isCompact_empty)
  filter_upwards [hpath, hsimp] with p hp h
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, fun s hs s' hs' e => ?_⟩
  have hmax : ((max s s' : ℝ≥0) : ℝ≥0∞) < ζ' p := by
    rcases le_total s s' with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨q, t, hmq, hqt, htζ, hclean⟩ := exists_clean_interval hp.1 hmax
  obtain ⟨l, m, K, g, -, -, hG, -, hX⟩ := h q t hqt.le htζ
    (by rw [hb]; exact empty_disjoint _) hclean
  obtain ⟨hreg, htlife, hagree⟩ := hX _ rfl
  set X := sampleStage (k, w, g) with hXdef
  have hgen : InteractingSLE.IsGeneratingTrace X.W (t : ℝ≥0∞) X.η :=
    hreg.2.1.1.mono_horizon htlife.le
  have hXc : ContinuousOn X.W {u : ℝ≥0 | (u : ℝ≥0∞) < (t : ℝ≥0∞)} := by
    have hwc : ContinuousOn (fun u => W u p) {u : ℝ≥0 | (u : ℝ≥0∞) < ζ' p} := hp.1.2.2.2.1
    refine (hwc.mono fun u hu => lt_trans hu htζ).congr fun u hu => ?_
    exact ((hagree u (le_of_lt (ENNReal.coe_lt_coe.1 hu))).1).symm
  have htr : ∀ u : ℝ≥0, u < t → traceFn (fun t => W t p) u = X.η u := by
    intro u hu
    by_cases hu0 : u = 0
    · rw [traceFn, if_pos hu0, hu0, hgen.1]
    rw [traceFn, if_neg hu0, InteractingSLE.LP.traceAt_congr (w' := X.W)
      fun r hr => (hagree r (hr.trans hu.le)).1]
    exact InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hgen hXc hreg.2.2.1
      (by exact_mod_cast hu)
  have hst : s < t := ((le_max_left s s').trans_lt hmq).trans hqt
  have hst' : s' < t := ((le_max_right s s').trans_lt hmq).trans hqt
  refine hG.2.2 (lt_trans (by exact_mod_cast hst) htlife) (lt_trans (by exact_mod_cast hst') htlife) ?_
  rw [← htr s hst, ← htr s' hst']
  exact e

end Before

end IGBlueprint.PrintedIV.R4A
