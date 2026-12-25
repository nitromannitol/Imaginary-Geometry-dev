import IGBlueprint.Lib.PrintedR4AEndClock
import IGBlueprint.Lib.PrintedR4AEndClockPath

/-!
# Uniform continuity and tubes in the clock

The two conclusions about a process with exponential martingales: see
`PrintedR4AEndClock`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open InteractingSLE.Sec6.Prop65

namespace IGBlueprint.PrintedIV.EndClock

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {σ : ℕ → Ω → ℝ≥0} {M s : ℝ≥0 → Ω → ℝ}

namespace Data

variable (h : Data 𝓕 P σ M s)
include h

/-! ### Uniform continuity in the clock -/

/-- Before `σ n`, some two times with clock below `R` and closer than `δ` where `M` moves more than
`ε`. -/
def Bad (_ : Data 𝓕 P σ M s) (R δ ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ t t' : ℝ≥0, t ≤ σ n ω ∧ t' ≤ σ n ω ∧ s t ω < R ∧ s t' ω < R ∧
    |s t ω - s t' ω| < δ ∧ ε < |M t ω - M t' ω|}

theorem measurableSet_Bad (R δ ε : ℝ) (n : ℕ) : MeasurableSet (h.Bad R δ ε n) := by
  set X : ℝ≥0 → Ω → ℝ := fun t ω => M (min t (σ n ω)) ω with hX
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => s (min t (σ n ω)) ω with hY
  have e : h.Bad R δ ε n = ⋃ q : ℚ≥0, ⋃ q' : ℚ≥0, {ω | Y q ω < R ∧ Y q' ω < R ∧
      |Y q ω - Y q' ω| < δ ∧ ε < |X q ω - X q' ω|} := by
    ext ω
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨t, t', ht, ht', h1, h2, h3, h4⟩
      set U : Set (ℝ≥0 × ℝ≥0) := {p | Y p.1 ω < R ∧ Y p.2 ω < R ∧ |Y p.1 ω - Y p.2 ω| < δ ∧
        ε < |X p.1 ω - X p.2 ω|} with hU
      have hYc := h.conts n ω
      have hXc := h.contM n ω
      have hUo : IsOpen U :=
        (isOpen_lt (hYc.comp continuous_fst) continuous_const).inter
          ((isOpen_lt (hYc.comp continuous_snd) continuous_const).inter
            ((isOpen_lt ((hYc.comp continuous_fst).sub (hYc.comp continuous_snd)).abs
              continuous_const).inter
              (isOpen_lt continuous_const
                ((hXc.comp continuous_fst).sub (hXc.comp continuous_snd)).abs)))
      have hne : (t, t') ∈ U := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hX, hY, min_eq_left ht, min_eq_left ht'] <;>
          assumption
      obtain ⟨p, hp⟩ := denseRange_nnrat_prod.exists_mem_open hUo ⟨_, hne⟩
      exact ⟨p.1, p.2, hp⟩
    · rintro ⟨q, q', h1, h2, h3, h4⟩
      exact ⟨min q (σ n ω), min q' (σ n ω), min_le_right _ _, min_le_right _ _, h1, h2, h3, h4⟩
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun q' => ?_
  have hYm : ∀ t, Measurable (Y t) := fun t => (h.ads n t).mono (𝓕.le t) le_rfl
  have hXm : ∀ t, Measurable (X t) := fun t => (h.adM n t).mono (𝓕.le t) le_rfl
  exact (measurableSet_lt (hYm _) measurable_const).inter
    ((measurableSet_lt (hYm _) measurable_const).inter
      ((measurableSet_lt (continuous_abs.measurable.comp ((hYm _).sub (hYm _)))
        measurable_const).inter
        (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((hXm _).sub (hXm _))))))

theorem monotone_Bad (R δ ε : ℝ) : Monotone (h.Bad R δ ε) := by
  rintro a b hab ω ⟨t, t', ht, ht', h1⟩
  exact ⟨t, t', ht.trans (h.mono ω hab), ht'.trans (h.mono ω hab), h1⟩

/-- The Brownian motion in the clock, up to `σ n`. -/
theorem exists_extension [IsProbabilityMeasure P] (n : ℕ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (β : ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ Measurable π ∧ P'.map π = P ∧ IsBrownianReal β P' ∧
        (∀ t, Measurable (β t)) ∧ (∀ ω', Continuous fun u => β u ω') ∧
        ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, t ≤ σ n (π ω') → β (s t (π ω')).toNNReal ω' = M t (π ω') := by
  obtain ⟨Ω', m', P', π, β, hP', hπ, hmap, hβ, hβc, hval⟩ :=
    (h.isTC n).exists_isBrownianReal_completion
  obtain ⟨β', hm, hc, -, hB, hae⟩ := QuantumZipper.RS.exists_good_version0 hβ
  refine ⟨Ω', m', P', π, β', hP', hπ, hmap, hB, hm, hc, ?_⟩
  filter_upwards [hae] with ω' hω' t ht
  have h0 : 0 ≤ s t (π ω') := h.s_nonneg ht
  set u := (s t (π ω')).toNNReal with hu
  have hue : (u : ℝ) = s t (π ω') := Real.coe_toNNReal _ h0
  have htau : h.tau n u (π ω') = t := h.tau_s ht hue
  have hell : h.ell n u (π ω') = u := by
    rw [← NNReal.coe_inj, h.coe_ell]
    exact min_eq_left (hue ▸ (h.strict n _).monotoneOn ht self_mem_Iic ht)
  rw [hω', hval ω' u hell, N, htau]

/-- **A bounded clock**: `M` is uniformly continuous as a function of the clock. -/
theorem ae_modulus [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, ∀ R : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ t t' : ℝ≥0, t ≤ σ n ω → t' ≤ σ n ω →
      s t ω ≤ R → s t' ω ≤ R → |s t ω - s t' ω| < δ → |M t ω - M t' ω| ≤ ε := by
  obtain ⟨Ω₀, m₀, P₀, B, hP₀, hBm, hBc, hB⟩ := exists_brownian
  have key : ∀ R k : ℕ, ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ n,
      ω ∉ h.Bad R (1 / (m + 1)) (1 / (k + 1)) n := by
    intro R k
    have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
    have hb : ∀ m : ℕ, P (⋃ n, h.Bad R (1 / (m + 1)) (1 / (k + 1)) n)
        ≤ P₀ ((fun ω t => B t ω) ⁻¹' Osc R (1 / (m + 1)) (1 / (k + 1))) := by
      intro m
      rw [(h.monotone_Bad _ _ _).measure_iUnion]
      refine iSup_le fun n => ?_
      obtain ⟨Ω', m', P', π, β, hP', hπ, hmap, hβ, hβm, hβc, hval⟩ := h.exists_extension n
      have hbad := h.measurableSet_Bad R (1 / (m + 1)) (1 / (k + 1)) n
      have hlaw := map_path_eq hβ.toIsPreBrownianReal hB.toIsPreBrownianReal hβm hBm
      calc P (h.Bad R (1 / (m + 1)) (1 / (k + 1)) n)
          = P' (π ⁻¹' h.Bad R (1 / (m + 1)) (1 / (k + 1)) n) := by
            rw [← Measure.map_apply hπ hbad, hmap]
        _ ≤ P' ((fun ω t => β t ω) ⁻¹' Osc R (1 / (m + 1)) (1 / (k + 1))) := by
            refine measure_mono_ae ?_
            filter_upwards [hval] with ω' hω'
            rintro ⟨t, t', ht, ht', h1, h2, h3, h4⟩
            have hx : ∀ r, r ≤ σ n (π ω') → ((s r (π ω')).toNNReal : ℝ) = s r (π ω') :=
              fun r hr => Real.coe_toNNReal _ (h.s_nonneg hr)
            set U : Set (ℝ≥0 × ℝ≥0) := {p | (p.1 : ℝ) < R ∧ (p.2 : ℝ) < R ∧
              |(p.1 : ℝ) - p.2| < 1 / (m + 1) ∧ 1 / (k + 1) < |β p.1 ω' - β p.2 ω'|} with hU
            have hUo : IsOpen U := by
              have c1 : Continuous fun p : ℝ≥0 × ℝ≥0 => (p.1 : ℝ) :=
                NNReal.continuous_coe.comp continuous_fst
              have c2 : Continuous fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ) :=
                NNReal.continuous_coe.comp continuous_snd
              exact (isOpen_lt c1 continuous_const).inter
                ((isOpen_lt c2 continuous_const).inter
                  ((isOpen_lt (c1.sub c2).abs continuous_const).inter
                    (isOpen_lt continuous_const
                      (((hβc ω').comp continuous_fst).sub ((hβc ω').comp continuous_snd)).abs)))
            have hne : ((s t (π ω')).toNNReal, (s t' (π ω')).toNNReal) ∈ U := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hx t ht]; exact h1
              · rw [hx t' ht']; exact h2
              · rw [hx t ht, hx t' ht']; exact h3
              · rw [hω' t ht, hω' t' ht']; exact h4
            obtain ⟨p, hp⟩ := denseRange_nnrat_prod.exists_mem_open hUo ⟨_, hne⟩
            exact ⟨p.1, p.2, hp⟩
        _ = P₀ ((fun ω t => B t ω) ⁻¹' Osc R (1 / (m + 1)) (1 / (k + 1))) := by
            rw [← Measure.map_apply (Measurable.of_eval hβm) (measurableSet_Osc _ _ _), hlaw,
              Measure.map_apply (Measurable.of_eval hBm) (measurableSet_Osc _ _ _)]
    have h0 : P (⋂ m : ℕ, ⋃ n, h.Bad R (1 / (m + 1)) (1 / (k + 1)) n) = 0 := by
      refine le_antisymm ?_ zero_le
      refine ge_of_tendsto' (tendsto_Osc (P₀ := P₀) hBm hBc R hε) fun m => ?_
      exact (measure_mono (iInter_subset _ m)).trans (hb m)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω hω
    simpa only [mem_iInter, mem_iUnion, not_forall, not_exists] using hω
  have hall : ∀ᵐ ω ∂P, ∀ R k : ℕ, ∃ m : ℕ, ∀ n,
      ω ∉ h.Bad R (1 / (m + 1)) (1 / (k + 1)) n :=
    ae_all_iff.2 fun R => ae_all_iff.2 fun k => key R k
  filter_upwards [hall] with ω hω R ε hε
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt R
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hω R₀ k
  refine ⟨1 / (m + 1), by positivity, fun n t t' ht ht' h1 h2 h3 => ?_⟩
  by_contra hcon
  exact hm n ⟨t, t', ht, ht', h1.trans_lt hR₀, h2.trans_lt hR₀, h3,
    hk.trans (not_le.1 hcon)⟩

end Data

end IGBlueprint.PrintedIV.EndClock
