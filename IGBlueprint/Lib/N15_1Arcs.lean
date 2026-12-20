import IGBlueprint.Lib.N15_1Walks
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N17_2Ends
import InteractingSLE.Spec.AuditFix.FrontierBridge

/-!
# Node 15.1 (C): the walks as simple chords

The walks of IG I, Theorem 1.4 are ranges of proper curves from `0` for any boundary data
(Lemma GW1 of the specification, p. 618), and the range of the counterflow is bounded by them:
Leo's `AuditFix.frontierBridge_holds` (axiom-clean), which allows boundary filling.

* `chordOf`: the curve `[0,1] → Sph`, `v ↦ γ (v/(1-v))`, `1 ↦ pole`, of a proper curve `γ`.
* `chordOf_simple`, `chordOf_halfChord`, `chordOf_finiteTrace`: it is a simple chord of the
  half-plane from `0` to `pole` whose finite points are the range of `γ`.
* `walk_chords`: in the setting of `FrontierCase K`, almost surely both walks are the finite traces of
  simple chords of the half-plane from `0` to `pole`, and the frontier identification of
  `frontierBridge_holds` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

/-- The compactified parametrization of a curve on `ℝ≥0`. -/
def chordF (γ : ℝ≥0 → ℂ) (v : ℝ) : Sph :=
  if v < 1 then pt (γ (v / (1 - v)).toNNReal) else pole

theorem chordF_continuousOn {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) :
    ContinuousOn (chordF γ) unitInterval := by
  have hpη : Continuous fun t => pt (γ t) := OnePoint.continuous_coe.comp hγ.1
  have hend : Tendsto (fun t => pt (γ t)) atTop (𝓝 pole) := by
    have h1 : Tendsto γ atTop (Bornology.cobounded ℂ) := tendsto_norm_atTop_iff_cobounded.1 hγ.2.2.2
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
    exact OnePoint.tendsto_coe_infty.comp h1
  have hlt : ∀ u : ℝ, u < 1 → ContinuousAt (chordF γ) u := by
    intro u hu
    have hev : chordF γ =ᶠ[𝓝 u] fun v => pt (γ (v / (1 - v)).toNNReal) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp [chordF, show v < 1 from hv]
    refine ContinuousAt.congr ?_ hev.symm
    have hr : ContinuousAt (fun v : ℝ => v / (1 - v)) u :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (ne_of_gt hu))
    exact hpη.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hr)
  intro u hu
  rcases hu.2.lt_or_eq with h1 | h1
  · exact (hlt u h1).continuousWithinAt
  · subst h1
    have hsub : unitInterval ⊆ Iic (1 : ℝ) := fun x hx => hx.2
    refine ContinuousWithinAt.mono ?_ hsub
    rw [← continuousWithinAt_Iio_iff_Iic]
    have hf1 : chordF γ 1 = pole := by simp [chordF]
    show Tendsto (chordF γ) (𝓝[<] 1) (𝓝 (chordF γ 1))
    rw [hf1]
    have hev : chordF γ =ᶠ[𝓝[<] 1] fun v => pt (γ (v / (1 - v)).toNNReal) :=
      eventually_nhdsWithin_of_forall fun v hv => by
        simp [chordF, show v < 1 from hv]
    refine Tendsto.congr' hev.symm ?_
    have hr : Tendsto (fun v : ℝ => (v / (1 - v)).toNNReal) (𝓝[<] 1) atTop :=
      tendsto_real_toNNReal_atTop.comp IGBlueprint.Lib.N1_2.tendsto_ratio
    exact hend.comp hr

/-- The raw chord of a proper curve. -/
def chordRaw {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) : RawCurve :=
  ⟨fun u => chordF γ u, (chordF_continuousOn hγ).comp_continuous continuous_subtype_val
    Subtype.prop⟩

/-- The chord of a proper curve. -/
def chordOf {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) : Curve :=
  Curve.ofRaw (chordRaw hγ)

theorem ratio_inj {u v : ℝ} (hu : u < 1) (hv : v < 1) (h : u / (1 - u) = v / (1 - v)) : u = v := by
  have h1 : 1 - u ≠ 0 := by linarith
  have h2 : 1 - v ≠ 0 := by linarith
  field_simp at h
  linarith

theorem chordOf_simple {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) :
    (chordOf hγ).Simple := by
  refine N4_5B.simple_ofRaw fun u v he => ?_
  have he' : chordF γ u = chordF γ v := he
  apply Subtype.ext
  unfold chordF at he'
  split_ifs at he' with hu hv hv
  · have h1 := hγ.2.1 (OnePoint.coe_injective he')
    have hu0 : 0 ≤ (u : ℝ) / (1 - u) := div_nonneg u.2.1 (by linarith)
    have hv0 : 0 ≤ (v : ℝ) / (1 - v) := div_nonneg v.2.1 (by linarith)
    have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
    simp only [Real.coe_toNNReal _ hu0, Real.coe_toNNReal _ hv0] at h2
    exact ratio_inj hu hv h2
  · exact absurd he' (OnePoint.coe_ne_infty _)
  · exact absurd he'.symm (OnePoint.coe_ne_infty _)
  · have h1 : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 hu)
    have h2 : (v : ℝ) = 1 := le_antisymm v.2.2 (not_lt.1 hv)
    rw [h1, h2]

theorem chordOf_trace {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) :
    (chordOf hγ).trace = range (chordRaw hγ) :=
  Subset.antisymm (N17_2Comp.trace_ofRaw_subset (isCompact_range (chordRaw hγ).continuous).isClosed
    fun u => ⟨u, rfl⟩) (N17_2Ends.range_subset_trace_ofRaw _)

theorem chordOf_finiteTrace {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) :
    (chordOf hγ).finiteTrace = range γ := by
  unfold Curve.finiteTrace
  rw [chordOf_trace]
  ext z
  simp only [mem_preimage, mem_range]
  constructor
  · rintro ⟨u, hu⟩
    have hu' : chordF γ u = pt z := hu
    unfold chordF at hu'
    split_ifs at hu' with h
    · exact ⟨_, OnePoint.coe_injective hu'⟩
    · exact absurd hu'.symm (OnePoint.coe_ne_infty _)
  · rintro ⟨t, rfl⟩
    have ht : (0 : ℝ) ≤ t := t.2
    set v : ℝ := t / (1 + t) with hv
    have h1 : 0 < 1 + (t : ℝ) := by linarith
    have hv0 : 0 ≤ v := div_nonneg ht h1.le
    have hv1 : v < 1 := by rw [hv, div_lt_one h1]; linarith
    have hr : v / (1 - v) = t := by
      rw [hv]; field_simp; ring
    refine ⟨⟨v, hv0, hv1.le⟩, ?_⟩
    show chordF γ v = pt (γ t)
    simp only [chordF, hv1, ite_true, hr, Real.toNNReal_coe]

theorem chordOf_halfChord {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ)
    (h0 : γ 0 = 0) : halfChord (chordOf hγ) := by
  refine ⟨?_, ?_, ?_⟩
  · show (Curve.ofRaw (chordRaw hγ)).start = pt 0
    rw [N4_3Rep.start_ofRaw]
    show chordF γ ((0 : unitInterval) : ℝ) = pt 0
    simp [chordF, h0]
  · show (Curve.ofRaw (chordRaw hγ)).finish = pole
    rw [N4_3Rep.finish_ofRaw]
    show chordF γ ((1 : unitInterval) : ℝ) = pole
    simp [chordF]
  · rw [chordOf_trace]
    rintro _ ⟨u, rfl⟩
    show chordF γ u ∈ closure half
    unfold chordF
    split_ifs
    · exact N4_5.pt_mem_closure_half (hγ.2.2.1 _)
    · exact N4_5.pole_mem_closure_half

/-- **Both walks are simple chords**, and the range of the counterflow is bounded by them, for any
boundary data. -/
theorem walk_chords {K : ℝ} (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω ∂P,
      let Kr := InteractingSLE.counterflowCompletedRange (fun t => (X ω).W t)
      let Rw := boundaryWalkSet (dual K) b E .right ω
      let Lw := boundaryWalkSet (dual K) b E .left ω
      ∃ L R : Curve, L.finiteTrace = Lw ∧ R.finiteTrace = Rw ∧
        L.Simple ∧ R.Simple ∧ halfChord L ∧ halfChord R ∧
        (IsClosed Kr ∧ closure (Kr ∩ QuantumZipper.H) = Kr) ∧
        (InteractingSLE.rightSideOf Kr = InteractingSLE.rightSideOf Rw ∧
          InteractingSLE.leftSideOf Kr = InteractingSLE.leftSideOf Lw) ∧
        (frontier (InteractingSLE.rightSideOf Kr) ∩ QuantumZipper.H = Rw ∩ QuantumZipper.H ∧
          frontier (InteractingSLE.leftSideOf Kr) ∩ QuantumZipper.H = Lw ∩ QuantumZipper.H) ∧
        (Rw ∩ ((↑) : ℝ → ℂ) '' Ici 0 = Kr ∩ ((↑) : ℝ → ℂ) '' Ici 0 ∧
          Lw ∩ ((↑) : ℝ → ℂ) '' Iic 0 = Kr ∩ ((↑) : ℝ → ℂ) '' Iic 0) := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by filter_upwards [hlife] with ω h using h.1
  filter_upwards [InteractingSLE.AuditFix.frontierBridge_holds (dual K) (dual_pos hK)
    (dual_lt_four hK) b.value b.changes hb P h hgff _ _ hcf hζ E
    (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2)] with ω hω
  intro Kr Rw Lw
  rw [show Rw = _ from walk_right (dual K) b E ω, show Lw = _ from walk_left (dual K) b E ω]
  obtain ⟨⟨⟨γR, hR1, hR2, hR3, hR4, hR0, hRr⟩, ⟨γL, hL1, hL2, hL3, hL4, hL0, hLr⟩⟩, hKc, hs,
    hfr, -, hre, -, -⟩ := hω
  have hγR : InteractingSLE.Supp9B.IsProperCurve γR := ⟨hR1, hR2, hR3, hR4⟩
  have hγL : InteractingSLE.Supp9B.IsProperCurve γL := ⟨hL1, hL2, hL3, hL4⟩
  refine ⟨chordOf hγL, chordOf hγR, by rw [chordOf_finiteTrace, hLr], by rw [chordOf_finiteTrace, hRr],
    chordOf_simple hγL, chordOf_simple hγR, chordOf_halfChord hγL hL0, chordOf_halfChord hγR hR0,
    hKc, hs, hfr, hre⟩

end IGBlueprint.Lib.N15_1
