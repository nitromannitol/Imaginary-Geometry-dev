import IGBlueprint.Lib.N6_5FinHold

/-!
# Node 6.5: null sets of a pair read through the resampling laws of its first curve

* `Dis M k w b σ`: the null sets of the law `M` of a pair (holder, curve) are those which are null
  for the resampling law beside almost every holder.
* `pair_move`: almost every pair has a partner with the same holder, off a given null set, whose
  second curve is changed between its first visit of `K` and the first visit of `J` by the holder,
  where it now misses the far shore.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- The null sets of `M` are read beside almost every holder. -/
structure Dis (M : Measure (Curve × Curve)) (k : ℝ) (w : Word) (b : ℝ) (σ : Side) : Prop where
  good : ∀ᵐ y ∂M.map Prod.fst, Good y
  null : ∀ N, MeasurableSet N → (M N = 0 ↔
    ∀ᵐ y ∂M.map Prod.fst, ∀ hy : Good y, N5_3Fin.resample k w b σ hy {x | (y, x) ∈ N} = 0)

variable {M : Measure (Curve × Curve)} {k b : ℝ} {w : Word} {σ : Side}

/-- Almost sure properties of the pair hold beside almost every holder. -/
theorem Dis.ae (h : Dis M k w b σ) {S : Curve × Curve → Prop} (hS : ∀ᵐ q ∂M, S q) :
    ∀ᵐ y ∂M.map Prod.fst, ∀ hy : Good y, ∀ᵐ x ∂N5_3Fin.resample k w b σ hy, S (y, x) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  filter_upwards [(h.null N hNm).1 hN0] with y hy hyG
  refine measure_mono_null (fun x hx => ?_) (hy hyG)
  exact hN hx

/-- The point of the first visit of `J`. -/
def hitPt (J : Set Sph) (y : Curve) : Sph := y.run (y.firstTime J)

theorem measurable_hitPt {J : Set Sph} (hJ : IsClosed J) : Measurable (hitPt J) := by
  have e : hitPt J = fun y : Curve => (y.through J).finish := by
    funext y
    rw [Curve.through, N1_1J.part_finish]
    rfl
  rw [e]
  exact (N1_1.measurable_run 1).comp (N2_9.measurable_through hJ)

/-- **Changing the second curve of a pair.** -/
theorem pair_move [IsFiniteMeasure M] (h : Dis M k w b σ) (hk : flowing k) (hw : w.legal)
    (hb : -2 < b) {K : Set Sph} (hK : IsClosed K) (hKh : K ⊆ half) {J : Set Sph}
    (hJ : IsClosed J) (hJs : J ⊆ shore σ) {N : Set (Curve × Curve)} (hN : M N = 0) :
    ∀ᵐ q ∂M, q.1.firstTime J < 1 ∧ q.2.firstTime K < q.2.firstTime {hitPt J q.1} →
      ∃ x', (q.1, x') ∉ N ∧ Mid K (hitPt J q.1) (shore σ.opp) x' ∧
        ends K (hitPt J q.1) x' = ends K (hitPt J q.1) q.2 := by
  have hz := measurable_hitPt hJ
  have hpt : Measurable fun q : Curve × Curve => (q.2, hitPt J q.1) :=
    measurable_snd.prodMk (hz.comp measurable_fst)
  have hE : Measurable fun q : Curve × Curve => ends K (hitPt J q.1) q.2 := by
    have := (measurable_ends hK).comp hpt
    exact this
  have hmid : MeasurableSet {q : Curve × Curve | Mid K (hitPt J q.1) (shore σ.opp) q.2} := by
    have := hpt (measurableSet_mid hK (S := shore σ.opp) isClosed_closure)
    exact this
  have hJm : MeasurableSet {q : Curve × Curve | q.1.firstTime J < 1} :=
    measurableSet_lt ((N2_9.measurable_firstTime hJ).comp measurable_fst) measurable_const
  have hlt : MeasurableSet {q : Curve × Curve | q.2.firstTime K < q.2.firstTime {hitPt J q.1}} := by
    have h1 : Measurable fun q : Curve × Curve => q.2.firstTime K :=
      (N2_9.measurable_firstTime hK).comp measurable_snd
    have h2 : Measurable fun q : Curve × Curve => q.2.firstTime {hitPt J q.1} := by
      have := N14_1.measurable_firstTime_point.comp hpt
      exact this
    exact measurableSet_lt h1 h2
  have key := exists_same (μ := M) (Φ := fun q => (q.1, ends K (hitPt J q.1) q.2))
    (measurable_fst.prodMk hE)
    (D := {q | q.1.firstTime J < 1} ∩ {q | Mid K (hitPt J q.1) (shore σ.opp) q.2})
    (E := {q | q.1.firstTime J < 1} ∩ {q | q.2.firstTime K < q.2.firstTime {hitPt J q.1}})
    (hJm.inter hmid) (fun B hB hz0 => ?_) hN
  · filter_upwards [key] with q hq hqE
    obtain ⟨⟨y', x'⟩, hD, hN', he⟩ := hq hqE
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    have h1' : y' = q.1 := h1
    subst h1'
    exact ⟨x', hN', hD.2, h2⟩
  · have hBm := (measurable_fst.prodMk hE : Measurable fun q : Curve × Curve =>
      (q.1, ends K (hitPt J q.1) q.2)) hB
    rw [h.null _ (hBm.inter (hJm.inter hmid))] at hz0
    rw [h.null _ (hBm.inter (hJm.inter hlt))]
    filter_upwards [hz0] with y hy hyG
    by_cases hyJ : y.firstTime J < 1
    · have hT : y.firstTime J ∈ contacts σ y := ⟨ft_mem J y, hJs (first_spec hJ hyJ)⟩
      have hA : MeasurableSet {e : Curve × Curve | (y, e) ∈ B} := measurable_prodMk_left hB
      have h0 : N5_3Fin.resample k w b σ hyG {x | ends K (y.run (y.firstTime J)) x ∈
          {e : Curve × Curve | (y, e) ∈ B} ∧
          Mid K (y.run (y.firstTime J)) (shore σ.opp) x} = 0 := by
        refine measure_mono_null ?_ (hy hyG)
        intro x hx
        exact ⟨hx.1, hyJ, hx.2⟩
      have hmove := holder_move hyG hk hw hb hK hKh hT hyJ hA h0
      refine measure_mono_null ?_ hmove
      intro x hx
      exact ⟨hx.1, hx.2.2⟩
    · exact measure_mono_null (t := ∅) (fun x hx => absurd hx.2.1 hyJ) measure_empty

end IGBlueprint.Lib.N6_5Fin
