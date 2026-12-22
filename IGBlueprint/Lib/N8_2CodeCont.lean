import IGBlueprint.Lib.N8_2Factor
import IGBlueprint.Lib.N6_3Inv
import IGBlueprint.Lib.N17_2Chart

/-! # 8.2: joint weak continuity of the coded downward kernel

`N8_2Factor.codedKernel L (F, z) = (L z).map (mapCurve F)` reads a wall-coded law `L z` through
a chart code `F : C(closure half, Sph)`. This module proves that it is weakly continuous at
`(F₀, z₀)` as soon as `L` is weakly continuous at `z₀` and every `L z` is carried by curves with
trace in the closed upper half.

* The wall variable: on such curves `mapCurve F₀` is the reading by the *continuous* sphere map
  `eval F₀ ∘ foldS` (`foldS` the fold of the sphere onto the closed upper half, `N6_3Inv`), and the
  push-forward by a continuous map is weakly continuous.
* The chart variable: close chart codes read every such law `Near` in both directions
  (`N8_2DownCont.near_code_change`), uniformly in the law, which bounds the Lévy–Prokhorov
  distance.

The two are combined in the Lévy–Prokhorov metric, whose topology on probability measures on the
separable space `Curve` is the weak topology. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2CodeCont

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Prox

/-- Two-sided `Near` at radius `ρ` and no mass bounds the Lévy–Prokhorov distance by `ρ`. -/
theorem levyProkhorovEDist_le_of_near {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ ν : Measure X} {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : Near ρ 0 μ ν)
    (h2 : Near ρ 0 ν μ) : levyProkhorovEDist μ ν ≤ ENNReal.ofReal ρ := by
  refine levyProkhorovEDist_le_of_forall μ ν _ fun ε B hε hεt hB => ?_
  have hρε : ρ ≤ ε.toReal := ((ENNReal.ofReal_lt_iff_lt_toReal hρ hεt.ne).1 hε).le
  have hε0 : (0 : ℝ≥0∞) ≤ ε := by simp
  exact ⟨(h1 B hB).trans (add_le_add (measure_mono (thickening_mono hρε B)) hε0),
    (h2 B hB).trans (add_le_add (measure_mono (thickening_mono hρε B)) hε0)⟩

/-! ### The fold of the sphere onto the closed upper half -/

/-- The fold `foldS` of the sphere is continuous. -/
theorem continuous_foldS : Continuous N6_3Inv.foldS := by
  refine OnePoint.continuous_map N6_3Inv.continuous_foldI ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have h : (norm ∘ N6_3Inv.foldI) = (norm : ℂ → ℝ) := funext N6_3Inv.norm_foldI
  rw [h]
  exact tendsto_comap

/-- The fold is the identity on the closed upper half. -/
theorem foldS_eqOn : EqOn N6_3Inv.foldS id (closure half) := by
  refine EqOn.of_subset_closure (s := half) ?_ continuous_foldS.continuousOn
    continuous_id.continuousOn subset_closure le_rfl
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 < z.im := hz
  show ((N6_3Inv.foldI z : ℂ) : Sph) = ((z : ℂ) : Sph)
  rw [N6_3Inv.foldI_of_pos hz']

section Code

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- The folded chart of a code: a continuous sphere map. -/
def foldChart (F : C(N42_1ChartRead.K, Sph)) : SphereMap :=
  N42_1ChartRead.eval F ∘ N6_3Inv.foldS

theorem continuous_foldChart (F : C(N42_1ChartRead.K, Sph)) : Continuous (foldChart F) :=
  (N8_2DownCont.eval_continuousOn' F).comp_continuous continuous_foldS N6_3Inv.foldS_mem

/-- On a curve with trace in the closed upper half, the code reading is the folded-chart reading. -/
theorem mapCurve_eq_foldChart (F : C(N42_1ChartRead.K, Sph)) {c : Curve}
    (hc : c.trace ⊆ closure half) :
    N42_1RecordOperations.mapCurve F c = c.map (foldChart F) := by
  refine N42_1RecordOperations.mapCurve_eq (continuous_foldChart F).continuousOn
    (fun z => ?_) hc
  have hz : N6_3Inv.foldS z = z := foldS_eqOn z.2
  show F z = N42_1ChartRead.eval F (N6_3Inv.foldS z)
  rw [hz]
  simp [N42_1ChartRead.eval, z.2]

variable {Z : Type} [TopologicalSpace Z] {L : Z → Measure Curve}

/-- **Continuity in the wall code.** -/
theorem continuousAt_codedKernel_snd (hL : ∀ z, IsProbabilityMeasure (L z))
    (htr : ∀ z, ∀ᵐ c ∂L z, c.trace ⊆ closure half) (F₀ : C(N42_1ChartRead.K, Sph)) {z₀ : Z}
    (hz : ContinuousAt (N8_2DownCont.toPM L hL) z₀) :
    ContinuousAt (fun z => N8_2DownCont.toPM (N8_2Factor.codedKernel L)
      (N8_2Factor.isProbabilityMeasure_codedKernel hL) (F₀, z)) z₀ := by
  have heq : (fun z => N8_2DownCont.toPM (N8_2Factor.codedKernel L)
      (N8_2Factor.isProbabilityMeasure_codedKernel hL) (F₀, z)) =
      (fun ν : ProbabilityMeasure Curve => ν.map fun c : Curve => c.map (foldChart F₀)) ∘
        N8_2DownCont.toPM L hL := by
    funext z
    apply Subtype.ext
    show (L z).map (N42_1RecordOperations.mapCurve F₀) =
      (L z).map fun c : Curve => c.map (foldChart F₀)
    refine Measure.map_congr ?_
    filter_upwards [htr z] with c hc
    exact mapCurve_eq_foldChart F₀ hc
  rw [heq]
  exact (ProbabilityMeasure.continuous_map
    (N17_2Chart.continuous_mapCurve (continuous_foldChart F₀))).continuousAt.comp hz

/-- **Uniform closeness in the chart code**: codes within `δ` read every law carried by the closed
upper half within Lévy–Prokhorov distance `2δ`. -/
theorem dist_codedKernel_fst_le (hL : ∀ z, IsProbabilityMeasure (L z))
    (htr : ∀ z, ∀ᵐ c ∂L z, c.trace ⊆ closure half) {F G : C(N42_1ChartRead.K, Sph)} {δ : ℝ}
    (hFG : dist F G < δ) (z : Z) :
    dist (LevyProkhorov.ofMeasure (N8_2DownCont.toPM (N8_2Factor.codedKernel L)
        (N8_2Factor.isProbabilityMeasure_codedKernel hL) (F, z)))
      (LevyProkhorov.ofMeasure (N8_2DownCont.toPM (N8_2Factor.codedKernel L)
        (N8_2Factor.isProbabilityMeasure_codedKernel hL) (G, z))) ≤ 2 * δ := by
  have hδ : 0 < δ := lt_of_le_of_lt dist_nonneg hFG
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hr : Real.pi / 2 * dist F G < 2 * δ := by
    calc Real.pi / 2 * dist F G ≤ 2 * dist F G := mul_le_mul_of_nonneg_right hpi dist_nonneg
      _ < 2 * δ := by linarith
  have hb : ∀ (A B : C(N42_1ChartRead.K, Sph)) (x : N42_1ChartRead.K),
      sdist (A x) (B x) ≤ Real.pi / 2 * dist A B := fun A B x =>
    (CurveBorel.sdist_le_dist (A x) (B x)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist x) (by positivity : (0 : ℝ) ≤ Real.pi / 2))
  have h1 := N8_2DownCont.near_code_change (L z) (htr z) F G (hb F G) hr
  have h2 := N8_2DownCont.near_code_change (L z) (htr z) G F
    (fun x => (hb G F x).trans_eq (by rw [dist_comm])) hr
  have hle := levyProkhorovEDist_le_of_near (by linarith) h1 h2
  rw [LevyProkhorov.dist_probabilityMeasure_def]
  show (levyProkhorovEDist ((L z).map (N42_1RecordOperations.mapCurve F))
    ((L z).map (N42_1RecordOperations.mapCurve G))).toReal ≤ 2 * δ
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle

/-- **Joint weak continuity of the coded kernel** at `(F₀, z₀)`, from weak continuity of the
wall-coded law at `z₀`. -/
theorem continuousAt_codedKernel (hL : ∀ z, IsProbabilityMeasure (L z))
    (htr : ∀ z, ∀ᵐ c ∂L z, c.trace ⊆ closure half) (F₀ : C(N42_1ChartRead.K, Sph)) {z₀ : Z}
    (hz : ContinuousAt (N8_2DownCont.toPM L hL) z₀) :
    ContinuousAt (N8_2DownCont.toPM (N8_2Factor.codedKernel L)
      (N8_2Factor.isProbabilityMeasure_codedKernel hL)) (F₀, z₀) := by
  set P := N8_2DownCont.toPM (N8_2Factor.codedKernel L)
    (N8_2Factor.isProbabilityMeasure_codedKernel hL) with hPdef
  set e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Curve) with hedef
  refine (e.comp_continuousAt_iff P (F₀, z₀)).1 ?_
  have hsnd : ContinuousAt (fun z => e (P (F₀, z))) z₀ :=
    e.continuous.continuousAt.comp (continuousAt_codedKernel_snd hL htr F₀ hz)
  unfold ContinuousAt
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hA : ∀ᶠ x : C(N42_1ChartRead.K, Sph) × Z in 𝓝 (F₀, z₀), dist x.1 F₀ < ε / 4 :=
    (continuous_fst.tendsto (F₀, z₀)).eventually (p := fun F => dist F F₀ < ε / 4)
      (Metric.ball_mem_nhds F₀ (by linarith))
  have hB : ∀ᶠ x : C(N42_1ChartRead.K, Sph) × Z in 𝓝 (F₀, z₀),
      dist (e (P (F₀, x.2))) (e (P (F₀, z₀))) < ε / 2 :=
    (continuous_snd.tendsto (F₀, z₀)).eventually
      (p := fun z => dist (e (P (F₀, z))) (e (P (F₀, z₀))) < ε / 2)
      (Metric.tendsto_nhds.1 hsnd _ (by linarith))
  filter_upwards [hA, hB] with x hx1 hx2
  have h1 : dist (e (P x)) (e (P (F₀, x.2))) ≤ 2 * (ε / 4) :=
    dist_codedKernel_fst_le hL htr hx1 x.2
  calc dist ((e ∘ P) x) (e (P (F₀, z₀)))
      ≤ dist (e (P x)) (e (P (F₀, x.2))) + dist (e (P (F₀, x.2))) (e (P (F₀, z₀))) :=
        dist_triangle _ _ _
    _ < ε := by linarith

/-- **The continuity set in product form**: if the wall-coded law is weakly continuous on `Cz`,
the coded kernel is weakly continuous on `univ ×ˢ Cz`. -/
theorem continuousAt_codedKernel_on (hL : ∀ z, IsProbabilityMeasure (L z))
    (htr : ∀ z, ∀ᵐ c ∂L z, c.trace ⊆ closure half) {Cz : Set Z}
    (hCz : ∀ z ∈ Cz, ContinuousAt (N8_2DownCont.toPM L hL) z) :
    ∀ y ∈ (univ : Set C(N42_1ChartRead.K, Sph)) ×ˢ Cz,
      ContinuousAt (N8_2DownCont.toPM (N8_2Factor.codedKernel L)
        (N8_2Factor.isProbabilityMeasure_codedKernel hL)) y := by
  rintro ⟨F, z⟩ ⟨-, hz⟩
  exact continuousAt_codedKernel hL htr F (hCz z hz)

end Code

end IGBlueprint.Lib.N8_2CodeCont
