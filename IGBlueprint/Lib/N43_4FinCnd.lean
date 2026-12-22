import IGBlueprint.Lib.N43_1FinCell
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N23_1HarmonicRestart
import IGBlueprint.Lib.N5_2FinH

/-!
# Node 43.4: the pieces of a chord in a random cell, on an event

`cell_on` is the conditional clause of 43.1 for a finite measure `P` with `P ≪ P₀`, where the rays are sampled under `P₀`. So `P`
may be the restriction of `P₀` to an event. `ae_back` returns from the conditional laws to the measure itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)

/-- **The conditional clause of 43.1 on an event.** -/
theorem cell_on {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    (θ : ℝ) {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P₀ : Measure Ω} {B : Background} {H₀ : Ω → Fld B.U}
    {z : ℕ → ℂ} {γ : Ω → ℕ → Ray} (hSF : SameField B k P₀ z (fun _ => θ) H₀ γ) (hz : denseList B.U z)
    {P : Measure Ω} [IsFiniteMeasure P] (hac : P ≪ P₀) {old : Ω → Y} {Q : Y → Measure Ω}
    {b : Y → Steps} {f : Y → SphereMap} {arg : Y → ℂ → ℝ} {h : Ω → HField} (hG : Given P old id Q)
    (hY : ∀ᵐ y ∂P.map old,
      let V := f y '' half
      IsUniformization (f y) half V ∧ V ⊆ onSphere B.U ∧
      Lift H (localCoord (f y)) (arg y) ∧ (b y).valid ∧ ((b y).word k 0 θ).ready ∧
      HasLawOn (Q y) h (b y).law ∧
      ∀ᵐ x ∂Q y, h x = coordField hWin (localCoord (f y)) (arg y) (chi k) (H₀ x)) :
    ∀ᵐ y ∂P.map old, ∀ᵐ x ∂Q y,
      (boundarySample k θ (b y) (h x)).interiorPieces (f y) (geometries B.U z (γ x)) := by
  obtain ⟨-, hB, hP, hH0, hray⟩ := hSF
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P₀
  have hgood := N26_1Fin.flow_good k hk
  set N := points B.U with hN
  have hw := ratW_basis N
  -- the physical codes
  have hphys : ∀ᵐ x ∂P₀, ∀ j l, z j ∈ points (ratW N l).1 → ∃ m,
      (codeO (.flow k 0 0) (z j) (θ * (Seed.flow k 0 0).σ) (ratW N l).1 (ratW N l).2
        (restrictField (ratW N l).2 (H₀ x))).Prefix (geometries B.U z (γ x) j m) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hj : z j ∈ points (ratW N l).1
    · have hp := hw.pair l
      filter_upwards [code_sample hgood hF hB (hray j) hj hp.c1 hp.c2 hp.ins (hp.inside subset_rfl),
        ae_rg_one hgood hB (hray j)] with x h1 h2 _ using h1.geometry h2
    · exact ae_of_all _ fun _ h => absurd h hj
  filter_upwards [hY, given_all hG (hac hphys)] with y ⟨y1, y2, y3, y4, y5, y6, y7⟩ hphy
  obtain ⟨hf, V, hV, C⟩ := cell_chart y1 y2 y3
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := exists_enum_dense hz hV hne
  have hHm : Harmonic (points hWin) (b y).mean := (N25_6Fin.mean_spec y4).1
  have f1 := ae_chart hk hF C hHG hHt hHc le_rfl hHm θ hw hV (q := z) (e := en)
  have f2 := ae_sample hk y4 y5 (chord_claims hk hS hF y5 (C.pull_dense hz hV hen) (C.pull_basis hw hV))
  have hlaw : (Q y).map h = (b y).law := y6.2
  have f1' : ∀ᵐ g ∂(b y).law, _ := f1
  rw [← hlaw] at f1' f2
  filter_upwards [y7, hphy, ae_of_ae_map y6.1 f1', ae_of_ae_map y6.1 f2] with x hx p1 g1 ⟨a1, a2, a3⟩
  have hch : ChartOk k (θ * (Seed.flow k 0 0).σ) hWin V (localCoord (f y)) _ z en (ratW N) (h x) (H₀ x) :=
    g1 B.U (H₀ x) hV fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [hx, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := B.U) (V := hWin) (W := O') (f := localCoord (f y))
        (g := fun v => v) (a := fun v => -chi k * arg y v) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hV (C.bij.mapsTo hv)) (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const (H₀ x)
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) (H₀ x))
  refine stage_pieces a1 a2 C.fd.continuousOn C.bij.injOn hf fun T r v n B' hB' c1 c2 c3 c4 c5 c6 => ?_
  have h1 := a3 T r v n B' hB' c1 c2 c3 c4 c5 c6
  have h2 : Hits RepW (.flow k 0 0) (θ * (Seed.flow k 0 0).σ) _ _ (h x) B' (points hWin) _ :=
    Hits.shift subset_rfl h1
  -- the stretch lies in a compact part of the half-plane
  set a := boundarySample k θ (b y) (h x) with ha
  have hη : Continuous a.η := N4_3Start.eta_continuous a1
  have hα : Continuous (tr a) := hη.comp continuous_real_toNNReal
  have hrv : (qn r : ℝ) ≤ qn v := NNReal.coe_le_coe.2 c3.le
  have him := im_all hη (NNReal.coe_lt_coe.2 (c2.trans c3)) c5
  have hKH : tr a '' Icc (qn r : ℝ) (qn v) ⊆ points hWin := by
    rintro _ ⟨s, hs, rfl⟩
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      (him s ⟨(NNReal.coe_le_coe.2 c2.le).trans hs.1, hs.2⟩)
  have hKT : (cut a (qn r) (qn v)).trace ⊆ pt '' (tr a '' Icc (qn r : ℝ) (qn v)) := by
    rw [cut_eq a1 a2 (c1.trans c2) c3 c4, trace_arc hrv hα.continuousOn]
  obtain ⟨j, l, j1, -, j3⟩ := hch.push C hw hV hen (isCompact_Icc.image hα) hKH hKT h2
  obtain ⟨m, hm⟩ := p1 j l j1
  exact ⟨j, m, j3.prefix_right hm⟩

/-- **Back from the conditional laws.** -/
theorem ae_back {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {old : Ω → Y} {Q : Y → Measure Ω} (hG : Given P old id Q) {p : Ω → Prop} (hp : NullMeasurableSet {x | p x} P)
    (h : ∀ᵐ y ∂P.map old, ∀ᵐ x ∂Q y, p x) : ∀ᵐ x ∂P, p x := by
  obtain ⟨T, hT, hTm, hTe⟩ := hp.exists_measurable_superset_ae_eq
  have h2 : ∀ᵐ x ∂P, x ∈ T := N1_1.ae_of_given hG (E := Prod.snd ⁻¹' T) (measurable_snd hTm) (by
    filter_upwards [h] with y hy
    filter_upwards [hy] with x hx using hT hx)
  filter_upwards [h2, hTe] with x h3 h4
  exact (iff_of_eq h4).1 h3

/-- The law of a part of the sample under the conditional laws. -/
theorem law_back {Ω Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {old : Ω → Y} {Q : Y → Measure Ω} (hG : Given P old id Q) {g g' : Ω → Z}
    (hg : Measurable g) (hgg : g' =ᵐ[P] g) {κ : Y → Measure Z} (hκ : Given P old g' κ) : ∀ᵐ x ∂P, (Q (old x)).map g = κ (old x) := by
  have h1 : Given P old g fun y => (Q y).map g := N29_2.given_comp_output hG hg
  have h2 : Given P old g κ := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hκ
    refine ⟨a1, hg.aemeasurable, a3, a4, fun A B hA hB => (measure_congr ?_).trans (a5 A B hA hB)⟩
    filter_upwards [hgg] with x hx
    show (_ ∧ g x ∈ B) = (_ ∧ g' x ∈ B)
    rw [hx]
  exact N27_1Fin.given_unique h1 h2 ⟨Z, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

end IGBlueprint.Lib.N43_4Fin
