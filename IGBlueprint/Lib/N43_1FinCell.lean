import IGBlueprint.Lib.N43_1FinStg
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N29_12FinLoc

/-!
# Node 43.1: the chord in a random cell

`Hits.shift`: a constant added to the field. `cell_chart`: the chart of a cell. `cell`: the conditional
clause of the node, from the first clause of 27.3 and a plane version.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)

theorem move_const {U W : Window} {z : ℂ} (hW : ∀ w ∈ points W, w + z ∈ points U) (h : Fld U) (c : ℝ) :
    moveField W z c h = moveField W z 0 (shift h c) := by
  rw [N29_12Fin.move_shift hW]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N28_2Fin.moveField_apply hW, N28_2Fin.moveField_apply hW]
  ring

/-- **A constant added to the field.** -/
theorem Hits.shift {R : Set Sph → Curve → Curve → Prop} {ι : Type} {p : Seed} {c : ℝ} {q : ℕ → ℂ}
    {w : ι → Window × Window} {U : Window} {h : Fld U} {O D : Set ℂ} {A : Curve} (hD : D ⊆ points U)
    (H : Hits R p 0 q w (IGBlueprint.shift h c) O D A) : Hits R p c q w h O D A := by
  obtain ⟨j, l, h1, h2, h3⟩ := H
  refine ⟨j, l, h1, h2, ?_⟩
  have hO : (w l).2 ≤ U := subset_closure.trans (h2.trans hD)
  have e : codeO p (q j) c (w l).1 (w l).2 (restrictField (w l).2 h) =
      codeO p (q j) 0 (w l).1 (w l).2 (restrictField (w l).2 (IGBlueprint.shift h c)) := by
    unfold codeO
    rw [move_const (fun v hv => N25_1Fin.mem_around.1 hv), N29_12Fin.restrict_shift hO]
  rw [e]; exact h3

/-- **The chart of a cell.** -/
theorem cell_chart {f : SphereMap} {U : Window} {a : ℂ → ℝ} (hu : IsUniformization f half (f '' half))
    (hV : f '' half ⊆ onSphere U) (hL : Lift H (localCoord f) a) :
    (∀ z ∈ H, f (pt z) = pt (localCoord f z)) ∧ ∃ V : Window, V ≤ U ∧
      Conf hWin V (localCoord f) (Function.invFunOn (localCoord f) (points hWin)) a := by
  have h1 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) ∧ localCoord f z ∈ points U := fun z hz => by
    obtain ⟨x, hx, h2⟩ := hV ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have h3 : localCoord f z = x := by show value (f (pt z)) = x; rw [← h2]; rfl
    exact ⟨by rw [h3, h2], by rw [h3]; exact hx⟩
  obtain ⟨-, -, hb, -, hd⟩ := hu
  have hfd : DifferentiableOn ℂ (localCoord f) (points hWin) := fun z hz =>
    (hd z ⟨z, hz, rfl⟩ (by rw [(h1 z hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hfi : InjOn (localCoord f) (points hWin) := fun x hx y hy hxy =>
    OnePoint.coe_injective (hb.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((h1 x hx).1.trans ((congrArg pt hxy).trans (h1 y hy).1.symm)))
  obtain ⟨h4, h5⟩ := conf_of half_sc hfd hfi hL.1 hL.2
  refine ⟨fun z hz => (h1 z hz).1, _, ?_, h5⟩
  show points _ ⊆ points U
  rw [h4]; rintro _ ⟨z, hz, rfl⟩; exact (h1 z hz).2

/-- The claims for a chord: all rational stretches, and the regularity of the stage. -/
theorem chord_claims {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    {u : Word} (hu : u.ready) {q : ℕ → ℂ} (hq : denseList hWin q) {ι : Type} [Countable ι]
    {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ p ∂coupled k u, p.1.generated ∧ InjOn p.1.η {t : ℝ≥0 | (t : ℝ≥0∞) < p.1.life} ∧
      ∀ (T r v : ℚ) (n : ℕ), ∀ B ∈ countableBasis ℂ, 0 < qn T → qn T < qn r → qn r < qn v →
        Claim k q w (qn T) (qn r) (qn v) n B p := by
  have h1 : ∀ᵐ p ∂coupled k u, p.1.generated ∧ InjOn p.1.η {t : ℝ≥0 | (t : ℝ≥0∞) < p.1.life} := by
    have h2 := N42_1Fin.ae_inj hk hu
    have h3 := N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hu
    rw [← N15_6.coupled_fst hk.1 hu.1] at h2 h3
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2,
      ae_of_ae_map measurable_fst.aemeasurable h3] with p a1 a2
    exact ⟨a2.2.1, a1.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le⟩
  have h2 : ∀ᵐ p ∂coupled k u, ∀ i : ℚ × ℚ × ℚ × ℕ × countableBasis ℂ, 0 < qn i.1 → qn i.1 < qn i.2.1 →
      qn i.2.1 < qn i.2.2.1 → Claim k q w (qn i.1) (qn i.2.1) (qn i.2.2.1) i.2.2.2.1 i.2.2.2.2 p := by
    have : Countable (countableBasis ℂ) := (countable_countableBasis ℂ).to_subtype
    refine ae_all_iff.2 fun i => ?_
    by_cases c1 : 0 < qn i.1
    · by_cases c2 : qn i.1 < qn i.2.1
      · by_cases c3 : qn i.2.1 < qn i.2.2.1
        · filter_upwards [coupled_claim hk hS hF hu hq hw c1 c2 c3 i.2.2.2.1
            (isOpen_of_mem_countableBasis i.2.2.2.2.2)] with p hp _ _ _ using hp
        · exact ae_of_all _ fun _ _ _ h => absurd h c3
      · exact ae_of_all _ fun _ _ h => absurd h c2
    · exact ae_of_all _ fun _ h => absurd h c1
  filter_upwards [h1, h2] with p a1 a2
  exact ⟨a1.1, a1.2, fun T r v n B hB c1 c2 c3 => a2 (T, r, v, n, ⟨B, hB⟩) c1 c2 c3⟩

/-- An almost sure property holds under the conditional laws; the spaces are arbitrary. -/
theorem given_all {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Nonempty Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {old : Ω → Y} {Q : Y → Measure Ω} (hG : Given P old id Q) {p : Ω → Prop}
    (h : ∀ᵐ x ∂P, p x) : ∀ᵐ y ∂P.map old, ∀ᵐ x ∂Q y, p x := by
  have h0 : P (toMeasurable P {x | ¬ p x}) = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have h1 := N5_2Fin.ae_kernel_of_ae hG
    (S := Prod.snd ⁻¹' (toMeasurable P {x | ¬ p x})ᶜ) (measurable_snd (measurableSet_toMeasurable _ _).compl)
    (measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [h1] with y h2
  filter_upwards [h2] with x h3
  by_contra h4
  exact h3 (subset_toMeasurable _ _ h4)

/-- **The conditional clause.** -/
theorem cell {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    (θ : ℝ) : conditionalHelpers k θ := by
  intro Ω Y _ _ P B H₀ z γ old Q b f arg h hSF hz hG hh hY
  obtain ⟨-, hB, hP, hH0, hray⟩ := hSF
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hgood := N26_1Fin.flow_good k hk
  set N := points B.U with hN
  have hw := ratW_basis N
  -- the physical codes
  have hphys : ∀ᵐ x ∂P, ∀ j l, z j ∈ points (ratW N l).1 → ∃ m,
      (codeO (.flow k 0 0) (z j) (θ * (Seed.flow k 0 0).σ) (ratW N l).1 (ratW N l).2
        (restrictField (ratW N l).2 (H₀ x))).Prefix (geometries B.U z (γ x) j m) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hj : z j ∈ points (ratW N l).1
    · have hp := hw.pair l
      filter_upwards [code_sample hgood hF hB (hray j) hj hp.c1 hp.c2 hp.ins (hp.inside subset_rfl),
        ae_rg_one hgood hB (hray j)] with x h1 h2 _ using h1.geometry h2
    · exact ae_of_all _ fun _ h => absurd h hj
  filter_upwards [hY, given_all hG hphys] with y ⟨y1, y2, y3, y4, y5, y6, y7⟩ hphy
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

end IGBlueprint.Lib.N43_1Fin
