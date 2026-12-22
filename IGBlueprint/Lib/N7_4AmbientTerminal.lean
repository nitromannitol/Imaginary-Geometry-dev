import IGBlueprint.Lib.N7_4AmbientGeom
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N7_4TwoSideUp
import IGBlueprint.Lib.N30_2Cpl

/-!
# Node 7.4: the terminal pocket of the ambient exploration

The ambient exploration of a profile stops after finitely many steps. At the completing step the
finished arc `U` is known, and the field in the pocket of `U` on the side opposite to the
exploration is an affine image of the current field (after a connector) or of the field in the
pocket of the last active path. The main result `ambient_terminal_pocket_fresh` says that given `U`
this pocket field has the field law of the profile left by `U`.

The proof splits over the completing step, uses the freshness of the field at that step, and checks
the conditional law fiber by fiber. `ae_map_of_ae` transports almost sure statements to image
measures without any measurability of the statement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Conditional laws -/

/-- An almost sure property of `F ω` holds for almost every value of `F`. The property needs no
measurability, since the conditional law of `ω` given `F ω` charges the fiber. -/
theorem ae_map_of_ae {Ω A : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace A] [MeasurableEq A] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → A}
    (hF : Measurable F) {p : A → Prop} (h : ∀ᵐ ω ∂P, p (F ω)) : ∀ᵐ a ∂P.map F, p a := by
  obtain ⟨T, hsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hE : MeasurableSet {q : A × Ω | F q.2 = q.1 ∧ q.2 ∉ T} :=
    (measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst).inter
      (measurable_snd hTm).compl
  have h1 : ∀ᵐ q ∂P.map (fun ω => (F ω, ω)), F q.2 = q.1 ∧ q.2 ∉ T := by
    refine (ae_map_iff (hF.prodMk measurable_id).aemeasurable hE).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0] with ω hω
    exact ⟨rfl, hω⟩
  rw [← compProd_map_condDistrib hF.aemeasurable (aemeasurable_id' (μ := P))] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with a ha
  obtain ⟨ω, hω, hωT⟩ := ha.exists
  have h2 : p (F ω) := by
    by_contra hn
    exact hωT (hsub hn)
  rwa [show F ω = a from hω] at h2

theorem given_zero {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    (F : Ω → A) (G : Ω → Y) (K : Kernel A Y) [IsMarkovKernel K] : Given (0 : Measure Ω) F G K :=
  ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, K.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B _ _ => by simp⟩

/-- Conditional laws add up over a countable sum of measures. -/
theorem given_sum {ι Ω A Y : Type} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Y] {μ : ι → Measure Ω} {F : Ω → A} {G : Ω → Y} (hF : Measurable F)
    (hG : Measurable G) (K : Kernel A Y) [IsMarkovKernel K] (h : ∀ i, Given (μ i) F G K) :
    Given (Measure.sum μ) F G K := by
  refine ⟨hF.aemeasurable, hG.aemeasurable, K.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  show Measure.sum μ (F ⁻¹' A ∩ G ⁻¹' B) = _
  rw [Measure.sum_apply _ ((hF hA).inter (hG hB)), Measure.restrict_sum _ (hF hA),
    lintegral_sum_measure]
  exact tsum_congr fun i => (h i).2.2.2.2 A B hA hB

/-- Restriction to an event of the condition. -/
theorem given_restrict_fst {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → A} {G : Ω → Y} (hF : Measurable F)
    (hG : Measurable G) (K : Kernel A Y) [IsMarkovKernel K] (h : Given P F G K) {E : Set A}
    (hE : MeasurableSet E) : Given (P.restrict (F ⁻¹' E)) F G K := by
  refine ⟨hF.aemeasurable, hG.aemeasurable, K.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have h1 := h.2.2.2.2 (A ∩ E) B (hA.inter hE) hB
  show P.restrict (F ⁻¹' E) (F ⁻¹' A ∩ G ⁻¹' B) = _
  rw [Measure.restrict_apply ((hF hA).inter (hG hB)), Measure.restrict_restrict (hF hA)]
  refine Eq.trans (congrArg P ?_) h1
  ext ω
  simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

/-- Push a conditional law through a jointly measurable map of the condition and the variable. -/
theorem given_push {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hG : Given P Z G K)
    {Ψ : X × Y → B} (hΨ : Measurable Ψ) {g : X → A} (hg : Measurable g) (L : Kernel A B)
    [IsMarkovKernel L] (h : ∀ᵐ x ∂P, (K (Z x)).map (fun y => Ψ (Z x, y)) = L (g (Z x))) :
    Given P (fun x => g (Z x)) (fun x => Ψ (Z x, G x)) L := by
  obtain ⟨κ, hκM, hκae, hpair⟩ := N1_1.map_pair_eq_compProd hG
  haveI := hκM
  have hZ := hG.1
  have hZG : AEMeasurable (fun x => (Z x, G x)) P := hZ.prodMk hG.2.1
  refine ⟨hg.comp_aemeasurable hZ, hΨ.comp_aemeasurable hZG, L.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun S B hS hB => ?_⟩
  have hE : MeasurableSet {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B} :=
    ((hg.comp measurable_fst) hS).inter (hΨ hB)
  have h1 : P {x | g (Z x) ∈ S ∧ Ψ (Z x, G x) ∈ B} =
      ∫⁻ x, κ (Z x) (Prod.mk (Z x) ⁻¹' {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B}) ∂P := by
    have h2 : P {x | g (Z x) ∈ S ∧ Ψ (Z x, G x) ∈ B} =
        (P.map fun x => (Z x, G x)) {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B} :=
      (Measure.map_apply_of_aemeasurable hZG hE).symm
    rw [h2, hpair, Measure.compProd_apply hE,
      lintegral_map' (Kernel.measurable_kernel_prodMk_left hE).aemeasurable hZ]
  have hnull : NullMeasurableSet ((fun x => g (Z x)) ⁻¹' S) P :=
    (hg.comp_aemeasurable hZ).nullMeasurable hS
  rw [h1, ← lintegral_indicator₀ hnull]
  refine lintegral_congr_ae ?_
  filter_upwards [h, ae_of_ae_map hZ hκae] with x hx hκx
  have hΨx : Measurable fun y => Ψ (Z x, y) := hΨ.comp measurable_prodMk_left
  by_cases hxS : g (Z x) ∈ S
  · rw [indicator_of_mem (show x ∈ (fun x => g (Z x)) ⁻¹' S from hxS), ← hx, hκx,
      Measure.map_apply hΨx hB]
    exact congrArg (K (Z x)) (by ext y; simp [hxS])
  · rw [indicator_of_notMem (show x ∉ (fun x => g (Z x)) ⁻¹' S from hxS)]
    have h0 : Prod.mk (Z x) ⁻¹' {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B} = ∅ := by
      ext y; simp [hxS]
    rw [h0, measure_empty]

/-- Conditional laws on an event of a pair with known conditional law are checked fiber by
fiber, along the condition. -/
theorem given_mix_along {Ω A B H Y : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace H] [MeasurableSpace Y] {Q : Measure Ω}
    [IsFiniteMeasure Q] {C : Ω → A} {W : Ω → B} (hC : Measurable C) (hW : Measurable W)
    {κ : Kernel A B} [IsMarkovKernel κ] (h0 : Given Q C W κ) {R : A × B → H} {G : A × B → Y}
    (hR : Measurable R) (hG : Measurable G) {D : Set (A × B)} (hD : MeasurableSet D)
    (K : Kernel H Y) [IsMarkovKernel K]
    (h : ∀ᵐ ω ∂Q, Given ((κ (C ω)).restrict {b | (C ω, b) ∈ D}) (fun b => R (C ω, b))
      (fun b => G (C ω, b)) K) :
    Given (Q.restrict {ω | (C ω, W ω) ∈ D}) (fun ω => R (C ω, W ω)) (fun ω => G (C ω, W ω)) K := by
  let Φ : Ω × B → A × B := fun x => (C x.1, x.2)
  have hΦ : Measurable Φ := (hC.comp measurable_fst).prodMk measurable_snd
  have hCW : Measurable fun ω => (C ω, W ω) := hC.prodMk hW
  have h1 : Given ((Q ⊗ₘ κ.comap C hC).restrict (Φ ⁻¹' D)) (R ∘ Φ) (G ∘ Φ) K :=
    given_restrict_mix (hR.comp hΦ) (hG.comp hΦ) (hΦ hD) K h
  have h2 := given_map_aem (P := (Q ⊗ₘ κ.comap C hC).restrict (Φ ⁻¹' D)) hΦ.aemeasurable hR hG
    K.measurable h1
  have hjoint : (Q ⊗ₘ κ.comap C hC).map Φ = Q.map fun ω => (C ω, W ω) := by
    haveI : IsFiniteMeasure (Q.map fun ω => (C ω, W ω)) := inferInstance
    haveI : IsFiniteMeasure ((Q ⊗ₘ κ.comap C hC).map Φ) := inferInstance
    refine Measure.ext_prod fun {S T} hS hT => ?_
    rw [Measure.map_apply hΦ (hS.prod hT), Measure.map_apply hCW (hS.prod hT),
      Measure.compProd_apply (hΦ (hS.prod hT))]
    refine Eq.trans ?_ (h0.2.2.2.2 S T hS hT).symm
    rw [← lintegral_indicator (hC hS)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : C ω ∈ S
    · rw [indicator_of_mem (show ω ∈ C ⁻¹' S from hω), Kernel.comap_apply]
      exact congrArg (κ (C ω)) (by ext y; simp [Φ, hω])
    · rw [indicator_of_notMem (show ω ∉ C ⁻¹' S from hω)]
      have h3 : Prod.mk ω ⁻¹' (Φ ⁻¹' S ×ˢ T) = ∅ := by ext y; simp [Φ, hω]
      rw [h3, measure_empty]
  rw [← Measure.restrict_map hΦ hD, hjoint, Measure.restrict_map hCW hD] at h2
  exact given_of_map hCW.aemeasurable hR hG h2

/-! ### 2. The field of the terminal pocket as an affine image -/

/-- The field `y` transported by the affine factor between the charts `q` and `g`, with a shift. -/
def affField (d : ℝ) (q g : C(N42_1ChartRead.K, Sph)) (y : HField) : HField :=
  shift (pullAdd hWin (affMap (affFactorCode (q, g)).1 (affFactorCode (q, g)).2) (fun _ => 0) y) d

theorem measurable_affField (d : ℝ) :
    Measurable fun x : (C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph)) × HField =>
      affField d x.1.1 x.1.2 x.2 := by
  have h1 : Measurable fun x : (C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph)) × HField =>
      (affFactorCode x.1, x.2) := (measurable_affFactorCode.comp measurable_fst).prodMk measurable_snd
  exact (N14_1.measurable_shift_c d).comp (measurable_pullAdd_affine.comp h1)

theorem measurable_affField_comp {α : Type} [MeasurableSpace α] (d : ℝ)
    {q g : α → C(N42_1ChartRead.K, Sph)} {y : α → HField} (hq : Measurable q) (hg : Measurable g)
    (hy : Measurable y) : Measurable fun x => affField d (q x) (g x) (y x) := by
  have h1 : Measurable fun x => (affFactorCode (q x, g x), y x) :=
    (measurable_affFactorCode.comp (hq.prodMk hg)).prodMk hy
  exact (N14_1.measurable_shift_c d).comp (measurable_pullAdd_affine.comp h1)

theorem affField_eq {d : ℝ} {q g : C(N42_1ChartRead.K, Sph)} {a c : ℝ} (ha : 0 < a)
    (h : affFactorCode (q, g) = (a, c)) (y : HField) :
    affField d q g y =
      shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (c : ℂ)) (fun _ => 0) y) d := by
  have he : affMap a c = fun z : ℂ => (a : ℂ) * z + (c : ℂ) := by
    funext z; simp only [affMap, if_pos ha]
  unfold affField
  rw [h, ← he]

/-- The affine factor of a terminal description is read from the chart codes. -/
theorem terminalAt_factor {p : Profile} {k : ℝ} {s : Side} {h : HField} {U : Curve}
    {f : SphereMap} {H₀ : HField} {hts : ℝ → ℝ} (ht : TerminalAt p k s h U f H₀ hts)
    {g : C(N42_1ChartRead.K, Sph)} (hg : ∀ z : N42_1ChartRead.K, g z = f z) :
    ∃ a c : ℝ, 0 < a ∧ affFactorCode (wallChart s.opp U, g) = (a, c) ∧
      (incident U s.opp.sign).inPocket k h =
        affField (s.sign * (2 * lp k)) (wallChart s.opp U) g H₀ ∧
      ∃ S : Set ℝ, S.Finite ∧
        ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).marks ⊆ S ∧
        ∀ x ∉ S, ((p.afterUp s (incident U s.opp.sign)
          (physRemaining s (p.wall s) U)).actual k).heights k x =
            hts (a * x + c) + s.sign * (2 * lp k) := by
  obtain ⟨hUs, hUh, hUopp, -, -, -, -, -, a, b, ha, hb, hch, hfd, S, hS, hSm, hSh⟩ := ht
  have hwc := wallChart_free hUs hUh hUopp
  have hq : (incident U s.opp.sign).ofChord U := (incident_side_of_free hUs hUh hUopp).2.1
  have hinj : ChartInjOnH (wallChart s.opp U) := fun z₁ hz₁ z₂ hz₂ he => by
    rw [hwc, hwc] at he
    exact (N4_5J.pocket_facts hq).2.2.1 hz₁ hz₂ (congrArg value he)
  have hfac : affFactorCode (wallChart s.opp U, g) = (a, s.opp.sign * b) := by
    refine affFactorCode_eq ha hinj fun z hz => ?_
    rw [hwc, hg]
    refine (hch (N1_1.pt_mem_cl (le_of_lt hz))).trans (congrArg f ?_)
    show translate _ (dilation a (pt z)) = _
    rw [N17_2Chart.dilation_eq, N17_2Chart.aff_pt]
    show pt _ = pt _
    congr 1
    push_cast
    ring
  exact ⟨a, s.opp.sign * b, ha, hfac, hfd.trans (affField_eq ha hfac H₀).symm, S, hS, hSm, hSh⟩

/-- The law of the terminal pocket field when the current field is Gaussian with the recorded
heights. -/
theorem terminalAt_law {p : Profile} {k : ℝ} {s : Side} {h : HField} {U : Curve}
    {f : SphereMap} {H₀ : HField} {hts : ℝ → ℝ} (hk : 0 < k) (hp : p.valid) (hreq : p.required s)
    (ht : TerminalAt p k s h U f H₀ hts) {g : C(N42_1ChartRead.K, Sph)}
    (hg : ∀ z : N42_1ChartRead.K, g z = f z) {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → HField} {S₀ : Set ℝ} {m₀ : ℂ → ℝ} (hS₀ : S₀.Finite)
    (hX : InteractingSLE.IsGFFWithBoundaryData ν X hts S₀)
    (hm₀ : InteractingSLE.IsBoundedHarmonicExtension hts S₀ m₀) :
    ν.map (fun ω => affField (s.sign * (2 * lp k)) (wallChart s.opp U) g (X ω)) =
      afterUpKernel p k hk s U := by
  obtain ⟨a, c, ha, hfac, -, S, hS, hSm, hSh⟩ := terminalAt_factor ht hg
  rw [afterUpKernel_eq hk hp hreq ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.2.2.1,
    ← gff_pullAdd_affine_shift hS₀ hX hm₀ ha hS hSm hSh]
  exact congrArg (fun φ : Ω → HField => ν.map φ) (funext fun ω => affField_eq ha hfac (X ω))

/-! ### 3. The completing step -/

/-- Once `done = true`, iterating `stepCode` leaves `(CursorCode × HField)` unchanged. -/
theorem stepCode_iterate_done (k : ℝ) (s : Side) (n : ℕ) (q : CursorCode × HField)
    (hd : q.1.2.2.1 = true) : (stepCode k s)^[n] q = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; exact stepCode_done hd

/-- The path of the active step from a code. -/
def stepPath (k : ℝ) (q : CursorCode × HField) : Curve :=
  Curve.ofRaw (PathMeasurable.raw (sampleStage (k, q.1.2.1, q.2)))

theorem measurable_stepPath (k : ℝ) (hsamp : Sampler sampleStage) : Measurable (stepPath k) := by
  have h1 : Measurable fun q : CursorCode × HField => ((k, q.1.2.1, q.2) : ℝ × Word × HField) :=
    measurable_const.prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  exact PathMeasurable.measurable_path'.comp (hsamp.1.comp h1)

/-- The arc obtained by attaching a path to the past. -/
def attach (q : CursorCode) (c : Curve) : Curve :=
  N1_1J.joinC (q.2.2.2, N42_1RecordOperations.mapCurve q.1 c)

theorem measurable_attach (q : CursorCode) : Measurable (attach q) := by
  have h1 : Measurable fun c : Curve => N42_1RecordOperations.mapCurve q.1 c :=
    N42_1RecordOperations.measurable_mapCurve.comp measurable_prodMk_left
  exact N1_1J.measurable_joinC.comp (measurable_const.prodMk h1)

theorem stepCode_ready_top {k : ℝ} {s : Side} {q : CursorCode} {y : HField}
    (hd : q.2.2.1 = false) (hr : q.2.1.ready) (hl : (sampleStage (k, q.2.1, y)).life = ⊤) :
    stepCode k s (q, y) = ((q.1, q.2.1, true, attach q (stepPath k (q, y))), y) := by
  simp [stepCode, hd, hr, hl, attach, stepPath]

theorem stepCode_ready_fin {k : ℝ} {s : Side} {q : CursorCode} {y : HField}
    (hd : q.2.2.1 = false) (hr : q.2.1.ready) (hl : (sampleStage (k, q.2.1, y)).life ≠ ⊤) :
    (stepCode k s (q, y)).1.2.2.1 = false := by
  simp [stepCode, hd, hr, hl]

theorem stepCode_connect_top {k : ℝ} {s : Side} {q : CursorCode} {y : HField}
    (hd : q.2.2.1 = false) (hr : ¬ q.2.1.ready) (hl : forwardDist s q.2.1 = ⊤) :
    stepCode k s (q, y) = ((q.1, q.2.1, true, attach q (alongRay s)), y) := by
  simp [stepCode, hd, hr, hl, attach]

theorem stepCode_connect_fin {k : ℝ} {s : Side} {q : CursorCode} {y : HField}
    (hd : q.2.2.1 = false) (hr : ¬ q.2.1.ready) (hl : forwardDist s q.2.1 ≠ ⊤) :
    (stepCode k s (q, y)).1.2.2.1 = false := by
  simp [stepCode, hd, hr, hl]

/-- The terminal description at a completing connector. -/
theorem terminal_connect_code {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hdone : c.done = false) (hnr : ¬ c.w.ready)
    (hopp0 : avoid k ≤ c.w.cum s.opp 0) (hemp : c.w.sites s ∩ s.ray = ∅) {q : CursorCode}
    (hm : CodeMatch (q, c.h) c) :
    TerminalAt p k s h (attach q (alongRay s)) c.chart c.h (c.w.heights k) := by
  have hqw : q.2.1 = c.w := hm.2.1
  have hqd : q.2.2.1 = false := hm.1.trans hdone
  have h1 := (codeMatch_step (k := k) (s := s) hm fun _ hr => (hnr hr).elim).2.2.2.1
  rw [stepCode_connect_top hqd (by rw [hqw]; exact hnr)
    (by rw [hqw]; exact (forwardDist_eq_top_iff s c.w).2 hemp)] at h1
  refine terminal_connect hk hp hend hreq hg hm.2.2.2.2.1 hnr hopp0 hemp ?_
  refine (show attach q (alongRay s) = (c.step k s).past from h1).trans ?_
  unfold Cursor.step
  rw [if_neg (by rw [hdone]; exact Bool.false_ne_true), if_neg hnr]
  unfold Cursor.connect
  simp only [if_pos hemp]
  rfl

/-- The terminal description at a completing active step, for any field at that step. -/
theorem terminal_active_code {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hdone : c.done = false) (hrdy : c.w.ready) {q : CursorCode}
    (hm : CodeMatch (q, c.h) c) {y : HField} (hge : sampleStage (k, c.w, y) ∈ N4_6Gen.Gen)
    (hG8 : sampleStage (k, c.w, y) ∈ N2_8Transfer.G8)
    (hdisj : Disjoint (sampleStage (k, c.w, y)).path.realTrace s.opp.ray)
    (htop : (sampleStage (k, c.w, y)).life = ⊤) :
    stepPath k (q, y) = (sampleStage (k, c.w, y)).path ∧
    (stepPath k (q, y)).Simple ∧ halfChord (stepPath k (q, y)) ∧
    Disjoint (stepPath k (q, y)).realTrace s.opp.ray ∧
    TerminalAt p k s h (attach q (stepPath k (q, y)))
      (c.chart ∘ (incident (stepPath k (q, y)) s.opp.sign).chart)
      ((incident (stepPath k (q, y)) s.opp.sign).inPocket k c.h)
      ((incident (stepPath k (q, y)) s.opp.sign).pocketHeights c.w k) := by
  have hqw : q.2.1 = c.w := hm.2.1
  have hqd : q.2.2.1 = false := hm.1.trans hdone
  have hgn := N4_6Gen.generated_of_mem hge
  have hpath : stepPath k (q, y) = (sampleStage (k, c.w, y)).path := by
    show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, q.2.1, y))) = _
    rw [hqw]
    exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgn)).symm
  obtain ⟨ha0, ha1, hasub, has, -⟩ :=
    N42_1InfiniteGeometry.infinite_geometry hgn (N2_8Transfer.simpleStage_of_mem hG8) htop
  let c' : Cursor := ⟨c.chart, c.w, y, c.past, c.done⟩
  have hm' : CodeMatch (q, y) c' :=
    ⟨hm.1, hm.2.1, rfl, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
  have h1 := (codeMatch_step (k := k) (s := s) hm' fun _ _ => ⟨hge, fun hl => (hl htop).elim⟩).2.2.2.1
  rw [stepCode_ready_top hqd (by rw [hqw]; exact hrdy) (by rw [hqw]; exact htop)] at h1
  have hU : attach q (stepPath k (q, y)) =
      c.past.join ((sampleStage (k, c.w, y)).path.map c.chart) := by
    refine (show attach q (stepPath k (q, y)) = (c'.step k s).past from h1).trans ?_
    unfold Cursor.step
    rw [if_neg (show ¬ c'.done = true by
      show ¬ c.done = true
      rw [hdone]; exact Bool.false_ne_true), if_pos (show c'.w.ready from hrdy)]
    unfold Cursor.activeStep
    rw [if_pos (show (sampleStage (k, c'.w, c'.h)).life = ⊤ from htop)]
    rfl
  have hT := terminal_active hk hp hend hreq hg hm.2.2.2.2.1 (hg.sRayFresh hrdy) hge hG8 htop hdisj hU
  rw [← hpath] at hT has hdisj
  exact ⟨hpath, has, by rw [hpath]; exact ⟨ha0, ha1, hasub⟩, hdisj, hT⟩

/-- The code of the chart of a pocket seen through the current chart. -/
theorem compCode_wallChart {q : CursorCode} {f : SphereMap}
    (hq : ∀ z : N42_1ChartRead.K, q.1 z = f z) {s : Side} {c : Curve} (hcs : c.Simple)
    (hch : halfChord c) (hcf : Disjoint c.realTrace s.opp.ray) (z : N42_1ChartRead.K) :
    N42_1RecordOperations.compCode (q.1, wallChart s.opp c) z =
      (f ∘ (incident c s.opp.sign).chart) z := by
  have hwc := wallChart_free hcs hch hcf
  have hmaps := mapsTo_incident_free (s := s.opp) (U := c) ⟨hcs, hch, hcf⟩
  rw [N42_1RecordOperations.compCode_eq (fun z => by rw [hwc z]; exact hmaps z.2), hq]
  exact congrArg f (hwc z)

/-! ### 4. The conditional law on each fiber -/

/-- The field of the terminal pocket read from the state before the completing step. -/
def readField (k : ℝ) (s : Side) (R : Curve × HField → HField) (q : CursorCode × HField) : HField :=
  if q.1.2.1.ready then
    affField (s.sign * (2 * lp k)) (wallChart s.opp (stepCode k s q).1.2.2.2)
      (N42_1RecordOperations.compCode (q.1.1, wallChart s.opp (stepPath k q))) (R (stepPath k q, q.2))
  else affField (s.sign * (2 * lp k)) (wallChart s.opp (stepCode k s q).1.2.2.2) q.1.1 q.2

theorem measurable_stepArc {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) :
    Measurable fun q : CursorCode × HField => (stepCode k s q).1.2.2.2 :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
    (measurable_stepCode s hsamp)

theorem measurable_readField {k : ℝ} (s : Side) (hsamp : Sampler sampleStage)
    {R : Curve × HField → HField} (hR : Measurable R) : Measurable (readField k s R) := by
  have hr0 : Measurable fun q : CursorCode × HField => q.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hr1 := hr0 N62_4.measurableSet_ready_word
  have hr : MeasurableSet {q : CursorCode × HField | q.1.2.1.ready} := hr1
  have hq1 : Measurable fun q : CursorCode × HField => q.1.1 := measurable_fst.comp measurable_fst
  have hq2 : Measurable fun q : CursorCode × HField => q.2 := measurable_snd
  have hp := measurable_stepPath k hsamp
  have hW : Measurable fun q : CursorCode × HField => wallChart s.opp (stepCode k s q).1.2.2.2 :=
    (N3_2.measurable_wallChart s.opp).comp (measurable_stepArc s hsamp)
  have hc : Measurable fun q : CursorCode × HField =>
      N42_1RecordOperations.compCode (q.1.1, wallChart s.opp (stepPath k q)) :=
    N42_1RecordOperations.measurable_compCode.comp
      (hq1.prodMk ((N3_2.measurable_wallChart s.opp).comp hp))
  have h1 : Measurable fun q : CursorCode × HField =>
      affField (s.sign * (2 * lp k)) (wallChart s.opp (stepCode k s q).1.2.2.2)
        (N42_1RecordOperations.compCode (q.1.1, wallChart s.opp (stepPath k q)))
        (R (stepPath k q, q.2)) :=
    measurable_affField_comp _ hW hc (hR.comp (hp.prodMk hq2))
  have h2 : Measurable fun q : CursorCode × HField =>
      affField (s.sign * (2 * lp k)) (wallChart s.opp (stepCode k s q).1.2.2.2) q.1.1 q.2 :=
    measurable_affField_comp _ hW hq1 hq2
  exact Measurable.ite hr h1 h2

/-- The fiber over a cursor which connects. -/
theorem fiber_connect {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) (hg : AmbGeom p k s h c) (hdone : c.done = false)
    (hnr : ¬ c.w.ready) (hopp0 : avoid k ≤ c.w.cum s.opp 0) {q : CursorCode}
    (hm : CodeMatch (q, c.h) c) {R : Curve × HField → HField} (hR : Measurable R) :
    Given ((c.w.field k).restrict {y | (stepCode k s (q, y)).1.2.2.1 = true})
      (fun y => (stepCode k s (q, y)).1.2.2.2) (fun y => readField k s R (q, y))
      (afterUpKernel p k hk.1 s) := by
  have hqw : q.2.1 = c.w := hm.2.1
  have hqd : q.2.2.1 = false := hm.1.trans hdone
  have hqr : ¬ q.2.1.ready := by rw [hqw]; exact hnr
  haveI : IsProbabilityMeasure (c.w.field k) := N7_1F.isProb_word k c.w
  by_cases hemp : c.w.sites s ∩ s.ray = ∅
  · have hdist : forwardDist s q.2.1 = ⊤ := by
      rw [hqw]; exact (forwardDist_eq_top_iff s c.w).2 hemp
    have hst : ∀ y : HField, stepCode k s (q, y) =
        ((q.1, q.2.1, true, attach q (alongRay s)), y) := fun y => stepCode_connect_top hqd hqr hdist
    have hset : {y : HField | (stepCode k s (q, y)).1.2.2.1 = true} = univ := by
      ext y; simp [hst]
    have hF : (fun y : HField => (stepCode k s (q, y)).1.2.2.2) =
        fun _ => attach q (alongRay s) := funext fun y => by rw [hst]
    have hG : (fun y : HField => readField k s R (q, y)) =
        fun y => affField (s.sign * (2 * lp k)) (wallChart s.opp (attach q (alongRay s))) q.1 y :=
      funext fun y => by
        unfold readField
        rw [if_neg (show ¬ ((q, y) : CursorCode × HField).1.2.1.ready from hqr), hst]
    have hGm : Measurable fun y : HField => readField k s R (q, y) :=
      (measurable_readField s hsamp hR).comp measurable_prodMk_left
    have hT := terminal_connect_code hk hp hend hreq hg hdone hnr hopp0 hemp hm
    rw [hset, Measure.restrict_univ, hF]
    refine given_const _ hGm _ ?_
    rw [hG]
    exact terminalAt_law hk.1 hp hreq hT hm.2.2.2.2.2.2.2.1 (N7_1H.finite_marks c.w)
      (N7_1F.gff_word k c.w) (N7_1F.mean_spec k c.w)
  · have hdist : forwardDist s q.2.1 ≠ ⊤ := by
      rw [hqw]; exact fun h1 => hemp ((forwardDist_eq_top_iff s c.w).1 h1)
    have hset : {y : HField | (stepCode k s (q, y)).1.2.2.1 = true} = ∅ := by
      ext y; simp [stepCode_connect_fin hqd hqr hdist]
    rw [hset, Measure.restrict_empty]
    exact given_zero _ _ _

/-- The path read from the field, together with the field, has the coupled law. -/
theorem stepPath_pair {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage) {w : Word}
    (hw : w.ready) {q : CursorCode} (hqw : q.2.1 = w) :
    (w.field k).map (fun y => (stepPath k (q, y), y)) = paired k w := by
  let aOf : HField → Stage := fun y => sampleStage (k, w, y)
  have haOf : Measurable aOf :=
    hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hR : Measurable fun y : HField => (aOf y, y) := haOf.prodMk measurable_id
  have hcpl : (w.field k).map (fun y => (aOf y, y)) = coupled k w := by
    have hae : (fun q : Stage × HField => (aOf q.2, q.2)) =ᵐ[coupled k w] id := by
      filter_upwards [hsamp.2 k hk w hw] with q hq
      exact Prod.ext hq rfl
    calc (w.field k).map (fun y => (aOf y, y))
        = ((coupled k w).map Prod.snd).map (fun y => (aOf y, y)) := by
          rw [N4_1.coupled_snd' hk.1 hw.1]
      _ = (coupled k w).map fun q => (aOf q.2, q.2) := Measure.map_map hR measurable_snd
      _ = coupled k w := by rw [Measure.map_congr hae, Measure.map_id]
  have hgen : ∀ᵐ y ∂w.field k, (aOf y).generated := by
    have h1 := N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hw.1)
    rw [← hcpl] at h1
    exact (ae_of_ae_map hR.aemeasurable h1).mono fun _ h => N4_6Gen.generated_of_mem h
  have hae : (fun y : HField => (stepPath k (q, y), y)) =ᵐ[w.field k]
      fun y => ((aOf y).path, y) := by
    filter_upwards [hgen] with y hy
    refine Prod.ext ?_ rfl
    show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, q.2.1, y))) = _
    rw [hqw]
    exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hy)).symm
  rw [Measure.map_congr hae]
  unfold paired
  have h2 : AEMeasurable (fun a : Stage × HField => (a.1.path, a.2))
      ((w.field k).map fun y => (aOf y, y)) := by
    rw [hcpl]; exact N4_5K.aem_pair hk.1 hw.1
  rw [← hcpl, AEMeasurable.map_map_of_aemeasurable h2 hR.aemeasurable]
  rfl

/-- The fiber over a cursor with an active step. -/
theorem fiber_active {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) (hg : AmbGeom p k s h c) (hdone : c.done = false)
    (hrdy : c.w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c.w.cum s.opp r) {q : CursorCode}
    (hm : CodeMatch (q, c.h) c) {R : Curve × HField → HField} (hR : Measurable R)
    (hRe : ∀ c h, c.Simple → halfChord c → Disjoint c.realTrace s.opp.ray →
      R (c, h) = (incident c s.opp.sign).inPocket k h) :
    Given ((c.w.field k).restrict {y | (stepCode k s (q, y)).1.2.2.1 = true})
      (fun y => (stepCode k s (q, y)).1.2.2.2) (fun y => readField k s R (q, y))
      (afterUpKernel p k hk.1 s) := by
  have hqw : q.2.1 = c.w := hm.2.1
  have hqd : q.2.2.1 = false := hm.1.trans hdone
  have hqr : q.2.1.ready := by rw [hqw]; exact hrdy
  haveI : IsProbabilityMeasure (c.w.field k) := N7_1F.isProb_word k c.w
  haveI : IsProbabilityMeasure (paired k c.w) := N4_5K.isProb_paired hk hrdy
  let μ := c.w.field k
  let Z : HField → Curve := fun y => stepPath k (q, y)
  have hZ : Measurable Z := (measurable_stepPath k hsamp).comp measurable_prodMk_left
  have hpair : μ.map (fun y => (Z y, y)) = paired k c.w := stepPath_pair hk hsamp hrdy hqw
  have hZi : Measurable fun y : HField => (Z y, y) := hZ.prodMk measurable_id
  have hfst : (paired k c.w).map Prod.fst = μ.map Z := by
    rw [← hpair, Measure.map_map measurable_fst hZi]
    rfl
  have hgood : ∀ᵐ y ∂μ, sampleStage (k, c.w, y) ∈ N4_6Gen.Gen ∧
      sampleStage (k, c.w, y) ∈ N2_8Transfer.G8 ∧
      Disjoint (sampleStage (k, c.w, y)).path.realTrace s.opp.ray := by
    filter_upwards [ae_ambGoodStep hk s hsamp c.w] with y hy
    have h1 := ambGood_active hm.2.2.2.2.1 hrdy hopp hy
    exact ⟨h1.1, h1.2.1, h1.2.2.2.1⟩
  have hdone_iff : ∀ y : HField, (stepCode k s (q, y)).1.2.2.1 = true ↔
      (sampleStage (k, c.w, y)).life = ⊤ := fun y => by
    by_cases hl : (sampleStage (k, c.w, y)).life = ⊤
    · rw [stepCode_ready_top hqd hqr (by rw [hqw]; exact hl)]
      simp [hl]
    · rw [stepCode_ready_fin hqd hqr (by rw [hqw]; exact hl)]
      simp [hl]
  let E : Set Curve := {c₁ | c₁.finish = pole}
  have hE : MeasurableSet E := N1_1.measurable_finish (measurableSet_singleton pole)
  have hDE : {y : HField | (stepCode k s (q, y)).1.2.2.1 = true} =ᵐ[μ] Z ⁻¹' E := by
    filter_upwards [hgood] with y hy
    refine propext ?_
    show (stepCode k s (q, y)).1.2.2.1 = true ↔ (Z y).finish = pole
    have hgn := N4_6Gen.generated_of_mem hy.1
    have hpath : Z y = (sampleStage (k, c.w, y)).path := by
      show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, q.2.1, y))) = _
      rw [hqw]
      exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgn)).symm
    rw [hdone_iff y, hpath]
    exact ⟨fun hl => (N42_1InfiniteGeometry.infinite_geometry hgn
      (N2_8Transfer.simpleStage_of_mem hy.2.1) hl).2.1, fun hf => life_top_of_finish_pole hgn hf⟩
  rw [Measure.restrict_congr_set hDE]
  -- the conditional law of the field given the path
  have hG0 : Given μ Z id (paired k c.w).condKernel := by
    have h1 : Given (μ.map fun y => (Z y, y)) Prod.fst Prod.snd (paired k c.w).condKernel := by
      rw [hpair]; exact N4_5K.given_condKernel
    exact given_of_map hZi.aemeasurable measurable_fst measurable_snd h1
  have hG1 := given_restrict_fst hZ measurable_id _ hG0 hE
  let Ψ : Curve × HField → HField := fun x =>
    affField (s.sign * (2 * lp k)) (wallChart s.opp (attach q x.1))
      (N42_1RecordOperations.compCode (q.1, wallChart s.opp x.1)) (R x)
  have hΨ : Measurable Ψ := by
    have h1 : Measurable fun x : Curve × HField => wallChart s.opp (attach q x.1) :=
      (N3_2.measurable_wallChart s.opp).comp ((measurable_attach q).comp measurable_fst)
    have h2 : Measurable fun x : Curve × HField =>
        N42_1RecordOperations.compCode (q.1, wallChart s.opp x.1) :=
      N42_1RecordOperations.measurable_compCode.comp
        (measurable_const.prodMk ((N3_2.measurable_wallChart s.opp).comp measurable_fst))
    exact measurable_affField_comp _ h1 h2 hR
  obtain ⟨G₀, -, -, hG₀, hG₀l⟩ := pocket_gff_of_life_top hk hrdy
  rw [hfst] at hG₀ hG₀l
  have hterm : ∀ᵐ y ∂μ.restrict (Z ⁻¹' E), (stepCode k s (q, y)).1.2.2.1 = true ∧
      (sampleStage (k, c.w, y)).life = ⊤ := by
    have h1 : ∀ᵐ y ∂μ.restrict {y : HField | (stepCode k s (q, y)).1.2.2.1 = true},
        (stepCode k s (q, y)).1.2.2.1 = true :=
      ae_restrict_mem ((measurable_code_done.comp
        ((measurable_stepCode s hsamp).comp measurable_prodMk_left)) (measurableSet_singleton true))
    rw [Measure.restrict_congr_set hDE] at h1
    exact h1.mono fun y hy => ⟨hy, (hdone_iff y).1 hy⟩
  have hfib : ∀ᵐ y ∂μ.restrict (Z ⁻¹' E),
      ((paired k c.w).condKernel (Z y)).map (fun y' => Ψ (Z y, y')) =
        afterUpKernel p k hk.1 s (attach q (Z y)) := by
    filter_upwards [hterm, ae_restrict_of_ae hgood,
      ae_restrict_of_ae (ae_of_ae_map hZ.aemeasurable hG₀),
      ae_restrict_of_ae (ae_of_ae_map hZ.aemeasurable hG₀l)] with y hl hy hy₀ hyl
    obtain ⟨hge, hG8, hdisj⟩ := hy
    obtain ⟨hpath, hZs, hZh, hZf, hT⟩ :=
      terminal_active_code hk hp hend hreq hg hdone hrdy hm hge hG8 hdisj hl.2
    obtain ⟨hP, hfr, hgen, hsim, hW0, htr⟩ := hy₀
    have hlife : (G₀ (Z y)).life = ⊤ :=
      life_top_of_finish_pole hgen (by rw [hP]; exact hZh.2.1)
    have hof : (incident (Z y) s.opp.sign).ofChord (Z y) :=
      (incident_side_of_free hZs hZh hZf).2.1
    have hgff := hyl hlife _ hof
    obtain ⟨u, hu, -⟩ :=
      (meanObs_pointMean_of_life_top hgen hfr hsim hW0 htr hlife (by rw [hP]; exact hof)).1
    have hlaw := terminalAt_law hk.1 hp hreq hT
      (compCode_wallChart hm.2.2.2.2.2.2.2.1 hZs hZh hZf) (N4_5J.changes_finite hof c.w) hgff hu
    refine Eq.trans ?_ hlaw
    refine congrArg (fun φ : HField → HField => ((paired k c.w).condKernel (Z y)).map φ)
      (funext fun y' => ?_)
    show affField _ _ _ (R (Z y, y')) = _
    rw [hRe _ _ hZs hZh hZf]
  have hG2 := given_push hG1 hΨ (measurable_attach q) (afterUpKernel p k hk.1 s) hfib
  refine RMk.given_congr hG2 ?_ ?_
  · filter_upwards [hterm] with y hy
    rw [stepCode_ready_top hqd hqr (by rw [hqw]; exact hy.2)]
  · filter_upwards [hterm] with y hy
    unfold readField
    rw [if_pos (show ((q, y) : CursorCode × HField).1.2.1.ready from hqr),
      stepCode_ready_top hqd hqr (by rw [hqw]; exact hy.2)]
    rfl

/-! ### 5. The terminal pocket field -/

theorem ambCodeN_succ (p : Profile) (k : ℝ) (s : Side) (n : ℕ) (h : HField) :
    ambCodeN p k s (n + 1) h = stepCode k s (ambCodeN p k s n h) :=
  Function.iterate_succ_apply' (stepCode k s) n _

theorem ambCodeN_persist {p : Profile} {k : ℝ} {s : Side} {n : ℕ} {h : HField}
    (hd : (ambCodeN p k s n h).1.2.2.1 = true) (d : ℕ) :
    ambCodeN p k s (n + d) h = ambCodeN p k s n h := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← add_assoc, ambCodeN_succ, ih]; exact stepCode_done hd

/-- The terminal pocket field at the completing step, with the kernel of the word code. -/
theorem ambient_terminal_kernel {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    Given ((p.actual k).field k) (ambArcCode p k s)
      (fun h => (incident (ambArcCode p k s h) s.opp.sign).inPocket k h)
      (afterUpKernel p k hk.1 s) := by
  let P := (p.actual k).field k
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k (p.actual k)
  obtain ⟨R, hR, hRe⟩ := exists_measurable_inPocket k s
  have hF : Measurable (ambArcCode p k s) := measurable_ambArcCode p s hsamp
  let G' : HField → HField := fun h => R (ambArcCode p k s h, h)
  have hG' : Measurable G' := hR.comp (hF.prodMk measurable_id)
  have hinv := ambCursor_terminates hk hp hend hreq hopp hsamp
  have hgeo := ambCursor_geom hk hp hend hreq hopp hsamp
  have hdm : ∀ n : ℕ, Measurable fun h : HField => (ambCodeN p k s n h).1.2.2.1 := fun n =>
    measurable_code_done.comp (measurable_ambCodeN p s hsamp n)
  let E : ℕ → Set HField := fun m =>
    {h | (ambCodeN p k s m h).1.2.2.1 = false ∧ (ambCodeN p k s (m + 1) h).1.2.2.1 = true}
  have hE : ∀ m, MeasurableSet (E m) := fun m =>
    ((hdm m) (measurableSet_singleton false)).inter ((hdm (m + 1)) (measurableSet_singleton true))
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    have key : ∀ i j : ℕ, i < j → Disjoint (E i) (E j) := fun i j hij => by
      refine disjoint_left.2 fun h hi hj => ?_
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from hij)
      have h1 := ambCodeN_persist hi.2 d
      rw [← hd] at h1
      have h2 : (ambCodeN p k s j h).1.2.2.1 = true := by rw [h1]; exact hi.2
      exact Bool.noConfusion (hj.1.symm.trans h2)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1
    · exact (key j i h1).symm
  have hcover : ∀ᵐ h ∂P, h ∈ ⋃ m, E m := by
    filter_upwards [hinv] with h hh
    obtain ⟨hc, hT, -⟩ := hh
    have hex : ∃ n, (ambCodeN p k s n h).1.2.2.1 = true := ⟨_, (hc _).1.trans hT⟩
    have h1 := Nat.find_spec hex
    rcases hn : Nat.find hex with _ | m
    · rw [hn] at h1
      exact Bool.noConfusion (show false = true from h1)
    · rw [hn] at h1
      have h3 := Nat.find_min hex (m := m) (by rw [hn]; exact Nat.lt_succ_self m)
      exact mem_iUnion.2 ⟨m, Bool.eq_false_of_not_eq_true h3, h1⟩
  -- the terminal description at the completing step
  have hread : ∀ m : ℕ, ∀ᵐ h ∂P, h ∈ E m →
      ambArcCode p k s h = (stepCode k s (ambCodeN p k s m h)).1.2.2.2 ∧
      G' h = readField k s R (ambCodeN p k s m h) ∧
      G' h = (incident (ambArcCode p k s h) s.opp.sign).inPocket k h := by
    intro m
    filter_upwards [hinv, hgeo] with h hh hge hhE
    obtain ⟨hc, -, -⟩ := hh
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc m
    have hdone : (ambCursor p k s h m).done = false := h1.symm.trans hhE.1
    have hm : CodeMatch ((ambCodeN p k s m h).1, (ambCursor p k s h m).h) (ambCursor p k s h m) :=
      ⟨h1, h2, rfl, h4, h5, h8, h9, h10, h11⟩
    have heq : ambCodeN p k s m h = ((ambCodeN p k s m h).1, (ambCursor p k s h m).h) :=
      Prod.ext rfl h3
    have harc : ambArcCode p k s h = (stepCode k s (ambCodeN p k s m h)).1.2.2.2 := by
      have hle : m + 1 ≤ ambTermBound p s := by
        have := h7 hdone
        unfold ambTermBound
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      unfold ambArcCode
      rw [hd, ambCodeN_persist hhE.2 d, ambCodeN_succ]
    have hstep : (stepCode k s (ambCodeN p k s m h)).1.2.2.1 = true := by
      rw [← ambCodeN_succ]; exact hhE.2
    have hqd : (ambCodeN p k s m h).1.2.2.1 = false := hhE.1
    have hfin : ∀ {f : SphereMap} {H₀ : HField} {hts : ℝ → ℝ} {g : C(N42_1ChartRead.K, Sph)},
        TerminalAt p k s h (ambArcCode p k s h) f H₀ hts → (∀ z : N42_1ChartRead.K, g z = f z) →
        G' h = affField (s.sign * (2 * lp k)) (wallChart s.opp (ambArcCode p k s h)) g H₀ ∧
        G' h = (incident (ambArcCode p k s h) s.opp.sign).inPocket k h := by
      intro f H₀ hts g hT hg
      have e1 : G' h = (incident (ambArcCode p k s h) s.opp.sign).inPocket k h :=
        hRe _ _ hT.1 hT.2.1 hT.2.2.1
      obtain ⟨-, -, -, -, e2, -⟩ := terminalAt_factor hT hg
      exact ⟨e1.trans e2, e1⟩
    by_cases hrdy : (ambCursor p k s h m).w.ready
    · obtain ⟨hgen, hG8, -, hdj, -⟩ := h12 hdone hrdy
      have hqr : (ambCodeN p k s m h).1.2.1.ready := by rw [h2]; exact hrdy
      have hlife : (sampleStage (k, (ambCursor p k s h m).w, (ambCursor p k s h m).h)).life = ⊤ := by
        by_contra hl
        rw [heq, stepCode_ready_fin hqd hqr (by rw [h2]; exact hl)] at hstep
        exact Bool.noConfusion hstep
      obtain ⟨-, hZs, hZh, hZf, hT⟩ := terminal_active_code hk hp hend hreq (hge m hdone) hdone hrdy
        hm hgen hG8 hdj hlife
      have hst := stepCode_ready_top (s := s) hqd hqr (by rw [h2]; exact hlife)
      have hU : ambArcCode p k s h = attach (ambCodeN p k s m h).1
          (stepPath k ((ambCodeN p k s m h).1, (ambCursor p k s h m).h)) := by
        rw [harc, heq, hst]
      rw [← hU] at hT
      obtain ⟨e1, e2⟩ := hfin hT (compCode_wallChart h10 hZs hZh hZf)
      refine ⟨harc, e1.trans ?_, e2⟩
      unfold readField
      rw [if_pos hqr, ← harc, ← hRe _ _ hZs hZh hZf, ← heq, ← h3]
    · have hqr : ¬ (ambCodeN p k s m h).1.2.1.ready := by rw [h2]; exact hrdy
      have hemp : (ambCursor p k s h m).w.sites s ∩ s.ray = ∅ := by
        by_contra hne
        rw [heq, stepCode_connect_fin hqd hqr
          (by rw [h2]; exact fun hl => hne ((forwardDist_eq_top_iff s _).1 hl))] at hstep
        exact Bool.noConfusion hstep
      have hT := terminal_connect_code hk hp hend hreq (hge m hdone) hdone hrdy (h6 0 le_rfl)
        hemp hm
      have hst := stepCode_connect_top (k := k) (y := (ambCursor p k s h m).h) hqd hqr
        (by rw [h2]; exact (forwardDist_eq_top_iff s _).2 hemp)
      have hU : ambArcCode p k s h = attach (ambCodeN p k s m h).1 (alongRay s) := by
        rw [harc, heq, hst]
      rw [← hU] at hT
      obtain ⟨e1, e2⟩ := hfin hT h10
      refine ⟨harc, e1.trans ?_, e2⟩
      unfold readField
      rw [if_neg hqr, ← harc, h3]
  -- the conditional law on each event
  have hEm : ∀ m : ℕ, Given (P.restrict (E m)) (ambArcCode p k s) G' (afterUpKernel p k hk.1 s) := by
    intro m
    let S : Set HField := {h | (ambCodeN p k s m h).1.2.2.1 = false}
    have hS : MeasurableSet S := (hdm m) (measurableSet_singleton false)
    have hC : Measurable fun h => (ambCodeN p k s m h).1 :=
      measurable_fst.comp (measurable_ambCodeN p s hsamp m)
    have hW : Measurable fun h => (ambCodeN p k s m h).2 :=
      measurable_snd.comp (measurable_ambCodeN p s hsamp m)
    obtain ⟨hfr, hord⟩ := ambStep_fresh hk hp hreq hsamp m
    have h0 : Given (P.restrict S) (fun h => (ambCodeN p k s m h).1)
        (fun h => (ambCodeN p k s m h).2) (curK k hk.1) := by
      refine given_coarse hfr (g := fun z : Fin (m + 1) → CursorCode => z (Fin.last m))
        (measurable_pi_apply _) (curK k hk.1) ?_
      filter_upwards [ae_restrict_of_ae hord, ae_restrict_mem hS] with h ho hh
      exact (curK_apply hk.1 (ho hh)).symm
    let D : Set (CursorCode × HField) := {q | (stepCode k s q).1.2.2.1 = true}
    have hD : MeasurableSet D :=
      (measurable_code_done.comp (measurable_stepCode s hsamp)) (measurableSet_singleton true)
    have h1 := given_mix_along hC hW h0 (measurable_stepArc s hsamp) (measurable_readField s hsamp hR)
      hD (afterUpKernel p k hk.1 s) (by
        filter_upwards [ae_restrict_of_ae hinv, ae_restrict_of_ae hgeo, ae_restrict_mem hS]
          with h hh hge hhS
        obtain ⟨hc, -, -⟩ := hh
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc m
        have hdone : (ambCursor p k s h m).done = false := h1.symm.trans hhS
        have hm : CodeMatch ((ambCodeN p k s m h).1, (ambCursor p k s h m).h)
            (ambCursor p k s h m) := ⟨h1, h2, rfl, h4, h5, h8, h9, h10, h11⟩
        rw [curK_apply hk.1 (show (ambCodeN p k s m h).1.2.1.ordered by rw [h2]; exact h5), h2]
        by_cases hrdy : (ambCursor p k s h m).w.ready
        · exact fiber_active hk hp hend hreq hsamp (hge m hdone) hdone hrdy h6 hm hR hRe
        · exact fiber_connect hk hp hend hreq hsamp (hge m hdone) hdone hrdy (h6 0 le_rfl) hm hR)
    have hset : (P.restrict S).restrict
        {h | ((ambCodeN p k s m h).1, (ambCodeN p k s m h).2) ∈ D} = P.restrict (E m) := by
      have h2 : {h : HField | ((ambCodeN p k s m h).1, (ambCodeN p k s m h).2) ∈ D} =
          {h | (ambCodeN p k s (m + 1) h).1.2.2.1 = true} := by
        ext h
        show (stepCode k s (ambCodeN p k s m h)).1.2.2.1 = true ↔ _
        rw [← ambCodeN_succ]
        rfl
      have hms : MeasurableSet {h : HField | (ambCodeN p k s (m + 1) h).1.2.2.1 = true} :=
        (hdm (m + 1)) (measurableSet_singleton true)
      rw [h2, Measure.restrict_restrict hms]
      exact congrArg P.restrict (inter_comm _ _)
    rw [hset] at h1
    refine RMk.given_congr h1 ?_ ?_
    · filter_upwards [ae_restrict_of_ae (hread m), ae_restrict_mem (hE m)] with h hh hhE
      exact (hh hhE).1.symm
    · filter_upwards [ae_restrict_of_ae (hread m), ae_restrict_mem (hE m)] with h hh hhE
      exact (hh hhE).2.1.symm
  have hsum := given_sum (μ := fun m => P.restrict (E m)) hF hG' (afterUpKernel p k hk.1 s) hEm
  rw [← Measure.restrict_iUnion hdisj hE, Measure.restrict_eq_self_of_ae_mem hcover] at hsum
  refine RMk.given_congr hsum Filter.EventuallyEq.rfl ?_
  filter_upwards [ae_all_iff.2 hread, hcover] with h hh hhc
  obtain ⟨m, hm⟩ := mem_iUnion.1 hhc
  exact (hh m hm).2.2

/-- **Ambient terminal pocket freshness**: given the completed ambient arc `U`, the field in its
pocket on the side `s.opp` has the field law of the profile left by `U`. -/
theorem ambient_terminal_pocket_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    Given ((p.actual k).field k) (ambArcCode p k s)
      (fun h => (incident (ambArcCode p k s h) s.opp.sign).inPocket k h)
      (fun U => ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k) := by
  haveI : IsProbabilityMeasure ((p.actual k).field k) := N7_1F.isProb_word k (p.actual k)
  refine N20_0.given_kernel_congr (ambient_terminal_kernel hk hp hend hreq hopp hsamp) ?_
  refine ae_map_of_ae (measurable_ambArcCode p s hsamp) ?_
  filter_upwards [ambCursor_terminal_geom hk hp hend hreq hopp hsamp] with h hh
  obtain ⟨m, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -, -, -, hdesc, -, -, hv, -⟩ := hh
  exact afterUpKernel_eq hk.1 hp hreq hUs hUh hUopp hdesc hv

end IGBlueprint.Lib.N7_4
