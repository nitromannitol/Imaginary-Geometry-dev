import IGBlueprint.Lib.N25_5BankWeak
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N25_2FieldMeas
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_2FinTests
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N29_12FinGood
import LQGMetric.Field.MarkovWeyl3
import LQGMetric.Field.HarmLocA

/-!
# Measurability and conditional expectation facts for the mean of a ray

The weak Laplace equation on a window as a measurable set of fields, the law of a field minus its mean,
the Green covariance off a random compact set, and two rules for conditional expectations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Laplacian
open scoped ENNReal NNReal Real Distributions
open IGBlueprint IGBlueprint.Lib LQGMetric

namespace IGBlueprint.PrintedP5.PrintedP5A4Help

/-- The fields on a window which satisfy countably many weak Laplace equations. -/
def lapSet (V : Window) : Set (Fld V) :=
  {T | ∀ j : ℕ × ℕ, T (N25_5BankWeak.lapTestCLM V (distGen V j)) = 0}

theorem measurableSet_lapSet (V : Window) : MeasurableSet (lapSet V) := by
  have e : lapSet V = ⋂ j : ℕ × ℕ, (fun T : Fld V => T (N25_5BankWeak.lapTestCLM V (distGen V j))) ⁻¹' {0} := by
    ext T
    simp [lapSet]
  rw [e]
  exact MeasurableSet.iInter fun j => N25_2.measurable_eval _ (measurableSet_singleton 0)

theorem mem_lapSet {V : Window} {T : Fld V} {g : ℂ → ℝ} (hg : Harmonic (points V) g)
    (h : Represents T (points V) g) : T ∈ lapSet V := by
  intro j
  set ψ : Test V := distGen V j with hψ
  rw [h _ (N25_5BankWeak.lapTestCLM V ψ).tsupport_subset, N25_5BankWeak.lapTestCLM_fun]
  exact HarmLoc.integral_mul_laplacian_of_harmonic V.isOpen hg (ψ.contDiff.of_le (by simp))
    ψ.hasCompactSupport ψ.tsupport_subset

theorem harmonic_of_mem_lapSet {V : Window} {T : Fld V} (hT : T ∈ lapSet V) :
    ∃ g : ℂ → ℝ, Harmonic (points V) g ∧ Represents T (points V) g ∧ T = regular V g := by
  set S : Fld V := T.comp (N25_5BankWeak.lapTestCLM V) with hS
  have h0 : S = 0 := injective_distOn_pairings V (funext fun j => by
    change T (N25_5BankWeak.lapTestCLM V (distGen V j)) = 0
    exact hT j)
  have hlap : ∀ ψ : Test V, T (N25_5BankWeak.lapTestCLM V ψ) = 0 := fun ψ => by
    change S ψ = 0
    rw [h0]
    rfl
  obtain ⟨g, hg, hr⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (V := V) T (fun f => by
    set p : Test V := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩ with hp
    have e : MarkovHarm.cmTestOn (U := V) f = (-(2 * π)⁻¹ : ℝ) • N25_5BankWeak.lapTestCLM V p := by
      refine TestFunction.ext fun z => ?_
      change -(2 * π)⁻¹ * Δ (f.1 : ℂ → ℝ) z = -(2 * π)⁻¹ * (N25_5BankWeak.lapTestCLM V p : ℂ → ℝ) z
      rw [N25_5BankWeak.lapTestCLM_fun]
      rfl
    rw [e, map_smul, hlap, smul_zero])
  have hr' : Represents T (points V) g := fun φ _ => hr φ
  have hl : LocallyIntegrableOn g (points V) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt)
      V.isOpen.measurableSet
  refine ⟨g, hg, hr', N25_2.fld_ext fun φ => ?_⟩
  rw [N25_2.regular_apply hl]
  exact hr φ

/-- The conic insertion is harmonic on the sheet. -/
theorem harmonic_insertion {l : Sheet} {O : Window} (hl : l.over O) (p : Seed) {A : Set ℂ} (hA : A ⊆ points O) :
    Harmonic A (l.insertion p) := by
  intro w hw
  have h1 : AnalyticAt ℂ l.log w := hl.1.analyticAt (O.isOpen.mem_nhds (hA hw))
  exact (h1.harmonicAt_im.const_smul (c := -p.A)).sub (h1.harmonicAt_re.const_smul (c := p.b))

/-- A field minus its mean has the law of the field with mean zero. -/
theorem map_sub_regular {V : Window} (hV : ZBAdmissible V) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points V)) :
    (gffLaw V m).map (fun T => T - regular V m) = gffLaw V fun _ => 0 := by
  obtain ⟨-, -, hZ⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hV hm)
  exact N25_2.map_eq_gffLaw_zero hV hZ

/-- Missing a fixed compact set is measurable if missing a closed disk is. -/
theorem measurableSet_disjoint_compact {X : Type} [MeasurableSpace X] {K : X → Set ℂ} (hKc : ∀ x, IsClosed (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)}) {L : Set ℂ} (hL : IsCompact L) :
    MeasurableSet {x | Disjoint L (K x)} := by
  classical
  set B : ℕ × ℕ → Set ℂ := fun k => closedBall (N21_2Fin.ctr k.1) (N21_2Fin.rad k.2) with hB
  have e : {x | Disjoint L (K x)} =
      ⋃ F : {F : Finset (ℕ × ℕ) // L ⊆ ⋃ k ∈ F, B k}, ⋂ k ∈ F.1, {x | Disjoint (B k) (K x)} := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro h
      have hU : IsOpen (K x)ᶜ := (hKc x).isOpen_compl
      have h1 : ∀ z ∈ L, ∃ k : ℕ × ℕ, z ∈ ball (N21_2Fin.ctr k.1) (N21_2Fin.rad k.2) ∧ B k ⊆ (K x)ᶜ := by
        intro z hz
        obtain ⟨i, j, -, h2, h3⟩ := N21_2Fin.exists_ball_idx hU (disjoint_left.1 h hz) one_pos
        exact ⟨(i, j), ball_subset_ball (by have := N21_2Fin.rad_pos j; linarith) h2, h3⟩
      choose! k hk using h1
      obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun z : L => ball (N21_2Fin.ctr (k z).1) (N21_2Fin.rad (k z).2))
        (fun _ => isOpen_ball) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, (hk z hz).1⟩)
      refine ⟨⟨t.image fun y : L => k y, fun z hz => ?_⟩, mem_iInter₂.2 fun k' hk' => ?_⟩
      · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
        exact mem_biUnion (Finset.mem_image_of_mem _ hy) (ball_subset_closedBall hzy)
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hk'
        exact subset_compl_iff_disjoint_right.1 (hk y y.2).2
    · rintro ⟨⟨F, hF⟩, hx⟩
      refine disjoint_left.2 fun z hz hzK => ?_
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (hF hz)
      exact disjoint_left.1 (mem_iInter₂.1 hx k hk) hzk hzK
  rw [e]
  exact MeasurableSet.iUnion fun F => MeasurableSet.biInter F.1.countable_toSet fun k _ => hK _ _

/-- The Green covariance off a translated random compact set is measurable. -/
theorem measurable_greenCov_diff {X : Type} [MeasurableSpace X] {K : X → Set ℂ} (hKc : ∀ x, IsClosed (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)}) (D : Window) (z : ℂ)
    (f g : ℂ → ℝ) : Measurable fun x => greenCov (points D \ (fun v => v + z) '' K x) f g := by
  refine N21_2Fin.measurable_greenCov_open
    (fun x => D.isOpen.sdiff ((Homeomorph.addRight z).isClosedMap _ (hKc x))) (fun C hC => ?_) f g
  change MeasurableSet {x : X | C ⊆ points D \ (fun v => v + z) '' K x}
  have e : {x : X | C ⊆ points D \ (fun v => v + z) '' K x} =
      {_x : X | C ⊆ points D} ∩ {x | Disjoint ((fun v => v - z) '' C) (K x)} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, subset_sdiff]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ hmem
      exact disjoint_left.1 h hv ⟨v - z, hmem, sub_add_cancel v z⟩
    · intro h
      refine disjoint_left.2 ?_
      rintro v hv ⟨u, hu, rfl⟩
      exact disjoint_left.1 h ⟨u + z, hv, add_sub_cancel_right u z⟩ hu
  rw [e]
  exact (MeasurableSet.const _).inter (measurableSet_disjoint_compact hKc hK
    (hC.image (continuous_id.sub continuous_const)))

/-- Conditioning on what is read from an observation is conditioning on a measurable version of it. -/
theorem condExp_readSigma {Ω Z : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω}
    [IsFiniteMeasure P] {F F' : Ω → Z} (hF' : Measurable F') (h : F =ᵐ[P] F') {X : Ω → ℂ} (hX : Integrable X P) :
    P[X | readSigma P F] =ᵐ[P] P[X | MeasurableSpace.comap F' inferInstance] := by
  set m := MeasurableSpace.comap F' inferInstance with hm
  let : MeasurableSpace Ω := mΩ
  have hmΩ : m ≤ mΩ := hF'.comap_le
  have hmr : m ≤ readSigma P F := by
    intro A hA
    refine MeasurableSpace.measurableSet_generateFrom ⟨hmΩ A hA, ?_⟩
    obtain ⟨C, hC, rfl⟩ := hA
    refine ⟨F ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
    filter_upwards [h] with ω hω
    show F' ω ∈ C ↔ F ω ∈ C
    rw [hω]
  have hr : readSigma P F ≤ mΩ := MeasurableSpace.generateFrom_le fun A hA => hA.1
  have h1 : readSigma P F ≤ eventuallyMeasurableSpace m (ae P) := by
    refine MeasurableSpace.generateFrom_le fun A hA => ?_
    obtain ⟨-, B, ⟨C, hC, rfl⟩, hAB⟩ := hA
    refine ⟨F' ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
    filter_upwards [h, hAB] with ω hω hω2
    refine propext (hω2.trans ?_)
    show F ω ∈ C ↔ F' ω ∈ C
    rw [hω]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hr hX (fun s _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => ?_) (stronglyMeasurable_condExp.mono hmr).aestronglyMeasurable).symm
  obtain ⟨B, hB, hsB⟩ := h1 s hs
  rw [setIntegral_congr_set hsB, setIntegral_congr_set hsB]
  exact setIntegral_condExp hmΩ hX hB

/-- Conditional expectations under the law of a map are those of the composition. -/
theorem condExp_comp {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {x : Ω → X} (hx : Measurable x) {T : X → Y} (hT : Measurable T)
    {F : X → ℂ} (hF : Integrable F (P.map x)) :
    (fun ω => ((P.map x)[F | MeasurableSpace.comap T inferInstance]) (x ω)) =ᵐ[P]
      P[fun ω => F (x ω) | MeasurableSpace.comap (fun ω => T (x ω)) inferInstance] := by
  set m := MeasurableSpace.comap T inferInstance with hm
  set m' := MeasurableSpace.comap (fun ω => T (x ω)) inferInstance with hm'
  let : MeasurableSpace Ω := mΩ
  let : MeasurableSpace X := mX
  have hmX : m ≤ mX := hT.comap_le
  have hm'Ω : m' ≤ mΩ := (hT.comp hx).comap_le
  have hmm : m' = MeasurableSpace.comap x m := by
    rw [hm', hm, MeasurableSpace.comap_comp]
    rfl
  have hxm : @Measurable Ω X m' m x := by
    rw [hmm]
    exact @comap_measurable Ω X m x
  set g := (P.map x)[F | m] with hg
  have hgs : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hgi : Integrable g (P.map x) := integrable_condExp
  have hFi : Integrable (fun ω => F (x ω)) P := hF.comp_measurable hx
  refine ae_eq_condExp_of_forall_setIntegral_eq hm'Ω hFi (fun s _ _ => (hgi.comp_measurable hx).integrableOn)
    (fun s hs _ => ?_)
    (show StronglyMeasurable[m'] (fun ω => g (x ω)) from hgs.comp_measurable hxm).aestronglyMeasurable
  have hs' : MeasurableSet[MeasurableSpace.comap x m] s := hmm ▸ hs
  obtain ⟨B, hB, rfl⟩ := hs'
  rw [← setIntegral_map (hmX B hB) (hgs.mono hmX).aestronglyMeasurable hx.aemeasurable,
    ← setIntegral_map (hmX B hB) hF.aestronglyMeasurable hx.aemeasurable]
  exact setIntegral_condExp hmX hF hB

end IGBlueprint.PrintedP5.PrintedP5A4Help
