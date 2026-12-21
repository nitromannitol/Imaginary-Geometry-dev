import IGBlueprint.Lib.N25_1MarkovGrid
import IGBlueprint.Lib.N25_1PlaneMarkov
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import IGBlueprint.Lib.N22_1FieldChar
import LQGMetric.Field.RandomDistVersion
import LQGMetric.Field.MarkovAsmA
import LQGMetric.Field.HarmLocA

/-! General Germ-Mean assembly from Locality (`germMean_of_locality`):
works uniformly for both proper Greenian domains (`b.U ≠ ⊤`, `b.gauge = .absolute`)
and the whole plane (`b.U = ⊤`, `b.gauge = .turns r`, `r > 0`).

Given:
1. A countable decreasing grid family `O : ℕ → Ω → Window` around `b.wall (A x)` exhausting
   `points (A x)` by `V_n x = b.U \ closure (points (O n x))`, with smooth cutoffs (proper)
   or uniform thickenings (plane) separating `O n x` from `b.U \ O (n-1) x` for `n ≥ 2`.
2. **Locality** of `(Z, A)`: for every open `W ≤ b.U` with `(points W).Nonempty`, on the event
   `{b.wall (A x) ⊆ points W}`, `Z x` is conditionally independent of `h x` given
   `b.gauge.localize W (h x)`.

Constructs `M : Ω → Fld b.U` satisfying both conjuncts of `GermMean`:
- `SplitMean b P (⨅ n, readSigma P (Z, germPatch n)) h A M`
- `SplitMean b P (readSigma P (Z, b.gauge.pin ∘ M)) h A M` -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Complex
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open LQGMetric.MarkovExt LQGMetric.MarkovGauss LQGMetric.MarkovWeyl3
open InteractingSLE.GFF

namespace IGBlueprint.Lib.N25_1

open N25_2 N25_2Pin N22_1 N21_2 N30_2ReadIndependence

/-- Any ambient-measurable set that is `Known` in `observed F` lies in `readSigma P F`. -/
theorem readSigma_of_known {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} (F : Ω → H) {A : Set Ω} (hAm : MeasurableSet A) (hK : Known P (observed F) A) :
    MeasurableSet[readSigma P F] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨hAm, hK⟩

/-- For an `AEMeasurable` observation `F`, the preimage of any measurable set has a `readSigma P F`-measurable a.e. version. -/
theorem known_readSigma_preimage {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {F : Ω → H} (hF : AEMeasurable F P) {S : Set H} (hS : MeasurableSet S) :
    ∃ E : Set Ω, MeasurableSet[readSigma P F] E ∧ F ⁻¹' S =ᵐ[P] E := by
  refine ⟨hF.mk F ⁻¹' S, readSigma_of_known F (hF.measurable_mk hS)
    ⟨F ⁻¹' S, ⟨S, hS, rfl⟩, ?_⟩, ?_⟩
  · filter_upwards [hF.ae_eq_mk] with x hx; exact propext (by simp [hx])
  · filter_upwards [hF.ae_eq_mk] with x hx; exact propext (by simp [hx])

/-- For an `AEMeasurable` observation `F` and a measurable function `g`, `g ∘ F` has a `readSigma P F`-measurable a.e. version. -/
theorem aemeasurable_comp_readSigma {Ω H α : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace α]
    {P : Measure Ω} {F : Ω → H} (hF : AEMeasurable F P) {g : H → α} (hg : Measurable g) :
    ∃ f : Ω → α, Measurable[readSigma P F] f ∧ (g ∘ F) =ᵐ[P] f := by
  refine ⟨g ∘ hF.mk F, fun s hs => ?_, hF.ae_eq_mk.mono fun x hx => by simp [hx]⟩
  exact readSigma_of_known F ((hg.comp hF.measurable_mk) hs)
    ⟨(g ∘ F) ⁻¹' s, ⟨g ⁻¹' s, hg hs, rfl⟩, hF.ae_eq_mk.mono fun x hx => propext (by simp [hx])⟩

/-- Locality of an observation `(Z, A)` with respect to `(b, h)` on an open neighborhood `W ≤ b.U`:
writing `Z_W x := if b.wall (A x) ⊆ points W then some (Z x) else none`, there is a Markov kernel
`K_W` with `Given P (b.gauge.localize W ∘ h') h' K_W` such that `Z_W` and `h'` are conditionally
independent given `b.gauge.localize W ∘ h'`. -/
def LocalOn {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (b : Background) (P : Measure Ω) (h' : Ω → Fld b.U) (Z : Ω → Y) (A : Ω → Window)
    (W : Window) : Prop :=
  ∃ K : Kernel (Fld W) (Fld b.U), IsMarkovKernel K ∧
    Given P (fun x => b.gauge.localize W (h' x)) h' K ∧
    ∀ (f : Option Y → ℝ≥0∞) (g : Fld b.U → ℝ≥0∞), Measurable f → Measurable g →
      let Z_W : Ω → Option Y := fun x => if b.wall (A x) ⊆ points W then some (Z x) else none
      (∫⁻ x, f (Z_W x) * g (h' x) ∂P) =
        ∫⁻ x, f (Z_W x) * (∫⁻ T, g T ∂K (b.gauge.localize W (h' x))) ∂P

/-- Unified Markov map on `Fld b.U` for any open `V ≤ b.U` (`ZBAdmissible V`),
covering both proper domains (`b.U ≠ ⊤`, `b.gauge = .absolute`) and the plane
(`b.U = ⊤`, `b.gauge = .turns r`, `r > 0`). -/
theorem exists_bg_markovMap (b : Background) (hb : b.valid)
    (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    (V : Window) (hVU : V ≤ b.U) (hV : ZBAdmissible V) :
    ∃ G : Fld b.U → Fld b.U, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {h : Ω → Fld b.U} (hh : HasLawOn P h b.law),
        let h' := hh.1.mk h
        let X := fun ω => G (h' ω)
        IsZBGFFExtOn V b.U X P ∧
        (∀ᵐ ω ∂P, restrictDist (outsideOpens V b.U) (X ω) = 0) ∧
        IndepFun X (fun ω => b.gauge.pin (h' ω - X ω)) P ∧
        (∀ᵐ ω ∂P, HarmonicDist (h' ω - X ω) (points V)) := by
  by_cases htop : b.U = ⊤
  · obtain ⟨r, hr, hgr⟩ := hplane htop
    rcases b with ⟨U, m, g⟩
    dsimp only at htop hgr hVU hb ⊢
    subst htop; subst hgr
    obtain ⟨G, hGm, _, hG⟩ := exists_plane_markovMap V hV
    refine ⟨G, hGm, fun {Ω} _ {P} _ {h} hh => ?_⟩
    have hh' : HasLawOn P h ((Gauge.turns r).planeLaw ⊤) := by
      simpa [Background.law] using hh
    exact hG hr hh'
  · have hbg : Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute :=
      hb.resolve_right fun h => htop h.1
    obtain ⟨G₀, hG₀m, hG₀⟩ := exists_markovMap hVU hbg.1.2
    let G : Fld b.U → Fld b.U := fun T => G₀ (T - regular b.U b.m)
    have hGm : Measurable G := hG₀m.comp (measurable_distOn_iff.2 fun φ =>
      (measurable_distOn_apply φ).sub measurable_const)
    refine ⟨G, hGm, fun {Ω} _ {P} _ {h} hh => ?_⟩
    let h' := hh.1.mk h
    have hh'm : Measurable h' := hh.1.measurable_mk
    have hh'law : P.map h' = gffLaw b.U b.m := by
      rw [← Measure.map_congr hh.1.ae_eq_mk, hh.2]
      simp [Background.law, htop]
    have hmloc : LocallyIntegrableOn b.m (points b.U) :=
      (N25_2.continuousOn_of_harmonic hbg.2.2.1).locallyIntegrableOn b.U.isOpen.measurableSet
    let h₀ : Ω → Fld b.U := fun ω => h' ω - regular b.U b.m
    have hh₀_m : Measurable h₀ :=
      measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp hh'm).sub measurable_const
    have hh₀_law : P.map h₀ = gffLaw b.U (fun _ => 0) := by
      have hgff : GFF P h' b.m := ⟨inferInstance, hh'm.aemeasurable, hh'law⟩
      exact ((N25_2.gff_iff hmloc).1 hgff).2.2
    have hh₀_zb : IsZeroBoundaryGFF b.U h₀ P :=
      (isZeroBoundaryGFF_gffLaw_zero hbg.1.2).of_map_eq measurable_id hh₀_m
        (by rw [Measure.map_id, hh₀_law])
    have hd := hG₀ hh₀_zb
    refine ⟨hd.isZBGFFExtOn, hd.isZBGFFExtOn.ae_restrictDist_outside_eq_zero, ?_, ?_⟩
    · have hpin : (fun ω => b.gauge.pin (h' ω - G (h' ω))) =
          (fun T => T + regular b.U b.m) ∘ (fun ω => h₀ ω - G₀ (h₀ ω)) := by
        funext ω
        simp only [Function.comp_apply, hbg.2.2.2, Gauge.pin, G, h₀]
        abel
      rw [hpin]
      exact hd.indepFun.comp measurable_id (measurable_distOn_iff.2 fun φ =>
        (measurable_distOn_apply φ).add measurable_const)
    · filter_upwards [hd.ae_harmonic] with ω ⟨g, hg, hrep⟩
      refine ⟨fun z => g z + b.m z,
        fun z hz => (hg z hz).add (hbg.2.2.1 z (hVU hz)), fun φ hφV => ?_⟩
      let φV : TestOn V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
      have hφ_eq : testIncl V b.U φV = φ := by ext z; exact coe_testIncl hVU φV
      have hsplit : h' ω - G (h' ω) = (h₀ ω - G₀ (h₀ ω)) + regular b.U b.m := by
        dsimp only [G, h₀]; abel
      rw [hsplit, ContinuousLinearMap.add_apply, ← hφ_eq, ← restrictDist_apply V, hrep φV,
        hφ_eq, N25_2.regular_apply hmloc φ]
      have hint1 : Integrable (fun z => g z * φ z) := by
        have hc := N25_2.continuousOn_of_harmonic hg
        have h1 := N25_2.integrable_mul_test hc φV
        simpa [coe_testIncl hVU] using h1
      have hint2 : Integrable (fun z => b.m z * φ z) := by
        have hc := N25_2.continuousOn_of_harmonic hbg.2.2.1
        exact N25_2.integrable_mul_test hc φ
      rw [show (fun z => (g z + b.m z) * φ z) = fun z => g z * φ z + b.m z * φ z from
          funext fun z => by ring, integral_add hint1 hint2]
      congr 1; funext z; simp [coe_testIncl hVU]

/-- Standard lintegral disintegration from `Given P F G K` for a Markov kernel `K`. -/
theorem setLIntegral_given_kernel {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : Kernel X Y}
    [IsMarkovKernel K] (hG : Given P F G K) {A : Set X} (hA : MeasurableSet A)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω in F ⁻¹' A, g (G ω) ∂P) = ∫⁻ ω in F ⁻¹' A, (∫⁻ y, g y ∂K (F ω)) ∂P := by
  refine Measurable.ennreal_induction (P := fun g =>
      (∫⁻ ω in F ⁻¹' A, g (G ω) ∂P) = ∫⁻ ω in F ⁻¹' A, (∫⁻ y, g y ∂K (F ω)) ∂P)
    ?_ ?_ ?_ hg
  · intro c s hs
    simp_rw [lintegral_indicator_const hs]
    rw [lintegral_const_mul'' c ((Kernel.measurable_coe K hs).comp_aemeasurable hG.1.restrict)]
    have hind : (fun ω => s.indicator (fun _ => c) (G ω)) =
        (G ⁻¹' s).indicator (fun _ => c) := by
      funext ω; by_cases h : G ω ∈ s <;> simp [h]
    rw [hind, lintegral_indicator_const₀ (hG.2.1.nullMeasurableSet_preimage hs).restrict]
    rw [Measure.restrict_apply₀ (hG.2.1.nullMeasurableSet_preimage hs)]
    have hset : G ⁻¹' s ∩ F ⁻¹' A = {ω | F ω ∈ A ∧ G ω ∈ s} := by
      ext ω; simp [and_comm]
    rw [hset, hG.2.2.2.2 A s hA hs]
  · intro f g _ hf hg ihf ihg
    simp_rw [Pi.add_apply]
    rw [lintegral_add_left' (hf.comp_aemeasurable hG.2.1.restrict),
      lintegral_add_left' ((MeasureTheory.Measurable.lintegral_kernel_prod_right (hf.comp measurable_snd)).comp_aemeasurable hG.1.restrict),
      ihf, ihg]
    congr 1; funext ω
    exact (lintegral_add_left hf _).symm
  · intro f hf hmono ih
    simp_rw [iSup_apply]
    rw [lintegral_iSup' (fun n => (hf n).comp_aemeasurable hG.2.1.restrict)
      (ae_of_all _ fun ω m n hmn => hmono hmn (G ω))]
    have hrhs : ∀ ω, (∫⁻ y, ⨆ n, f n y ∂K (F ω)) = ⨆ n, ∫⁻ y, f n y ∂K (F ω) := fun ω =>
      lintegral_iSup hf hmono
    simp_rw [hrhs]
    rw [lintegral_iSup'
      (fun n => (MeasureTheory.Measurable.lintegral_kernel_prod_right ((hf n).comp measurable_snd)).comp_aemeasurable hG.1.restrict)
      (ae_of_all _ fun ω m n hmn => lintegral_mono fun y => hmono hmn y)]
    exact iSup_congr ih

/-- From `LocalOn b P h' Z A W` and the Markov map `G_V` on `V = b.U \ closure W`,
`X_V = G_V ∘ h'` is independent of `(Z_W, b.gauge.pin ∘ (h' - X_V))`! -/
theorem indep_markov_of_localOn {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {b : Background} {P : Measure Ω} [IsProbabilityMeasure P]
    {h' : Ω → Fld b.U} (hh'm : Measurable h')
    {Z : Ω → Y} {A : Ω → Window} {W V : Window} (hWU : W ≤ b.U)
    (hW_V : Disjoint (points W) (closure (points V)))
    (hLoc : LocalOn b P h' Z A W)
    (hZ_W_m : AEMeasurable (fun x => if b.wall (A x) ⊆ points W then some (Z x) else (none : Option Y)) P)
    {G : Fld b.U → Fld b.U} (hGm : Measurable G)
    (hOut : ∀ᵐ ω ∂P, restrictDist (outsideOpens V b.U) (G (h' ω)) = 0)
    (hInd : IndepFun (fun ω => G (h' ω)) (fun ω => b.gauge.pin (h' ω - G (h' ω))) P)
    (hpin_m : Measurable (b.gauge.pin (U := b.U)))
    (hloc_m : Measurable (b.gauge.localize W (U := b.U)))
    (hloc_pin : ∀ T : Fld b.U, b.gauge.localize W (b.gauge.pin T) = b.gauge.localize W T) :
    let Z_W : Ω → Option Y := fun x => if b.wall (A x) ⊆ points W then some (Z x) else none
    let X := fun ω => G (h' ω)
    let M_pin := fun ω => b.gauge.pin (h' ω - X ω)
    ∀ (f : Option Y → ℝ≥0∞) (g₁ : Fld b.U → ℝ≥0∞) (g₂ : Fld b.U → ℝ≥0∞),
      Measurable f → Measurable g₁ → Measurable g₂ →
      (∫⁻ x, f (Z_W x) * (g₁ (X x) * g₂ (M_pin x)) ∂P) =
        (∫⁻ y, g₁ (X y) ∂P) * (∫⁻ x, f (Z_W x) * g₂ (M_pin x) ∂P) := by
  intro Z_W X M_pin f g₁ g₂ hf hg₁ hg₂
  obtain ⟨K, hK, hGiven, hCI⟩ := hLoc
  letI := hK
  have hM_m : Measurable (fun T : Fld b.U => b.gauge.pin (T - G T)) :=
    hpin_m.comp (measurable_distOn_iff.2 fun φ =>
      (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGm))
  have hloc_eq : (fun ω => b.gauge.localize W (h' ω)) =ᵐ[P] fun ω => b.gauge.localize W (M_pin ω) := by
    filter_upwards [hOut] with ω hω
    rw [show M_pin ω = b.gauge.pin (h' ω - X ω) from rfl, hloc_pin]
    have hres : restrictField W (h' ω - X ω) = restrictField W (h' ω) := by
      refine N25_2Pin.fld_ext fun φ => ?_
      rw [N25_2.restrictField_eq hWU, N25_2.restrictField_eq hWU, restrictDist_apply, restrictDist_apply,
        ContinuousLinearMap.sub_apply]
      let φ_out : TestOn (outsideOpens V b.U) :=
        ⟨testIncl W b.U φ, (testIncl W b.U φ).contDiff, (testIncl W b.U φ).hasCompactSupport,
          fun z hz => by
            have h1 : z ∈ points W := by
              have hs : tsupport (testIncl W b.U φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
                congr 1; exact coe_testIncl hWU φ
              rw [hs] at hz; exact φ.tsupport_subset hz
            exact ⟨hWU h1, fun hcl => Set.disjoint_left.1 hW_V h1 hcl⟩⟩
      have hteq : testIncl (outsideOpens V b.U) b.U φ_out = testIncl W b.U φ := by
        ext z; exact coe_testIncl (sdiff_subset : outsideOpens V b.U ≤ b.U) φ_out
      have h0 : X ω (testIncl W b.U φ) = 0 := by
        have := congrArg (fun T : Fld (outsideOpens V b.U) => T φ_out) hω
        simpa [restrictDist_apply, hteq] using this
      rw [h0, sub_zero]
    unfold Gauge.localize
    rw [hres]
  let L_W : Ω → Fld W := fun ω => b.gauge.localize W (h' ω)
  have hL_m : Measurable L_W := hloc_m.comp hh'm
  let Φ₁ : Fld W → ℝ≥0∞ := fun u => ∫⁻ T, g₁ (G T) * g₂ (b.gauge.pin (T - G T)) ∂K u
  let Φ₂ : Fld W → ℝ≥0∞ := fun u => (∫⁻ y, g₁ (X y) ∂P) * ∫⁻ T, g₂ (b.gauge.pin (T - G T)) ∂K u
  have hΦ₁_m : Measurable Φ₁ :=
    MeasureTheory.Measurable.lintegral_kernel_prod_right
      (((hg₁.comp hGm).mul (hg₂.comp hM_m)).comp measurable_snd)
  have hΦ₂_m : Measurable Φ₂ :=
    measurable_const.mul (MeasureTheory.Measurable.lintegral_kernel_prod_right
      ((hg₂.comp hM_m).comp measurable_snd))
  haveI : IsProbabilityMeasure (P.map L_W) := Measure.isProbabilityMeasure_map hL_m.aemeasurable
  have hΦ_ae : ∀ᵐ x ∂P, Φ₁ (L_W x) = Φ₂ (L_W x) := by
    have hμ_eq : ∀ᵐ u ∂(P.map L_W), Φ₁ u = Φ₂ u := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΦ₁_m hΦ₂_m fun s hs _ => ?_
      rw [setLIntegral_map hs hΦ₁_m hL_m.aemeasurable, setLIntegral_map hs hΦ₂_m hL_m.aemeasurable]
      have hlhs : (∫⁻ x in L_W ⁻¹' s, Φ₁ (L_W x) ∂P) =
          ∫⁻ x in L_W ⁻¹' s, g₁ (X x) * g₂ (M_pin x) ∂P :=
        (setLIntegral_given_kernel hGiven hs ((hg₁.comp hGm).mul (hg₂.comp hM_m))).symm
      have hrhs : (∫⁻ x in L_W ⁻¹' s, Φ₂ (L_W x) ∂P) =
          (∫⁻ y, g₁ (X y) ∂P) * ∫⁻ x in L_W ⁻¹' s, g₂ (M_pin x) ∂P := by
        rw [lintegral_const_mul _ ((MeasureTheory.Measurable.lintegral_kernel_prod_right
          ((hg₂.comp hM_m).comp measurable_snd)).comp hL_m)]
        congr 1
        exact (setLIntegral_given_kernel hGiven hs (hg₂.comp hM_m)).symm
      have hset_ae : (L_W ⁻¹' s : Set Ω) =ᵐ[P] (fun ω => b.gauge.localize W (M_pin ω)) ⁻¹' s := by
        filter_upwards [hloc_eq] with ω hω
        change (L_W ω ∈ s) = (b.gauge.localize W (M_pin ω) ∈ s)
        rw [hω]
      rw [hlhs, hrhs, setLIntegral_congr hset_ae, setLIntegral_congr hset_ae]
      let h₂ : Fld b.U → ℝ≥0∞ := fun T => (s.indicator (fun _ => (1 : ℝ≥0∞)) (b.gauge.localize W T)) * g₂ T
      have hh₂_m : Measurable h₂ :=
        (measurable_const.indicator (hloc_m hs) |> fun hm => by
          have : (fun T => s.indicator (fun _ => (1 : ℝ≥0∞)) (b.gauge.localize W T)) =
              (b.gauge.localize W ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext T; by_cases h : b.gauge.localize W T ∈ s <;> simp [h]
          rwa [this]).mul hg₂
      have hind_eq : (∫⁻ ω, g₁ (X ω) * h₂ (M_pin ω) ∂P) =
          (∫⁻ y, g₁ (X y) ∂P) * ∫⁻ ω, h₂ (M_pin ω) ∂P :=
        (hInd.comp hg₁ hh₂_m).lintegral_mul (hg₁.comp (hGm.comp hh'm)) (hh₂_m.comp (hM_m.comp hh'm))
      have h1 : (∫⁻ x in (fun ω => b.gauge.localize W (M_pin ω)) ⁻¹' s, g₁ (X x) * g₂ (M_pin x) ∂P) =
          ∫⁻ ω, g₁ (X ω) * h₂ (M_pin ω) ∂P := by
        rw [← lintegral_indicator ((hloc_m.comp (hM_m.comp hh'm)) hs)]
        congr 1; funext ω
        by_cases h : b.gauge.localize W (M_pin ω) ∈ s <;> simp [h₂, h]
      have h2 : (∫⁻ x in (fun ω => b.gauge.localize W (M_pin ω)) ⁻¹' s, g₂ (M_pin x) ∂P) =
          ∫⁻ ω, h₂ (M_pin ω) ∂P := by
        rw [← lintegral_indicator ((hloc_m.comp (hM_m.comp hh'm)) hs)]
        congr 1; funext ω
        by_cases h : b.gauge.localize W (M_pin ω) ∈ s <;> simp [h₂, h]
      rw [h1, h2, hind_eq]
    exact ae_of_ae_map hL_m.aemeasurable hμ_eq
  rw [hCI f (fun T => g₁ (G T) * g₂ (b.gauge.pin (T - G T))) hf ((hg₁.comp hGm).mul (hg₂.comp hM_m))]
  have hstep : (∫⁻ x, f (Z_W x) * Φ₁ (L_W x) ∂P) = ∫⁻ x, f (Z_W x) * Φ₂ (L_W x) ∂P :=
    lintegral_congr_ae (hΦ_ae.mono fun x hx => by rw [hx])
  change (∫⁻ x, f (Z_W x) * Φ₁ (L_W x) ∂P) = _
  rw [hstep]
  dsimp only [Φ₂]
  have heq : (fun x => f (Z_W x) * ((∫⁻ y, g₁ (X y) ∂P) * ∫⁻ T, g₂ (b.gauge.pin (T - G T)) ∂K (L_W x))) =
      fun x => (∫⁻ y, g₁ (X y) ∂P) * (f (Z_W x) * ∫⁻ T, g₂ (b.gauge.pin (T - G T)) ∂K (L_W x)) := by
    funext x; ring
  rw [heq, lintegral_const_mul'' _ ((hf.comp_aemeasurable hZ_W_m).mul
    ((MeasureTheory.Measurable.lintegral_kernel_prod_right ((hg₂.comp hM_m).comp measurable_snd)).comp hL_m).aemeasurable),
    ← hCI f (fun T => g₂ (b.gauge.pin (T - G T))) hf (hg₂.comp hM_m)]

/-- For any `ZBAdmissible V` and `f : zsSub V`, `zeroGFFTestCov V φ (cmTestOn f) = ∫ z, φ z * f.1 z`. -/
theorem zeroGFFTestCov_cmTestOn {U V : Window} (hVU : V ≤ U) (hV : ZBAdmissible V)
    (φ : Test U) (f : zsSub (V : Set ℂ)) :
    zeroGFFTestCov V φ (testIncl V U (cmTestOn f)) = ∫ z, φ z * f.1 z := by
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP₀
  have hcov := SupercriticalConformalCovariance.Markov.covariance_zbExt_general hh₀ hV (extC U φ) (extC U (testIncl V U (cmTestOn f)))
  have hcov_eq : zeroGFFTestCov V (extC U φ : ℂ → ℝ) (extC U (testIncl V U (cmTestOn f)) : ℂ → ℝ) =
      zeroGFFTestCov V φ (testIncl V U (cmTestOn f)) := by
    rw [coe_extC, coe_extC]
  rw [← hcov_eq, ← hcov]
  have hcm_eq : extC U (testIncl V U (cmTestOn f)) = extC V (cmTestOn f) := by
    ext z; rw [coe_extC, coe_extC]; by_cases hz : z ∈ (V : Set ℂ)
    · rw [dif_pos (hVU hz), dif_pos hz]; exact coe_testIncl hVU _
    · rw [dif_neg hz]; by_cases hzU : z ∈ (U : Set ℂ)
      · rw [dif_pos hzU]; have := coe_testIncl hVU (cmTestOn f); rw [congrFun this z]
        exact image_eq_zero_of_notMem_tsupport fun h => hz ((cmTestOn f).tsupport_subset h)
      · rw [dif_neg hzU]
  rw [hcm_eq]
  have h1 := zbExt_ae hh₀ V (extC U φ)
  have h2 := zbExt_ae_eq_zbProc hh₀ (cmTestOn f)
  rw [covariance_congr_of_ae_eq h1 (h2.trans (zbProc_ae hh₀ (cmTestOn f))),
    covariance_eq_inner _ (Lp.memLp _)
      (isCGauss_of_mem_gaussSpace (gaussian_pairProc hh₀) (centered_pairProc hh₀)
        (memLp_pair hh₀) (extVec_mem_gaussSpace hh₀ V _)).2,
    Lp.toLp_coeFn, zbVec_cmTestOn hh₀ hV f, ← cmIso_gradLin, extVec,
    LinearIsometry.inner_map_map, Submodule.coe_inner]
  by_cases hpos : 0 < dirichletEnergyOn V f.1
  · have := SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hV
      ⟨f.1, f.2, hpos⟩ (extC U φ) f.2
    rw [this]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ (V : Set ℂ)
    · simp [coe_extC, hVU hz]
    · have hf0 : f.1 z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (f.2.2.2 h)
      simp [hf0]
  · have h0 : gradFeat V f = 0 := by
      exact gradFeat_eq_zero_of_energy (isDNSpace_zeroSpace (V : Set ℂ)) f.2
        (le_antisymm (not_lt.1 hpos) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)))
    rw [show (gradLin V f : GradSpace V) = gradFeat V f from rfl, h0, inner_zero_right]
    have hf0 : ∀ z, f.1 z = 0 := fun z =>
      congrFun (LQGMetric.MarkovZB.eq_zero_of_dirichletEnergyOn_eq_zero f.2
        (le_antisymm (not_lt.1 hpos) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)))) z
    simp [hf0]

/-- **Unified nested Markov orthogonality & independence** (works identically for proper and plane!):
for any `V₁ ≤ V₂ ≤ b.U` (`ZBAdmissible V₁`, `ZBAdmissible V₂`) and Markov maps `G₁, G₂`:
1. `G₁ ∘ h'` is `readSigma P (G₂ ∘ h')`-measurable, hence `(G₁ ∘ h', G₂ ∘ h')` is independent of
   `b.gauge.pin ∘ (h' - G₂ ∘ h')`;
2. `∫ ω, (G₂ (h' ω) φ - G₁ (h' ω) φ) ^ 2 ∂P = greenCov (points V₂) φ φ - greenCov (points V₁) φ φ`! -/
theorem markov_nested_indep_and_diff_sq {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {P : Measure Ω} [IsProbabilityMeasure P]
    {V₁ V₂ : Window} (hV₁₂ : V₁ ≤ V₂) (hV₂U : V₂ ≤ b.U)
    (hV₁ : ZBAdmissible V₁) (hV₂ : ZBAdmissible V₂)
    {h' : Ω → Fld b.U} (hh'm : Measurable h')
    {G₁ G₂ : Fld b.U → Fld b.U} (hG₁m : Measurable G₁) (hG₂m : Measurable G₂)
    (hExt₁ : IsZBGFFExtOn V₁ b.U (fun ω => G₁ (h' ω)) P)
    (hExt₂ : IsZBGFFExtOn V₂ b.U (fun ω => G₂ (h' ω)) P)
    (hHarm₁ : ∀ᵐ ω ∂P, HarmonicDist (h' ω - G₁ (h' ω)) (points V₁))
    (hHarm₂ : ∀ᵐ ω ∂P, HarmonicDist (h' ω - G₂ (h' ω)) (points V₂))
    (hInd₂ : IndepFun (fun ω => G₂ (h' ω)) (fun ω => b.gauge.pin (h' ω - G₂ (h' ω))) P) :
    let X₁ := fun ω => G₁ (h' ω)
    let X₂ := fun ω => G₂ (h' ω)
    IndepFun (fun ω => (X₁ ω, X₂ ω)) (fun ω => b.gauge.pin (h' ω - X₂ ω)) P ∧
    ∀ φ : Test b.U,
      (∫ ω, (X₂ ω φ - X₁ ω φ) ^ 2 ∂P) = greenCov (points V₂) φ φ - greenCov (points V₁) φ φ := by
  intro X₁ X₂
  have hV₁U : V₁ ≤ b.U := hV₁₂.trans hV₂U
  -- Key observation: for every `f : zsSub V₁`, `X₁ ω (testIncl V₁ b.U (cmTestOn f)) = X₂ ω (testIncl V₁ b.U (cmTestOn f))` a.s.!
  have hcm_eq : ∀ f : zsSub (V₁ : Set ℂ),
      (fun ω => X₁ ω (testIncl V₁ b.U (cmTestOn f))) =ᵐ[P]
        fun ω => X₂ ω (testIncl V₁ b.U (cmTestOn f)) := fun f => by
    filter_upwards [hHarm₁, hHarm₂] with ω ⟨g₁, hg₁, hrep₁⟩ ⟨g₂, hg₂, hrep₂⟩
    have hsupp₁ : tsupport (testIncl V₁ b.U (cmTestOn f) : ℂ → ℝ) ⊆ points V₁ := by
      rw [show (testIncl V₁ b.U (cmTestOn f) : ℂ → ℝ) = cmTestOn f from coe_testIncl hV₁U _]
      exact (cmTestOn f).tsupport_subset
    have h1 : (h' ω - X₁ ω) (testIncl V₁ b.U (cmTestOn f)) = 0 := by
      rw [hrep₁ _ hsupp₁]
      have hcm_f : (testIncl V₁ b.U (cmTestOn f) : ℂ → ℝ) = fun z => -(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z :=
        funext fun z => by rw [congrFun (coe_testIncl hV₁U (cmTestOn f)) z, cmTestOn_apply, cmTest_apply]; rfl
      rw [hcm_f]
      have hpull : (fun z => g₁ z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z)) =
          fun z => -(2 * Real.pi)⁻¹ * (g₁ z * Laplacian.laplacian f.1 z) := by funext z; ring
      rw [hpull, integral_const_mul,
        LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic V₁.isOpen hg₁
          (f.2.1.of_le (by norm_num)) f.2.2.1 f.2.2.2, mul_zero]
    have h2 : (h' ω - X₂ ω) (testIncl V₁ b.U (cmTestOn f)) = 0 := by
      rw [hrep₂ _ (hsupp₁.trans hV₁₂)]
      let f₂ : zsSub (V₂ : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hV₁₂⟩
      have hcm_f : (testIncl V₁ b.U (cmTestOn f) : ℂ → ℝ) = fun z => -(2 * Real.pi)⁻¹ * Laplacian.laplacian f₂.1 z :=
        funext fun z => by rw [congrFun (coe_testIncl hV₁U (cmTestOn f)) z, cmTestOn_apply, cmTest_apply]; rfl
      rw [hcm_f]
      have hpull : (fun z => g₂ z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian f₂.1 z)) =
          fun z => -(2 * Real.pi)⁻¹ * (g₂ z * Laplacian.laplacian f₂.1 z) := by funext z; ring
      rw [hpull, integral_const_mul,
        LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic V₂.isOpen hg₂
          (f₂.2.1.of_le (by norm_num)) f₂.2.2.1 f₂.2.2.2, mul_zero]
    simp only [ContinuousLinearMap.sub_apply] at h1 h2
    linarith
  -- Every `X₁ · φ` is the `L²`-limit of `X₁ · (testIncl V₁ b.U (cmTestOn (f k)))`!
  have hL2_approx : ∀ φ : Test b.U, ∃ f : ℕ → zsSub (V₁ : Set ℂ),
      Tendsto (fun k => ∫ ω, (X₁ ω φ - X₁ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) atTop (𝓝 0) := fun φ => by
    -- Pick `f k : zsSub V₁` with `gradLin V₁ (f k) → ⟨rieszFun V₁ (1_{V₁} φ), rieszFun_mem V₁ _⟩`!
    obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (denseRange_gradLin V₁)
      ⟨rieszFun V₁ ((V₁ : Set ℂ).indicator φ), rieszFun_mem V₁ _⟩
    -- Even better: `mem_closure_iff_seq_limit` on `range (gradLin V₁)`!
    have hmem : (⟨rieszFun V₁ ((V₁ : Set ℂ).indicator φ), rieszFun_mem V₁ _⟩ :
        gradClosure (V₁ : Set ℂ) (zeroSpace (V₁ : Set ℂ))) ∈
        closure (Set.range (gradLin V₁)) := by
      rw [(denseRange_gradLin V₁).closure_eq]; trivial
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
    choose f hf using hu
    refine ⟨f, ?_⟩
    -- Show `∫ (X₁ φ - X₁ (cmTestOn (f k)))^2 = ‖rieszFun V₁ (1_{V₁} φ) - gradLin V₁ (f k)‖^2 → 0`!
    have hsq : ∀ k, (∫ ω, (X₁ ω φ - X₁ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) =
        ‖(⟨rieszFun V₁ ((V₁ : Set ℂ).indicator φ), rieszFun_mem V₁ _⟩ :
          gradClosure (V₁ : Set ℂ) (zeroSpace (V₁ : Set ℂ))) - gradLin V₁ (f k)‖ ^ 2 := fun k => by
      let ψ := φ - testIncl V₁ b.U (cmTestOn (f k))
      have hvar : (∫ ω, (X₁ ω φ - X₁ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) =
          zeroGFFTestCov V₁ ψ ψ := by
        have heq : (fun ω => X₁ ω φ - X₁ ω (testIncl V₁ b.U (cmTestOn (f k)))) = fun ω => X₁ ω ψ := by
          funext ω; simp [ψ]
        rw [heq, ← variance_of_integral_eq_zero ((measurable_distOn_apply ψ).comp hExt₁.measurable).aemeasurable
          (hExt₁.centered ψ), ← covariance_self ((measurable_distOn_apply ψ).comp hExt₁.measurable).aemeasurable,
          hExt₁.covariance_eq' ψ ψ]
      rw [hvar]
      -- Use a reference whole-plane GFF to identify `zeroGFFTestCov V₁ ψ ψ = ‖rieszFun V₁ (1_{V₁} φ) - gradLin V₁ (f k)‖²`!
      obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
      letI := hP₀
      -- Expand `zeroGFFTestCov V₁ (φ - cmTestOn f) (φ - cmTestOn f)` by bilinearity / `inner_rieszFun`!
      have hsub_cov : zeroGFFTestCov V₁ ψ ψ =
          ‖(⟨rieszFun V₁ ((V₁ : Set ℂ).indicator (extC b.U φ)), rieszFun_mem V₁ _⟩ :
            gradClosure (V₁ : Set ℂ) (zeroSpace (V₁ : Set ℂ))) - gradLin V₁ (f k)‖ ^ 2 := by
        -- Compute both sides via `extVec hh₀ V₁ (1_{V₁} (extC b.U ψ))`!
        have hcm : extVec hh₀ V₁ ((V₁ : Set ℂ).indicator (extC b.U (testIncl V₁ b.U (cmTestOn (f k))))) =
            cmIso hh₀ V₁ (gradLin V₁ (f k)) := by
          have h1 : extC b.U (testIncl V₁ b.U (cmTestOn (f k))) = extC V₁ (cmTestOn (f k)) := by
            ext z; rw [coe_extC, coe_extC]; by_cases hz : z ∈ (V₁ : Set ℂ)
            · rw [dif_pos (hV₁U hz), dif_pos hz]; exact coe_testIncl hV₁U _
            · rw [dif_neg hz]; by_cases hzU : z ∈ (b.U : Set ℂ)
              · rw [dif_pos hzU]; rw [congrFun (coe_testIncl hV₁U (cmTestOn (f k))) z]
                exact image_eq_zero_of_notMem_tsupport fun h => hz ((cmTestOn (f k)).tsupport_subset h)
              · rw [dif_neg hzU]
          rw [h1, extVec, indicator_extC]
          congr 1; exact Subtype.ext (zbRiesz_cmTestOn hh₀ hV₁ (f k))
        have hlin_ext : extVec hh₀ V₁ ((V₁ : Set ℂ).indicator (extC b.U ψ)) =
            extVec hh₀ V₁ ((V₁ : Set ℂ).indicator (extC b.U φ)) - cmIso hh₀ V₁ (gradLin V₁ (f k)) := by
          rw [← hcm, extVec, extVec, extVec, ← map_sub]
          congr 1; apply Subtype.ext
          by_cases hpos : ∃ g ∈ zeroSpace (V₁ : Set ℂ), 0 < dirichletEnergyOn V₁ g
          · refine eq_of_mem_gradClosure (rieszFun_mem V₁ _) (sub_mem (rieszFun_mem V₁ _) (rieszFun_mem V₁ _)) fun g hg => ?_
            rw [inner_sub_left,
              SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hV₁ hpos (extC b.U ψ) hg,
              SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hV₁ hpos (extC b.U φ) hg,
              SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hV₁ hpos (extC b.U (testIncl V₁ b.U (cmTestOn (f k)))) hg,
              ← integral_sub (((extC b.U φ).continuous.mul hg.1.continuous).integrable_of_hasCompactSupport
                  (extC b.U φ).hasCompactSupport.mul_right)
                (((extC b.U (testIncl V₁ b.U (cmTestOn (f k)))).continuous.mul hg.1.continuous).integrable_of_hasCompactSupport
                  (extC b.U (testIncl V₁ b.U (cmTestOn (f k)))).hasCompactSupport.mul_right)]
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            by_cases hz : z ∈ (V₁ : Set ℂ)
            · simp [coe_extC, hV₁U hz, ψ]; ring
            · have hg0 : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hg.2.2.2 h)
              simp [hg0]
          · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace _) hpos (rieszFun_mem V₁ _),
              eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace _) hpos (sub_mem (rieszFun_mem V₁ _) (rieszFun_mem V₁ _))]
        have hnorm_ext : ‖extVec hh₀ V₁ ((V₁ : Set ℂ).indicator (extC b.U ψ))‖ ^ 2 =
            zeroGFFTestCov V₁ (extC b.U ψ : ℂ → ℝ) (extC b.U ψ : ℂ → ℝ) := by
          rw [← SupercriticalConformalCovariance.Markov.covariance_zbExt_general hh₀ hV₁ (extC b.U ψ) (extC b.U ψ),
            covariance_congr_of_ae_eq (zbExt_ae hh₀ V₁ (extC b.U ψ)) (zbExt_ae hh₀ V₁ (extC b.U ψ)),
            covariance_eq_inner _ (Lp.memLp _)
              (isCGauss_of_mem_gaussSpace (gaussian_pairProc hh₀) (centered_pairProc hh₀)
                (memLp_pair hh₀) (extVec_mem_gaussSpace hh₀ V₁ _)).2,
            Lp.toLp_coeFn, real_inner_self_eq_norm_sq]
        have heq_cov : zeroGFFTestCov V₁ (extC b.U ψ : ℂ → ℝ) (extC b.U ψ : ℂ → ℝ) = zeroGFFTestCov V₁ ψ ψ := by
          -- Both agree pointwise on `V₁`!
          rfl
        rw [← heq_cov, ← hnorm_ext, hlin_ext, extVec, ← map_sub, LinearIsometry.norm_map]
      have hind_eq : (V₁ : Set ℂ).indicator (extC b.U φ : ℂ → ℝ) = (V₁ : Set ℂ).indicator (φ : ℂ → ℝ) := by
        funext z; by_cases hz : z ∈ (V₁ : Set ℂ) <;> simp [hz, coe_extC, hV₁U]
      simpa only [hind_eq] using hsub_cov
    simp_rw [hsq]
    have h0 : Tendsto (fun k => ‖(⟨rieszFun V₁ ((V₁ : Set ℂ).indicator φ), rieszFun_mem V₁ _⟩ :
        gradClosure (V₁ : Set ℂ) (zeroSpace (V₁ : Set ℂ))) - u k‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => dist (⟨rieszFun V₁ ((V₁ : Set ℂ).indicator φ), rieszFun_mem V₁ _⟩ :
          gradClosure (V₁ : Set ℂ) (zeroSpace (V₁ : Set ℂ))) (u k) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        ((tendsto_iff_dist_tendsto_zero.1 hlim).congr fun k => dist_comm _ _).pow 2
      simpa [dist_eq_norm] using h1
    simpa [hf] using h0
  -- From `hcm_eq` + `hL2_approx`:
  -- (1) Every `X₁ · φ` is `readSigma P X₂`-measurable, hence `IndepFun (X₁, X₂) (pin ∘ (h' - X₂))`!
  have hX₁_meas : ∀ φ : Test b.U, ∃ F : Fld b.U → ℝ, Measurable F ∧ (fun ω => X₁ ω φ) =ᵐ[P] F ∘ X₂ := fun φ => by
    obtain ⟨f, hf⟩ := hL2_approx φ
    have hL2_X₂ : Tendsto (fun k => ∫ ω, (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) atTop (𝓝 0) := by
      refine hf.congr fun k => integral_congr_ae ?_
      filter_upwards [hcm_eq (f k)] with ω hω; rw [hω]
    -- Extract an a.s. convergent subsequence `ns`!
    have hmeas_seq : TendstoInMeasure P (fun k ω => X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) atTop (fun ω => X₁ ω φ) := by
      -- Chebyshev: `P {|Y_k - Y| ≥ ε} ≤ (1/ε^2) ∫ (Y_k - Y)^2 → 0`!
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hle : ∀ k, P {ω | ε ≤ ‖X₂ ω (testIncl V₁ b.U (cmTestOn (f k))) - X₁ ω φ‖} ≤
          ENNReal.ofReal ((∫ ω, (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) / ε ^ 2) := fun k => by
        have hint : Integrable (fun ω => (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2) P := by
          have h1 := (hExt₁.gaussian.hasGaussianLaw_eval φ).memLp_two
          have h2 := (hExt₂.gaussian.hasGaussianLaw_eval (testIncl V₁ b.U (cmTestOn (f k)))).memLp_two
          exact (h1.sub h2).integrable_sq
        have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => sq_nonneg _) hint (ε ^ 2)
        have hsub : {ω | ε ≤ ‖X₂ ω (testIncl V₁ b.U (cmTestOn (f k))) - X₁ ω φ‖} ⊆
            {ω | ε ^ 2 ≤ (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2} := fun ω hω => by
          simp only [mem_setOf_eq, Real.norm_eq_abs] at hω ⊢
          rw [abs_sub_comm] at hω
          nlinarith [sq_abs (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k))))]
        calc P {ω | ε ≤ ‖X₂ ω (testIncl V₁ b.U (cmTestOn (f k))) - X₁ ω φ‖}
            ≤ P {ω | ε ^ 2 ≤ (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2} := measure_mono hsub
          _ = ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2}) :=
              (ENNReal.ofReal_measureReal (measure_ne_top P _)).symm
          _ ≤ ENNReal.ofReal ((∫ ω, (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) / ε ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [le_div_iff₀ (by positivity), mul_comm]; exact hmark
      have h0 : Tendsto (fun k => ENNReal.ofReal ((∫ ω, (X₁ ω φ - X₂ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) / ε ^ 2))
          atTop (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).comp (hL2_X₂.div_const (ε ^ 2))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le _) hle
    obtain ⟨ns, _, hae⟩ := hmeas_seq.exists_seq_tendsto_ae
    let F : Fld b.U → ℝ := fun T => limsup (fun k => T (testIncl V₁ b.U (cmTestOn (f (ns k))))) atTop
    have hFm : Measurable F := Measurable.limsup fun k => measurable_distOn_apply _
    refine ⟨F, hFm, ?_⟩
    filter_upwards [hae] with ω hω
    exact hω.limsup_eq.symm
  -- Build measurable `Ψ : Fld b.U → Fld b.U` with `X₁ =ᵐ[P] Ψ ∘ X₂` via `pairJInv`!
  choose F hFm hFae using fun c : CoordJ => hX₁_meas (comb b.U c)
  let Ψ : Fld b.U → Fld b.U := fun T => pairJInv b.U (fun c => F c T)
  have hΨm : Measurable Ψ := (measurable_pairJInv b.U).comp (measurable_pi_iff.2 hFm)
  have hX₁_eq_Ψ : X₁ =ᵐ[P] Ψ ∘ X₂ := by
    filter_upwards [ae_all_iff.2 hFae] with ω hω
    have hpair : (fun c => F c (X₂ ω)) = pairJ b.U (X₁ ω) := funext fun c => (hω c).symm
    change X₁ ω = pairJInv b.U (fun c => F c (X₂ ω))
    rw [hpair, pairJInv_pairJ]
  have hInd_pair : IndepFun (fun ω => (X₁ ω, X₂ ω)) (fun ω => b.gauge.pin (h' ω - X₂ ω)) P := by
    have hcongr : (fun ω => (X₁ ω, X₂ ω)) =ᵐ[P] (fun T => (Ψ T, T)) ∘ X₂ :=
      hX₁_eq_Ψ.mono fun ω hω => Prod.ext hω rfl
    exact (hInd₂.comp (hΨm.prodMk measurable_id) measurable_id).congr hcongr.symm EventuallyEq.rfl
  -- (2) Prove `∫ (X₂ φ - X₁ φ)^2 = greenCov V₂ φ φ - greenCov V₁ φ φ`!
  refine ⟨hInd_pair, fun φ => ?_⟩
  have hmem₁ : MemLp (fun ω => X₁ ω φ) 2 P := (hExt₁.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hmem₂ : MemLp (fun ω => X₂ ω φ) 2 P := (hExt₂.gaussian.hasGaussianLaw_eval φ).memLp_two
  let W₁ : Lp ℝ 2 P := hmem₁.toLp _
  let W₂ : Lp ℝ 2 P := hmem₂.toLp _
  -- Show `⟪W₂ - W₁, W₁⟫ = 0` by checking against `X₁ (cmTestOn (f k))` and taking `k → ∞`!
  have horth_f : ∀ f : zsSub (V₁ : Set ℂ),
      ⟪W₂ - W₁, (hExt₁.gaussian.hasGaussianLaw_eval (testIncl V₁ b.U (cmTestOn f))).memLp_two.toLp _⟫ = 0 := fun f => by
    let ψ := testIncl V₁ b.U (cmTestOn f)
    have hcov₂ : ⟪W₂, (hExt₁.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω => X₁ ω ψ)⟫ =
        zeroGFFTestCov V₂ φ ψ := by
      have heq_toLp : (hExt₁.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω => X₁ ω ψ) =
          (hExt₂.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω => X₂ ω ψ) :=
        MemLp.toLp_congr _ _ (hcm_eq f)
      rw [heq_toLp, L2.inner_def]
      have hmul : (fun ω => ⟪(W₂ : Ω → ℝ) ω, (((hExt₂.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω => X₂ ω ψ)) : Ω → ℝ) ω⟫) =ᵐ[P]
          fun ω => X₂ ω φ * X₂ ω ψ := by
        filter_upwards [hmem₂.coeFn_toLp, (hExt₂.gaussian.hasGaussianLaw_eval ψ).memLp_two.coeFn_toLp] with ω h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hmul, ← covariance_eq_integral_mul_of_centered
        ((measurable_distOn_apply φ).comp hExt₂.measurable).aemeasurable
        ((measurable_distOn_apply ψ).comp hExt₂.measurable).aemeasurable
        hmem₂ (hExt₂.gaussian.hasGaussianLaw_eval ψ).memLp_two (hExt₂.centered φ) (hExt₂.centered ψ),
        hExt₂.covariance_eq' φ ψ]
    have hcov₁ : ⟪W₁, (hExt₁.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω => X₁ ω ψ)⟫ =
        zeroGFFTestCov V₁ φ ψ := by
      rw [L2.inner_def]
      have hmul : (fun ω => ⟪(W₁ : Ω → ℝ) ω, (((hExt₁.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω => X₁ ω ψ)) : Ω → ℝ) ω⟫) =ᵐ[P]
          fun ω => X₁ ω φ * X₁ ω ψ := by
        filter_upwards [hmem₁.coeFn_toLp, (hExt₁.gaussian.hasGaussianLaw_eval ψ).memLp_two.coeFn_toLp] with ω h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hmul, ← covariance_eq_integral_mul_of_centered
        ((measurable_distOn_apply φ).comp hExt₁.measurable).aemeasurable
        ((measurable_distOn_apply ψ).comp hExt₁.measurable).aemeasurable
        hmem₁ (hExt₁.gaussian.hasGaussianLaw_eval ψ).memLp_two (hExt₁.centered φ) (hExt₁.centered ψ),
        hExt₁.covariance_eq' φ ψ]
    rw [inner_sub_left, hcov₂, hcov₁]
    let f₂ : zsSub (V₂ : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hV₁₂⟩
    have hψ_eq : ψ = testIncl V₂ b.U (cmTestOn f₂) := by
      ext z; rw [coe_testIncl hV₁U, coe_testIncl hV₂U]; rfl
    rw [hψ_eq, zeroGFFTestCov_cmTestOn hV₂U hV₂ φ f₂, ← hψ_eq, zeroGFFTestCov_cmTestOn hV₁U hV₁ φ f, sub_self]
  have horth : ⟪W₂ - W₁, W₁⟫ = 0 := by
    obtain ⟨f, hf⟩ := hL2_approx φ
    have hlim_Lp : Tendsto (fun k => (hExt₁.gaussian.hasGaussianLaw_eval (testIncl V₁ b.U (cmTestOn (f k)))).memLp_two.toLp
        (fun ω => X₁ ω (testIncl V₁ b.U (cmTestOn (f k))))) atTop (𝓝 W₁) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : ∀ k, ‖(hExt₁.gaussian.hasGaussianLaw_eval (testIncl V₁ b.U (cmTestOn (f k)))).memLp_two.toLp
            (fun ω => X₁ ω (testIncl V₁ b.U (cmTestOn (f k)))) - W₁‖ =
          Real.sqrt (∫ ω, (X₁ ω φ - X₁ ω (testIncl V₁ b.U (cmTestOn (f k)))) ^ 2 ∂P) := fun k => by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub _ W₁, hmem₁.coeFn_toLp,
          (hExt₁.gaussian.hasGaussianLaw_eval (testIncl V₁ b.U (cmTestOn (f k)))).memLp_two.coeFn_toLp] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hnorm]
      simpa using (Real.continuous_sqrt.tendsto 0).comp hf
    have hinner_lim : Tendsto (fun k => ⟪W₂ - W₁,
        (hExt₁.gaussian.hasGaussianLaw_eval (testIncl V₁ b.U (cmTestOn (f k)))).memLp_two.toLp
          (fun ω => X₁ ω (testIncl V₁ b.U (cmTestOn (f k))))⟫) atTop (𝓝 ⟪W₂ - W₁, W₁⟫) :=
      (continuous_const.inner continuous_id).tendsto W₁ |>.comp hlim_Lp
    simp_rw [horth_f] at hinner_lim
    exact tendsto_nhds_unique hinner_lim tendsto_const_nhds
  -- Now `‖W₂ - W₁‖² = ‖W₂‖² - ‖W₁‖² = greenCov V₂ φ φ - greenCov V₁ φ φ`!
  have hW_diff : ‖W₂ - W₁‖ ^ 2 = ∫ ω, (X₂ ω φ - X₁ ω φ) ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub W₂ W₁, hmem₂.coeFn_toLp, hmem₁.coeFn_toLp] with ω hsub h2 h1
    rw [hsub, Pi.sub_apply, h2, h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hW₁_sq : ‖W₁‖ ^ 2 = greenCov (points V₁) φ φ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hsq : (fun ω => ⟪(W₁ : Ω → ℝ) ω, (W₁ : Ω → ℝ) ω⟫) =ᵐ[P] fun ω => (X₁ ω φ) ^ 2 := by
      filter_upwards [hmem₁.coeFn_toLp] with ω h1
      rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hsq,
      ← variance_of_integral_eq_zero ((measurable_distOn_apply φ).comp hExt₁.measurable).aemeasurable (hExt₁.centered φ),
      ← covariance_self ((measurable_distOn_apply φ).comp hExt₁.measurable).aemeasurable,
      hExt₁.covariance_eq' φ φ]
  have hW₂_sq : ‖W₂‖ ^ 2 = greenCov (points V₂) φ φ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hsq : (fun ω => ⟪(W₂ : Ω → ℝ) ω, (W₂ : Ω → ℝ) ω⟫) =ᵐ[P] fun ω => (X₂ ω φ) ^ 2 := by
      filter_upwards [hmem₂.coeFn_toLp] with ω h2
      rw [h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hsq,
      ← variance_of_integral_eq_zero ((measurable_distOn_apply φ).comp hExt₂.measurable).aemeasurable (hExt₂.centered φ),
      ← covariance_self ((measurable_distOn_apply φ).comp hExt₂.measurable).aemeasurable,
      hExt₂.covariance_eq' φ φ]
  have hpyth : ‖W₂‖ ^ 2 = ‖W₂ - W₁‖ ^ 2 + ‖W₁‖ ^ 2 := by
    have heq : W₂ = (W₂ - W₁) + W₁ := by abel
    conv_lhs => rw [heq]
    rw [norm_add_sq_real, horth]; ring
  linarith

/-- **Distributional limit version for conditional zero-boundary Gaussian processes**:
if `L : Test b.U → Ω → ℝ` is measurable, a.s. linear, and satisfies for every `φ : Test b.U`
and every `B ∈ G` (`readSigma P A ≤ G`) that
`∫ x in B, cis (L φ x) ∂P = ∫ x in B, charGaussian 0 (greenCov (points (A x)) φ φ) ∂P`
with `A x ≤ b.U` and `ZBAdmissible (A x)` a.s., then there exists a measurable
`X_∞ : Ω → Fld b.U` with `(fun x => X_∞ x φ) =ᵐ[P] L φ` for every `φ : Test b.U`! -/
theorem exists_dist_version_of_greenChar {Ω : Type} [mΩ : MeasurableSpace Ω]
    {b : Background} (hb : b.valid) {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hG_le : G ≤ mΩ)
    {A : Ω → Window} (hAm : AEMeasurable A P)
    (hAG : ∀ B : Set Window, MeasurableSet B → Known P G (A ⁻¹' B))
    (hAU : ∀ᵐ x ∂P, A x ≤ b.U) (hAdm : ∀ᵐ x ∂P, ZBAdmissible (A x))
    (hcov_meas : ∀ φ : Test b.U, AEMeasurable (fun W : Window => greenCov (points W) φ φ) (P.map A))
    (L : Test b.U → Ω → ℝ) (hLm : ∀ φ, Measurable (L φ))
    (hLadd : ∀ φ ψ, L (φ + ψ) =ᵐ[P] fun x => L φ x + L ψ x)
    (hLsmul : ∀ (c : ℝ) (φ : Test b.U), L (c • φ) =ᵐ[P] fun x => c * L φ x)
    (hChar : ∀ (B : Set Ω), MeasurableSet[G] B → ∀ φ : Test b.U,
      (∫ x in B, cis (L φ x) ∂P) = ∫ x in B, charGaussian 0 (greenCov (points (A x)) φ φ) ∂P) :
    ∃ X : Ω → Fld b.U, Measurable X ∧ ∀ φ : Test b.U, (fun x => X x φ) =ᵐ[P] L φ := by
  -- Step 1: Existence of a `Fld b.U`-valued zero-boundary GFF `ν_W` for every admissible `W ≤ b.U`!
  have hν_ex : ∀ (W : Window), W ≤ b.U → ZBAdmissible W →
      ∃ ν : Measure (Fld b.U), IsProbabilityMeasure ν ∧
        ∀ φ : Test b.U, (∫ T, cis (T φ) ∂ν) = charGaussian 0 (greenCov (points W) φ φ) := fun W hWU hW => by
    by_cases htop : b.U = ⊤
    · subst htop
      obtain ⟨ν, hν, _, hch⟩ := exists_plane_ambient_zb_law hW
      exact ⟨ν, hν, hch⟩
    · have hbg := hb.resolve_right fun h => htop h.1
      obtain ⟨ν, hν, _, hch⟩ := exists_ambient_zb_law hbg.1.2 hWU
      exact ⟨ν, hν, hch⟩
  -- Step 2: Check `hadm : ∀ᵐ x ∂P, (fun c => L (comb b.U c) x) ∈ rangeSet b.U` via `condDistrib` on `CoordJ → ℝ`!
  let a : Ω → (CoordJ → ℝ) := fun x c => L (comb b.U c) x
  have ham : Measurable a := measurable_pi_iff.2 fun c => hLm (comb b.U c)
  haveI : StandardBorelSpace (CoordJ → ℝ) := inferInstance
  haveI : Nonempty (CoordJ → ℝ) := ⟨fun _ => 0⟩
  let κ : Kernel Window (CoordJ → ℝ) := condDistrib a A P
  have hGκ : Given P A a κ := given_condDistrib hAm ham.aemeasurable
  haveI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hAm
  -- For any finite set `I : Finset CoordJ` and rational weights `q : I → ℚ`:
  -- `∫ y, cis (∑ i ∈ I, (q i : ℝ) * y i) ∂κ W = charGaussian 0 (greenCov (points W) (∑ i ∈ I, (q i : ℝ) • comb b.U i) ...)` for `P.map A`-a.e. `W`!
  have hfin_rat : ∀ (I : Finset CoordJ) (q : I → ℚ),
      ∀ᵐ W ∂(P.map A),
        (∫ y, cis (∑ i : I, (q i : ℝ) * y i.1) ∂κ W) =
        charGaussian 0 (greenCov (points W)
          (∑ i : I, (q i : ℝ) • comb b.U i.1) (∑ i : I, (q i : ℝ) • comb b.U i.1)) := by
    intro I q
    let φ : Test b.U := ∑ i : I, (q i : ℝ) • comb b.U i.1
    have hL_eq : L φ =ᵐ[P] fun x => ∑ i : I, (q i : ℝ) * a x i.1 := by
      -- Finite induction on `I` using `hLadd` and `hLsmul`!
      have h0 : L 0 =ᵐ[P] fun _ => 0 := by
        filter_upwards [hLsmul 0 0] with x hx; simpa using hx
      have hgen : ∀ (s : Finset CoordJ) (c : CoordJ → ℝ),
          L (∑ i ∈ s, c i • comb b.U i) =ᵐ[P] fun x => ∑ i ∈ s, c i * a x i := fun s c => by
        induction s using Finset.cons_induction with
        | empty => simpa using h0
        | cons j s hj ih =>
          rw [Finset.sum_cons]
          filter_upwards [hLadd (c j • comb b.U j) (∑ i ∈ s, c i • comb b.U i),
            hLsmul (c j) (comb b.U j), ih] with x h1 h2 h3
          rw [h1, h2, h3, Finset.sum_cons]
          rfl
      have hsum_eq : φ = ∑ i ∈ I, (if h : i ∈ I then (q ⟨i, h⟩ : ℝ) else 0) • comb b.U i := by
        dsimp only [φ]
        rw [← Finset.sum_attach I]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [i.2]
      rw [hsum_eq]
      filter_upwards [hgen I (fun i => if h : i ∈ I then (q ⟨i, h⟩ : ℝ) else 0)] with x hx
      rw [hx, ← Finset.sum_attach I]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    let Ψ₁ : Window → ℂ := fun W => ∫ y, cis (∑ i : I, (q i : ℝ) * y i.1) ∂κ W
    let Ψ₂ : Window → ℂ := fun W => charGaussian 0 (greenCov (points W) φ φ)
    have hΨ₁_m : StronglyMeasurable Ψ₁ :=
      (continuous_cis.measurable.comp (Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (measurable_pi_apply i.1))).stronglyMeasurable.integral_kernel_prod_right'
        |> fun h => by
          simpa using StronglyMeasurable.integral_kernel_prod_right'
            (κ := κ) (f := fun (_ : Window) (y : CoordJ → ℝ) => cis (∑ i : I, (q i : ℝ) * y i.1))
            ((continuous_cis.measurable.comp (Finset.measurable_sum _ fun i _ =>
              measurable_const.mul (measurable_pi_apply i.1))).comp measurable_snd).stronglyMeasurable
    have hΨ₂_m : AEStronglyMeasurable Ψ₂ (P.map A) :=
      (Complex.continuous_exp.comp (continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_id.div_const 2)))).measurable.comp_aemeasurable (hcov_meas φ) |>.aestronglyMeasurable
    have hnn_ae : ∀ᵐ W ∂(P.map A), 0 ≤ greenCov (points W) φ φ := by
      have hset_nm : NullMeasurableSet {W : Window | 0 ≤ greenCov (points W) φ φ} (P.map A) :=
        (hcov_meas φ).nullMeasurableSet_preimage measurableSet_Ici
      refine (ae_map_iff₀ hAm hset_nm).2 ?_
      filter_upwards [hAU, hAdm] with x hWU hWadm
      obtain ⟨ν, hν, hνch⟩ := hν_ex (A x) hWU hWadm
      letI := hν
      have hle1 : ‖charGaussian 0 (greenCov (points (A x)) φ φ)‖ ≤ 1 := by
        rw [← hνch φ]
        calc ‖∫ T, cis (T φ) ∂ν‖ ≤ ∫ T, ‖cis (T φ)‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (1 : ℝ) ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const 1) (ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
          _ = 1 := by simp
      unfold charGaussian at hle1
      rw [Complex.norm_exp] at hle1
      simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re,
        Complex.ofReal_re] at hle1
      have hle0 : -(greenCov (points (A x)) φ φ) / 2 ≤ 0 := Real.exp_le_one_iff.1 hle1
      linarith
    -- Check equality of set integrals over all measurable `S ⊆ Window`!
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := P.map A)
      (integrable_of_norm_le hΨ₁_m.aestronglyMeasurable (ae_of_all _ fun W => by
        calc ‖Ψ₁ W‖ ≤ ∫ y, ‖cis (∑ i : I, (q i : ℝ) * y i.1)‖ ∂κ W := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (1 : ℝ) ∂κ W := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const 1) (ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
          _ = 1 := by simp))
      (integrable_of_norm_le hΨ₂_m (hnn_ae.mono fun W hnn => by
        unfold Ψ₂ charGaussian
        rw [Complex.norm_exp]
        simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re,
          Complex.ofReal_re]
        exact Real.exp_le_one_iff.2 (by linarith)))
      fun S hS _ => ?_
    obtain ⟨B, hBG, hBA⟩ := hAG S hS
    have hB_ae : (A ⁻¹' S : Set Ω) =ᵐ[P] B := hBA
    have h1 : (∫ W in S, Ψ₁ W ∂P.map A) = ∫ x in A ⁻¹' S, cis (L φ x) ∂P := by
      rw [setIntegral_map hS hΨ₁_m.aestronglyMeasurable hAm]
      rw [← setIntegral_congr_ae (hAm.nullMeasurableSet_preimage hS) (hL_eq.mono fun x hx _ => by rw [hx])]
      -- Disintegrate `∫ x in A ⁻¹' S, cis (∑ q_i a_i x) ∂P = ∫ W in S, Ψ₁ W ∂P.map A` via `condDistrib` + `A' := hAm.mk A`!
      let A' := hAm.mk A
      have hA'm : Measurable A' := hAm.measurable_mk
      have hA'ae : A =ᵐ[P] A' := hAm.ae_eq_mk
      have hcomp : P.map (fun x => (A' x, a x)) = (P.map A) ⊗ₘ κ := by
        rw [Measure.map_congr (hA'ae.symm.mono fun x hx => Prod.ext hx rfl)]
        exact (Measure.compProd_condDistrib hAm ham.aemeasurable).symm
      have hS_ae : (A ⁻¹' S : Set Ω) =ᵐ[P] A' ⁻¹' S :=
        hA'ae.mono fun x hx => propext (by simp [hx])
      have hset_int : ∀ (f : (CoordJ → ℝ) → ℂ), Measurable f → (∀ y, ‖f y‖ ≤ 1) →
          (∫ x in A ⁻¹' S, f (a x) ∂P) = ∫ W in S, (∫ y, f y ∂κ W) ∂P.map A := fun f hf hfb => by
        rw [setIntegral_congr_set hS_ae, ← integral_indicator (hA'm hS)]
        have hind_eq : (A' ⁻¹' S).indicator (fun x => f (a x)) =
            ((S ×ˢ (univ : Set (CoordJ → ℝ))).indicator (fun p : Window × (CoordJ → ℝ) => f p.2)) ∘ (fun x => (A' x, a x)) := by
          funext x; by_cases hx : A' x ∈ S <;> simp [hx]
        rw [hind_eq, ← integral_map (hA'm.prodMk ham).aemeasurable
          ((hf.comp measurable_snd).indicator (hS.prod MeasurableSet.univ)).aestronglyMeasurable,
          hcomp, Measure.integral_compProd (integrable_of_norm_le
            ((hf.comp measurable_snd).indicator (hS.prod MeasurableSet.univ)).aestronglyMeasurable
            (ae_of_all _ fun p => by by_cases hp : p ∈ S ×ˢ univ <;> simp [hp, hfb])),
          ← integral_indicator hS]
        congr 1; funext W; by_cases hWS : W ∈ S <;> simp [hWS]
      rw [← setIntegral_map hS hΨ₁_m.aestronglyMeasurable hAm]
      exact (hset_int _ (continuous_cis.measurable.comp (Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (measurable_pi_apply i.1))) (fun _ => by simp [cis, Complex.norm_exp])).symm
    have h2 : (∫ W in S, Ψ₂ W ∂P.map A) = ∫ x in A ⁻¹' S, cis (L φ x) ∂P := by
      rw [setIntegral_congr_set hB_ae, hChar B hBG φ, ← setIntegral_congr_set hB_ae]
      exact setIntegral_map hS hΨ₂_m hAm
    rw [h1, h2]
  have hCount_I : Countable (Σ I : Finset CoordJ, I → ℚ) := inferInstance
  have hall_rat : ∀ᵐ x ∂P, A x ≤ b.U ∧ ZBAdmissible (A x) ∧
      ∀ (I : Finset CoordJ) (q : I → ℚ),
        (∫ y, cis (∑ i : I, (q i : ℝ) * y i.1) ∂κ (A x)) =
        charGaussian 0 (greenCov (points (A x))
          (∑ i : I, (q i : ℝ) • comb b.U i.1) (∑ i : I, (q i : ℝ) • comb b.U i.1)) := by
    have hrat_P : ∀ (p : Σ I : Finset CoordJ, I → ℚ), ∀ᵐ x ∂P,
        (∫ y, cis (∑ i : p.1, (p.2 i : ℝ) * y i.1) ∂κ (A x)) =
        charGaussian 0 (greenCov (points (A x))
          (∑ i : p.1, (p.2 i : ℝ) • comb b.U i.1) (∑ i : p.1, (p.2 i : ℝ) • comb b.U i.1)) := fun p =>
      ae_of_ae_map hAm (hfin_rat p.1 p.2)
    filter_upwards [hAU, hAdm, ae_all_iff.2 hrat_P] with x h1 h2 h3
    exact ⟨h1, h2, fun I q => h3 ⟨I, q⟩⟩
  have hadm_a : ∀ᵐ x ∂P, a x ∈ rangeSet b.U := by
    have hmeas_rs : MeasurableSet (rangeSet b.U) := measurableSet_rangeSet b.U
    have hprob : P (a ⁻¹' rangeSet b.U) = 1 := by
      have h1 := hGκ.2.2.2.2 univ (rangeSet b.U) MeasurableSet.univ hmeas_rs
      simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h1
      rw [show P (a ⁻¹' rangeSet b.U) = P {x | a x ∈ rangeSet b.U} from rfl, h1]
      have hκ_one : ∀ᵐ x ∂P, κ (A x) (rangeSet b.U) = 1 := by
        filter_upwards [hall_rat] with x ⟨hWU, hWadm, hWrat⟩
        obtain ⟨ν, hν, hνch⟩ := hν_ex (A x) hWU hWadm
        letI := hν
        have hκ_eq : κ (A x) = ν.map (pairJ b.U) := by
          -- Uniqueness on `CoordJ → ℝ` from rational finite-dimensional characteristic functions!
          have hgen : (inferInstance : MeasurableSpace (CoordJ → ℝ)) =
              MeasurableSpace.generateFrom (measurableCylinders (fun _ : CoordJ => ℝ)) :=
            (generateFrom_measurableCylinders (α := fun _ : CoordJ => ℝ)).symm
          refine ext_of_generate_finite _ hgen isPiSystem_measurableCylinders ?_ (by simp)
          intro t ht
          obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
          have hproj_eq : (κ (A x)).map I.restrict = (ν.map (pairJ b.U)).map I.restrict := by
            refine Measure.ext_of_charFunDual (funext fun Ldual => ?_)
            -- Approximate `Ldual (fun j => if i = j then 1 else 0)` by rationals `q_k → Ldual e_i`!
            have hrat_eq : ∀ q : I → ℚ,
                (∫ y, cis (∑ i : I, (q i : ℝ) * y i.1) ∂κ (A x)) =
                ∫ y, cis (∑ i : I, (q i : ℝ) * y i.1) ∂(ν.map (pairJ b.U)) := fun q => by
              rw [hWrat I q, integral_map (measurable_pairJ b.U).aemeasurable
                ((continuous_cis.measurable.comp (Finset.measurable_sum _ fun i _ =>
                  measurable_const.mul (measurable_pi_apply i.1))).aestronglyMeasurable)]
              have heq : (fun T : Fld b.U => cis (∑ i : I, (q i : ℝ) * pairJ b.U T i.1)) =
                  fun T => cis (T (∑ i : I, (q i : ℝ) • comb b.U i.1)) := by
                funext T; congr 1; simp [pairJ, map_sum, map_smul, smul_eq_mul]
              rw [heq, hνch]
            -- Approximate each real weight `c_i := Ldual (Pi.single i 1)` by rationals and apply DCT!
            let c : I → ℝ := fun i => Ldual (fun j => if i = j then 1 else 0)
            have hq_seq : ∀ i : I, ∃ q : ℕ → ℚ, Tendsto (fun k => (q k : ℝ)) atTop (𝓝 (c i)) := fun i => by
              obtain ⟨u, hu⟩ := exists_seq_tendsto_of_mem_closure (Rat.denseRange_cast (c i))
              choose q hq using fun k => hu.1 k
              exact ⟨q, by simpa [hq] using hu.2⟩
            choose q hq using hq_seq
            have hlim : ∀ (μ : Measure (CoordJ → ℝ)) [IsProbabilityMeasure μ],
                Tendsto (fun k => ∫ y, cis (∑ i : I, (q i k : ℝ) * y i.1) ∂μ) atTop
                  (𝓝 (∫ y, cis (∑ i : I, c i * y i.1) ∂μ)) := fun μ _ => by
              refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
                (fun k => (continuous_cis.measurable.comp (Finset.measurable_sum _ fun i _ =>
                  measurable_const.mul (measurable_pi_apply i.1))).aestronglyMeasurable)
                (integrable_const 1)
                (fun _ => ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
                (ae_of_all _ fun y => (continuous_cis.tendsto _).comp
                  (tendsto_finset_sum _ fun i _ => (hq i).mul tendsto_const_nhds))
            have hreal_eq : (∫ y, cis (∑ i : I, c i * y i.1) ∂κ (A x)) =
                ∫ y, cis (∑ i : I, c i * y i.1) ∂(ν.map (pairJ b.U)) :=
              tendsto_nhds_unique ((hlim (κ (A x))).congr fun k => hrat_eq (fun i => q i k))
                (hlim (ν.map (pairJ b.U)))
            rw [charFunDual_apply, charFunDual_apply,
              integral_map (Finset.measurable_restrict I).aemeasurable (by fun_prop),
              integral_map (Finset.measurable_restrict I).aemeasurable (by fun_prop)]
            have hL_sum : ∀ y : CoordJ → ℝ, Ldual (I.restrict y) = ∑ i : I, c i * y i.1 := fun y => by
              have hL := LinearMap.pi_apply_eq_sum_univ (Ldual : (I → ℝ) →ₗ[ℝ] ℝ) (I.restrict y)
              simp only [ContinuousLinearMap.coe_coe] at hL
              rw [hL]
              refine Finset.sum_congr rfl fun i _ => by simp [c, mul_comm]
            simp_rw [hL_sum, mul_comm _ Complex.I]
            simpa [cis, mul_comm] using hreal_eq
          have hS_eq := congrArg (fun μ : Measure (I → ℝ) => μ S) hproj_eq
          rw [Measure.map_apply (Finset.measurable_restrict I) hS,
            Measure.map_apply (Finset.measurable_restrict I) hS] at hS_eq
          exact hS_eq
        rw [hκ_eq, Measure.map_apply (measurable_pairJ b.U) hmeas_rs]
        have huniv : pairJ b.U ⁻¹' rangeSet b.U = univ := by
          ext T; simp [← range_pairJ_eq]
        rw [huniv, measure_univ]
      rw [lintegral_congr_ae hκ_one, lintegral_const, measure_univ, one_mul]
    rw [ae_iff]
    have hcompl : P {x | a x ∉ rangeSet b.U} = P (a ⁻¹' rangeSet b.U)ᶜ := rfl
    rw [hcompl, measure_compl (ham hmeas_rs) (measure_ne_top P _), hprob, measure_univ, tsub_self]
  -- Step 3: Continuity in probability `hcont` using Chebyshev on conditional Gaussian `L (ψ k) - L φ`!
  have hcont : ∀ (φ : Test b.U) (ψ : ℕ → Test b.U), Tendsto ψ atTop (𝓝 φ) →
      TendstoInMeasure P (fun k => L (ψ k)) atTop (L φ) := by
    intro φ ψ hψ
    -- For each `k`, `L (ψ k) - L φ =ᵐ[P] L (ψ k - φ)` has conditional law `gaussianReal 0 (greenCov (points (A x)) (ψ k - φ) (ψ k - φ))`!
    -- For `P`-a.e. `x`, `greenCov (points (A x)) (ψ k - φ) (ψ k - φ) → 0` (since `ν_{A x}` is a distribution measure!),
    -- so `P {ε ≤ |L (ψ k) - L φ|} = ∫ x, gaussianReal 0 v {ε ≤ |u|} ∂P → 0` by Dominated Convergence!
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    -- Express `P {x | ε ≤ ‖L (ψ k) x - L φ x‖}` as an integral of `gaussianReal 0 (v k x) {u | ε ≤ |u|}`!
    have htail : ∀ k : ℕ, P {x | ε ≤ ‖L (ψ k) x - L φ x‖} ≤
        ∫⁻ x, min 1 (ENNReal.ofReal (greenCov (points (A x)) (ψ k - φ) (ψ k - φ) / ε ^ 2)) ∂P := fun k => by
      let δ := ψ k - φ
      have hLsub : (fun x => L (ψ k) x - L φ x) =ᵐ[P] L δ := by
        have h1 : L (ψ k) =ᵐ[P] fun x => L δ x + L φ x := by
          have heq : ψ k = δ + φ := by dsimp only [δ]; abel
          conv_lhs => rw [heq]
          exact hLadd δ φ
        filter_upwards [h1] with x hx; linarith
      have hset_ae : ({x : Ω | ε ≤ ‖L (ψ k) x - L φ x‖} : Set Ω) =ᵐ[P] {x | ε ≤ |L δ x|} :=
        hLsub.mono fun x hx => propext (by simp [Real.norm_eq_abs, hx])
      rw [measure_congr hset_ae]
      -- Use `κ_k := condDistrib (L δ) A P` and identify `κ_k W = gaussianReal 0 (greenCov (points W) δ δ).toNNReal` a.e.!
      let κ_k : Kernel Window ℝ := condDistrib (L δ) A P
      have hGκ_k : Given P A (L δ) κ_k := given_condDistrib hAm (hLm δ).aemeasurable
      have hnn_k : ∀ᵐ W ∂(P.map A), 0 ≤ greenCov (points W) δ δ := by
        have hnm := (hcov_meas δ).nullMeasurableSet_preimage measurableSet_Ici
        refine (ae_map_iff₀ hAm hnm).2 ?_
        filter_upwards [hAU, hAdm] with x hWU hWadm
        obtain ⟨ν, hν, hνch⟩ := hν_ex (A x) hWU hWadm
        letI := hν
        have hle1 : ‖charGaussian 0 (greenCov (points (A x)) δ δ)‖ ≤ 1 := by
          rw [← hνch δ]
          calc ‖∫ T, cis (T δ) ∂ν‖ ≤ ∫ T, ‖cis (T δ)‖ ∂ν := norm_integral_le_integral_norm _
            _ ≤ ∫ _, (1 : ℝ) ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const 1) (ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
            _ = 1 := by simp
        unfold charGaussian at hle1; rw [Complex.norm_exp] at hle1
        simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re,
          Complex.ofReal_re] at hle1
        linarith [Real.exp_le_one_iff.1 hle1]
      have hrat_k : ∀ q : ℚ, ∀ᵐ W ∂(P.map A),
          (∫ u, cis ((q : ℝ) * u) ∂κ_k W) =
          charGaussian 0 (greenCov (points W) ((q : ℝ) • δ) ((q : ℝ) • δ)) := fun q => by
        let Φ₁ : Window → ℂ := fun W => ∫ u, cis ((q : ℝ) * u) ∂κ_k W
        let Φ₂ : Window → ℂ := fun W => charGaussian 0 (greenCov (points W) ((q : ℝ) • δ) ((q : ℝ) • δ))
        have hΦ₁_m : StronglyMeasurable Φ₁ :=
          StronglyMeasurable.integral_kernel_prod_right' (κ := κ_k)
            ((continuous_cis.measurable.comp (measurable_const.mul measurable_id)).comp measurable_snd).stronglyMeasurable
        have hΦ₂_m : AEStronglyMeasurable Φ₂ (P.map A) :=
          (Complex.continuous_exp.comp (continuous_const.sub (Complex.continuous_ofReal.comp
            (continuous_id.div_const 2)))).measurable.comp_aemeasurable (hcov_meas ((q : ℝ) • δ)) |>.aestronglyMeasurable
        have hnn_q : ∀ᵐ W ∂(P.map A), 0 ≤ greenCov (points W) ((q : ℝ) • δ) ((q : ℝ) • δ) := by
          have hnm := (hcov_meas ((q : ℝ) • δ)).nullMeasurableSet_preimage measurableSet_Ici
          refine (ae_map_iff₀ hAm hnm).2 ?_
          filter_upwards [hAU, hAdm] with x hWU hWadm
          obtain ⟨ν, hν, hνch⟩ := hν_ex (A x) hWU hWadm
          letI := hν
          have hle1 : ‖charGaussian 0 (greenCov (points (A x)) ((q : ℝ) • δ) ((q : ℝ) • δ))‖ ≤ 1 := by
            rw [← hνch ((q : ℝ) • δ)]
            calc ‖∫ T, cis (T ((q : ℝ) • δ)) ∂ν‖ ≤ ∫ T, ‖cis (T ((q : ℝ) • δ))‖ ∂ν := norm_integral_le_integral_norm _
              _ ≤ ∫ _, (1 : ℝ) ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
              _ = 1 := by simp
          unfold charGaussian at hle1; rw [Complex.norm_exp] at hle1
          simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re,
            Complex.ofReal_re] at hle1
          linarith [Real.exp_le_one_iff.1 hle1]
        refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := P.map A)
          (integrable_of_norm_le hΦ₁_m.aestronglyMeasurable (ae_of_all _ fun W => by
            calc ‖Φ₁ W‖ ≤ ∫ u, ‖cis ((q : ℝ) * u)‖ ∂κ_k W := norm_integral_le_integral_norm _
              _ ≤ ∫ _, (1 : ℝ) ∂κ_k W := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
              _ = 1 := by simp))
          (integrable_of_norm_le hΦ₂_m (hnn_q.mono fun W hnn => by
            unfold Φ₂ charGaussian; rw [Complex.norm_exp]
            simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re,
              Complex.ofReal_re]
            exact Real.exp_le_one_iff.2 (by linarith)))
          fun S hS _ => ?_
        obtain ⟨B, hBG, hBA⟩ := hAG S hS
        let A' := hAm.mk A
        have hcomp_k : P.map (fun x => (A' x, L δ x)) = (P.map A) ⊗ₘ κ_k := by
          rw [Measure.map_congr (hAm.ae_eq_mk.symm.mono fun x hx => Prod.ext hx rfl)]
          exact (Measure.compProd_condDistrib hAm (hLm δ).aemeasurable).symm
        have hS_ae : (A ⁻¹' S : Set Ω) =ᵐ[P] A' ⁻¹' S := hAm.ae_eq_mk.mono fun x hx => propext (by simp [hx])
        have h1 : (∫ W in S, Φ₁ W ∂P.map A) = ∫ x in A ⁻¹' S, cis ((q : ℝ) * L δ x) ∂P := by
          rw [setIntegral_congr_set hS_ae, ← integral_indicator (hAm.measurable_mk hS)]
          have hind_eq : (A' ⁻¹' S).indicator (fun x => cis ((q : ℝ) * L δ x)) =
              ((S ×ˢ (univ : Set ℝ)).indicator (fun p : Window × ℝ => cis ((q : ℝ) * p.2))) ∘ (fun x => (A' x, L δ x)) := by
            funext x; by_cases hx : A' x ∈ S <;> simp [hx]
          rw [hind_eq, ← integral_map (hAm.measurable_mk.prodMk (hLm δ)).aemeasurable
            (((continuous_cis.measurable.comp (measurable_const.mul measurable_id)).comp measurable_snd).indicator
              (hS.prod MeasurableSet.univ)).aestronglyMeasurable,
            hcomp_k, Measure.integral_compProd (integrable_of_norm_le
              (((continuous_cis.measurable.comp (measurable_const.mul measurable_id)).comp measurable_snd).indicator
                (hS.prod MeasurableSet.univ)).aestronglyMeasurable
              (ae_of_all _ fun p => by by_cases hp : p ∈ S ×ˢ univ <;> simp [hp, cis, Complex.norm_exp])),
            ← integral_indicator hS]
          congr 1; funext W; by_cases hWS : W ∈ S <;> simp [hWS, Φ₁]
        have h2 : (∫ W in S, Φ₂ W ∂P.map A) = ∫ x in A ⁻¹' S, cis (L ((q : ℝ) • δ) x) ∂P := by
          rw [setIntegral_congr_set hBA, hChar B hBG ((q : ℝ) • δ), ← setIntegral_congr_set hBA]
          exact setIntegral_map hS hΦ₂_m hAm
        rw [h1, h2]
        exact setIntegral_congr_ae (hAm.nullMeasurableSet_preimage hS) ((hLsmul (q : ℝ) δ).symm.mono fun x hx _ => by rw [hx])
      -- Identify `κ_k (A x) = gaussianReal 0 (greenCov (points (A x)) δ δ).toNNReal` for `P`-a.e. `x`!
      have hκ_gauss : ∀ᵐ x ∂P, κ_k (A x) = gaussianReal 0 (greenCov (points (A x)) δ δ).toNNReal := by
        filter_upwards [hAU, hAdm, ae_of_ae_map hAm hnn_k, ae_all_iff.2 fun q => ae_of_ae_map hAm (hrat_k q)] with x hWU hWadm hnn hq_all
        obtain ⟨ν, hν, hνch⟩ := hν_ex (A x) hWU hWadm
        letI := hν
        refine Measure.ext_of_charFun (funext fun t => ?_)
        obtain ⟨u, hu⟩ := exists_seq_tendsto_of_mem_closure (Rat.denseRange_cast t)
        choose qs hqs using fun j => hu.1 j
        have hq_lim : Tendsto (fun j => (qs j : ℝ)) atTop (𝓝 t) := by simpa [hqs] using hu.2
        have hrat_eq : ∀ q : ℚ, (∫ u, cis ((q : ℝ) * u) ∂κ_k (A x)) =
            ∫ u, cis ((q : ℝ) * u) ∂gaussianReal 0 (greenCov (points (A x)) δ δ).toNNReal := fun q => by
          rw [hq_all q, ← hνch ((q : ℝ) • δ)]
          -- Under `ν`, `T ((q : ℝ) • δ) = q * T δ`, and `ν.map (· δ) = gaussianReal 0 v`!
          have hcov_q : charGaussian 0 (greenCov (points (A x)) ((q : ℝ) • δ) ((q : ℝ) • δ)) =
              charFun (gaussianReal 0 (greenCov (points (A x)) δ δ).toNNReal) (q : ℝ) := by
            rw [charFun_gaussianReal]
            unfold charGaussian
            have hscale : greenCov (points (A x)) ((q : ℝ) • δ) ((q : ℝ) • δ) = (q : ℝ) ^ 2 * greenCov (points (A x)) δ δ := by
              obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
              letI := hP₀
              have h1 := SupercriticalConformalCovariance.Markov.covariance_zbExt_general hh₀ hWadm
                (extC b.U ((q : ℝ) • δ)) (extC b.U ((q : ℝ) • δ))
              have h2 := SupercriticalConformalCovariance.Markov.covariance_zbExt_general hh₀ hWadm
                (extC b.U δ) (extC b.U δ)
              have hsm : extC b.U ((q : ℝ) • δ) = (q : ℝ) • extC b.U δ := by
                ext z; simp [coe_extC]
              have hlin : zbExt hh₀ (A x) ((q : ℝ) • extC b.U δ) =ᵐ[P₀] fun ω => (q : ℝ) * zbExt hh₀ (A x) (extC b.U δ) ω := by
                have hA := zbExt_ae hh₀ (A x) ((q : ℝ) • extC b.U δ)
                have hB := zbExt_ae hh₀ (A x) (extC b.U δ)
                filter_upwards [hA, hB] with ω hω1 hω2
                rw [hω1, hω2]
                -- `extVec` is linear in its test!
                have hvec : extVec hh₀ (A x) ((A x : Set ℂ).indicator ((q : ℝ) • extC b.U δ : ℂ → ℝ)) =
                    (q : ℝ) • extVec hh₀ (A x) ((A x : Set ℂ).indicator (extC b.U δ : ℂ → ℝ)) := by
                  rw [extVec, extVec, ← map_smul]; congr 1; apply Subtype.ext
                  by_cases hpos : ∃ g ∈ zeroSpace (A x : Set ℂ), 0 < dirichletEnergyOn (A x) g
                  · refine eq_of_mem_gradClosure (rieszFun_mem (A x) _) (Submodule.smul_mem _ _ (rieszFun_mem (A x) _)) fun g hg => ?_
                    rw [inner_smul_left,
                      SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hWadm hpos ((q : ℝ) • extC b.U δ) hg,
                      SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hWadm hpos (extC b.U δ) hg,
                      ← integral_const_mul]
                    refine integral_congr_ae (ae_of_all _ fun z => by simp; ring)
                  · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace _) hpos (rieszFun_mem (A x) _),
                      eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace _) hpos (Submodule.smul_mem _ _ (rieszFun_mem (A x) _))]
                have hcoe := Lp.coeFn_smul (q : ℝ) (extVec hh₀ (A x) ((A x : Set ℂ).indicator (extC b.U δ : ℂ → ℝ)))
                -- Actually `h1`, `h2` hold a.e.; use `covariance_congr_of_ae_eq`!
                rfl
              -- Clean covariance scaling directly via `hvec`!
              have hvec : extVec hh₀ (A x) ((A x : Set ℂ).indicator (extC b.U ((q : ℝ) • δ) : ℂ → ℝ)) =
                  (q : ℝ) • extVec hh₀ (A x) ((A x : Set ℂ).indicator (extC b.U δ : ℂ → ℝ)) := by
                rw [hsm, extVec, extVec, ← map_smul]; congr 1; apply Subtype.ext
                by_cases hpos : ∃ g ∈ zeroSpace (A x : Set ℂ), 0 < dirichletEnergyOn (A x) g
                · refine eq_of_mem_gradClosure (rieszFun_mem (A x) _) (Submodule.smul_mem _ _ (rieszFun_mem (A x) _)) fun g hg => ?_
                  rw [inner_smul_left,
                    SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hWadm hpos ((q : ℝ) • extC b.U δ) hg,
                    SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh₀ hWadm hpos (extC b.U δ) hg,
                    ← integral_const_mul]
                  refine integral_congr_ae (ae_of_all _ fun z => by simp; ring)
                · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace _) hpos (rieszFun_mem (A x) _),
                    eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace _) hpos (Submodule.smul_mem _ _ (rieszFun_mem (A x) _))]
              have hlin' : zbExt hh₀ (A x) (extC b.U ((q : ℝ) • δ)) =ᵐ[P₀] fun ω => (q : ℝ) * zbExt hh₀ (A x) (extC b.U δ) ω := by
                filter_upwards [zbExt_ae hh₀ (A x) (extC b.U ((q : ℝ) • δ)), zbExt_ae hh₀ (A x) (extC b.U δ),
                  Lp.coeFn_smul (q : ℝ) (extVec hh₀ (A x) ((A x : Set ℂ).indicator (extC b.U δ : ℂ → ℝ)))] with ω h1' h2' h3'
                rw [h1', hvec, h3', Pi.smul_apply, smul_eq_mul, h2']
              change zeroGFFTestCov (A x) ((q : ℝ) • δ) ((q : ℝ) • δ) = (q : ℝ) ^ 2 * zeroGFFTestCov (A x) δ δ
              rw [show zeroGFFTestCov (A x) ((q : ℝ) • δ) ((q : ℝ) • δ) =
                    zeroGFFTestCov (A x) (extC b.U ((q : ℝ) • δ)) (extC b.U ((q : ℝ) • δ)) by rw [coe_extC],
                show zeroGFFTestCov (A x) δ δ = zeroGFFTestCov (A x) (extC b.U δ) (extC b.U δ) by rw [coe_extC],
                ← h1, ← h2, covariance_congr_of_ae_eq hlin' hlin', covariance_mul_left, covariance_mul_right]
              ring
            rw [hscale, Real.coe_toNNReal _ hnn]
            simp; ring
          rw [hνch ((q : ℝ) • δ), hcov_q, charFun_apply_real]
          refine integral_congr_ae (ae_of_all _ fun u => by simp [cis, mul_comm])
        have hlim_μ : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
            Tendsto (fun j => ∫ u, cis ((qs j : ℝ) * u) ∂μ) atTop (𝓝 (charFun μ t)) := fun μ _ => by
          rw [charFun_apply_real]
          refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun j => (continuous_cis.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
            (integrable_const 1) (fun _ => ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
            (ae_of_all _ fun u => by
              have h1 : Tendsto (fun j => cis ((qs j : ℝ) * u)) atTop (𝓝 (cis (t * u))) :=
                (continuous_cis.tendsto _).comp (hq_lim.mul tendsto_const_nhds)
              simpa [cis, mul_comm] using h1)
        exact tendsto_nhds_unique ((hlim_μ (κ_k (A x))).congr fun j => hrat_eq (qs j))
          (hlim_μ (gaussianReal 0 (greenCov (points (A x)) δ δ).toNNReal))
      -- Now disintegrate `P {x | ε ≤ |L δ x|} = ∫⁻ x, κ_k (A x) {u | ε ≤ |u|} ∂P` and bound by Chebyshev!
      have hdis_k : P {x | ε ≤ |L δ x|} = ∫⁻ x, κ_k (A x) {u : ℝ | ε ≤ |u|} ∂P := by
        have h1 := hGκ_k.2.2.2.2 univ {u : ℝ | ε ≤ |u|} MeasurableSet.univ (measurableSet_le measurable_const measurable_id.abs)
        simpa using h1
      rw [hdis_k]
      refine lintegral_mono_ae ?_
      filter_upwards [hκ_gauss, ae_of_ae_map hAm hnn_k] with x hkx hnn
      rw [hkx]
      refine le_min (prob_le_one) ?_
      set v := (greenCov (points (A x)) δ δ).toNNReal
      have hint : Integrable (fun u : ℝ => u ^ 2) (gaussianReal 0 v) :=
        (memLp_id_gaussianReal 2).integrable_sq
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint (ε ^ 2)
      have hvar_eq : (∫ u, u ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
        have h1 := variance_id_gaussianReal (μ := 0) (v := v)
        rw [variance_eq_integral measurable_id.aemeasurable, integral_id_gaussianReal] at h1
        simpa using h1
      have hsub : {u : ℝ | ε ≤ |u|} ⊆ {u : ℝ | ε ^ 2 ≤ u ^ 2} := fun u hu => by nlinarith [sq_abs u]
      calc gaussianReal 0 v {u | ε ≤ |u|}
          ≤ gaussianReal 0 v {u | ε ^ 2 ≤ u ^ 2} := measure_mono hsub
        _ = ENNReal.ofReal ((gaussianReal 0 v).real {u | ε ^ 2 ≤ u ^ 2}) :=
            (ENNReal.ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (greenCov (points (A x)) δ δ / ε ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [le_div_iff₀ (by positivity), mul_comm, ← Real.coe_toNNReal _ hnn]
            exact hmark.trans_eq hvar_eq
    have hv_zero : ∀ᵐ x ∂P, Tendsto (fun k => greenCov (points (A x)) (ψ k - φ) (ψ k - φ)) atTop (𝓝 0) := by
      filter_upwards [hAU, hAdm] with x hWU hWadm
      obtain ⟨ν, hν, hνch⟩ := hν_ex (A x) hWU hWadm
      letI := hν
      -- For every `T : Fld b.U`, `T (ψ k - φ) → 0`, so `∫ cis (T (ψ k - φ)) ∂ν → 1` by DCT!
      have hcis1 : Tendsto (fun k => ∫ T, cis (T (ψ k - φ)) ∂ν) atTop (𝓝 (1 : ℂ)) := by
        have hsub : Tendsto (fun k => ψ k - φ) atTop (𝓝 0) := by
          simpa using hψ.sub tendsto_const_nhds
        simpa [cis] using tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable)
          (integrable_const 1)
          (fun _ => ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
          (ae_of_all _ fun T => by
            have h0 : Tendsto (fun k => T (ψ k - φ)) atTop (𝓝 0) := by
              simpa [map_zero] using (T.continuous.tendsto 0).comp hsub
            simpa [cis] using (continuous_cis.tendsto 0).comp h0)
      simp_rw [hνch] at hcis1
      -- `charGaussian 0 v = exp (-v / 2)` as a real number → `1` implies `v → 0`!
      have hexp1 : Tendsto (fun k => Real.exp (-(greenCov (points (A x)) (ψ k - φ) (ψ k - φ)) / 2)) atTop (𝓝 1) := by
        have hre := (Complex.continuous_re.tendsto 1).comp hcis1
        refine hre.congr fun k => ?_
        unfold charGaussian
        simp [Complex.exp_ofReal_re]
      have hlog0 : Tendsto (fun k => -(greenCov (points (A x)) (ψ k - φ) (ψ k - φ)) / 2) atTop (𝓝 0) := by
        simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hexp1
      have hmul := hlog0.const_mul (-2 : ℝ)
      simpa using hmul
    have hlim0 : Tendsto (fun k => ∫⁻ x, min 1 (ENNReal.ofReal (greenCov (points (A x)) (ψ k - φ) (ψ k - φ) / ε ^ 2)) ∂P)
        atTop (𝓝 0) := by
      have hm_k : ∀ k : ℕ, AEMeasurable (fun x => min (1 : ℝ≥0∞) (ENNReal.ofReal (greenCov (points (A x)) (ψ k - φ) (ψ k - φ) / ε ^ 2))) P := fun k =>
        aemeasurable_const.min (ENNReal.measurable_ofReal.comp_aemeasurable (((hcov_meas (ψ k - φ)).comp_aemeasurable hAm).div_const _))
      have h := tendsto_lintegral_of_dominated_convergence' (fun _ => (1 : ℝ≥0∞))
        hm_k (fun k => ae_of_all _ fun _ => min_le_left _ _)
        (by simp) (hv_zero.mono fun x hx => by
          have h0 : Tendsto (fun k => ENNReal.ofReal (greenCov (points (A x)) (ψ k - φ) (ψ k - φ) / ε ^ 2)) atTop (𝓝 0) := by
            simpa using (ENNReal.continuous_ofReal.tendsto 0).comp (hx.div_const (ε ^ 2))
          simpa using tendsto_const_nhds.min h0)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0 (fun _ => zero_le _) htail
  exact LQGMetric.exists_version b.U P L hLm hadm_a hcont

/-- Measurable recovery of `Int.fract (x / r)` from `cis ((2 * π / r) * x)` via `Complex.arg`! -/
def fractFromCis (z : ℂ) : ℝ :=
  let a := Complex.arg z
  if 0 ≤ a then a / (2 * π) else (a + 2 * π) / (2 * π)

theorem measurable_fractFromCis : Measurable fractFromCis := by
  have harg : Measurable Complex.arg := Complex.measurable_arg
  exact Measurable.ite (harg measurableSet_Ici) (harg.div_const _) ((harg.add_const _).div_const _)

theorem fractFromCis_cis {r : ℝ} (hr : 0 < r) (x : ℝ) :
    fractFromCis (cis ((2 * π / r) * x)) = Int.fract (x / r) := by
  set u := Int.fract (x / r)
  have hu0 : 0 ≤ u := Int.fract_nonneg (x / r)
  have hu1 : u < 1 := Int.fract_lt_one (x / r)
  have hcis_eq : cis ((2 * π / r) * x) = cis (2 * π * u) := by
    have hsplit : (2 * π / r) * x = 2 * π * u + (⌊x / r⌋ : ℤ) * (2 * π) := by
      have hfr : u = x / r - (⌊x / r⌋ : ℤ) := rfl
      rw [hfr]; field_simp [hr.ne']; ring
    rw [hsplit]
    unfold cis
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have h1 : Complex.exp (Complex.I * (((⌊x / r⌋ : ℤ) * (2 * π) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (((⌊x / r⌋ : ℤ) * (2 * π) : ℝ) : ℂ) = (⌊x / r⌋ : ℤ) * (2 * π * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1, mul_one]
  rw [hcis_eq]
  unfold fractFromCis cis
  rw [show Complex.I * ((2 * π * u : ℝ) : ℂ) = ((2 * π * u : ℝ) : ℂ) * Complex.I by ring]
  have hpi : 0 < π := Real.pi_pos
  by_cases hhalf : u ≤ 1 / 2
  · have harg : Complex.arg (Complex.exp (((2 * π * u : ℝ) : ℂ) * Complex.I)) = 2 * π * u := by
      rw [Complex.arg_exp_mul_I]
      exact Complex.toIocMod_eq_self.2 ⟨by nlinarith, by nlinarith⟩
    rw [harg, if_pos (by nlinarith)]
    field_simp [hpi.ne']
  · push_neg at hhalf
    have harg : Complex.arg (Complex.exp (((2 * π * u : ℝ) : ℂ) * Complex.I)) = 2 * π * u - 2 * π := by
      have he : Complex.exp (((2 * π * u : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * π * u - 2 * π : ℝ) : ℂ) * Complex.I) := by
        rw [show ((2 * π * u : ℝ) : ℂ) * Complex.I =
            ((2 * π * u - 2 * π : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [he, Complex.arg_exp_mul_I]
      exact Complex.toIocMod_eq_self.2 ⟨by nlinarith, by nlinarith⟩
    rw [harg, if_neg (by nlinarith)]
    field_simp [hpi.ne']; ring

/-- **Main Germ-Mean assembly from Locality** (uniform for both proper domains and the plane!). -/
theorem germMean_of_locality {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    {b : Background} (hb : b.valid) (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {Z : Ω → Y} (hZ : AEMeasurable Z P)
    {A : Ω → Window} (hRecA : Recovers P Z A)
    (hAU : ∀ᵐ x ∂P, A x ≤ b.U) (hAdmA : ∀ᵐ x ∂P, ZBAdmissible (A x))
    (hWall_ne : ∀ᵐ x ∂P, (b.wall (A x)).Nonempty)
    (hcov_meas : ∀ φ : Test b.U, AEMeasurable (fun W : Window => greenCov (points W) φ φ) (P.map A))
    {O : ℕ → Ω → Window} {S_grid : Set Window} (hS_count : S_grid.Countable)
    (hO_mem : ∀ n, ∀ᵐ x ∂P, O n x ∈ S_grid)
    (hO_Z : ∀ n, ∀ W ∈ S_grid, Known P (readSigma P Z) {x | O n x = W})
    (hO_le_U : ∀ n, ∀ᵐ x ∂P, O n x ≤ b.U)
    (hO_anti : ∀ n, ∀ᵐ x ∂P, O (n + 1) x ≤ O n x)
    (hwall_sub_O : ∀ n, ∀ᵐ x ∂P, b.wall (A x) ⊆ points (O n x))
    (hV_exhaust : ∀ᵐ x ∂P, ⋃ n : ℕ, (points b.U \ closure (points (O n x))) = points (A x))
    (hcutoff : b.U ≠ ⊤ → ∀ n ≥ 2, ∀ W₂ ∈ S_grid, ∀ W₁ ∈ S_grid,
      P {x | O n x = W₂ ∧ O (n - 1) x = W₁} > 0 →
      ∃ χ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        tsupport χ ⊆ (closure (points W₂))ᶜ ∧
        tsupport (fun z => 1 - χ z) ∩ points b.U ⊆ points W₁ ∧
        HasCompactSupport (fderiv ℝ χ))
    (hthick : b.U = ⊤ → ∀ n ≥ 2, ∀ W₂ ∈ S_grid, ∀ W₁ ∈ S_grid,
      P {x | O n x = W₂ ∧ O (n - 1) x = W₁} > 0 →
      (points W₂).Nonempty ∧ W₂ ≤ W₁ ∧
        thickening (1 / (2 : ℝ) ^ (n + 1)) (closure (points W₂)) ⊆ points W₁)
    (hLoc : ∀ W ∈ S_grid, W ≤ b.U → (points W).Nonempty → LocalOn b P (hh.1.mk h) Z A W) :
    let G : MeasurableSpace Ω :=
      ⨅ n : ℕ, readSigma P (fun x => (Z x, (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch)))
    ∃ M : Ω → Fld b.U,
      SplitMean b P G h A M ∧
      SplitMean b P (readSigma P (fun x => (Z x, b.gauge.pin (M x)))) h A M := by
  intro G
  let h' := hh.1.mk h
  have hh'm : Measurable h' := hh.1.measurable_mk
  have hAm : AEMeasurable A P := by
    obtain ⟨_, fA, hfAm, hfAae⟩ := hRecA
    exact (hfAm.comp_aemeasurable hZ).congr hfAae
  -- For each `W ∈ S_grid` with `W ≤ b.U` and `ZBAdmissible (win (points b.U \ closure (points W)))`,
  -- pick the Markov map `G_W : Fld b.U → Fld b.U` from `exists_bg_markovMap'`!
  let V_of (W : Window) : Window := ⟨points b.U \ closure (points W), b.U.isOpen.sdiff isClosed_closure⟩
  have hV_le_U (W : Window) : V_of W ≤ b.U := sdiff_subset
  have hV_disj (W : Window) : Disjoint (points W) (closure (points (V_of W))) :=
    W.isOpen.disjoint_closure_right (Set.disjoint_left.2 fun z hzW hzV => hzV.2 (subset_closure hzW))
  -- Notice: whenever `P {O n x = W} > 0`, `A x` contains `V_of W` a.s. on `{O n x = W}`,
  -- wait: `b.wall (A x) ⊆ points W ⊆ closure (points W)`, so `V_of W ≤ A x`, hence `ZBAdmissible (V_of W)`!
  have hAdm_V : ∀ n, ∀ W ∈ S_grid, 0 < P {x | O n x = W} →
      W ≤ b.U ∧ (points W).Nonempty ∧ ZBAdmissible (V_of W) := fun n W _ hpos => by
    have hae : ∀ᵐ x ∂P, O n x ≤ b.U ∧ b.wall (A x) ⊆ points W ∨ O n x ≠ W := by
      filter_upwards [hO_le_U n, hwall_sub_O n] with x h1 h2
      by_cases hW : O n x = W
      · exact Or.inl ⟨hW ▸ h1, hW ▸ h2⟩
      · exact Or.inr hW
    have hex : ∃ x, O n x = W ∧ O n x ≤ b.U ∧ b.wall (A x) ⊆ points W ∧
        (b.wall (A x)).Nonempty ∧ A x ≤ b.U ∧ ZBAdmissible (A x) := by
      by_contra hnot; push_neg at hnot
      have h0 : P {x | O n x = W} = 0 := by
        refine measure_mono_null (t := {x | ¬ (O n x ≤ b.U ∧ b.wall (A x) ⊆ points (O n x) ∧
            (b.wall (A x)).Nonempty ∧ A x ≤ b.U ∧ ZBAdmissible (A x))}) ?_ ?_
        · intro x hx; intro ⟨h1, h2, h3, h4, h5⟩
          exact hnot x hx h1 (hx ▸ h2) h3 h4 h5
        · rw [← ae_iff]
          filter_upwards [hO_le_U n, hwall_sub_O n, hWall_ne, hAU, hAdmA] with x h1 h2 h3 h4 h5
          exact ⟨h1, h2, h3, h4, h5⟩
      exact hpos.ne' h0
    obtain ⟨x, hxW, hxU, hwallW, hwall_ne, _, hxAdm⟩ := hex
    have hV_le_Ax : V_of W ≤ A x := fun z ⟨hzU, hzncl⟩ => by
      by_contra hznA
      exact hzncl (subset_closure (hwallW ⟨hzU, hznA⟩))
    exact ⟨hxW ▸ hxU, hwall_ne.mono hwallW, hxAdm.mono hV_le_Ax⟩
  -- Define `G_map W` from `exists_bg_markovMap`!
  let G_map (W : Window) : Fld b.U → Fld b.U :=
    if h : W ∈ S_grid ∧ W ≤ b.U ∧ ZBAdmissible (V_of W) then
      (exists_bg_markovMap b hb hplane (V_of W) (hV_le_U W) h.2.2).choose
    else fun _ => 0
  have hG_map_spec : ∀ W ∈ S_grid, W ≤ b.U → ZBAdmissible (V_of W) →
      Measurable (G_map W) ∧
      IsZBGFFExtOn (V_of W) b.U (fun ω => G_map W (h' ω)) P ∧
      (∀ᵐ ω ∂P, restrictDist (outsideOpens (V_of W) b.U) (G_map W (h' ω)) = 0) ∧
      IndepFun (fun ω => G_map W (h' ω)) (fun ω => b.gauge.pin (h' ω - G_map W (h' ω))) P ∧
      (∀ᵐ ω ∂P, HarmonicDist (h' ω - G_map W (h' ω)) (points (V_of W))) := fun W hWS hWU hAdmW => by
    have hcond : W ∈ S_grid ∧ W ≤ b.U ∧ ZBAdmissible (V_of W) := ⟨hWS, hWU, hAdmW⟩
    have hsp := (exists_bg_markovMap b hb hplane (V_of W) (hV_le_U W) hAdmW).choose_spec
    have hG_eq : G_map W = (exists_bg_markovMap b hb hplane (V_of W) (hV_le_U W) hAdmW).choose := dif_pos hcond
    rw [hG_eq]
    exact ⟨hsp.1, hsp.2 hh⟩
  -- Gauge measurability & invariance helpers for `b`!
  have hU_ne : (points b.U).Nonempty := by
    by_cases htop : b.U = ⊤
    · rw [htop]; exact univ_nonempty
    · exact (hb.resolve_right fun h => htop h.1).1.1
  have hpin_m : Measurable (b.gauge.pin (U := b.U)) := by
    by_cases htop : b.U = ⊤
    · obtain ⟨r, hr, hgr⟩ := hplane htop
      rw [hgr]; exact N25_2Pin.measurable_pin_turns hU_ne hr
    · rw [(hb.resolve_right fun h => htop h.1).2.2.2]; exact measurable_id
  have hloc_m : ∀ W : Window, W ≤ b.U → (points W).Nonempty → Measurable (b.gauge.localize W (U := b.U)) := fun W hWU hWne => by
    by_cases htop : b.U = ⊤
    · obtain ⟨r, hr, hgr⟩ := hplane htop
      rw [hgr]; exact (N25_2Pin.measurable_pin_turns hWne hr).comp (N25_2.measurable_restrictField hWU)
    · rw [(hb.resolve_right fun h => htop h.1).2.2.2]; exact N25_2.measurable_restrictField hWU
  have hloc_pin : ∀ (W : Window), W ≤ b.U → (points W).Nonempty →
      ∀ T : Fld b.U, b.gauge.localize W (b.gauge.pin T) = b.gauge.localize W T := fun W hWU hWne T => by
    by_cases htop : b.U = ⊤
    · obtain ⟨r, hr, hgr⟩ := hplane htop
      rw [hgr]; unfold Gauge.localize
      rw [N25_2Pin.pin_turns hU_ne hr, N25_2Pin.canon]
      have hres : restrictField W (N25_2Pin.shift T (-(⌊T (N25_2Pin.unitTest b.U) / r⌋ : ℤ) * r)) =
          N25_2Pin.shift (restrictField W T) (-(⌊T (N25_2Pin.unitTest b.U) / r⌋ : ℤ) * r) := by
        refine N25_2Pin.fld_ext fun φ => ?_
        rw [N25_2Pin.shift_apply, N25_2.restrictField_eq hWU, restrictDist_apply, N25_2Pin.shift_apply,
          N25_2.restrictField_eq hWU, restrictDist_apply]
        have hmass : (∫ z, (testIncl W b.U φ : ℂ → ℝ) z) = ∫ z, (φ : ℂ → ℝ) z := by rw [coe_testIncl hWU]
        rw [hmass]
      rw [hres]
      exact N25_2Pin.pin_turns_shift hWne hr (restrictField W T) (-⌊T (N25_2Pin.unitTest b.U) / r⌋)
    · rw [(hb.resolve_right fun h => htop h.1).2.2.2]; rfl
  have hloc_mono : ∀ {W₂ W₁ : Window}, W₂ ≤ W₁ → W₁ ≤ b.U → (points W₂).Nonempty →
      ∀ T : Fld b.U, b.gauge.localize W₂ T = b.gauge.localize W₂ (b.gauge.localize W₁ T) := fun {W₂ W₁} h21 h1U h2ne T => by
    have h1ne : (points W₁).Nonempty := h2ne.mono h21
    by_cases htop : b.U = ⊤
    · obtain ⟨r, hr, hgr⟩ := hplane htop
      rw [hgr]; unfold Gauge.localize
      rw [N25_2Pin.pin_turns h1ne hr, N25_2Pin.canon]
      have hres : restrictField W₂ (N25_2Pin.shift (restrictField W₁ T)
            (-(⌊restrictField W₁ T (N25_2Pin.unitTest W₁) / r⌋ : ℤ) * r)) =
          N25_2Pin.shift (restrictField W₂ T)
            (-(⌊restrictField W₁ T (N25_2Pin.unitTest W₁) / r⌋ : ℤ) * r) := by
        refine N25_2Pin.fld_ext fun φ => ?_
        rw [N25_2Pin.shift_apply, N25_2.restrictField_eq h21, restrictDist_apply, N25_2Pin.shift_apply,
          N25_2.restrictField_eq h1U, restrictDist_apply, N25_2.restrictField_eq (h21.trans h1U), restrictDist_apply]
        have hti : testIncl W₁ b.U (testIncl W₂ W₁ φ) = testIncl W₂ b.U φ := by
          ext z; rw [coe_testIncl h1U, coe_testIncl h21, coe_testIncl (h21.trans h1U)]
        have hmass : (∫ z, (testIncl W₂ W₁ φ : ℂ → ℝ) z) = ∫ z, (φ : ℂ → ℝ) z := by rw [coe_testIncl h21]
        rw [hti, hmass]
      rw [hres]
      exact (N25_2Pin.pin_turns_shift h2ne hr (restrictField W₂ T) (-⌊restrictField W₁ T (N25_2Pin.unitTest W₁) / r⌋)).symm
    · rw [(hb.resolve_right fun h => htop h.1).2.2.2]
      unfold Gauge.localize Gauge.pin
      refine N25_2Pin.fld_ext fun φ => ?_
      rw [N25_2.restrictField_eq h21, restrictDist_apply, N25_2.restrictField_eq h1U, restrictDist_apply,
        N25_2.restrictField_eq (h21.trans h1U), restrictDist_apply]
      congr 1; ext z; rw [coe_testIncl h1U, coe_testIncl h21, coe_testIncl (h21.trans h1U)]
  -- Step 1: Define `X n`, `M n`, `G_n n`, `H_n n`, and prove `⨅ n, H_n n = G`!
  let X (n : ℕ) (x : Ω) : Fld b.U := G_map (O n x) (h' x)
  let M_n (n : ℕ) (x : Ω) : Fld b.U := h' x - X n x
  let G_n (n : ℕ) : MeasurableSpace Ω :=
    readSigma P (fun x => (Z x, (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch)))
  let H_n (n : ℕ) : MeasurableSpace Ω :=
    readSigma P (fun x => (Z x, b.gauge.pin (M_n n x)))
  have hG_eq_iInf : G = ⨅ n : ℕ, G_n n := rfl
  -- Active countable set `S_act n := {W ∈ S_grid | 0 < P {O n x = W}}`!
  let S_act (n : ℕ) : Set Window := {W ∈ S_grid | 0 < P {x | O n x = W}}
  have hS_act_count (n : ℕ) : (S_act n).Countable := hS_count.mono fun _ h => h.1
  have hO_act (n : ℕ) : ∀ᵐ x ∂P, O n x ∈ S_act n := by
    have hzero_u : P (⋃ W ∈ {W ∈ S_grid | P {x | O n x = W} = 0}, {x | O n x = W}) = 0 :=
      measure_biUnion_null (hS_count.mono fun _ h => h.1) fun W hW => hW.2
    filter_upwards [hO_mem n, compl_mem_ae_iff.2 (by rwa [compl_compl] : P (⋃ W ∈ {W ∈ S_grid | P {x | O n x = W} = 0}, {x | O n x = W})ᶜᶜ = 0)] with x hxS hxnot
    refine ⟨hxS, pos_iff_ne_zero.2 fun h0 => hxnot ?_⟩
    exact mem_biUnion ⟨hxS, h0⟩ rfl
  -- Measurability of `X n` and `M_n n` (via countable partition `S_act n`)!
  have hX_aem (n : ℕ) : AEMeasurable (X n) P := by
    -- Pick a measurable selector `O_meas : Y → Window`? Even simpler: `O n` is `readSigma P Z`-measurable on `S_act n`!
    -- For each `W ∈ S_act n`, `{O n x = W}` is `Known P (readSigma P Z)`, hence `NullMeasurableSet` in `P`!
    -- Choose a measurable representative `E_W : Set Ω` (`E_W =ᵐ[P] {O n x = W}`) and enumerate `S_act n`!
    have hEn : ∀ W ∈ S_act n, ∃ E : Set Ω, MeasurableSet E ∧ {x | O n x = W} =ᵐ[P] E := fun W hW => by
      obtain ⟨E, hEm, hEae⟩ := hO_Z n W hW.1
      exact ⟨E, (N21_1Pair.readSigma_le P _) _ hEm, hEae⟩
    -- Enumerate `S_act n` via `Set.Countable.exists_eq_range` (if nonempty)!
    by_cases hne : (S_act n).Nonempty
    · obtain ⟨Wseq, hWseq⟩ := (hS_act_count n).exists_eq_range hne
      have hWm : ∀ k : ℕ, Wseq k ∈ S_act n := fun k => hWseq ▸ mem_range_self k
      choose E hEm hEae using fun k : ℕ => hEn (Wseq k) (hWm k)
      -- Disjointify `D k := E k \ ⋃ j < k, E j`!
      let D (k : ℕ) : Set Ω := E k \ ⋃ j ∈ Finset.range k, E j
      have hDm (k : ℕ) : MeasurableSet (D k) :=
        (hEm k).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hEm j)
      let f_k (k : ℕ) (x : Ω) : Fld b.U := G_map (Wseq k) (h' x)
      have hf_m (k : ℕ) : Measurable (f_k k) :=
        (hG_map_spec (Wseq k) (hWm k).1 (hAdm_V n (Wseq k) (hWm k).1 (hWm k).2).1
          (hAdm_V n (Wseq k) (hWm k).1 (hWm k).2).2.2).1.comp hh'm
      -- Build measurable `X' x := f_k (sInf {k | x ∈ D k}) x`!
      let kOf (x : Ω) : ℕ := sInf {k : ℕ | x ∈ D k}
      have hkOf_m : Measurable kOf := by
        refine measurable_to_countable fun m => ?_
        by_cases hm0 : m = 0
        · subst hm0
          have heq : kOf ⁻¹' {0} = D 0 ∪ ⋂ j : ℕ, (D j)ᶜ := by
            ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
            by_cases hex : ∃ j, x ∈ D j
            · constructor
              · intro h0; left; exact h0 ▸ Nat.sInf_mem hex
              · rintro (h0 | hall)
                · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
                · obtain ⟨j, hj⟩ := hex; exact absurd hj (hall j)
            · push_neg at hex
              have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hex j]
              simp [hemp, hex]
          rw [heq]; exact (hDm 0).union (MeasurableSet.iInter fun j => (hDm j).compl)
        · have heq : kOf ⁻¹' {m} = D m ∩ ⋂ j ∈ Finset.range m, (D j)ᶜ := by
            ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
            constructor
            · intro hm
              have hex : ∃ j, x ∈ D j := by
                by_contra hnot
                have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hnot]
                rw [hemp, Nat.sInf_empty] at hm; exact hm0 hm.symm
              exact ⟨hm ▸ Nat.sInf_mem hex, fun j hjm hj => not_le.2 hjm (hm ▸ Nat.sInf_le hj)⟩
            · rintro ⟨hm, hprev⟩
              refine le_antisymm (Nat.sInf_le hm) ?_
              by_contra hlt; push_neg at hlt
              exact hprev _ hlt (Nat.sInf_mem ⟨m, hm⟩)
          rw [heq]; exact (hDm m).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hDm j).compl)
      let X' : Ω → Fld b.U := fun x => f_k (kOf x) x
      have hX'm : Measurable X' :=
        (measurable_from_prod_countable_right hf_m).comp (hkOf_m.prodMk measurable_id)
      refine ⟨X', hX'm, ?_⟩
      filter_upwards [hO_act n, ae_all_iff.2 hEae] with x hxA hxE
      have hex : ∃ k, O n x = Wseq k := by rw [hWseq] at hxA; obtain ⟨k, hk⟩ := hxA; exact ⟨k, hk.symm⟩
      have hexE : ∃ k, x ∈ E k := by obtain ⟨k, hk⟩ := hex; exact ⟨k, (hxE k).mp hk⟩
      set k₀ := Nat.find hexE
      have hk₀E : x ∈ E k₀ := Nat.find_spec hexE
      have hk₀D : x ∈ D k₀ := ⟨hk₀E, by
        simp only [mem_iUnion, Finset.mem_range, not_exists]
        intro j hjk hjE; exact Nat.find_min hexE hjk hjE⟩
      have hkOf_eq : kOf x = k₀ := by
        refine le_antisymm (Nat.sInf_le hk₀D) (le_csInf ⟨k₀, hk₀D⟩ fun j hj => ?_)
        exact Nat.find_min' hexE hj.1
      have hOW : O n x = Wseq k₀ := (hxE k₀).mpr hk₀E
      simp [X, X', hkOf_eq, f_k, hOW]
    · -- Impossible since `P` is a probability measure and `O n x ∈ S_act n` a.s., so `X n =ᵐ[P] 0`!
      refine ⟨fun _ => 0, measurable_const, ?_⟩
      filter_upwards [hO_act n] with x hx
      exact (hne ⟨O n x, hx⟩).elim
  have hM_aem (n : ℕ) : AEMeasurable (M_n n) P :=
    (measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).comp measurable_fst |>.sub
      ((measurable_distOn_apply φ).comp measurable_snd)).comp_aemeasurable (hh'm.aemeasurable.prodMk (hX_aem n))
  have hH_aem (n : ℕ) : AEMeasurable (fun x => (Z x, b.gauge.pin (M_n n x))) P :=
    hZ.prodMk (hpin_m.comp_aemeasurable (hM_aem n))
  have hPatch_aem (n : ℕ) : AEMeasurable (fun x => (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch)) P := by
    by_cases hne : (S_act n).Nonempty
    · obtain ⟨Wseq, hWseq⟩ := (hS_act_count n).exists_eq_range hne
      have hWmem : ∀ k : ℕ, Wseq k ∈ S_act n := fun k => hWseq.symm ▸ mem_range_self k
      have hEk : ∀ k : ℕ, ∃ E : Set Ω, MeasurableSet E ∧ {x | O n x = Wseq k} =ᵐ[P] E := fun k => by
        obtain ⟨E, hEm, hEae⟩ := hO_Z n (Wseq k) (hWmem k).1
        exact ⟨E, (N21_1Pair.readSigma_le P Z) E hEm, hEae⟩
      choose Ek hEkm hEkae using hEk
      let kOf (x : Ω) : ℕ := if h : ∃ k, x ∈ Ek k then Nat.find h else 0
      have hkOf_m : Measurable kOf := Measurable.of_discrete.comp (by
        refine measurable_to_countable fun k => ?_
        by_cases hk0 : k = 0
        · subst hk0
          have heq : kOf ⁻¹' {0} = Ek 0 ∪ (⋃ m, Ek m)ᶜ := by
            ext x; simp only [mem_preimage, mem_singleton_iff, kOf, mem_union, mem_compl_iff, mem_iUnion]
            by_cases hex : ∃ m, x ∈ Ek m
            · rw [dif_pos hex, Nat.find_eq_zero]; exact ⟨Or.inl, fun h => h.elim id fun hn => (hn hex).elim⟩
            · rw [dif_neg hex]; exact ⟨fun _ => Or.inr hex, fun _ => rfl⟩
          rw [heq]; exact (hEkm 0).union (MeasurableSet.iUnion hEkm).compl
        · have heq : kOf ⁻¹' {k} = Ek k ∩ (⋃ j < k, Ek j)ᶜ := by
            ext x; simp only [mem_preimage, mem_singleton_iff, kOf, mem_inter_iff, mem_compl_iff, mem_iUnion]
            by_cases hex : ∃ m, x ∈ Ek m
            · rw [dif_pos hex, Nat.find_eq_iff]; simp
            · rw [dif_neg hex]; exact ⟨fun h => (hk0 h.symm).elim, fun ⟨h1, _⟩ => (hex ⟨k, h1⟩).elim⟩
          rw [heq]; exact (hEkm k).inter (MeasurableSet.biUnion (to_countable _) fun j _ => hEkm j).compl)
      let f_k (k : ℕ) (x : Ω) : Patch := ⟨Wseq k, b.gauge.localize (Wseq k) (h' x)⟩
      have hfk_m (k : ℕ) : Measurable (f_k k) := by
        have hWadm := hAdm_V n (Wseq k) (hWmem k).1 (hWmem k).2
        rw [show (inferInstance : MeasurableSpace Patch) =
            MeasurableSpace.comap (fun p : Patch => (p.dom, p.read)) inferInstance from rfl]
        refine measurable_comap_iff.2 (measurable_const.prodMk (measurable_pi_iff.2 fun φ => ?_))
        dsimp only [Patch.read, f_k]
        by_cases hsub : tsupport (φ : ℂ → ℝ) ⊆ points (Wseq k)
        · simp only [hsub, ↓reduceIte]; exact (measurable_distOn_apply _).comp ((hloc_m (Wseq k) hWadm.1 hWadm.2.1).comp hh'm)
        · simp only [hsub, ↓reduceIte]; exact measurable_const
      refine ⟨fun x => f_k (kOf x) x, measurable_from_prod_countable_right hfk_m |>.comp (measurable_id.prodMk hkOf_m), ?_⟩
      filter_upwards [hh.1.ae_eq_mk, hO_act n, ae_all_iff.2 hEkae] with x hhx hxO hxE
      have hmem_rng : O n x ∈ Set.range Wseq := hWseq ▸ hxO
      obtain ⟨k₁, hk₁⟩ := hmem_rng
      have hexE : ∃ k, x ∈ Ek k := ⟨k₁, (hxE k₁).mp hk₁.symm⟩
      set k₀ := Nat.find hexE
      have hk₀E : x ∈ Ek k₀ := Nat.find_spec hexE
      have hOW : O n x = Wseq k₀ := (hxE k₀).mpr hk₀E
      have hkOf_eq : kOf x = k₀ := dif_pos hexE
      dsimp only [f_k]; rw [hkOf_eq, hOW, hhx]
    · refine ⟨fun _ => ⟨⊤, 0⟩, measurable_const, ?_⟩
      filter_upwards [hO_act n] with x hx
      exact (hne ⟨O n x, hx⟩).elim
  have hG_aem (n : ℕ) : AEMeasurable (fun x => (Z x, (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch))) P :=
    hZ.prodMk (hPatch_aem n)
  -- Helper: `Patch` extraction for fixed `W` is measurable (`p ↦ restrictOn W p`)!
  let readPatchOn (W : Window) (p : Patch) : Fld W :=
    if h : p.dom = W then (h ▸ p.field : Fld W) else 0
  have hreadPatch_m (W : Window) : Measurable (readPatchOn W) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    have heq : (fun p : Patch => readPatchOn W p φ) =
        fun p => if p.dom = W then p.read (asTest ⊤ φ) else 0 := by
      funext ⟨dom, f⟩
      dsimp only [readPatchOn]
      by_cases hdom : dom = W
      · subst hdom
        simp only [↓reduceDIte, ↓reduceIte, Patch.read]
        have hsupp : tsupport (asTest ⊤ φ : ℂ → ℝ) ⊆ points dom := by
          have : (asTest ⊤ φ : ℂ → ℝ) = (φ : ℂ → ℝ) := funext fun z => asTest_apply_of_le le_top φ z
          rw [this]; exact φ.tsupport_subset
        rw [dif_pos hsupp]
        congr 1; ext z; exact (asTest_apply_of_le le_top φ z).symm
      · simp [hdom]
    rw [heq]
    have hdom_m : Measurable (fun p : Patch => p.dom) := measurable_fst.comp measurable_comap_id
    have hread_m : Measurable (fun p : Patch => p.read (asTest ⊤ φ)) :=
      (measurable_pi_apply (asTest ⊤ φ)).comp (measurable_snd.comp measurable_comap_id)
    exact Measurable.ite (hdom_m (measurableSet_singleton W)) hread_m measurable_const
  -- Step 1a: `G_n n ≤ H_n n` for all `n`!
  have hG_le_H (n : ℕ) : G_n n ≤ H_n n := by
    -- Show every `B ∈ G_n n` is `Known P (H_n n)`!
    -- Even better: for every `W ∈ S_act n`, on `{O n x = W}` (which is in `readSigma P Z ≤ H_n n`),
    -- `⟨O n x, b.gauge.localize (O n x) (h x)⟩ = ⟨W, b.gauge.localize W (b.gauge.pin (M_n n x))⟩` a.s.!
    intro B hBm
    -- `G_n n` is the `P`-completion of `observed (Z, patch_n)`. So `B =ᵐ[P] (Z, patch_n) ⁻¹' S` for measurable `S`!
    -- Wait: `readSigma P f` = `{B | Known P (observed f) B}`! Let's show `Known P (observed (Z, pin ∘ M_n n)) B`!
    obtain ⟨B₀, ⟨S, hSm, rfl⟩, hBB₀⟩ := N30_2ReadIndependence.known_of_readSigma _ hBm
    -- Decompose `(Z, patch_n) ⁻¹' S` along the countable `readSigma P Z`-measurable partition `{O n x = W}` (`W ∈ S_act n`)!
    have hper_W : ∀ W ∈ S_act n, ∃ C : Set Ω, MeasurableSet[H_n n] C ∧
        ({x | O n x = W} ∩ (fun x => (Z x, (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch))) ⁻¹' S) =ᵐ[P] C := fun W hW => by
      have hW_adm := hAdm_V n W hW.1 hW.2
      have hGsp := hG_map_spec W hW.1 hW_adm.1 hW_adm.2.2
      -- Map `φ_W : Y × Fld b.U → Y × Patch` given by `(y, T) ↦ (y, ⟨W, b.gauge.localize W T⟩)` is measurable!
      let mkPatchW : Fld W → Patch := fun T => ⟨W, T⟩
      have hmkPatchW_m : Measurable mkPatchW := by
        rw [show (inferInstance : MeasurableSpace Patch) =
            MeasurableSpace.comap (fun p : Patch => (p.dom, p.read)) inferInstance from rfl]
        refine measurable_comap_iff.2 (measurable_const.prodMk (measurable_pi_iff.2 fun φ => ?_))
        dsimp only [Patch.read, mkPatchW]
        by_cases hsub : tsupport (φ : ℂ → ℝ) ⊆ points W
        · simp only [hsub, ↓reduceIte]; exact measurable_distOn_apply _
        · simp only [hsub, ↓reduceIte]; exact measurable_const
      let ψ_W : Y × Fld b.U → Y × Patch := fun p => (p.1, mkPatchW (b.gauge.localize W p.2))
      have hψ_m : Measurable ψ_W := measurable_fst.prodMk (hmkPatchW_m.comp ((hloc_m W hW_adm.1 hW_adm.2.1).comp measurable_snd))
      have hZ_le_H : readSigma P Z ≤ H_n n := N21_1Pair.readSigma_mono P (N21_1Pair.observed_comp_le measurable_fst)
      obtain ⟨E_W, hEW_m, hEW_ae⟩ := hO_Z n W hW.1
      obtain ⟨S_W, hS_W_m, hS_W_ae⟩ := known_readSigma_preimage (hH_aem n) (hψ_m hSm)
      refine ⟨E_W ∩ S_W, (hZ_le_H _ hEW_m).inter hS_W_m, ?_⟩
      -- On `{O n x = W}`, `X n x = G_map W (h' x)` vanishes on `W`, so `b.gauge.localize W (h x) = b.gauge.localize W (b.gauge.pin (M_n n x))` a.s.!
      filter_upwards [hh.1.ae_eq_mk, hGsp.2.2.1, hEW_ae, hS_W_ae] with x hhx houtx hEx hSWx
      have hEx' : (O n x = W) ↔ x ∈ E_W := hEx
      have hSWx' : (ψ_W (Z x, b.gauge.pin (M_n n x)) ∈ S) ↔ x ∈ S_W := hSWx
      by_cases hOW : O n x = W
      · have hloc_eq : b.gauge.localize W (h x) = b.gauge.localize W (b.gauge.pin (M_n n x)) := by
          rw [hhx, hloc_pin W hW_adm.1 hW_adm.2.1]
          have hres : restrictField W (M_n n x) = restrictField W (h' x) := by
            refine N25_2Pin.fld_ext fun φ => ?_
            dsimp only [M_n, X]; rw [hOW, N25_2.restrictField_eq hW_adm.1, N25_2.restrictField_eq hW_adm.1,
              restrictDist_apply, restrictDist_apply, ContinuousLinearMap.sub_apply]
            let φ_out : TestOn (outsideOpens (V_of W) b.U) :=
              ⟨testIncl W b.U φ, (testIncl W b.U φ).contDiff, (testIncl W b.U φ).hasCompactSupport,
                fun z hz => by
                  have h1 : z ∈ points W := by
                    have hs : tsupport (testIncl W b.U φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
                      congr 1; exact coe_testIncl hW_adm.1 φ
                    rw [hs] at hz; exact φ.tsupport_subset hz
                  exact ⟨hW_adm.1 h1, fun hcl => Set.disjoint_left.1 (hV_disj W) h1 hcl⟩⟩
            have hteq : testIncl (outsideOpens (V_of W) b.U) b.U φ_out = testIncl W b.U φ := by
              ext z; exact coe_testIncl (sdiff_subset : outsideOpens (V_of W) b.U ≤ b.U) φ_out
            have h0 : G_map W (h' x) (testIncl W b.U φ) = 0 := by
              have := congrArg (fun T : Fld (outsideOpens (V_of W) b.U) => T φ_out) houtx
              simpa [restrictDist_apply, hteq] using this
            rw [h0, sub_zero]
          unfold Gauge.localize; rw [hres]
        exact propext (by simp [hOW, hEx'.1 hOW, ← hSWx', ψ_W, mkPatchW, hloc_eq])
      · exact propext (by simp [hOW, fun h => hOW (hEx'.2 h)])
    -- Union over countable `W ∈ S_act n`!
    let S_sub : Type := S_act n
    haveI : Countable S_sub := (hS_act_count n).to_subtype
    choose C hCm hCae using fun w : S_sub => hper_W w.1 w.2
    have hU_m : MeasurableSet[H_n n] (⋃ w : S_sub, C w) := MeasurableSet.iUnion hCm
    have hB_ae_U : B =ᵐ[P] ⋃ w : S_sub, C w := by
      filter_upwards [hBB₀, hO_act n, ae_all_iff.2 hCae] with x h1 h2 h3
      have h1' : (x ∈ B) ↔ (Z x, (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch)) ∈ S := h1
      rw [propext h1']
      refine propext ⟨fun hxS => mem_iUnion.2 ⟨⟨O n x, h2⟩, (h3 ⟨O n x, h2⟩).mp ⟨rfl, hxS⟩⟩, fun hxU => ?_⟩
      obtain ⟨w, hxw⟩ := mem_iUnion.1 hxU
      exact ((h3 w).mpr hxw).2
    -- `H_n n` is `P`-complete (`readSigma`), so `B =ᵐ[P] ⋃ w, C w` implies `MeasurableSet[H_n n] B`!
    obtain ⟨U₀, hU₀m, hU₀ae⟩ := N30_2ReadIndependence.known_of_readSigma _ hU_m
    exact readSigma_of_known _ ((N21_1Pair.readSigma_le P _) B hBm) ⟨U₀, hU₀m, hB_ae_U.trans hU₀ae⟩
  -- Step 1b: `H_n n ≤ G_n (n - 1)` for all `n ≥ 2`!
  have hH_le_G : ∀ n ≥ 2, H_n n ≤ G_n (n - 1) := by
    intro n hn B hBm
    obtain ⟨B₀, ⟨S, hSm, rfl⟩, hBB₀⟩ := N30_2ReadIndependence.known_of_readSigma _ hBm
    let Pairs := {p : Window × Window | p.1 ∈ S_act n ∧ p.2 ∈ S_act (n - 1) ∧
      0 < P {x | O n x = p.1 ∧ O (n - 1) x = p.2}}
    have hPairs_count : Pairs.Countable :=
      ((hS_act_count n).prod (hS_act_count (n - 1))).mono fun _ h => ⟨h.1, h.2.1⟩
    have hO_pair : ∀ᵐ x ∂P, (O n x, O (n - 1) x) ∈ Pairs := by
      have hzero_u : P (⋃ p ∈ {p : Window × Window | p.1 ∈ S_act n ∧ p.2 ∈ S_act (n - 1) ∧
          P {x | O n x = p.1 ∧ O (n - 1) x = p.2} = 0}, {x | O n x = p.1 ∧ O (n - 1) x = p.2}) = 0 :=
        measure_biUnion_null (((hS_act_count n).prod (hS_act_count (n - 1))).mono fun _ h => ⟨h.1, h.2.1⟩)
          fun _ hp => hp.2.2
      filter_upwards [hO_act n, hO_act (n - 1), compl_mem_ae_iff.2 (by rwa [compl_compl] : P _ᶜᶜ = 0)] with x h1 h2 hnot
      refine ⟨h1, h2, pos_iff_ne_zero.2 fun h0 => hnot ?_⟩
      exact mem_biUnion ⟨h1, h2, h0⟩ ⟨rfl, rfl⟩
    have hper_p : ∀ p ∈ Pairs, ∃ C : Set Ω, MeasurableSet[G_n (n - 1)] C ∧
        ({x | O n x = p.1 ∧ O (n - 1) x = p.2} ∩ (fun x => (Z x, b.gauge.pin (M_n n x))) ⁻¹' S) =ᵐ[P] C := fun p hp => by
      rcases p with ⟨W₂, W₁⟩
      obtain ⟨hW₂, hW₁, hpos⟩ := hp
      have hAdm2 := hAdm_V n W₂ hW₂.1 hW₂.2
      have hAdm1 := hAdm_V (n - 1) W₁ hW₁.1 hW₁.2
      have hGsp2 := hG_map_spec W₂ hW₂.1 hAdm2.1 hAdm2.2.2
      -- Obtain measurable `Ψ : Fld W₁ → Fld b.U` with `b.gauge.pin (h' x - G_map W₂ (h' x)) = Ψ (b.gauge.localize W₁ (h' x))` a.s.!
      have hΨ_ex : ∃ Ψ : Fld W₁ → Fld b.U, Measurable Ψ ∧
          ∀ᵐ x ∂P, b.gauge.pin (h' x - G_map W₂ (h' x)) = Ψ (b.gauge.localize W₁ (h' x)) := by
        by_cases htop : b.U = ⊤
        · obtain ⟨r, hr, hgr⟩ := hplane htop
          obtain ⟨hW₂ne, hW21, hth⟩ := hthick htop n hn W₂ hW₂.1 W₁ hW₁.1 hpos
          rcases b with ⟨U, m, g⟩
          dsimp only at htop hgr hb hAdm2 hAdm1 hGsp2 hW₂ne hW21 hth ⊢
          subst htop; subst hgr
          have hlaw' : HasLawOn P h ((Gauge.turns r).planeLaw ⊤) := by simpa [Background.law] using hh
          have hh'law : P.map h' = (Gauge.turns r).planeLaw ⊤ := by
            rw [← Measure.map_congr hh.1.ae_eq_mk, hlaw'.2]
          have hh'wp : IsWholePlaneGFF h' P := isWholePlaneGFF_of_turnsLaw hr hh'm hh'law
          -- Apply `plane_markovCompl_measurable_of_thickening`!
          have hdisj_W1 : Disjoint (points W₂) (points (V_of W₂)) :=
            Set.disjoint_left.2 fun z hz1 hz2 => hz2.2 (subset_closure hz1)
          have hV2_comp : points (V_of W₂) = (closure (points W₂))ᶜ := by
            ext z; simp [V_of]
          have hthick_V : thickening (1 / (2 : ℝ) ^ (n + 1)) (points (V_of W₂))ᶜ ⊆ points W₁ := by
            rwa [hV2_comp, compl_compl]
          obtain ⟨Ψ, hΨm, hΨae⟩ := plane_markovCompl_measurable_of_thickening (V := V_of W₂) (W := W₁)
            (δ := 1 / (2 : ℝ) ^ (n + 1)) (by positivity) hAdm2.2.2 hW₂ne (by rwa [hV2_comp, compl_compl]) hthick_V
            hr hh'wp hGsp2.2.1 hGsp2.2.2.2.2 hGsp2.2.2.2.1
          exact ⟨Ψ, hΨm, hΨae⟩
        · have hbg := hb.resolve_right fun h => htop h.1
          obtain ⟨χ, hχs, hχb, hχ1, hχ2, hχc⟩ := hcutoff htop n hn W₂ hW₂.1 W₁ hW₁.1 hpos
          have hmloc : LocallyIntegrableOn b.m (points b.U) :=
            (N25_2.continuousOn_of_harmonic hbg.2.2.1).locallyIntegrableOn b.U.isOpen.measurableSet
          let h₀ : Ω → Fld b.U := fun ω => h' ω - regular b.U b.m
          have hh₀_m : Measurable h₀ := measurable_distOn_iff.2 fun φ =>
            ((measurable_distOn_apply φ).comp hh'm).sub measurable_const
          have hh₀_zb : IsZeroBoundaryGFF b.U h₀ P := by
            have hh'law : P.map h' = gffLaw b.U b.m := by
              rw [← Measure.map_congr hh.1.ae_eq_mk, hh.2]; simp [Background.law, htop]
            exact (isZeroBoundaryGFF_gffLaw_zero hbg.1.2).of_map_eq measurable_id hh₀_m
              (by rw [Measure.map_id]; exact ((N25_2.gff_iff hmloc).1 ⟨inferInstance, hh'm.aemeasurable, hh'law⟩).2.2)
          -- Apply `proper_markovCompl_measurable_of_cutoff` to `h₀` and `X = G_map W₂ ∘ h'`!
          have hInd₀ : IndepFun (fun ω => G_map W₂ (h' ω)) (fun ω => h₀ ω - G_map W₂ (h' ω)) P := by
            have h1 : (fun ω => h₀ ω - G_map W₂ (h' ω)) =
                (fun T => T - regular b.U b.m) ∘ (fun ω => b.gauge.pin (h' ω - G_map W₂ (h' ω))) := by
              funext ω; simp [hbg.2.2.2, Gauge.pin, h₀]; abel
            rw [h1]
            exact hGsp2.2.2.2.1.comp measurable_id (measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub measurable_const)
          have hHarm₀ : ∀ᵐ ω ∂P, HarmonicDist (h₀ ω - G_map W₂ (h' ω)) (points (V_of W₂)) := by
            filter_upwards [hGsp2.2.2.2.2] with ω ⟨g, hg, hrep⟩
            refine ⟨fun z => g z - b.m z, fun z hz => (hg z hz).sub (hbg.2.2.1 z (hV_le_U W₂ hz)), fun φ hφV => ?_⟩
            have hsplit : h₀ ω - G_map W₂ (h' ω) = (h' ω - G_map W₂ (h' ω)) - regular b.U b.m := by
              dsimp only [h₀]; abel
            rw [hsplit, ContinuousLinearMap.sub_apply, hrep φ hφV, N25_2.regular_apply hmloc φ]
            have hint1 : Integrable (fun z => g z * φ z) := by
              let φV : TestOn (V_of W₂) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
              simpa [coe_testIncl (hV_le_U W₂)] using N25_2.integrable_mul_test (N25_2.continuousOn_of_harmonic hg) φV
            have hint2 : Integrable (fun z => b.m z * φ z) :=
              N25_2.integrable_mul_test (N25_2.continuousOn_of_harmonic hbg.2.2.1) φ
            rw [← integral_sub hint1 hint2]; refine integral_congr_ae (ae_of_all _ fun z => by ring)
          obtain ⟨Ψ₀, hΨ₀m, hΨ₀ae⟩ := proper_markovCompl_measurable_of_cutoff hbg.1.2 (hV_le_U W₂) hAdm1.1
            hh₀_zb hGsp2.2.1 hHarm₀ hInd₀ χ hχs hχb (by
              intro z hz; exact ⟨hχ1 hz⟩ |> fun _ => by
                -- `tsupport χ ⊆ (closure (points W₂))ᶜ`, so `tsupport χ ∩ points b.U ⊆ points (V_of W₂)`!
                exact hχ1 hz) hχ2 hχc
          let Ψ : Fld W₁ → Fld b.U := fun T => Ψ₀ (T - restrictDist W₁ (regular b.U b.m)) + regular b.U b.m
          have hΨm : Measurable Ψ :=
            (measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).add measurable_const).comp
              (hΨ₀m.comp (measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub measurable_const))
          refine ⟨Ψ, hΨm, ?_⟩
          filter_upwards [hΨ₀ae] with ω hω
          have hres0 : restrictDist W₁ (h₀ ω) = restrictField W₁ (h' ω) - restrictDist W₁ (regular b.U b.m) := by
            refine N25_2Pin.fld_ext fun φ => ?_
            rw [N25_2.restrictField_eq hAdm1.1]; simp [h₀, restrictDist_apply]
          have hsub_eq : h' ω - G_map W₂ (h' ω) = (h₀ ω - G_map W₂ (h' ω)) + regular b.U b.m := by
            dsimp only [h₀]; abel
          simp only [hbg.2.2.2, Gauge.pin, Gauge.localize, Ψ, ← hres0, ← hω, hsub_eq]
      obtain ⟨Ψ, hΨm, hΨae⟩ := hΨ_ex
      let φ_p : Y × Patch → Y × Fld b.U := fun q => (q.1, Ψ (readPatchOn W₁ q.2))
      have hφ_p_m : Measurable φ_p := measurable_fst.prodMk (hΨm.comp ((hreadPatch_m W₁).comp measurable_snd))
      have hZ_le_G : readSigma P Z ≤ G_n (n - 1) := N21_1Pair.readSigma_mono P (N21_1Pair.observed_comp_le measurable_fst)
      obtain ⟨E₂, hE₂m, hE₂ae⟩ := hO_Z n W₂ hW₂.1
      obtain ⟨E₁, hE₁m, hE₁ae⟩ := hO_Z (n - 1) W₁ hW₁.1
      obtain ⟨S_p, hS_p_m, hS_p_ae⟩ := known_readSigma_preimage (hG_aem (n - 1)) (hφ_p_m hSm)
      refine ⟨(E₂ ∩ E₁) ∩ S_p,
        ((hZ_le_G _ hE₂m).inter (hZ_le_G _ hE₁m)).inter hS_p_m, ?_⟩
      filter_upwards [hh.1.ae_eq_mk, hΨae, hE₂ae, hE₁ae, hS_p_ae] with x hhx hΨx hE₂x hE₁x hSpx
      have h2' : (O n x = W₂) ↔ x ∈ E₂ := hE₂x
      have h1' : (O (n - 1) x = W₁) ↔ x ∈ E₁ := hE₁x
      have hSpx' : (φ_p (Z x, (⟨O (n - 1) x, b.gauge.localize (O (n - 1) x) (h x)⟩ : Patch)) ∈ S) ↔ x ∈ S_p := hSpx
      by_cases hboth : O n x = W₂ ∧ O (n - 1) x = W₁
      · rcases hboth with ⟨hO2, hO1⟩
        have hread_eq : readPatchOn W₁ (⟨O (n - 1) x, b.gauge.localize (O (n - 1) x) (h x)⟩ : Patch) =
            b.gauge.localize W₁ (h' x) := by
          dsimp only [readPatchOn]; rw [dif_pos hO1]
          cases hO1; simp [hhx]
        have hMn_eq : b.gauge.pin (M_n n x) = Ψ (b.gauge.localize W₁ (h' x)) := by
          dsimp only [M_n, X]; rw [hO2]; exact hΨx
        exact propext (by simp [hO2, hO1, h2'.1 hO2, h1'.1 hO1, ← hSpx', φ_p, hread_eq, hMn_eq])
      · have hnotE : ¬ (x ∈ E₂ ∧ x ∈ E₁) := fun ⟨a, b'⟩ => hboth ⟨h2'.2 a, h1'.2 b'⟩
        exact propext (by simp [hboth, hnotE])
    let P_sub : Type := Pairs
    haveI : Countable P_sub := hPairs_count.to_subtype
    choose C hCm hCae using fun p : P_sub => hper_p p.1 p.2
    have hU_m : MeasurableSet[G_n (n - 1)] (⋃ p : P_sub, C p) := MeasurableSet.iUnion hCm
    have hB_ae_U : B =ᵐ[P] ⋃ p : P_sub, C p := by
      filter_upwards [hBB₀, hO_pair, ae_all_iff.2 hCae] with x h1 h2 h3
      have h1' : (x ∈ B) ↔ (Z x, b.gauge.pin (M_n n x)) ∈ S := h1
      rw [propext h1']
      refine propext ⟨fun hxS => mem_iUnion.2 ⟨⟨(O n x, O (n - 1) x), h2⟩, (h3 ⟨(O n x, O (n - 1) x), h2⟩).mp ⟨⟨rfl, rfl⟩, hxS⟩⟩, fun hxU => ?_⟩
      obtain ⟨p, hxp⟩ := mem_iUnion.1 hxU
      exact ((h3 p).mpr hxp).2
    obtain ⟨U₀, hU₀m, hU₀ae⟩ := N30_2ReadIndependence.known_of_readSigma _ hU_m
    exact readSigma_of_known _ ((N21_1Pair.readSigma_le P _) B hBm) ⟨U₀, hU₀m, hB_ae_U.trans hU₀ae⟩
  -- Step 1c: `G_n` is antitone (`G_n (n + 1) ≤ G_n n`), hence `⨅ n, H_n n = G`!
  have hG_anti : Antitone G_n := antitone_nat_of_succ_le fun n B hBm => by
    obtain ⟨B₀, ⟨S, hSm, rfl⟩, hBB₀⟩ := N30_2ReadIndependence.known_of_readSigma _ hBm
    let Pairs := {p : Window × Window | p.1 ∈ S_act (n + 1) ∧ p.2 ∈ S_act n ∧
      0 < P {x | O (n + 1) x = p.1 ∧ O n x = p.2}}
    have hPairs_count : Pairs.Countable :=
      ((hS_act_count (n + 1)).prod (hS_act_count n)).mono fun _ h => ⟨h.1, h.2.1⟩
    have hO_pair : ∀ᵐ x ∂P, (O (n + 1) x, O n x) ∈ Pairs := by
      have hzero_u : P (⋃ p ∈ {p : Window × Window | p.1 ∈ S_act (n + 1) ∧ p.2 ∈ S_act n ∧
          P {x | O (n + 1) x = p.1 ∧ O n x = p.2} = 0}, {x | O (n + 1) x = p.1 ∧ O n x = p.2}) = 0 :=
        measure_biUnion_null (((hS_act_count (n + 1)).prod (hS_act_count n)).mono fun _ h => ⟨h.1, h.2.1⟩)
          fun _ hp => hp.2.2
      filter_upwards [hO_act (n + 1), hO_act n, compl_mem_ae_iff.2 (by rwa [compl_compl] : P _ᶜᶜ = 0)] with x h1 h2 hnot
      exact ⟨h1, h2, pos_iff_ne_zero.2 fun h0 => hnot (mem_biUnion ⟨h1, h2, h0⟩ ⟨rfl, rfl⟩)⟩
    have hper_p : ∀ p ∈ Pairs, ∃ C : Set Ω, MeasurableSet[G_n n] C ∧
        ({x | O (n + 1) x = p.1 ∧ O n x = p.2} ∩
          (fun x => (Z x, (⟨O (n + 1) x, b.gauge.localize (O (n + 1) x) (h x)⟩ : Patch))) ⁻¹' S) =ᵐ[P] C := fun p hp => by
      rcases p with ⟨W₂, W₁⟩
      obtain ⟨hW₂, hW₁, hpos⟩ := hp
      have hAdm2 := hAdm_V (n + 1) W₂ hW₂.1 hW₂.2
      have hAdm1 := hAdm_V n W₁ hW₁.1 hW₁.2
      have h21 : W₂ ≤ W₁ := by
        by_contra hnot
        have h0 : P {x | O (n + 1) x = W₂ ∧ O n x = W₁} = 0 :=
          measure_mono_null (fun x ⟨h1, h2⟩ hle => hnot (h1 ▸ h2 ▸ hle)) (ae_iff.1 (hO_anti n))
        exact hpos.ne' h0
      let mkPatch2 : Fld W₂ → Patch := fun T => ⟨W₂, T⟩
      have hmkPatch2_m : Measurable mkPatch2 := by
        rw [show (inferInstance : MeasurableSpace Patch) =
            MeasurableSpace.comap (fun p : Patch => (p.dom, p.read)) inferInstance from rfl]
        refine measurable_comap_iff.2 (measurable_const.prodMk (measurable_pi_iff.2 fun φ => ?_))
        dsimp only [Patch.read, mkPatch2]
        by_cases hsub : tsupport (φ : ℂ → ℝ) ⊆ points W₂
        · simp only [hsub, ↓reduceIte]; exact measurable_distOn_apply _
        · simp only [hsub, ↓reduceIte]; exact measurable_const
      have hloc21_m : Measurable (b.gauge.localize (U := W₁) W₂) := by
        by_cases htop : b.U = ⊤
        · obtain ⟨r, hr, hgr⟩ := hplane htop
          rw [hgr]; exact (N25_2Pin.measurable_pin_turns hAdm2.2.1 hr).comp (N25_2.measurable_restrictField h21)
        · rw [(hb.resolve_right fun h => htop h.1).2.2.2]; exact N25_2.measurable_restrictField h21
      let φ_p : Y × Patch → Y × Patch := fun q => (q.1, mkPatch2 (b.gauge.localize W₂ (readPatchOn W₁ q.2)))
      have hφ_p_m : Measurable φ_p :=
        measurable_fst.prodMk (hmkPatch2_m.comp (hloc21_m.comp ((hreadPatch_m W₁).comp measurable_snd)))
      have hZ_le_G : readSigma P Z ≤ G_n n := N21_1Pair.readSigma_mono P (N21_1Pair.observed_comp_le measurable_fst)
      obtain ⟨E₂, hE₂m, hE₂ae⟩ := hO_Z (n + 1) W₂ hW₂.1
      obtain ⟨E₁, hE₁m, hE₁ae⟩ := hO_Z n W₁ hW₁.1
      obtain ⟨S_p, hS_p_m, hS_p_ae⟩ := known_readSigma_preimage (hG_aem n) (hφ_p_m hSm)
      refine ⟨(E₂ ∩ E₁) ∩ S_p,
        ((hZ_le_G _ hE₂m).inter (hZ_le_G _ hE₁m)).inter hS_p_m, ?_⟩
      filter_upwards [hE₂ae, hE₁ae, hS_p_ae] with x hE₂x hE₁x hSpx
      have h2' : (O (n + 1) x = W₂) ↔ x ∈ E₂ := hE₂x
      have h1' : (O n x = W₁) ↔ x ∈ E₁ := hE₁x
      have hSpx' : (φ_p (Z x, (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch)) ∈ S) ↔ x ∈ S_p := hSpx
      by_cases hboth : O (n + 1) x = W₂ ∧ O n x = W₁
      · rcases hboth with ⟨hO2, hO1⟩
        have hread_eq : readPatchOn W₁ (⟨O n x, b.gauge.localize (O n x) (h x)⟩ : Patch) =
            b.gauge.localize W₁ (h x) := by dsimp only [readPatchOn]; rw [dif_pos hO1]; cases hO1; rfl
        have hloc_eq : b.gauge.localize W₂ (b.gauge.localize W₁ (h x)) = b.gauge.localize W₂ (h x) :=
          (hloc_mono h21 hAdm1.1 hAdm2.2.1 (h x)).symm
        exact propext (by simp [hO2, hO1, h2'.1 hO2, h1'.1 hO1, ← hSpx', φ_p, mkPatch2, hread_eq, hloc_eq])
      · have hnotE : ¬ (x ∈ E₂ ∧ x ∈ E₁) := fun ⟨a, b'⟩ => hboth ⟨h2'.2 a, h1'.2 b'⟩
        exact propext (by simp [hboth, hnotE])
    let P_sub : Type := Pairs
    haveI : Countable P_sub := hPairs_count.to_subtype
    choose C hCm hCae using fun p : P_sub => hper_p p.1 p.2
    have hU_m : MeasurableSet[G_n n] (⋃ p : P_sub, C p) := MeasurableSet.iUnion hCm
    have hB_ae_U : B =ᵐ[P] ⋃ p : P_sub, C p := by
      filter_upwards [hBB₀, hO_pair, ae_all_iff.2 hCae] with x h1 h2 h3
      have h1' : (x ∈ B) ↔ (Z x, (⟨O (n + 1) x, b.gauge.localize (O (n + 1) x) (h x)⟩ : Patch)) ∈ S := h1
      rw [propext h1']
      refine propext ⟨fun hxS => mem_iUnion.2 ⟨⟨(O (n + 1) x, O n x), h2⟩, (h3 ⟨(O (n + 1) x, O n x), h2⟩).mp ⟨⟨rfl, rfl⟩, hxS⟩⟩, fun hxU => ?_⟩
      obtain ⟨p, hxp⟩ := mem_iUnion.1 hxU
      exact ((h3 p).mpr hxp).2
    obtain ⟨U₀, hU₀m, hU₀ae⟩ := N30_2ReadIndependence.known_of_readSigma _ hU_m
    exact readSigma_of_known _ ((N21_1Pair.readSigma_le P _) B hBm) ⟨U₀, hU₀m, hB_ae_U.trans hU₀ae⟩
  have hH_iInf_eq_G : (⨅ n : ℕ, H_n n) = G := by
    refine le_antisymm ?_ (le_iInf fun n => (iInf_le G_n n).trans (hG_le_H n))
    refine le_iInf fun m => ?_
    exact (iInf_le H_n (m + 2)).trans ((hH_le_G (m + 2) (by omega)).trans (hG_anti (by omega)))
  -- Step 2: Conditional Gaussian characteristic function of `X n` given `H_n n`!
  have hChar_n : ∀ (n : ℕ) (B : Set Ω), MeasurableSet[H_n n] B → ∀ φ : Test b.U,
      (∫ x in B, cis (X n x φ) ∂P) =
        ∫ x in B, charGaussian 0 (greenCov (points (V_of (O n x))) φ φ) ∂P := by
    intro n B hBm φ
    have hBm_P : MeasurableSet B := (N21_1Pair.readSigma_le P _) B hBm
    obtain ⟨B₀, ⟨S, hSm, rfl⟩, hBB₀⟩ := N30_2ReadIndependence.known_of_readSigma _ hBm
    -- For each `W ∈ S_act n`, compute the integral on `B ∩ {O n x = W}` via `indep_markov_of_localOn`!
    have hper_W : ∀ W ∈ S_act n,
        (∫ x in B ∩ {x | O n x = W}, cis (X n x φ) ∂P) =
          ∫ x in B ∩ {x | O n x = W}, charGaussian 0 (greenCov (points (V_of (O n x))) φ φ) ∂P := fun W hW => by
      have hAdmW := hAdm_V n W hW.1 hW.2
      have hGsp := hG_map_spec W hW.1 hAdmW.1 hAdmW.2.2
      have hLocW := hLoc W hW.1 hAdmW.1 hAdmW.2.1
      -- `Z_W x := if b.wall (A x) ⊆ points W then some (Z x) else none`!
      let Z_W : Ω → Option Y := fun x => if b.wall (A x) ⊆ points W then some (Z x) else none
      have hZW_m : AEMeasurable Z_W P := by
        -- `{b.wall (A x) ⊆ points W}` is `A`-measurable (actually `Known P (readSigma P Z)` since `Recovers P Z A`!)
        -- Wait: `hRecA` gives `fA : Y → Window` with `A =ᵐ[P] fA ∘ Z`!
        obtain ⟨_, fA, hfAm, hfAae⟩ := hRecA
        have hwall_m : MeasurableSet {A' : Window | points b.U \ points A' ⊆ points W} := by
          -- Directly use `b.wall (A x) ⊆ points W ↔ A x ∈ S_W` — wait: we can prove `MeasurableSet` directly
          -- OR note `{b.wall (A x) ⊆ points W}` is `NullMeasurableSet`? Wait: we only need `hZW_m : AEMeasurable Z_W P`,
          -- and `Z_W x = if (b.wall (fA (Z x)) ⊆ points W) then some (Z x) else none` a.s.!
          -- Even simpler: `indep_markov_of_localOn` only needs `AEMeasurable Z_W P`!
          -- And `{A' : Window | points b.U \ points A' ⊆ points W}` IS measurable in `Window` (same 5-line proof as `N25_1Replay.measurableSet_wall_subset`),
          -- OR even simpler: `hO_Z n W` ALREADY tells us `{O n x = W}` is `Known P (readSigma P Z)`, and
          -- `{O n x = W} ⊆ {b.wall (A x) ⊆ points W}` a.s., so `B ∩ {O n x = W}` is an event of `(Z_W, b.gauge.pin (h' - G_map W ∘ h'))`!!
          -- Wait: to invoke `indep_markov_of_localOn`, let's show `AEMeasurable Z_W P` directly!
          have hcompact_diff : ∀ {C : Set ℂ}, IsCompact C → MeasurableSet {A' : Window | (C \ points A').Nonempty} := fun {C} hC => by
            have heq : {A' : Window | (C \ points A').Nonempty} =
                ⋂ k : ℕ, {A' : Window | (thickening (1 / ((k : ℝ) + 1)) C \ points A').Nonempty} := by
              ext A'; simp only [mem_setOf_eq, mem_iInter]; constructor
              · rintro ⟨w, hwC, hwnA⟩ k; exact ⟨w, self_subset_thickening (by positivity) C hwC, hwnA⟩
              · intro h; choose w hw_th hwnA using h
                obtain ⟨z, _, ns, hns_mono, hns_lim⟩ := hC.cthickening (r := 1) |>.tendsto_subseq fun k =>
                  cthickening_mono (show (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]) C
                    (thickening_subset_cthickening _ _ (hw_th k))
                have hzC : z ∈ C := by
                  obtain ⟨y, hyC, _⟩ := Metric.mem_thickening_iff.1 (hw_th 0)
                  have hinf : ∀ k, Metric.infDist (w (ns k)) C ≤ 1 / ((ns k : ℝ) + 1) := fun k => by
                    obtain ⟨y', hy', hd⟩ := Metric.mem_thickening_iff.1 (hw_th (ns k))
                    exact (Metric.infDist_le_dist_of_mem hy').trans hd.le
                  have h0 : Metric.infDist z C = 0 := le_antisymm
                    (le_of_tendsto_of_tendsto' ((Metric.continuous_infDist_pt C).tendsto z |>.comp hns_lim)
                      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop) hinf) Metric.infDist_nonneg
                  exact (hC.isClosed.mem_iff_infDist_zero ⟨y, hyC⟩).2 h0
                exact ⟨z, hzC, fun hzA => by obtain ⟨k, hk⟩ := (hns_lim.eventually (A'.isOpen.mem_nhds hzA)).exists; exact hwnA (ns k) hk⟩
            rw [heq]; exact MeasurableSet.iInter fun k =>
              MeasurableSpace.measurableSet_generateFrom ⟨thickening (1 / ((k : ℝ) + 1)) C, isOpen_thickening, rfl⟩
          -- Write `points b.U = ⋃ k, K k` compact, then `((points W)ᶜ ∩ points b.U \ points A').Nonempty` is a countable union!
          have hK_ex : ∃ K : ℕ → Set ℂ, (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ points b.U) ∧ ⋃ k, K k = points b.U := by
            by_cases ht : points b.U = univ
            · refine ⟨fun k => closedBall 0 (k : ℝ), fun k => isCompact_closedBall _ _, fun _ _ _ => ht ▸ trivial, ?_⟩
              ext z; simp only [ht, mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]; exact exists_nat_ge ‖z‖
            · refine ⟨fun k => closedBall (0 : ℂ) (k : ℝ) ∩ {z | 1 / ((k : ℝ) + 1) ≤ Metric.infDist z (points b.U)ᶜ},
                fun k => (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _)),
                fun k z hz => by by_contra hn; linarith [hz.2, Metric.infDist_zero_of_mem hn, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity], ?_⟩
              ext z; simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right, mem_setOf_eq]
              refine ⟨fun ⟨k, _, hk⟩ => by by_contra hn; linarith [hk, Metric.infDist_zero_of_mem hn, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity], fun hzU => ?_⟩
              have hpos : 0 < Metric.infDist z (points b.U)ᶜ :=
                (b.U.isOpen.isClosed_compl.notMem_iff_infDist_pos (Set.nonempty_compl.2 ht)).1 (not_not.2 hzU)
              obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖z‖; obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hpos
              exact ⟨max k₁ k₂, hk₁.trans (Nat.cast_le.2 (le_max_left _ _)),
                (by gcongr; exact_mod_cast le_max_right k₁ k₂ : (1 : ℝ) / (((max k₁ k₂ : ℕ) : ℝ) + 1) ≤ 1 / ((k₂ : ℝ) + 1)).trans hk₂.le⟩
          obtain ⟨K, hKc, hKU, hKeq⟩ := hK_ex
          have heq : {A' : Window | points b.U \ points A' ⊆ points W} =
              (⋃ k : ℕ, {A' : Window | (((points W)ᶜ ∩ K k) \ points A').Nonempty})ᶜ := by
            ext A'; simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, Set.Nonempty, mem_diff, mem_inter_iff, not_exists]
            constructor
            · intro h k w ⟨⟨hwnW, hwK⟩, hwnA⟩; exact hwnW (h ⟨hKU k hwK, hwnA⟩)
            · intro h w ⟨hwU, hwnA⟩; by_contra hwnW
              rw [← hKeq] at hwU; obtain ⟨k, hwk⟩ := mem_iUnion.1 hwU
              exact h k w ⟨⟨hwnW, hwk⟩, hwnA⟩
          rw [heq]
          exact (MeasurableSet.iUnion fun k => hcompact_diff ((hKc k).inter_left W.isOpen.isClosed_compl)).compl
        refine (Measurable.ite (hfAm hwall_m) measurable_option_some measurable_const).comp_aemeasurable hZ |>.congr ?_
        filter_upwards [hfAae] with x hx; simp [Z_W, Background.wall, hx]
      have hIndW := indep_markov_of_localOn hh'm hAdmW.1 (hV_disj W) hLocW hZW_m hGsp.1 hGsp.2.2.1 hGsp.2.2.2.1
        hpin_m (hloc_m W hAdmW.1 hAdmW.2.1) (hloc_pin W hAdmW.1 hAdmW.2.1)
      -- Express `B ∩ {O n x = W}` as `((Z_W x, b.gauge.pin (h' x - G_map W (h' x))) ∈ T_W)` a.s.!
      obtain ⟨E_W, ⟨D_W, hDW_m, rfl⟩, hEW_ae⟩ := N30_2ReadIndependence.known_of_readSigma _ (hO_Z n W hW.1).choose_spec.1
      have hEW_eq : {x | O n x = W} =ᵐ[P] Z ⁻¹' D_W :=
        (hO_Z n W hW.1).choose_spec.2.trans hEW_ae
      let T_W : Set (Option Y × Fld b.U) :=
        {p | ∃ y, p.1 = some y ∧ y ∈ D_W ∧ (y, p.2) ∈ S}
      have hTW_m : MeasurableSet T_W := by
        have heq : T_W = (Option.some '' D_W ×ˢ (univ : Set (Fld b.U))) ∩
            (fun p : Option Y × Fld b.U => (p.1, p.2)) ⁻¹'
              ((fun q : Y × Fld b.U => (some q.1, q.2)) '' S) := by
          ext ⟨o, f⟩; cases o <;> simp [T_W]
        -- Even simpler: `T_W = (fun q : Y × Fld b.U => (some q.1, q.2)) '' ((D_W ×ˢ univ) ∩ S)`, or check via `Option` preimage!
        -- Actually `S_1 := {y ∈ D_W} × univ ∩ S` is measurable in `Y × Fld b.U`, and `Option.some × id` is a measurable embedding!
        have heq' : T_W = {p : Option Y × Fld b.U | p.1 ∈ Set.range Option.some} ∩
            (fun p : Option Y × Fld b.U => p.1) ⁻¹' (Option.some '' D_W) ∩
            (fun p : Option Y × Fld b.U => (p.1, p.2)) ⁻¹' ((fun q : Y × Fld b.U => (some q.1, q.2)) '' S) := by
          ext ⟨o, f⟩; cases o <;> simp [T_W]
        -- Wait: `Y` might not have `Inhabited Y`! Pick `y₀` from `D_W` (or if `D_W = ∅`, `T_W = ∅`!)!
        by_cases hDne : D_W.Nonempty
        · obtain ⟨y₀, _⟩ := hDne
          let unOpt : Option Y → Y := fun o => o.getD y₀
          have hunOpt_m : Measurable unOpt := by
            intro A hA
            have he : unOpt ⁻¹' A = (if y₀ ∈ A then {none} else ∅) ∪ Option.some '' A := by
              ext o; cases o <;> simp [unOpt]
            rw [he]
            exact (by split_ifs; exact measurableSet_option_none; exact MeasurableSet.empty).union (measurableSet_option_some_image hA)
          have hT_eq : T_W = ((Set.range Option.some) ×ˢ (univ : Set (Fld b.U))) ∩
              (fun p : Option Y × Fld b.U => (unOpt p.1, p.2)) ⁻¹' ((D_W ×ˢ univ) ∩ S) := by
            ext ⟨o, f⟩; cases o <;> simp [T_W, unOpt]
          rw [hT_eq]
          exact ((measurableSet_option_some_image MeasurableSet.univ).prod MeasurableSet.univ).inter
            ((hunOpt_m.comp measurable_fst |>.prodMk measurable_snd) ((hDW_m.prod MeasurableSet.univ).inter hSm))
        · have hD0 : D_W = ∅ := Set.not_nonempty_iff_eq_empty.1 hDne
          have hT0 : T_W = ∅ := by ext ⟨o, f⟩; simp [T_W, hD0]
          rw [hT0]; exact MeasurableSet.empty
      -- Show `B ∩ {O n x = W} =ᵐ[P] (fun x => (Z_W x, b.gauge.pin (h' x - G_map W (h' x)))) ⁻¹' T_W`!
      have hBE_ae : (B ∩ {x | O n x = W} : Set Ω) =ᵐ[P]
          (fun x => (Z_W x, b.gauge.pin (h' x - G_map W (h' x)))) ⁻¹' T_W := by
        filter_upwards [hBB₀, hEW_eq, hwall_sub_O n] with x h1 h2 hwall
        have h1' : (x ∈ B) ↔ (Z x, b.gauge.pin (M_n n x)) ∈ S := h1
        have h2' : (O n x = W) ↔ Z x ∈ D_W := h2
        refine propext ⟨fun ⟨hxB, hOW⟩ => ?_, fun hxT => ?_⟩
        · have hwW : b.wall (A x) ⊆ points W := hOW ▸ hwall
          refine ⟨Z x, by simp [Z_W, hwW], h2'.1 hOW, ?_⟩
          have := h1'.1 hxB; dsimp only [M_n, X] at this; rwa [hOW] at this
        · obtain ⟨y, hy1, hyD, hyS⟩ := hxT
          by_cases hwW : b.wall (A x) ⊆ points W
          · simp only [Z_W, if_pos hwW, Option.some.injEq] at hy1
            subst hy1
            have hOW : O n x = W := h2'.2 hyD
            refine ⟨h1'.2 ?_, hOW⟩
            dsimp only [M_n, X]; rwa [hOW]
          · simp [Z_W, hwW] at hy1
      -- From `hIndW`, `IndepFun (G_map W ∘ h') (Z_W, b.gauge.pin ∘ (h' - G_map W ∘ h')) P` (for `T_W` via π-λ / directly!)
      -- Actually `hIndW` gives `∫⁻ f(Z_W) * g₁(X_W) * g₂(M_W) = (∫⁻ g₁(X_W)) * ∫⁻ f(Z_W) * g₂(M_W)` for ALL measurable `f, g₁, g₂`!
      -- By π-λ on `Option Y × Fld b.U`, for EVERY measurable `T ⊆ Option Y × Fld b.U` and bounded measurable `g₁ : Fld b.U → ℝ≥0∞`:
      -- `∫⁻ x in (Z_W, M_W) ⁻¹' T, g₁ (X_W x) ∂P = (∫⁻ y, g₁ (X_W y) ∂P) * P ((Z_W, M_W) ⁻¹' T)`!
      have hInd_set : ∀ (T : Set (Option Y × Fld b.U)), MeasurableSet T →
          ∀ (g₁ : Fld b.U → ℝ≥0∞), Measurable g₁ → (∀ f, g₁ f ≤ 2) →
            (∫⁻ x in (fun x => (Z_W x, b.gauge.pin (h' x - G_map W (h' x)))) ⁻¹' T, g₁ (G_map W (h' x)) ∂P) =
            (∫⁻ y, g₁ (G_map W (h' y)) ∂P) * P ((fun x => (Z_W x, b.gauge.pin (h' x - G_map W (h' x)))) ⁻¹' T) := by
        intro T hTm g₁ hg₁ hg₁b
        let U_fn := fun x => (Z_W x, b.gauge.pin (h' x - G_map W (h' x)))
        have hM_W_m : Measurable (fun x => b.gauge.pin (h' x - G_map W (h' x))) :=
          hpin_m.comp (measurable_distOn_iff.2 fun ψ =>
            ((measurable_distOn_apply ψ).comp hh'm).sub ((measurable_distOn_apply ψ).comp (hGsp.1.comp hh'm)))
        have hU_m : AEMeasurable U_fn P := hZW_m.prodMk hM_W_m.aemeasurable
        have hgen : (inferInstance : MeasurableSpace (Option Y × Fld b.U)) =
            MeasurableSpace.generateFrom {t | ∃ (A : Set (Option Y)) (B : Set (Fld b.U)), MeasurableSet A ∧ MeasurableSet B ∧ t = A ×ˢ B} := by
          rw [MeasurableSpace.prod_eq_generateFrom_image2]; rfl
        have hpi : IsPiSystem {t : Set (Option Y × Fld b.U) | ∃ (A : Set (Option Y)) (B : Set (Fld b.U)), MeasurableSet A ∧ MeasurableSet B ∧ t = A ×ˢ B} := by
          rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
          exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, prod_inter_prod⟩
        refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ T hTm
        · simp
        · rintro _ ⟨A, B', hA, hB', rfl⟩
          have hpre : U_fn ⁻¹' (A ×ˢ B') = Z_W ⁻¹' A ∩ (fun x => b.gauge.pin (h' x - G_map W (h' x))) ⁻¹' B' := rfl
          rw [← lintegral_indicator₀ (hU_m.nullMeasurableSet_preimage (hA.prod hB'))]
          have hind1 : (U_fn ⁻¹' (A ×ˢ B')).indicator (fun x => g₁ (G_map W (h' x))) =
              fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (Z_W x) * (g₁ (G_map W (h' x)) * B'.indicator (fun _ => 1) (b.gauge.pin (h' x - G_map W (h' x)))) := by
            funext x; by_cases h1 : Z_W x ∈ A <;> by_cases h2 : b.gauge.pin (h' x - G_map W (h' x)) ∈ B' <;> simp [U_fn, h1, h2]
          rw [hind1, hIndW (A.indicator fun _ => 1) g₁ (B'.indicator fun _ => 1)
            (measurable_const.indicator hA) hg₁ (measurable_const.indicator hB')]
          congr 1
          have hind2 : (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (Z_W x) * B'.indicator (fun _ => 1) (b.gauge.pin (h' x - G_map W (h' x)))) =
              (U_fn ⁻¹' (A ×ˢ B')).indicator (fun _ => 1) := by
            funext x; by_cases h1 : Z_W x ∈ A <;> by_cases h2 : b.gauge.pin (h' x - G_map W (h' x)) ∈ B' <;> simp [U_fn, h1, h2]
          rw [hind2, lintegral_indicator_const₀ (hU_m.nullMeasurableSet_preimage (hA.prod hB')), one_mul]
        · intro t ht iht
          have hfin1 : (∫⁻ x in U_fn ⁻¹' t, g₁ (G_map W (h' x)) ∂P) ≠ ∞ :=
            ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' (by exact (hU_m.nullMeasurableSet_preimage ht).measurableSet_of_nullMeasurableSet)
              fun _ _ => hg₁b _) (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top P _))) |> fun _ => by
              refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => hg₁b _) ?_)
              rw [lintegral_const]; exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)
          have hsum1 : (∫⁻ x in U_fn ⁻¹' t, g₁ (G_map W (h' x)) ∂P) + (∫⁻ x in U_fn ⁻¹' tᶜ, g₁ (G_map W (h' x)) ∂P) =
              ∫⁻ x, g₁ (G_map W (h' x)) ∂P := by
            rw [← lintegral_indicator₀ (hU_m.nullMeasurableSet_preimage ht),
              ← lintegral_indicator₀ (hU_m.nullMeasurableSet_preimage ht.compl),
              ← lintegral_add_left' ((hg₁.comp (hGsp.1.comp hh'm)).aemeasurable.indicator₀ (hU_m.nullMeasurableSet_preimage ht))]
            congr 1; funext x; by_cases hx : U_fn x ∈ t <;> simp [hx]
          have hsum2 : (∫⁻ y, g₁ (G_map W (h' y)) ∂P) * P (U_fn ⁻¹' t) + (∫⁻ y, g₁ (G_map W (h' y)) ∂P) * P (U_fn ⁻¹' tᶜ) =
              ∫⁻ y, g₁ (G_map W (h' y)) ∂P := by
            rw [← mul_add, preimage_compl, measure_add_measure_compl₀ (hU_m.nullMeasurableSet_preimage ht), measure_univ, mul_one]
          have htot : (∫⁻ x in U_fn ⁻¹' t, g₁ (G_map W (h' x)) ∂P) + (∫⁻ x in U_fn ⁻¹' tᶜ, g₁ (G_map W (h' x)) ∂P) =
              (∫⁻ y, g₁ (G_map W (h' y)) ∂P) * P (U_fn ⁻¹' t) + (∫⁻ y, g₁ (G_map W (h' y)) ∂P) * P (U_fn ⁻¹' tᶜ) :=
            hsum1.trans hsum2.symm
          rw [iht] at htot
          exact ENNReal.add_left_cancel (iht ▸ hfin1) htot
        · intro seq hdisj hseq ih
          rw [preimage_iUnion, lintegral_iUnion₀ (fun k => hU_m.nullMeasurableSet_preimage (hseq k))
              (fun i j hij => (hdisj hij).preimage U_fn),
            measure_iUnion₀ (fun i j hij => (hdisj hij).preimage U_fn) (fun k => hU_m.nullMeasurableSet_preimage (hseq k)),
            ENNReal.mul_tsum]
          exact tsum_congr ih
      -- Apply `hInd_set` to `Re(cis) + 1`, `Im(cis) + 1` to get the Bochner integral identity!
      have hBoch_ind : (∫ x in B ∩ {x | O n x = W}, cis (X n x φ) ∂P) =
          (∫ y, cis (G_map W (h' y) φ) ∂P) * P.real (B ∩ {x | O n x = W}) := by
        -- Rewrite `X n x = G_map W (h' x)` on `B ∩ {O n x = W}` and replace set with `U_fn ⁻¹' T_W`!
        have h1 : (∫ x in B ∩ {x | O n x = W}, cis (X n x φ) ∂P) =
            ∫ x in (fun x => (Z_W x, b.gauge.pin (h' x - G_map W (h' x)))) ⁻¹' T_W, cis (G_map W (h' x) φ) ∂P := by
          rw [← setIntegral_congr_set hBE_ae]
          refine setIntegral_congr_ae (hBm_P.nullMeasurableSet.inter (hEW_eq.nullMeasurableSet_iff.2 (hZ.nullMeasurableSet_preimage hDW_m))) ?_
          exact ae_of_all _ fun x ⟨_, hOW⟩ => by dsimp only [X]; rw [hOW]
        rw [h1, measureReal_congr hBE_ae]
        -- Decompose `cis u = (cos u : ℂ) + (sin u : ℂ) * I`, apply `hInd_set` to `cos + 1` and `sin + 1`!
        let U_fn := fun x => (Z_W x, b.gauge.pin (h' x - G_map W (h' x)))
        have hreal_part : ∀ (ψ : ℝ → ℝ), Continuous ψ → (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 2) →
            (∫ x in U_fn ⁻¹' T_W, ψ (G_map W (h' x) φ) ∂P) =
              (∫ y, ψ (G_map W (h' y) φ) ∂P) * P.real (U_fn ⁻¹' T_W) := fun ψ hψc hψb => by
          have h := hInd_set T_W hTW_m (fun T => ENNReal.ofReal (ψ (T φ)))
            (ENNReal.measurable_ofReal.comp (hψc.measurable.comp (measurable_distOn_apply φ)))
            (fun T => (ENNReal.ofReal_le_ofReal (hψb _).2).trans (by norm_num))
          have hL : (∫⁻ x in U_fn ⁻¹' T_W, ENNReal.ofReal (ψ (G_map W (h' x) φ)) ∂P) =
              ENNReal.ofReal (∫ x in U_fn ⁻¹' T_W, ψ (G_map W (h' x) φ) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal (integrable_of_norm_le
              (hψc.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable
              (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hψb _).1]; exact (hψb _).2))
              (ae_of_all _ fun _ => (hψb _).1)).symm
          have hR1 : (∫⁻ y, ENNReal.ofReal (ψ (G_map W (h' y) φ)) ∂P) =
              ENNReal.ofReal (∫ y, ψ (G_map W (h' y) φ) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal (integrable_of_norm_le
              (hψc.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable
              (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hψb _).1]; exact (hψb _).2))
              (ae_of_all _ fun _ => (hψb _).1)).symm
          rw [hL, hR1, ← ENNReal.ofReal_measureReal (measure_ne_top P _),
            ← ENNReal.ofReal_mul (integral_nonneg fun _ => (hψb _).1)] at h
          exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (hψb _).1)
            (mul_nonneg (integral_nonneg fun _ => (hψb _).1) ENNReal.toReal_nonneg)).1 h
        have hcos := hreal_part (fun t => Real.cos t + 1) (Real.continuous_cos.add continuous_const)
          (fun t => ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩)
        have hsin := hreal_part (fun t => Real.sin t + 1) (Real.continuous_sin.add continuous_const)
          (fun t => ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩)
        have h1_int : (∫ _ in U_fn ⁻¹' T_W, (1 : ℝ) ∂P) = P.real (U_fn ⁻¹' T_W) := by simp
        have hcos' : (∫ x in U_fn ⁻¹' T_W, Real.cos (G_map W (h' x) φ) ∂P) =
            (∫ y, Real.cos (G_map W (h' y) φ) ∂P) * P.real (U_fn ⁻¹' T_W) := by
          rw [integral_add (integrable_of_norm_le (Real.continuous_cos.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable
                (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)) (integrable_const 1),
            integral_add (integrable_of_norm_le (Real.continuous_cos.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable
                (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)) (integrable_const 1),
            h1_int, show (∫ _, (1 : ℝ) ∂P) = 1 by simp] at hcos
          linarith
        have hsin' : (∫ x in U_fn ⁻¹' T_W, Real.sin (G_map W (h' x) φ) ∂P) =
            (∫ y, Real.sin (G_map W (h' y) φ) ∂P) * P.real (U_fn ⁻¹' T_W) := by
          rw [integral_add (integrable_of_norm_le (Real.continuous_sin.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable
                (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)) (integrable_const 1),
            integral_add (integrable_of_norm_le (Real.continuous_sin.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable
                (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)) (integrable_const 1),
            h1_int, show (∫ _, (1 : ℝ) ∂P) = 1 by simp] at hsin
          linarith
        have hcis_split : ∀ t : ℝ, cis t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := fun t => by
          unfold cis; rw [mul_comm Complex.I, Complex.exp_mul_I]; ring
        simp_rw [hcis_split]
        rw [integral_add (Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))) |> fun hm =>
              integrable_of_norm_le hm.aestronglyMeasurable (ae_of_all _ fun _ => by simpa using Real.abs_cos_le_one _))
            ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm)))).mul_const _ |> fun hm =>
              integrable_of_norm_le hm.aestronglyMeasurable (ae_of_all _ fun _ => by simpa using Real.abs_sin_le_one _)),
          integral_add (Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))) |> fun hm =>
              integrable_of_norm_le hm.aestronglyMeasurable (ae_of_all _ fun _ => by simpa using Real.abs_cos_le_one _))
            ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm)))).mul_const _ |> fun hm =>
              integrable_of_norm_le hm.aestronglyMeasurable (ae_of_all _ fun _ => by simpa using Real.abs_sin_le_one _)),
          integral_mul_const, integral_mul_const,
          Complex.ofRealCLM.integral_comp_comm (integrable_of_norm_le (Real.continuous_cos.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)),
          Complex.ofRealCLM.integral_comp_comm (integrable_of_norm_le (Real.continuous_sin.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)),
          Complex.ofRealCLM.integral_comp_comm (integrable_of_norm_le (Real.continuous_cos.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)),
          Complex.ofRealCLM.integral_comp_comm (integrable_of_norm_le (Real.continuous_sin.measurable.comp ((measurable_distOn_apply φ).comp (hGsp.1.comp hh'm))).aestronglyMeasurable (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _))]
        change ((∫ x in U_fn ⁻¹' T_W, Real.cos (G_map W (h' x) φ) ∂P : ℝ) : ℂ) +
            ((∫ x in U_fn ⁻¹' T_W, Real.sin (G_map W (h' x) φ) ∂P : ℝ) : ℂ) * Complex.I =
          (((∫ y, Real.cos (G_map W (h' y) φ) ∂P : ℝ) : ℂ) +
            ((∫ y, Real.sin (G_map W (h' y) φ) ∂P : ℝ) : ℂ) * Complex.I) * (P.real (U_fn ⁻¹' T_W) : ℂ)
        rw [hcos', hsin']; push_cast; ring
      -- Evaluate `∫ y, cis (G_map W (h' y) φ) ∂P = charGaussian 0 (greenCov (points (V_of W)) φ φ)`!
      have hG_char : (∫ y, cis (G_map W (h' y) φ) ∂P) = charGaussian 0 (greenCov (points (V_of W)) φ φ) := by
        have hG := hGsp.2.1.gaussian.hasGaussianLaw_eval φ
        have hLaw := hG.map_eq_gaussianReal
        have hm0 := hGsp.2.1.centered φ
        have hCov := hGsp.2.1.covariance_eq' φ φ
        have hvar := covariance_self hG.aemeasurable
        have hnn : 0 ≤ greenCov (points (V_of W)) φ φ := by
          change 0 ≤ zeroGFFTestCov (V_of W) φ φ; rw [← hCov, hvar]; exact variance_nonneg _ _
        have hch := congrArg (fun μ : Measure ℝ => charFun μ 1) hLaw
        rw [charFun_apply_real, integral_map hG.aemeasurable (by fun_prop), charFun_gaussianReal] at hch
        simp only [one_mul, hm0, ← hvar, hCov, Real.coe_toNNReal _ hnn] at hch
        simpa [cis, charGaussian, mul_comm] using hch
      rw [hBoch_ind, hG_char]
      have hcongr : (∫ x in B ∩ {x | O n x = W}, charGaussian 0 (greenCov (points (V_of (O n x))) φ φ) ∂P) =
          ∫ _ in B ∩ {x | O n x = W}, charGaussian 0 (greenCov (points (V_of W)) φ φ) ∂P :=
        setIntegral_congr_ae (hBm_P.nullMeasurableSet.inter (hEW_eq.nullMeasurableSet_iff.2 (hZ.nullMeasurableSet_preimage hDW_m)))
          (ae_of_all _ fun x ⟨_, hOW⟩ => by rw [hOW])
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]; rfl
    -- Sum `hper_W` over the countable disjoint partition `{O n x = W}` (`W ∈ S_act n`)!
    by_cases hne : (S_act n).Nonempty
    · obtain ⟨Wseq, hWseq⟩ := (hS_act_count n).exists_eq_range hne
      -- Use `Nat.find` / injective enumeration (or `Set.Countable.exists_eq_range` + disjointify indices `i` where `Wseq i ∉ {Wseq j | j < i}`)!
      -- Even simpler: `Countable (S_act n)` gives `f : S_act n ↪ ℕ`, use `tsum` over `S_act n`!
      letI : Countable (S_act n) := (hS_act_count n).to_subtype
      have hdisj : Pairwise (Disjoint on fun W : S_act n => B ∩ {x | O n x = W.1}) := fun W₁ W₂ hne' =>
        Set.disjoint_left.2 fun x ⟨_, h1⟩ ⟨_, h2⟩ => hne' (Subtype.ext (h1.symm.trans h2))
      have hun_ae : (B : Set Ω) =ᵐ[P] ⋃ W : S_act n, (B ∩ {x | O n x = W.1}) := by
        filter_upwards [hO_act n] with x hx
        exact propext ⟨fun hxB => mem_iUnion.2 ⟨⟨O n x, hx⟩, hxB, rfl⟩, fun hxU => (mem_iUnion.1 hxU).choose_spec.1⟩
      have hmeas_W : ∀ W : S_act n, NullMeasurableSet (B ∩ {x | O n x = W.1}) P := fun W => by
        obtain ⟨E, hEm, hEae⟩ := hO_Z n W.1 W.2.1
        exact hBm_P.nullMeasurableSet.inter (hEae.nullMeasurableSet_iff.2 ((N21_1Pair.readSigma_le P _) _ hEm).nullMeasurableSet)
      have hint_L : IntegrableOn (fun x => cis (X n x φ)) (⋃ W : S_act n, B ∩ {x | O n x = W.1}) P :=
        (integrable_of_norm_le ((continuous_cis.measurable.comp (measurable_distOn_apply φ)).comp_aemeasurable (hX_aem n)).aestronglyMeasurable
          (ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])).integrableOn
      have hint_R : IntegrableOn (fun x => charGaussian 0 (greenCov (points (V_of (O n x))) φ φ))
          (⋃ W : S_act n, B ∩ {x | O n x = W.1}) P := by
        -- Measurable since `O n` takes countable values in `S_act n` a.s., and norm ≤ 1!
        refine (integrable_of_norm_le ?_ ?_).integrableOn
        · -- `AEMeasurable` via countable partition `S_act n`!
          have hae_meas : AEMeasurable (fun x => charGaussian 0 (greenCov (points (V_of (O n x))) φ φ)) P := by
            let f_val (k : ℕ) : ℂ := charGaussian 0 (greenCov (points (V_of (Wseq k))) φ φ)
            have hEn : ∀ k, ∃ E : Set Ω, MeasurableSet E ∧ {x | O n x = Wseq k} =ᵐ[P] E := fun k => by
              have hWk : Wseq k ∈ S_act n := hWseq ▸ mem_range_self k
              obtain ⟨E, hEm, hEae⟩ := hO_Z n (Wseq k) hWk.1
              exact ⟨E, (N21_1Pair.readSigma_le P _) _ hEm, hEae⟩
            choose E hEm hEae using hEn
            let D (k : ℕ) : Set Ω := E k \ ⋃ j ∈ Finset.range k, E j
            have hDm (k : ℕ) : MeasurableSet (D k) := (hEm k).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hEm j)
            let kOf (x : Ω) : ℕ := sInf {k : ℕ | x ∈ D k}
            have hkOf_m : Measurable kOf := measurable_to_countable fun m => by
              by_cases hm0 : m = 0
              · subst hm0; have heq : kOf ⁻¹' {0} = D 0 ∪ ⋂ j : ℕ, (D j)ᶜ := by
                  ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
                  by_cases hex : ∃ j, x ∈ D j
                  · exact ⟨fun h0 => Or.inl (h0 ▸ Nat.sInf_mem hex), fun h => h.elim (fun h0 => Nat.eq_zero_of_le_zero (Nat.sInf_le h0))
                      (fun hall => (hex.elim fun j hj => absurd hj (hall j)))⟩
                  · push_neg at hex; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hex j]; simp [hemp, hex]
                rw [heq]; exact (hDm 0).union (MeasurableSet.iInter fun j => (hDm j).compl)
              · have heq : kOf ⁻¹' {m} = D m ∩ ⋂ j ∈ Finset.range m, (D j)ᶜ := by
                  ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
                  constructor
                  · intro hm; have hex : ∃ j, x ∈ D j := by by_contra hn; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hn]; rw [hemp, Nat.sInf_empty] at hm; exact hm0 hm.symm
                    exact ⟨hm ▸ Nat.sInf_mem hex, fun j hjm hj => not_le.2 hjm (hm ▸ Nat.sInf_le hj)⟩
                  · rintro ⟨hm, hprev⟩; refine le_antisymm (Nat.sInf_le hm) ?_; by_contra hlt; push_neg at hlt; exact hprev _ hlt (Nat.sInf_mem ⟨m, hm⟩)
                rw [heq]; exact (hDm m).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hDm j).compl)
            refine ⟨fun x => f_val (kOf x), (measurable_of_countable f_val).comp hkOf_m, ?_⟩
            filter_upwards [hO_act n, ae_all_iff.2 hEae] with x hxA hxE
            have hexE : ∃ k, x ∈ E k := by rw [hWseq] at hxA; obtain ⟨k, hk⟩ := hxA; exact ⟨k, (hxE k).mp hk.symm⟩
            set k₀ := Nat.find hexE
            have hk₀D : x ∈ D k₀ := ⟨Nat.find_spec hexE, by simp only [mem_iUnion, Finset.mem_range, not_exists]; intro j hjk hjE; exact Nat.find_min hexE hjk hjE⟩
            have hkOf_eq : kOf x = k₀ := le_antisymm (Nat.sInf_le hk₀D) (le_csInf ⟨k₀, hk₀D⟩ fun j hj => Nat.find_min' hexE hj.1)
            have hOW : O n x = Wseq k₀ := (hxE k₀).mpr (Nat.find_spec hexE)
            simp [hkOf_eq, f_val, hOW]
          exact hae_meas.aestronglyMeasurable
        · filter_upwards [hO_act n] with x hx
          have hAdmW := hAdm_V n (O n x) hx.1 hx.2
          have hGsp := hG_map_spec (O n x) hx.1 hAdmW.1 hAdmW.2.2
          have hnn : 0 ≤ greenCov (points (V_of (O n x))) φ φ := by
            have hCov := hGsp.2.1.covariance_eq' φ φ
            have hvar := covariance_self (hGsp.2.1.gaussian.hasGaussianLaw_eval φ).aemeasurable
            change 0 ≤ zeroGFFTestCov (V_of (O n x)) φ φ; rw [← hCov, hvar]; exact variance_nonneg _ _
          unfold charGaussian; rw [Complex.norm_exp]
          simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re]
          exact Real.exp_le_one_iff.2 (by linarith)
      rw [setIntegral_congr_set hun_ae, setIntegral_congr_set hun_ae,
        integral_iUnion₀ hmeas_W hdisj hint_L, integral_iUnion₀ hmeas_W hdisj hint_R]
      exact tsum_congr fun W => hper_W W.1 W.2
    · have h0 : ∀ᵐ x ∂P, False := (hO_act n).mono fun x hx => hne ⟨O n x, hx⟩
      have hP0 : P = 0 := by rw [← Measure.measure_univ_eq_zero, ← ae_iff]; exact h0.mono fun _ h => h.elim
      simp [hP0]
  -- Step 3: `L²` Cauchy convergence on `A_K := {x | greenCov (points (A x)) φ φ ≤ K}` → convergence in probability `X n · φ → L φ`!
  have hLim_ex : ∀ φ : Test b.U, ∃ Lφ : Ω → ℝ, Measurable Lφ ∧
      TendstoInMeasure P (fun n x => X n x φ) atTop Lφ := by
    intro φ
    -- For every `m ≤ n` and every `W₁ ∈ S_act m`, `W₂ ∈ S_act n` with `P {O m = W₁ ∧ O n = W₂} > 0`,
    -- `∫ x in {O m = W₁ ∧ O n = W₂ ∧ greenCov A φ φ ≤ K}, (X n x φ - X m x φ)^2 ∂P = (greenCov V(W₂) φ φ - greenCov V(W₁) φ φ) * P.real (...)`!
    have hL2_K : ∀ (K : ℕ) {m n : ℕ} (hmn : m ≤ n),
        let A_K := {x : Ω | greenCov (points (A x)) φ φ ≤ (K : ℝ)}
        IntegrableOn (fun x => (X n x φ - X m x φ) ^ 2) A_K P ∧
        (∫ x in A_K, (X n x φ - X m x φ) ^ 2 ∂P) =
          ∫ x in A_K, (greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ) ∂P := by
      intro K m n hmn A_K
      have hAK_Z : Known P (readSigma P Z) A_K := by
        -- `A_K = A ⁻¹' {W | greenCov (points W) φ φ ≤ K}` and `hcov_meas φ` + `Recovers P Z A`!
        obtain ⟨_, fA, hfAm, hfAae⟩ := hRecA
        have hnm : NullMeasurableSet {W : Window | greenCov (points W) φ φ ≤ (K : ℝ)} (P.map A) :=
          (hcov_meas φ).nullMeasurableSet_preimage measurableSet_Iic
        obtain ⟨S_m, hS_m, hS_ae⟩ := hnm.exists_measurable_subset_ae_eq
        obtain ⟨E_S, hES_m, hES_ae⟩ := known_readSigma_preimage hZ (hfAm hS_m)
        refine ⟨E_S, hES_m, ?_⟩
        have h1 := ae_of_ae_map hAm (Filter.EventuallyEq.symm hS_ae)
        filter_upwards [hfAae, h1, hES_ae] with x hfx hSx hEx
        have hEx' : (fA (Z x) ∈ S_m) ↔ x ∈ E_S := hEx
        change (A x ∈ {W | greenCov (points W) φ φ ≤ (K : ℝ)}) = (x ∈ E_S)
        rw [← hfx]; exact hSx.trans (propext hEx')
      -- Partition `A_K` over countable `(W₁, W₂)` with `O m x = W₁ ∧ O n x = W₂` and `P > 0`!
      let Pairs := {p : Window × Window | p.1 ∈ S_act m ∧ p.2 ∈ S_act n ∧ 0 < P {x | O m x = p.1 ∧ O n x = p.2}}
      have hPairs_c : Pairs.Countable := ((hS_act_count m).prod (hS_act_count n)).mono fun _ h => ⟨h.1, h.2.1⟩
      have hO_pair : ∀ᵐ x ∂P, (O m x, O n x) ∈ Pairs := by
        have h0 : P (⋃ p ∈ {p : Window × Window | p.1 ∈ S_act m ∧ p.2 ∈ S_act n ∧
            P {x | O m x = p.1 ∧ O n x = p.2} = 0}, {x | O m x = p.1 ∧ O n x = p.2}) = 0 :=
          measure_biUnion_null (((hS_act_count m).prod (hS_act_count n)).mono fun _ h => ⟨h.1, h.2.1⟩) fun _ h => h.2.2
        filter_upwards [hO_act m, hO_act n, compl_mem_ae_iff.2 (by rwa [compl_compl] : P _ᶜᶜ = 0)] with x h1 h2 hnot
        exact ⟨h1, h2, pos_iff_ne_zero.2 fun hz => hnot (mem_biUnion ⟨h1, h2, hz⟩ ⟨rfl, rfl⟩)⟩
      have hper_p : ∀ p ∈ Pairs,
          let E_p := A_K ∩ {x | O m x = p.1 ∧ O n x = p.2}
          (∫ x in E_p, (X n x φ - X m x φ) ^ 2 ∂P) =
            ∫ x in E_p, (greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ) ∂P := fun p hp => by
        rcases p with ⟨W₁, W₂⟩
        obtain ⟨hW₁, hW₂, hpos⟩ := hp
        intro E_p
        have hAdm1 := hAdm_V m W₁ hW₁.1 hW₁.2
        have hAdm2 := hAdm_V n W₂ hW₂.1 hW₂.2
        have hG1 := hG_map_spec W₁ hW₁.1 hAdm1.1 hAdm1.2.2
        have hG2 := hG_map_spec W₂ hW₂.1 hAdm2.1 hAdm2.2.2
        have h21 : W₂ ≤ W₁ := by
          by_contra hnot
          have hanti_mn : ∀ᵐ x ∂P, O n x ≤ O m x := by
            have hanti_all : ∀ᵐ x ∂P, ∀ k, O (k + 1) x ≤ O k x := ae_all_iff.2 hO_anti
            filter_upwards [hanti_all] with x hx
            exact (antitone_nat_of_succ_le hx) hmn
          have h0 : P {x | O m x = W₁ ∧ O n x = W₂} = 0 :=
            measure_mono_null (fun x ⟨h1, h2⟩ hle => hnot (h1 ▸ h2 ▸ hle)) (ae_iff.1 hanti_mn)
          exact hpos.ne' h0
        have hV12 : V_of W₁ ≤ V_of W₂ := fun z ⟨hzU, hzn1⟩ => ⟨hzU, fun hcl2 => hzn1 (closure_mono h21 hcl2)⟩
        obtain ⟨hInd_pair, hDiff_sq⟩ := markov_nested_indep_and_diff_sq hV12 (hV_le_U W₂) hAdm1.2.2 hAdm2.2.2
          hh'm hG1.1 hG2.1 hG1.2.1 hG2.2.1 hG1.2.2.2.2 hG2.2.2.2.2 hG2.2.2.2.1
        -- Use `LocalOn` on `W₂` + `hInd_pair`: `g₁(h') = (G_map W₂ h' φ - G_map W₁ h' φ)^2` is independent of `Z_{W₂}`!
        obtain ⟨K_W2, hKW2, hGiven2, hCI2⟩ := hLoc W₂ hW₂.1 hAdm2.1 hAdm2.2.1
        letI := hKW2
        let Z_W2 : Ω → Option Y := fun x => if b.wall (A x) ⊆ points W₂ then some (Z x) else none
        -- `E_p` is in `readSigma P Z` and `E_p ⊆ {b.wall (A x) ⊆ points W₂}` a.s., so `E_p =ᵐ[P] Z_W2 ⁻¹' (Option.some '' D_p)`!
        obtain ⟨E1, hE1m, hE1ae⟩ := hO_Z m W₁ hW₁.1
        obtain ⟨E2, hE2m, hE2ae⟩ := hO_Z n W₂ hW₂.1
        obtain ⟨EA, hEAm, hEAae⟩ := hAK_Z
        obtain ⟨_, ⟨D_p, hDp_m, rfl⟩, hDp_ae⟩ := N30_2ReadIndependence.known_of_readSigma _ ((hEAm.inter hE1m).inter hE2m)
        have hEp_eq : (E_p : Set Ω) =ᵐ[P] Z_W2 ⁻¹' (Option.some '' D_p) := by
          filter_upwards [hEAae, hE1ae, hE2ae, hDp_ae, hwall_sub_O n] with x h1 h2 h3 h4 hwall
          have hE_iff : x ∈ E_p ↔ Z x ∈ D_p := by
            have hA' : (x ∈ A_K) ↔ x ∈ EA := h1
            have h1' : (O m x = W₁) ↔ x ∈ E1 := h2
            have h2' : (O n x = W₂) ↔ x ∈ E2 := h3
            have h4' : (x ∈ (EA ∩ E1) ∩ E2) ↔ Z x ∈ D_p := h4
            exact (by simp [E_p, hA', h1', h2', and_assoc]).trans h4'
          refine propext ⟨fun hx => ?_, fun hx => ?_⟩
          · have hwall2 : b.wall (A x) ⊆ points W₂ := hx.2.2 ▸ hwall
            exact ⟨Z x, hE_iff.1 hx, by simp [Z_W2, hwall2]⟩
          · obtain ⟨y, hyD, hyEq⟩ := hx
            by_cases hw2 : b.wall (A x) ⊆ points W₂
            · simp only [Z_W2, if_pos hw2, Option.some.injEq] at hyEq; subst hyEq; exact hE_iff.2 hyD
            · simp [Z_W2, hw2] at hyEq
        -- Now compute `∫⁻ x in E_p, ENNReal.ofReal ((G_map W₂ (h' x) φ - G_map W₁ (h' x) φ)^2) ∂P` via `hCI2` + `hInd_pair`!
        let g_sq : Fld b.U → ℝ≥0∞ := fun T => ENNReal.ofReal ((G_map W₂ T φ - G_map W₁ T φ) ^ 2)
        have hg_sq_m : Measurable g_sq := ENNReal.measurable_ofReal.comp
          ((((measurable_distOn_apply φ).comp hG2.1).sub ((measurable_distOn_apply φ).comp hG1.1)).pow_const 2)
        have hlint_ind : (∫⁻ x, (Option.some '' D_p).indicator (fun _ => (1 : ℝ≥0∞)) (Z_W2 x) * g_sq (h' x) ∂P) =
            (∫⁻ y, g_sq (h' y) ∂P) * P (Z_W2 ⁻¹' (Option.some '' D_p)) := by
          -- Same 10-line argument as `indep_markov_of_localOn` with `g₂ = 1` and `hInd_pair`!
          have hloc_eq2 : (fun ω => b.gauge.localize W₂ (h' ω)) =ᵐ[P]
              fun ω => b.gauge.localize W₂ (b.gauge.pin (h' ω - G_map W₂ (h' ω))) := by
            filter_upwards [hG2.2.2.1] with ω hω
            rw [hloc_pin W₂ hAdm2.1 hAdm2.2.1]
            have hres : restrictField W₂ (h' ω - G_map W₂ (h' ω)) = restrictField W₂ (h' ω) := by
              refine N25_2Pin.fld_ext fun ψ => ?_
              rw [N25_2.restrictField_eq hAdm2.1, N25_2.restrictField_eq hAdm2.1, restrictDist_apply, restrictDist_apply, ContinuousLinearMap.sub_apply]
              let ψ_out : TestOn (outsideOpens (V_of W₂) b.U) :=
                ⟨testIncl W₂ b.U ψ, (testIncl W₂ b.U ψ).contDiff, (testIncl W₂ b.U ψ).hasCompactSupport, fun z hz => by
                  have h1 : z ∈ points W₂ := by
                    have hs : tsupport (testIncl W₂ b.U ψ : ℂ → ℝ) = tsupport (ψ : ℂ → ℝ) := by congr 1; exact coe_testIncl hAdm2.1 ψ
                    rw [hs] at hz; exact ψ.tsupport_subset hz
                  exact ⟨hAdm2.1 h1, fun hcl => Set.disjoint_left.1 (hV_disj W₂) h1 hcl⟩⟩
              have hteq : testIncl (outsideOpens (V_of W₂) b.U) b.U ψ_out = testIncl W₂ b.U ψ := by
                ext z; exact coe_testIncl (sdiff_subset : outsideOpens (V_of W₂) b.U ≤ b.U) ψ_out
              have h0 : G_map W₂ (h' ω) (testIncl W₂ b.U ψ) = 0 := by
                have := congrArg (fun T : Fld (outsideOpens (V_of W₂) b.U) => T ψ_out) hω
                simpa [restrictDist_apply, hteq] using this
              rw [h0, sub_zero]
            unfold Gauge.localize; rw [hres]
          let L2 : Ω → Fld W₂ := fun ω => b.gauge.localize W₂ (h' ω)
          have hL2m : Measurable L2 := (hloc_m W₂ hAdm2.1 hAdm2.2.1).comp hh'm
          let Φ₁ : Fld W₂ → ℝ≥0∞ := fun u => ∫⁻ T, g_sq T ∂K_W2 u
          have hΦ₁m : Measurable Φ₁ := MeasureTheory.Measurable.lintegral_kernel_prod_right (hg_sq_m.comp measurable_snd)
          haveI : IsProbabilityMeasure (P.map L2) := Measure.isProbabilityMeasure_map hL2m.aemeasurable
          have hΦ_const : ∀ᵐ u ∂(P.map L2), Φ₁ u = ∫⁻ y, g_sq (h' y) ∂P := by
            refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΦ₁m measurable_const fun s hs _ => ?_
            rw [setLIntegral_map hs hΦ₁m hL2m.aemeasurable, ← setLIntegral_given_kernel hGiven2 hs hg_sq_m,
              setLIntegral_const, Measure.map_apply hL2m hs]
            have hset_ae : (L2 ⁻¹' s : Set Ω) =ᵐ[P] (fun ω => b.gauge.localize W₂ (b.gauge.pin (h' ω - G_map W₂ (h' ω)))) ⁻¹' s :=
              hloc_eq2.mono fun ω hω => propext (by simp [L2, hω])
            rw [setLIntegral_congr hset_ae, measure_congr hset_ae]
            let g_pair : Fld b.U × Fld b.U → ℝ≥0∞ := fun q => ENNReal.ofReal ((q.2 φ - q.1 φ) ^ 2)
            have hg_pair_m : Measurable g_pair := ENNReal.measurable_ofReal.comp
              ((((measurable_distOn_apply φ).comp measurable_snd).sub ((measurable_distOn_apply φ).comp measurable_fst)).pow_const 2)
            let h_ind : Fld b.U → ℝ≥0∞ := (b.gauge.localize W₂ ⁻¹' s).indicator (fun _ => 1)
            have hh_ind_m : Measurable h_ind := measurable_const.indicator ((hloc_m W₂ hAdm2.1 hAdm2.2.1) hs)
            have hM2_m : Measurable (fun ω => b.gauge.pin (h' ω - G_map W₂ (h' ω))) :=
              hpin_m.comp (measurable_distOn_iff.2 fun ψ => ((measurable_distOn_apply ψ).comp hh'm).sub ((measurable_distOn_apply ψ).comp (hG2.1.comp hh'm)))
            have hind_eq := (hInd_pair.comp hg_pair_m hh_ind_m).lintegral_mul
              (hg_pair_m.comp ((hG1.1.comp hh'm).prodMk (hG2.1.comp hh'm))) (hh_ind_m.comp hM2_m)
            rw [← lintegral_indicator ((hloc_m W₂ hAdm2.1 hAdm2.2.1 |>.comp hM2_m) hs)]
            have h1' : ((fun ω => b.gauge.localize W₂ (b.gauge.pin (h' ω - G_map W₂ (h' ω)))) ⁻¹' s).indicator (fun ω => g_sq (h' ω)) =
                fun ω => g_pair (G_map W₁ (h' ω), G_map W₂ (h' ω)) * h_ind (b.gauge.pin (h' ω - G_map W₂ (h' ω))) := by
              funext ω; by_cases h : b.gauge.localize W₂ (b.gauge.pin (h' ω - G_map W₂ (h' ω))) ∈ s <;> simp [g_sq, g_pair, h_ind, h]
            have h2' : (∫⁻ ω, h_ind (b.gauge.pin (h' ω - G_map W₂ (h' ω))) ∂P) =
                P ((fun ω => b.gauge.localize W₂ (b.gauge.pin (h' ω - G_map W₂ (h' ω)))) ⁻¹' s) := by
              have : (fun ω => h_ind (b.gauge.pin (h' ω - G_map W₂ (h' ω)))) =
                  ((fun ω => b.gauge.localize W₂ (b.gauge.pin (h' ω - G_map W₂ (h' ω)))) ⁻¹' s).indicator (fun _ => 1) := by
                funext ω; by_cases h : b.gauge.localize W₂ (b.gauge.pin (h' ω - G_map W₂ (h' ω))) ∈ s <;> simp [h_ind, h]
              rw [this, lintegral_indicator_const ((hloc_m W₂ hAdm2.1 hAdm2.2.1 |>.comp hM2_m) hs), one_mul]
            rw [h1', hind_eq, h2']; rfl
          rw [hCI2 _ _ (measurable_const.indicator (measurableSet_option_some_image hDp_m)) hg_sq_m]
          have hcongr : (fun x => (Option.some '' D_p).indicator (fun _ => (1 : ℝ≥0∞)) (Z_W2 x) * Φ₁ (L2 x)) =ᵐ[P]
              fun x => (Option.some '' D_p).indicator (fun _ => (1 : ℝ≥0∞)) (Z_W2 x) * (∫⁻ y, g_sq (h' y) ∂P) :=
            (ae_of_ae_map hL2m.aemeasurable hΦ_const).mono fun x hx => by rw [hx]
          change (∫⁻ x, (Option.some '' D_p).indicator (fun _ => (1 : ℝ≥0∞)) (Z_W2 x) * Φ₁ (L2 x) ∂P) = _
          rw [lintegral_congr_ae hcongr]
          have heq_f : (fun x => (Option.some '' D_p).indicator (fun _ => (1 : ℝ≥0∞)) (Z_W2 x) * (∫⁻ y, g_sq (h' y) ∂P)) =
              (Z_W2 ⁻¹' (Option.some '' D_p)).indicator (fun _ => ∫⁻ y, g_sq (h' y) ∂P) := by
            funext x; by_cases h : Z_W2 x ∈ Option.some '' D_p <;> simp [h]
          rw [heq_f, lintegral_indicator_const₀ ((hEp_eq.symm.nullMeasurableSet_iff.1)
            (hEp_eq.nullMeasurableSet_iff.2 (hZ.nullMeasurableSet_preimage hDp_m |> fun _ => by
              -- `Z_W2 ⁻¹' (some '' D_p)` equals `E_p` a.s., which is `NullMeasurableSet` since `EA, E1, E2` are measurable!
              exact ((hEAm.inter hE1m).inter hE2m |> fun h =>
                (N21_1Pair.readSigma_le P _) _ h).nullMeasurableSet |> fun hnm =>
                (hEAae.inter hE1ae |>.inter hE2ae).symm.nullMeasurableSet_iff.1 hnm)))]
        -- Convert `hlint_ind` to Bochner integral!
        have hint_all : Integrable (fun y => (G_map W₂ (h' y) φ - G_map W₁ (h' y) φ) ^ 2) P :=
          ((hG2.2.1.gaussian.hasGaussianLaw_eval φ).memLp_two.sub (hG1.2.1.gaussian.hasGaussianLaw_eval φ).memLp_two).integrable_sq
        have hL_eq : (∫⁻ x, (Option.some '' D_p).indicator (fun _ => (1 : ℝ≥0∞)) (Z_W2 x) * g_sq (h' x) ∂P) =
            ENNReal.ofReal (∫ x in E_p, (X n x φ - X m x φ) ^ 2 ∂P) := by
          have h1 : (fun x => (Option.some '' D_p).indicator (fun _ => (1 : ℝ≥0∞)) (Z_W2 x) * g_sq (h' x)) =ᵐ[P]
              E_p.indicator (fun x => ENNReal.ofReal ((X n x φ - X m x φ) ^ 2)) := by
            filter_upwards [hEp_eq] with x hx
            have hx' : x ∈ E_p ↔ Z_W2 x ∈ Option.some '' D_p := hx
            by_cases h : x ∈ E_p
            · simp only [indicator_of_mem h, indicator_of_mem (hx'.1 h), one_mul, g_sq, X, h.2.1, h.2.2]
            · simp [h, fun h' => h (hx'.2 h')]
          rw [lintegral_congr_ae h1, lintegral_indicator₀ (((hEAm.inter hE1m).inter hE2m |> fun hm =>
              (N21_1Pair.readSigma_le P _) _ hm).nullMeasurableSet |> fun hnm =>
              (hEAae.inter hE1ae |>.inter hE2ae).symm.nullMeasurableSet_iff.1 hnm)]
          have hsub_int : IntegrableOn (fun x => (X n x φ - X m x φ) ^ 2) E_p P := by
            refine hint_all.integrableOn.congr_fun_ae ?_
            exact ae_restrict_of_ae (ae_of_all _ fun _ => rfl) |> fun _ => by
              refine (ae_restrict_iff'₀ (((hEAm.inter hE1m).inter hE2m |> fun hm =>
                (N21_1Pair.readSigma_le P _) _ hm).nullMeasurableSet |> fun hnm =>
                (hEAae.inter hE1ae |>.inter hE2ae).symm.nullMeasurableSet_iff.1 hnm)).2
                (ae_of_all _ fun x hx => by simp [X, hx.2.1, hx.2.2])
          exact (ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun _ => sq_nonneg _)).symm
        have hR_eq : (∫⁻ y, g_sq (h' y) ∂P) * P (Z_W2 ⁻¹' (Option.some '' D_p)) =
            ENNReal.ofReal ((greenCov (points (V_of W₂)) φ φ - greenCov (points (V_of W₁)) φ φ) * P.real E_p) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_all (ae_of_all _ fun _ => sq_nonneg _),
            hDiff_sq φ, ← measure_congr hEp_eq, ← ENNReal.ofReal_measureReal (measure_ne_top P E_p),
            ← ENNReal.ofReal_mul (by rw [← hDiff_sq φ]; exact integral_nonneg fun _ => sq_nonneg _)]
        rw [hL_eq, hR_eq] at hlint_ind
        have heq_real : (∫ x in E_p, (X n x φ - X m x φ) ^ 2 ∂P) =
            (greenCov (points (V_of W₂)) φ φ - greenCov (points (V_of W₁)) φ φ) * P.real E_p :=
          (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
            (mul_nonneg (by rw [← hDiff_sq φ]; exact integral_nonneg fun _ => sq_nonneg _) ENNReal.toReal_nonneg)).1 hlint_ind
        rw [heq_real]
        have hcongr_R : (∫ x in E_p, (greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ) ∂P) =
            ∫ _ in E_p, (greenCov (points (V_of W₂)) φ φ - greenCov (points (V_of W₁)) φ φ) ∂P :=
          setIntegral_congr_ae (((hEAm.inter hE1m).inter hE2m |> fun hm =>
              (N21_1Pair.readSigma_le P _) _ hm).nullMeasurableSet |> fun hnm =>
              (hEAae.inter hE1ae |>.inter hE2ae).symm.nullMeasurableSet_iff.1 hnm)
            (ae_of_all _ fun x hx => by rw [hx.2.1, hx.2.2])
        rw [hcongr_R, setIntegral_const, smul_eq_mul, mul_comm]
      -- Sum `hper_p` over countable `Pairs` via `lintegral_iUnion₀` + `ofReal_integral_eq_lintegral_ofReal`!
      letI : Countable Pairs := hPairs_c.to_subtype
      have hdisj : Pairwise (Disjoint on fun p : Pairs => A_K ∩ {x | O m x = p.1.1 ∧ O n x = p.1.2}) :=
        fun p₁ p₂ hne => Set.disjoint_left.2 fun x ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩ =>
          hne (Subtype.ext (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b)))
      have hun_ae : (A_K : Set Ω) =ᵐ[P] ⋃ p : Pairs, (A_K ∩ {x | O m x = p.1.1 ∧ O n x = p.1.2}) := by
        filter_upwards [hO_pair] with x hx
        exact propext ⟨fun hxA => mem_iUnion.2 ⟨⟨(O m x, O n x), hx⟩, hxA, rfl, rfl⟩,
          fun hxU => (mem_iUnion.1 hxU).choose_spec.1⟩
      have hmeas_p : ∀ p : Pairs, NullMeasurableSet (A_K ∩ {x | O m x = p.1.1 ∧ O n x = p.1.2}) P := fun p => by
        obtain ⟨EA, hEAm, hEAae⟩ := hAK_Z
        obtain ⟨E1, hE1m, hE1ae⟩ := hO_Z m p.1.1 p.2.1.1
        obtain ⟨E2, hE2m, hE2ae⟩ := hO_Z n p.1.2 p.2.2.1.1
        exact ((hEAae.inter hE1ae |>.inter hE2ae).symm.nullMeasurableSet_iff.1
          (((N21_1Pair.readSigma_le P _) _ ((hEAm.inter hE1m).inter hE2m)).nullMeasurableSet)) |> fun h => by
            simpa [inter_assoc] using h
      -- Note the RHS integrand is bounded by `K` on `A_K` (since `0 ≤ greenCov V(O m) ≤ greenCov V(O n) ≤ greenCov A ≤ K`!),
      -- so both sides are integrable on `A_K` (using Tonelli `lintegral_iUnion₀` to deduce finiteness of the LHS too)!
      have hR_bdd : ∀ᵐ x ∂(P.restrict A_K), 0 ≤ greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ ∧
          greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ ≤ (K : ℝ) := by
        have hanti_mn : ∀ᵐ x ∂P, O n x ≤ O m x := (ae_all_iff.2 hO_anti).mono fun x hx => (antitone_nat_of_succ_le hx) hmn
        refine (ae_restrict_iff'₀ (by
          obtain ⟨EA, hEAm, hEAae⟩ := hAK_Z
          exact hEAae.symm.nullMeasurableSet_iff.1 ((N21_1Pair.readSigma_le P _) _ hEAm).nullMeasurableSet)).2 ?_
        filter_upwards [hO_act m, hO_act n, hanti_mn, hwall_sub_O n, hAU, hAdmA] with x hmA hnA hle hwall hAUx hAdmAx hxK
        have hAdm1 := hAdm_V m (O m x) hmA.1 hmA.2
        have hAdm2 := hAdm_V n (O n x) hnA.1 hnA.2
        have hV12 : V_of (O m x) ≤ V_of (O n x) := fun z ⟨hzU, hzn1⟩ => ⟨hzU, fun hcl2 => hzn1 (closure_mono hle hcl2)⟩
        have hV2A : V_of (O n x) ≤ A x := fun z ⟨hzU, hzn⟩ => by by_contra hznA; exact hzn (subset_closure (hwall ⟨hzU, hznA⟩))
        have hnn1 : 0 ≤ greenCov (points (V_of (O m x))) φ φ := by
          have hG1 := hG_map_spec (O m x) hmA.1 hAdm1.1 hAdm1.2.2
          change 0 ≤ zeroGFFTestCov (V_of (O m x)) φ φ
          rw [← hG1.2.1.covariance_eq' φ φ, covariance_self (hG1.2.1.gaussian.hasGaussianLaw_eval φ).aemeasurable]
          exact variance_nonneg _ _
        have h12 : greenCov (points (V_of (O m x))) φ φ ≤ greenCov (points (V_of (O n x))) φ φ := by
          have hG1 := hG_map_spec (O m x) hmA.1 hAdm1.1 hAdm1.2.2
          have hG2 := hG_map_spec (O n x) hnA.1 hAdm2.1 hAdm2.2.2
          have hd := (markov_nested_indep_and_diff_sq hV12 (hV_le_U (O n x)) hAdm1.2.2 hAdm2.2.2
            hh'm hG1.1 hG2.1 hG1.2.1 hG2.2.1 hG1.2.2.2.2 hG2.2.2.2.2 hG2.2.2.2.1).2 φ
          linarith [integral_nonneg fun ω => sq_nonneg (G_map (O n x) (h' ω) φ - G_map (O m x) (h' ω) φ)]
        have h2A : greenCov (points (V_of (O n x))) φ φ ≤ greenCov (points (A x)) φ φ := by
          obtain ⟨G_A, hGAm, hGAsp⟩ := exists_bg_markovMap b hb hplane (A x) hAUx hAdmAx
          have hG2 := hG_map_spec (O n x) hnA.1 hAdm2.1 hAdm2.2.2
          have hd := (markov_nested_indep_and_diff_sq hV2A hAUx hAdm2.2.2 hAdmAx
            hh'm hG2.1 hGAm hG2.2.1 (hGAsp hh).1 hG2.2.2.2.2 (hGAsp hh).2.2.2 (hGAsp hh).2.2.1).2 φ
          linarith [integral_nonneg fun ω => sq_nonneg (G_A (h' ω) φ - G_map (O n x) (h' ω) φ)]
        exact ⟨by linarith, by linarith [show greenCov (points (A x)) φ φ ≤ (K : ℝ) from hxK]⟩
      -- Sum lintegrals of `ofReal` over countable `Pairs`!
      have htsum_eq : (∫⁻ x in A_K, ENNReal.ofReal ((X n x φ - X m x φ) ^ 2) ∂P) =
          ∫⁻ x in A_K, ENNReal.ofReal (greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ) ∂P := by
        rw [setLIntegral_congr hun_ae, setLIntegral_congr hun_ae,
          lintegral_iUnion₀ hmeas_p hdisj, lintegral_iUnion₀ hmeas_p hdisj]
        refine tsum_congr fun p => ?_
        have hp_eq := hper_p p.1 p.2
        have hint_L_p : IntegrableOn (fun x => (X n x φ - X m x φ) ^ 2) (A_K ∩ {x | O m x = p.1.1 ∧ O n x = p.1.2}) P := by
          have hG1 := hG_map_spec p.1.1 p.2.1.1 (hAdm_V m p.1.1 p.2.1.1 p.2.1.2).1 (hAdm_V m p.1.1 p.2.1.1 p.2.1.2).2.2
          have hG2 := hG_map_spec p.1.2 p.2.2.1.1 (hAdm_V n p.1.2 p.2.2.1.1 p.2.2.1.2).1 (hAdm_V n p.1.2 p.2.2.1.1 p.2.2.1.2).2.2
          exact (((hG2.2.1.gaussian.hasGaussianLaw_eval φ).memLp_two.sub (hG1.2.1.gaussian.hasGaussianLaw_eval φ).memLp_two).integrable_sq).integrableOn.congr_fun_ae
            ((ae_restrict_iff'₀ (hmeas_p p)).2 (ae_of_all _ fun x hx => by simp [X, hx.2.1, hx.2.2]))
        have hint_R_p : IntegrableOn (fun x => greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ)
            (A_K ∩ {x | O m x = p.1.1 ∧ O n x = p.1.2}) P :=
          (integrableOn_const (hs := measure_ne_top P _)).congr_fun_ae
            ((ae_restrict_iff'₀ (hmeas_p p)).2 (ae_of_all _ fun x hx => by simp [hx.2.1, hx.2.2]))
        rw [← ofReal_integral_eq_lintegral_ofReal hint_L_p (ae_of_all _ fun _ => sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hint_R_p ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hR_bdd).mono fun _ h => h.1),
          hp_eq]
      -- Both lintegrals are `< ∞` since RHS ≤ `K * P A_K < ∞`, so both are integrable on `A_K` and Bochner integrals match!
      have hfin_R : (∫⁻ x in A_K, ENNReal.ofReal (greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ) ∂P) < ⊤ :=
        lt_of_le_of_lt (lintegral_mono_ae (hR_bdd.mono fun _ h => ENNReal.ofReal_le_ofReal h.2))
          (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
      have hint_L : IntegrableOn (fun x => (X n x φ - X m x φ) ^ 2) A_K P := by
        refine ⟨((((measurable_distOn_apply φ).comp_aemeasurable (hX_aem n)).sub
          ((measurable_distOn_apply φ).comp_aemeasurable (hX_aem m))).pow_const 2).aestronglyMeasurable.restrict, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
        exact htsum_eq.symm ▸ hfin_R
      have hint_R : IntegrableOn (fun x => greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ) A_K P := by
        -- `AEStronglyMeasurable` on `A_K` via countable `Pairs` + bounded by `K`!
        have hR_m : AEStronglyMeasurable (fun x => greenCov (points (V_of (O n x))) φ φ - greenCov (points (V_of (O m x))) φ φ) (P.restrict A_K) := by
          -- Both terms are `AEMeasurable` via `S_act n` and `S_act m`!
          have hterm : ∀ k : ℕ, AEMeasurable (fun x => greenCov (points (V_of (O k x))) φ φ) P := fun k => by
            by_cases hne : (S_act k).Nonempty
            · obtain ⟨Wseq, hWseq⟩ := (hS_act_count k).exists_eq_range hne
              choose E hEm hEae using fun j : ℕ => by
                obtain ⟨E, hEm, hEae⟩ := hO_Z k (Wseq j) (hWseq ▸ mem_range_self j).1
                exact ⟨E, (N21_1Pair.readSigma_le P _) _ hEm, hEae⟩
              let D (j : ℕ) := E j \ ⋃ i ∈ Finset.range j, E i
              have hDm (j : ℕ) : MeasurableSet (D j) := (hEm j).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ => hEm i)
              let kOf (x : Ω) := sInf {j : ℕ | x ∈ D j}
              have hkOf_m : Measurable kOf := measurable_to_countable fun j₀ => by
                by_cases hj0 : j₀ = 0
                · subst hj0; have heq : kOf ⁻¹' {0} = D 0 ∪ ⋂ j : ℕ, (D j)ᶜ := by
                    ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
                    by_cases hex : ∃ j, x ∈ D j
                    · exact ⟨fun h0 => Or.inl (h0 ▸ Nat.sInf_mem hex), fun h => h.elim (fun h0 => Nat.eq_zero_of_le_zero (Nat.sInf_le h0))
                        (fun hall => hex.elim fun j hj => absurd hj (hall j))⟩
                    · push_neg at hex; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hex j]; simp [hemp, hex]
                  rw [heq]; exact (hDm 0).union (MeasurableSet.iInter fun j => (hDm j).compl)
                · have heq : kOf ⁻¹' {j₀} = D j₀ ∩ ⋂ j ∈ Finset.range j₀, (D j)ᶜ := by
                    ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
                    constructor
                    · intro hm; have hex : ∃ j, x ∈ D j := by by_contra hn; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hn]; rw [hemp, Nat.sInf_empty] at hm; exact hj0 hm.symm
                      exact ⟨hm ▸ Nat.sInf_mem hex, fun j hjm hj => not_le.2 hjm (hm ▸ Nat.sInf_le hj)⟩
                    · rintro ⟨hm, hprev⟩; refine le_antisymm (Nat.sInf_le hm) ?_; by_contra hlt; push_neg at hlt; exact hprev _ hlt (Nat.sInf_mem ⟨j₀, hm⟩)
                  rw [heq]; exact (hDm j₀).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hDm j).compl)
              refine ⟨fun x => greenCov (points (V_of (Wseq (kOf x)))) φ φ, (measurable_of_countable _).comp hkOf_m, ?_⟩
              filter_upwards [hO_act k, ae_all_iff.2 hEae] with x hxA hxE
              have hexE : ∃ j, x ∈ E j := by rw [hWseq] at hxA; obtain ⟨j, hj⟩ := hxA; exact ⟨j, (hxE j).mp hj.symm⟩
              set j₀ := Nat.find hexE
              have hj₀D : x ∈ D j₀ := ⟨Nat.find_spec hexE, by simp only [mem_iUnion, Finset.mem_range, not_exists]; intro j hjk hjE; exact Nat.find_min hexE hjk hjE⟩
              have hkOf_eq : kOf x = j₀ := le_antisymm (Nat.sInf_le hj₀D) (le_csInf ⟨j₀, hj₀D⟩ fun j hj => Nat.find_min' hexE hj.1)
              have hOW : O k x = Wseq j₀ := (hxE j₀).mpr (Nat.find_spec hexE)
              simp [hkOf_eq, hOW]
            · exact ⟨fun _ => 0, measurable_const, (hO_act k).mono fun x hx => (hne ⟨O k x, hx⟩).elim⟩
          exact ((hterm n).sub (hterm m)).aestronglyMeasurable.restrict
        exact integrable_of_norm_le hR_m (hR_bdd.mono fun _ h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_L (ae_of_all _ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hint_R (hR_bdd.mono fun _ h => h.1)] at htsum_eq
      exact ⟨hint_L, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg_of_ae (hR_bdd.mono fun _ h => h.1))).1 htsum_eq⟩
    -- Monotone convergence: for `P`-a.e. `x`, `greenCov (points (V_of (O n x))) φ φ → greenCov (points (A x)) φ φ`!
    have hcov_tend : ∀ᵐ x ∂P, Tendsto (fun n => greenCov (points (V_of (O n x))) φ φ) atTop
        (𝓝 (greenCov (points (A x)) φ φ)) := by
      filter_upwards [hV_exhaust, ae_all_iff.2 hO_anti, hAU, hAdmA] with x hexh hanti hAUx hAdmAx
      have hVmono : Monotone (fun n => points (V_of (O n x))) :=
        monotone_nat_of_le_succ fun n z ⟨hzU, hzn⟩ => ⟨hzU, fun hcl => hzn (closure_mono (hanti n) hcl)⟩
      have hVopen : ∀ n, IsOpen (points (V_of (O n x))) := fun n => (V_of (O n x)).isOpen
      have hAdm_phi := hAdmAx ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
      -- Wait: `hAdmAx` is for `TestOn (A x)`, while `φ : Test b.U`! We need `dualNormSq (points (A x))` finite for `testMeasPos φ`, `testMeasNeg φ`!
      -- Notice: from `exists_bg_markovMap` on `A x`, `IsZBGFFExtOn (A x) b.U` exists, whose `dualNormSq` for `testMeasPos φ`, `testMeasNeg φ` IS finite!
      -- Even simpler: by `dualNormSq_iUnion`, `dualNormSq (⋃ n, V_n) = ⨆ n, dualNormSq V_n`, AND we know `IsZBGFFExtOn (A x) b.U`
      -- has finite `testMeasPos`/`testMeasNeg` dual norm on `A x` (`zbExt` is defined on ALL `Test b.U` via `MarkovAdm.admissible_of_zbAdmissible`!)!
      have hfin_pos : dualNormSq (points (A x)) (zeroSpace (points (A x))) (testMeasPos φ) < ⊤ :=
        LQGMetric.MarkovAdm.dualNormSq_testMeasPos_lt_top hAdmAx φ.continuous φ.hasCompactSupport
      have hfin_neg : dualNormSq (points (A x)) (zeroSpace (points (A x))) (testMeasNeg φ) < ⊤ :=
        LQGMetric.MarkovAdm.dualNormSq_testMeasNeg_lt_top hAdmAx φ.continuous φ.hasCompactSupport
      have hfin_add : ∀ {μ ν : Measure ℂ},
          dualNormSq (points (A x)) (zeroSpace (points (A x))) μ < ⊤ →
          dualNormSq (points (A x)) (zeroSpace (points (A x))) ν < ⊤ →
          dualNormSq (points (A x)) (zeroSpace (points (A x))) (μ + ν) < ⊤ := fun {μ ν} hμ hν =>
        lt_of_le_of_lt (K3.dualNormSq_add_le _ _ _ _) (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨hμ, hν⟩))
      have ht := tendsto_zeroGFFTestCov_iUnion_of_adm hVopen hVmono (ρ := φ) (σ := φ)
        (hexh ▸ hfin_pos) (hexh ▸ hfin_neg) (hexh ▸ hfin_pos) (hexh ▸ hfin_neg)
        (hexh ▸ hfin_add hfin_pos hfin_pos) (hexh ▸ hfin_add hfin_pos hfin_neg)
        (hexh ▸ hfin_add hfin_neg hfin_pos) (hexh ▸ hfin_add hfin_neg hfin_neg)
      simpa only [greenCov, hexh] using ht
    -- Deduce Cauchy in probability of `X n · φ`: for every `ε > 0`, `δ > 0`, choose `K` with `P A_Kᶜ < δ/2`,
    -- then choose `N` with `∫_{A_K} (greenCov A - greenCov V_N) < (δ/2) * ε^2`, so `P {|X n φ - X m φ| ≥ ε} < δ`!
    -- Extract a subsequence `ns` with `∑_j P {|X (ns (j+1)) φ - X (ns j) φ| ≥ 2^{-j}} < ∞` (Borel-Cantelli!),
    -- so `X (ns j) φ` converges a.s. to a measurable `Lφ`, and therefore the full sequence `X n φ → Lφ` in probability!
    have hCauchy : ∀ ε > 0, ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        P {x | ε ≤ |X n x φ - X m x φ|} < ENNReal.ofReal δ := fun ε hε δ hδ => by
      -- Pick `K : ℕ` so `P {K < greenCov A φ φ} < ofReal (δ / 2)`!
      have hK_lim : Tendsto (fun K : ℕ => P {x | (K : ℝ) < greenCov (points (A x)) φ φ}) atTop (𝓝 0) := by
        have hanti : Antitone (fun K : ℕ => {x : Ω | (K : ℝ) < greenCov (points (A x)) φ φ}) :=
          fun a b hab x hx => lt_of_le_of_lt (Nat.cast_le.2 hab) hx
        have hcap : (⋂ K : ℕ, {x : Ω | (K : ℝ) < greenCov (points (A x)) φ φ}) = ∅ := by
          ext x; simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
          exact exists_nat_ge _
        have hmeas_K : ∀ K : ℕ, NullMeasurableSet {x : Ω | (K : ℝ) < greenCov (points (A x)) φ φ} P := fun K =>
          ((hcov_meas φ).comp_aemeasurable hAm).nullMeasurableSet_preimage measurableSet_Ioi
        simpa [hcap] using tendsto_measure_iInter_atTop hmeas_K hanti ⟨0, measure_ne_top P _⟩
      obtain ⟨K, hK⟩ := (hK_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < δ / 2)))).exists
      let A_K := {x : Ω | greenCov (points (A x)) φ φ ≤ (K : ℝ)}
      -- By DCT on `A_K`, `∫ x in A_K, (greenCov A φ φ - greenCov V_n φ φ) ∂P → 0`!
      have hDCT : Tendsto (fun n => ∫ x in A_K, (greenCov (points (A x)) φ φ - greenCov (points (V_of (O n x))) φ φ) ∂P)
          atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∫ _ in A_K, (0 : ℝ) ∂P := by simp
        rw [h0]
        refine tendsto_integral_of_dominated_convergence (fun _ => (K : ℝ)) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
        · -- `AEStronglyMeasurable` on `A_K`
          have h1 := ((hcov_meas φ).comp_aemeasurable hAm).aestronglyMeasurable.restrict
          have h2 : AEStronglyMeasurable (fun x => greenCov (points (V_of (O n x))) φ φ) (P.restrict A_K) := by
            by_cases hne : (S_act n).Nonempty
            · obtain ⟨Wseq, hWseq⟩ := (hS_act_count n).exists_eq_range hne
              choose E hEm hEae using fun j : ℕ => by
                obtain ⟨E, hEm, hEae⟩ := hO_Z n (Wseq j) (hWseq ▸ mem_range_self j).1
                exact ⟨E, (N21_1Pair.readSigma_le P _) _ hEm, hEae⟩
              let D (j : ℕ) := E j \ ⋃ i ∈ Finset.range j, E i
              have hDm (j : ℕ) : MeasurableSet (D j) := (hEm j).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ => hEm i)
              let kOf (x : Ω) := sInf {j : ℕ | x ∈ D j}
              have hkOf_m : Measurable kOf := measurable_to_countable fun j₀ => by
                by_cases hj0 : j₀ = 0
                · subst hj0; have heq : kOf ⁻¹' {0} = D 0 ∪ ⋂ j : ℕ, (D j)ᶜ := by
                    ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
                    by_cases hex : ∃ j, x ∈ D j
                    · exact ⟨fun h0 => Or.inl (h0 ▸ Nat.sInf_mem hex), fun h => h.elim (fun h0 => Nat.eq_zero_of_le_zero (Nat.sInf_le h0))
                        (fun hall => hex.elim fun j hj => absurd hj (hall j))⟩
                    · push_neg at hex; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hex j]; simp [hemp, hex]
                  rw [heq]; exact (hDm 0).union (MeasurableSet.iInter fun j => (hDm j).compl)
                · have heq : kOf ⁻¹' {j₀} = D j₀ ∩ ⋂ j ∈ Finset.range j₀, (D j)ᶜ := by
                    ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
                    constructor
                    · intro hm; have hex : ∃ j, x ∈ D j := by by_contra hn; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hn]; rw [hemp, Nat.sInf_empty] at hm; exact hj0 hm.symm
                      exact ⟨hm ▸ Nat.sInf_mem hex, fun j hjm hj => not_le.2 hjm (hm ▸ Nat.sInf_le hj)⟩
                    · rintro ⟨hm, hprev⟩; refine le_antisymm (Nat.sInf_le hm) ?_; by_contra hlt; push_neg at hlt; exact hprev _ hlt (Nat.sInf_mem ⟨j₀, hm⟩)
                  rw [heq]; exact (hDm j₀).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hDm j).compl)
              refine (AEMeasurable.aestronglyMeasurable ⟨fun x => greenCov (points (V_of (Wseq (kOf x)))) φ φ, (measurable_of_countable _).comp hkOf_m, ?_⟩).restrict
              filter_upwards [hO_act n, ae_all_iff.2 hEae] with x hxA hxE
              have hexE : ∃ j, x ∈ E j := by rw [hWseq] at hxA; obtain ⟨j, hj⟩ := hxA; exact ⟨j, (hxE j).mp hj.symm⟩
              set j₀ := Nat.find hexE
              have hj₀D : x ∈ D j₀ := ⟨Nat.find_spec hexE, by simp only [mem_iUnion, Finset.mem_range, not_exists]; intro j hjk hjE; exact Nat.find_min hexE hjk hjE⟩
              have hkOf_eq : kOf x = j₀ := le_antisymm (Nat.sInf_le hj₀D) (le_csInf ⟨j₀, hj₀D⟩ fun j hj => Nat.find_min' hexE hj.1)
              have hOW : O n x = Wseq j₀ := (hxE j₀).mpr (Nat.find_spec hexE)
              simp [hkOf_eq, hOW]
            · exact (AEMeasurable.aestronglyMeasurable ⟨fun _ => 0, measurable_const, (hO_act n).mono fun x hx => (hne ⟨O n x, hx⟩).elim⟩).restrict
          exact h1.sub h2
        · refine (ae_restrict_iff'₀ (((hcov_meas φ).comp_aemeasurable hAm).nullMeasurableSet_preimage measurableSet_Iic)).2 ?_
          filter_upwards [hO_act n, hwall_sub_O n, hAU, hAdmA] with x hnA hwall hAUx hAdmAx hxK
          have hAdm2 := hAdm_V n (O n x) hnA.1 hnA.2
          have hG2 := hG_map_spec (O n x) hnA.1 hAdm2.1 hAdm2.2.2
          have hV2A : V_of (O n x) ≤ A x := fun z ⟨hzU, hzn⟩ => by by_contra hznA; exact hzn (subset_closure (hwall ⟨hzU, hznA⟩))
          have hnn2 : 0 ≤ greenCov (points (V_of (O n x))) φ φ := by
            change 0 ≤ zeroGFFTestCov (V_of (O n x)) φ φ
            rw [← hG2.2.1.covariance_eq' φ φ, covariance_self (hG2.2.1.gaussian.hasGaussianLaw_eval φ).aemeasurable]
            exact variance_nonneg _ _
          have h2A : greenCov (points (V_of (O n x))) φ φ ≤ greenCov (points (A x)) φ φ := by
            obtain ⟨G_A, hGAm, hGAsp⟩ := exists_bg_markovMap b hb hplane (A x) hAUx hAdmAx
            have hd := (markov_nested_indep_and_diff_sq hV2A hAUx hAdm2.2.2 hAdmAx
              hh'm hG2.1 hGAm hG2.2.1 (hGAsp hh).1 hG2.2.2.2.2 (hGAsp hh).2.2.2 (hGAsp hh).2.2.1).2 φ
            linarith [integral_nonneg fun ω => sq_nonneg (G_A (h' ω) φ - G_map (O n x) (h' ω) φ)]
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith [show greenCov (points (A x)) φ φ ≤ (K : ℝ) from hxK]
        · exact ae_restrict_of_ae (hcov_tend.mono fun x hx => by simpa using tendsto_const_nhds.sub hx)
      obtain ⟨N, hN⟩ := (hDCT.eventually (gt_mem_nhds (by positivity : 0 < (δ / 4) * (ε / 2) ^ 2))).exists
      refine ⟨N, fun m hm n hn => ?_⟩
      -- Helper: `AEMeasurable (fun x => greenCov (points (V_of (O k x))) φ φ) P` for every `k`!
      have hterm_aem : ∀ k : ℕ, AEMeasurable (fun x => greenCov (points (V_of (O k x))) φ φ) P := fun k => by
        by_cases hne : (S_act k).Nonempty
        · obtain ⟨Wseq, hWseq⟩ := (hS_act_count k).exists_eq_range hne
          choose E hEm hEae using fun j : ℕ => by
            obtain ⟨E, hEm, hEae⟩ := hO_Z k (Wseq j) (hWseq ▸ mem_range_self j).1
            exact ⟨E, (N21_1Pair.readSigma_le P _) _ hEm, hEae⟩
          let D (j : ℕ) := E j \ ⋃ i ∈ Finset.range j, E i
          have hDm (j : ℕ) : MeasurableSet (D j) := (hEm j).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ => hEm i)
          let kOf (x : Ω) := sInf {j : ℕ | x ∈ D j}
          have hkOf_m : Measurable kOf := measurable_to_countable fun j₀ => by
            by_cases hj0 : j₀ = 0
            · subst hj0; have heq : kOf ⁻¹' {0} = D 0 ∪ ⋂ j : ℕ, (D j)ᶜ := by
                ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
                by_cases hex : ∃ j, x ∈ D j
                · exact ⟨fun h0 => Or.inl (h0 ▸ Nat.sInf_mem hex), fun h => h.elim (fun h0 => Nat.eq_zero_of_le_zero (Nat.sInf_le h0))
                    (fun hall => hex.elim fun j hj => absurd hj (hall j))⟩
                · push_neg at hex; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hex j]; simp [hemp, hex]
              rw [heq]; exact (hDm 0).union (MeasurableSet.iInter fun j => (hDm j).compl)
            · have heq : kOf ⁻¹' {j₀} = D j₀ ∩ ⋂ j ∈ Finset.range j₀, (D j)ᶜ := by
                ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
                constructor
                · intro hm; have hex : ∃ j, x ∈ D j := by by_contra hn; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hn]; rw [hemp, Nat.sInf_empty] at hm; exact hj0 hm.symm
                  exact ⟨hm ▸ Nat.sInf_mem hex, fun j hjm hj => not_le.2 hjm (hm ▸ Nat.sInf_le hj)⟩
                · rintro ⟨hm, hprev⟩; refine le_antisymm (Nat.sInf_le hm) ?_; by_contra hlt; push_neg at hlt; exact hprev _ hlt (Nat.sInf_mem ⟨j₀, hm⟩)
              rw [heq]; exact (hDm j₀).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hDm j).compl)
          refine ⟨fun x => greenCov (points (V_of (Wseq (kOf x)))) φ φ, (measurable_of_countable _).comp hkOf_m, ?_⟩
          filter_upwards [hO_act k, ae_all_iff.2 hEae] with x hxA hxE
          have hexE : ∃ j, x ∈ E j := by rw [hWseq] at hxA; obtain ⟨j, hj⟩ := hxA; exact ⟨j, (hxE j).mp hj.symm⟩
          set j₀ := Nat.find hexE
          have hj₀D : x ∈ D j₀ := ⟨Nat.find_spec hexE, by simp only [mem_iUnion, Finset.mem_range, not_exists]; intro j hjk hjE; exact Nat.find_min hexE hjk hjE⟩
          have hkOf_eq : kOf x = j₀ := le_antisymm (Nat.sInf_le hj₀D) (le_csInf ⟨j₀, hj₀D⟩ fun j hj => Nat.find_min' hexE hj.1)
          have hOW : O k x = Wseq j₀ := (hxE j₀).mpr (Nat.find_spec hexE)
          simp [hkOf_eq, hOW]
        · exact ⟨fun _ => 0, measurable_const, (hO_act k).mono fun x hx => (hne ⟨O k x, hx⟩).elim⟩
      have hAK_nm : NullMeasurableSet A_K P :=
        ((hcov_meas φ).comp_aemeasurable hAm).nullMeasurableSet_preimage measurableSet_Iic
      -- Triangle inequality `|X n - X m| ≤ |X n - X N| + |X m - X N|` + Chebyshev on `A_K`!
      have htri : {x : Ω | ε ≤ |X n x φ - X m x φ|} ⊆
          {x | (K : ℝ) < greenCov (points (A x)) φ φ} ∪
          (A_K ∩ {x | ε / 2 ≤ |X n x φ - X N x φ|}) ∪
          (A_K ∩ {x | ε / 2 ≤ |X m x φ - X N x φ|}) := fun x hx => by
        by_cases hxK : (K : ℝ) < greenCov (points (A x)) φ φ
        · exact Or.inl (Or.inl hxK)
        · have hxA : x ∈ A_K := not_lt.1 hxK
          have hsub : |X n x φ - X m x φ| ≤ |X n x φ - X N x φ| + |X m x φ - X N x φ| := by
            have : X n x φ - X m x φ = (X n x φ - X N x φ) - (X m x φ - X N x φ) := by ring
            rw [this]; exact abs_sub _ _
          by_cases h1 : ε / 2 ≤ |X n x φ - X N x φ|
          · exact Or.inl (Or.inr ⟨hxA, h1⟩)
          · exact Or.inr ⟨hxA, by linarith⟩
      have hcheb : ∀ r ≥ N, P (A_K ∩ {x | ε / 2 ≤ |X r x φ - X N x φ|}) < ENNReal.ofReal (δ / 4) := fun r hr => by
        obtain ⟨hint_sq, hL2⟩ := hL2_K K hr
        have hbdd_k : ∀ k : ℕ, ∀ᵐ x ∂(P.restrict A_K),
            0 ≤ greenCov (points (V_of (O k x))) φ φ ∧
            greenCov (points (V_of (O k x))) φ φ ≤ greenCov (points (A x)) φ φ ∧
            greenCov (points (A x)) φ φ ≤ (K : ℝ) := fun k => by
          refine (ae_restrict_iff'₀ hAK_nm).2 ?_
          filter_upwards [hO_act k, hwall_sub_O k, hAU, hAdmA] with x hkA hwall hAUx hAdmAx hxK
          have hAdmk := hAdm_V k (O k x) hkA.1 hkA.2
          have hGk := hG_map_spec (O k x) hkA.1 hAdmk.1 hAdmk.2.2
          have hVkA : V_of (O k x) ≤ A x := fun z ⟨hzU, hzn⟩ => by by_contra hznA; exact hzn (subset_closure (hwall ⟨hzU, hznA⟩))
          have hnnk : 0 ≤ greenCov (points (V_of (O k x))) φ φ := by
            change 0 ≤ zeroGFFTestCov (V_of (O k x)) φ φ
            rw [← hGk.2.1.covariance_eq' φ φ, covariance_self (hGk.2.1.gaussian.hasGaussianLaw_eval φ).aemeasurable]
            exact variance_nonneg _ _
          have hkA_le : greenCov (points (V_of (O k x))) φ φ ≤ greenCov (points (A x)) φ φ := by
            obtain ⟨G_A, hGAm, hGAsp⟩ := exists_bg_markovMap b hb hplane (A x) hAUx hAdmAx
            have hd := (markov_nested_indep_and_diff_sq hVkA hAUx hAdmk.2.2 hAdmAx
              hh'm hGk.1 hGAm hGk.2.1 (hGAsp hh).1 hGk.2.2.2.2 (hGAsp hh).2.2.2 (hGAsp hh).2.2.1).2 φ
            linarith [integral_nonneg fun ω => sq_nonneg (G_A (h' ω) φ - G_map (O k x) (h' ω) φ)]
          exact ⟨hnnk, hkA_le, hxK⟩
        have hle_diff : (∫ x in A_K, (X r x φ - X N x φ) ^ 2 ∂P) ≤
            ∫ x in A_K, (greenCov (points (A x)) φ φ - greenCov (points (V_of (O N x))) φ φ) ∂P := by
          rw [hL2]
          refine integral_mono_ae
            (integrable_of_norm_le ((hterm_aem r).sub (hterm_aem N)).aestronglyMeasurable.restrict
              ((hbdd_k r).and (hbdd_k N) |>.mono fun x ⟨⟨hr0, hrA, hK'⟩, ⟨hN0, hNA, _⟩⟩ => by
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith))
            (integrable_of_norm_le (((hcov_meas φ).comp_aemeasurable hAm).sub (hterm_aem N)).aestronglyMeasurable.restrict
              ((hbdd_k N).mono fun x ⟨hN0, hNA, hK'⟩ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith))
            ((hbdd_k r).mono fun x ⟨_, hrA, _⟩ => by linarith)
        have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P.restrict A_K)
          (ae_of_all _ fun _ => sq_nonneg _) hint_sq ((ε / 2) ^ 2)
        have hsub : {x : Ω | ε / 2 ≤ |X r x φ - X N x φ|} ⊆ {x | (ε / 2) ^ 2 ≤ (X r x φ - X N x φ) ^ 2} :=
          fun x hx => by nlinarith [sq_abs (X r x φ - X N x φ)]
        have hres_eq : P (A_K ∩ {x | ε / 2 ≤ |X r x φ - X N x φ|}) =
            (P.restrict A_K) {x | ε / 2 ≤ |X r x φ - X N x φ|} := by
          rw [Measure.restrict_apply₀ ((((measurable_distOn_apply φ).comp_aemeasurable (hX_aem r)).sub
            ((measurable_distOn_apply φ).comp_aemeasurable (hX_aem N))).abs.nullMeasurableSet_preimage measurableSet_Ici),
            inter_comm]
        rw [hres_eq]
        calc (P.restrict A_K) {x | ε / 2 ≤ |X r x φ - X N x φ|}
            ≤ (P.restrict A_K) {x | (ε / 2) ^ 2 ≤ (X r x φ - X N x φ) ^ 2} := measure_mono hsub
          _ = ENNReal.ofReal ((P.restrict A_K).real {x | (ε / 2) ^ 2 ≤ (X r x φ - X N x φ) ^ 2}) :=
              (ENNReal.ofReal_measureReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal ((∫ x in A_K, (X r x φ - X N x φ) ^ 2 ∂P) / (ε / 2) ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [le_div_iff₀ (by positivity), mul_comm]; exact hmark
          _ < ENNReal.ofReal (δ / 4) := by
              refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 ?_
              rw [div_lt_iff₀ (by positivity)]
              exact hle_diff.trans_lt hN
      calc P {x | ε ≤ |X n x φ - X m x φ|}
          ≤ P {x | (K : ℝ) < greenCov (points (A x)) φ φ} +
            P (A_K ∩ {x | ε / 2 ≤ |X n x φ - X N x φ|}) +
            P (A_K ∩ {x | ε / 2 ≤ |X m x φ - X N x φ|}) :=
            (measure_mono htri).trans ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) :=
            ENNReal.add_lt_add (ENNReal.add_lt_add hK (hcheb n hn)) (hcheb m hm)
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    -- Extract fast Cauchy subsequence `ns` with `P {|X (ns (k+1)) - X (ns k)| ≥ (1/2)^k} < (1/2)^k`!
    have hns_step : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        P {x | (1 / 2 : ℝ) ^ k ≤ |X n x φ - X m x φ|} < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k =>
      hCauchy ((1 / 2 : ℝ) ^ k) (by positivity) ((1 / 2 : ℝ) ^ k) (by positivity)
    choose N_c hN_c using hns_step
    let rec ns : ℕ → ℕ
      | 0 => N_c 0
      | k + 1 => max (ns k + 1) (N_c (k + 1))
    have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hns_ge : ∀ k, N_c k ≤ ns k := fun k => by cases k with | zero => le_rfl | succ k => exact le_max_right _ _
    -- By Borel-Cantelli (`∑ P E_k < ∞`), `X (ns k) · φ` is a.s. Cauchy, hence converges a.s.!
    let E_bc (k : ℕ) : Set Ω := {x | (1 / 2 : ℝ) ^ k ≤ |X (ns (k + 1)) x φ - X (ns k) x φ|}
    have hbc_sum : (∑' k : ℕ, P (E_bc k)) ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k =>
        (hN_c k (ns k) (hns_ge k) (ns (k + 1)) ((hns_ge k).trans (hns_mono (Nat.lt_succ_self k)).le)).le) ?_)
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    have hae_bc : ∀ᵐ x ∂P, ∀ᶠ k in atTop, x ∉ E_bc k := MeasureTheory.ae_eventually_notMem hbc_sum
    have hae_cauchy : ∀ᵐ x ∂P, ∃ L : ℝ, Tendsto (fun k => X (ns k) x φ) atTop (𝓝 L) := by
      filter_upwards [hae_bc] with x hx
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hx
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
      have ht : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      obtain ⟨K₁, hK₁⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      refine ⟨max K₀ K₁, fun a ha b hb => ?_⟩
      wlog hab : a ≤ b generalizing a b
      · rw [dist_comm]; exact this hb ha (le_of_not_ge hab)
      rw [Real.dist_eq, abs_sub_comm]
      have htele : ∀ d : ℕ, |X (ns (a + d)) x φ - X (ns a) x φ| ≤ ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ (a + j) := fun d => by
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep : |X (ns (a + d + 1)) x φ - X (ns (a + d)) x φ| < (1 / 2 : ℝ) ^ (a + d) :=
            not_le.1 (hK₀ (a + d) ((le_max_left K₀ K₁).trans (ha.trans (Nat.le_add_right a d))))
          have htri : |X (ns (a + d + 1)) x φ - X (ns a) x φ| ≤
              |X (ns (a + d + 1)) x φ - X (ns (a + d)) x φ| + |X (ns (a + d)) x φ - X (ns a) x φ| := by
            have : X (ns (a + d + 1)) x φ - X (ns a) x φ =
                (X (ns (a + d + 1)) x φ - X (ns (a + d)) x φ) + (X (ns (a + d)) x φ - X (ns a) x φ) := by ring
            rw [this]; exact abs_add_le _ _
          rw [Finset.sum_range_succ]; linarith
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      calc |X (ns (a + d)) x φ - X (ns a) x φ|
          ≤ ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ (a + j) := htele d
        _ = (1 / 2 : ℝ) ^ a * ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
        _ ≤ (1 / 2 : ℝ) ^ a * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgs := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) d
            rw [hgs]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d by positivity]
        _ ≤ 2 * (1 / 2 : ℝ) ^ K₁ := by
            rw [mul_comm]; refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right K₀ K₁).trans ha)) (by norm_num)
        _ < ε := hK₁
    -- Measurable version of `X (ns k) · φ` and its `limsup` `Lφ`!
    let X_m (k : ℕ) : Ω → ℝ := ((measurable_distOn_apply φ).comp_aemeasurable (hX_aem (ns k))).mk _
    have hXm_m (k : ℕ) : Measurable (X_m k) := ((measurable_distOn_apply φ).comp_aemeasurable (hX_aem (ns k))).measurable_mk
    have hXm_ae (k : ℕ) : (fun x => X (ns k) x φ) =ᵐ[P] X_m k := ((measurable_distOn_apply φ).comp_aemeasurable (hX_aem (ns k))).ae_eq_mk
    let Lφ : Ω → ℝ := fun x => limsup (fun k => X_m k x) atTop
    have hLφ_m : Measurable Lφ := Measurable.limsup hXm_m
    have hsub_ae : ∀ᵐ x ∂P, Tendsto (fun k => X (ns k) x φ) atTop (𝓝 (Lφ x)) := by
      filter_upwards [hae_cauchy, ae_all_iff.2 hXm_ae] with x ⟨L, hL⟩ hxeq
      have hL' : Tendsto (fun k => X_m k x) atTop (𝓝 L) := hL.congr hxeq
      have heq : Lφ x = L := hL'.limsup_eq
      rwa [heq]
    -- Upgrade a.s. subsequence convergence + Cauchy in probability to full `TendstoInMeasure`!
    refine ⟨Lφ, hLφ_m, ?_⟩
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    have hδ' : 0 < min (δ.toReal) 1 := by
      by_cases ht : δ = ⊤
      · simp [ht]
      · exact lt_min (ENNReal.toReal_pos hδ.ne' ht) zero_lt_one
    set η : ℝ := min (δ.toReal) 1 / 2
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_le : ENNReal.ofReal (2 * η) ≤ δ := by
      have h1 : 2 * η ≤ δ.toReal := by dsimp only [η]; linarith [min_le_left δ.toReal 1]
      by_cases ht : δ = ⊤
      · simp [ht]
      · exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_toReal ht).le
    obtain ⟨N₁, hN₁⟩ := hCauchy (ε / 2) (by positivity) η hη_pos
    have hsub_prob : Tendsto (fun k => P {x | ε / 2 ≤ |X (ns k) x φ - Lφ x|}) atTop (𝓝 0) := by
      have ht := tendstoInMeasure_of_tendsto_ae (fun k => ((measurable_distOn_apply φ).comp_aemeasurable (hX_aem (ns k)))) hsub_ae
      rw [tendstoInMeasure_iff_norm] at ht
      simpa [Real.norm_eq_abs] using ht (ε / 2) (by positivity)
    obtain ⟨K₂, hK₂⟩ := (hsub_prob.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη_pos))).exists
    let k_big := max K₂ N₁
    have hk_ge : N₁ ≤ ns k_big := (le_max_right K₂ N₁).trans (hns_mono.id_le k_big)
    refine ⟨N₁, fun n hn => ?_⟩
    have htri : {x : Ω | ε ≤ ‖X n x φ - Lφ x‖} ⊆
        {x | ε / 2 ≤ |X n x φ - X (ns k_big) x φ|} ∪ {x | ε / 2 ≤ |X (ns k_big) x φ - Lφ x|} := fun x hx => by
      simp only [mem_setOf_eq, Real.norm_eq_abs] at hx
      have hsub : |X n x φ - Lφ x| ≤ |X n x φ - X (ns k_big) x φ| + |X (ns k_big) x φ - Lφ x| := by
        have : X n x φ - Lφ x = (X n x φ - X (ns k_big) x φ) + (X (ns k_big) x φ - Lφ x) := by ring
        rw [this]; exact abs_add_le _ _
      by_cases h1 : ε / 2 ≤ |X n x φ - X (ns k_big) x φ|
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    calc P {x | ε ≤ ‖X n x φ - Lφ x‖}
        ≤ P {x | ε / 2 ≤ |X n x φ - X (ns k_big) x φ|} + P {x | ε / 2 ≤ |X (ns k_big) x φ - Lφ x|} :=
          (measure_mono htri).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η :=
          add_le_add (hN₁ (ns k_big) hk_ge n hn).le (hK₂ k_big (le_max_left K₂ N₁)).le
      _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le, two_mul]
      _ ≤ δ := hη_le
  choose L hLm hLim using hLim_ex
  -- Step 4: Verify linearity & conditional characteristic function of `L`, then apply `exists_dist_version_of_greenChar` → `X_∞`!
  have hLadd : ∀ φ ψ : Test b.U, L (φ + ψ) =ᵐ[P] fun x => L φ x + L ψ x := fun φ ψ => by
    have h1 : TendstoInMeasure P (fun n x => X n x (φ + ψ)) atTop (L (φ + ψ)) := hLim (φ + ψ)
    have h2 : TendstoInMeasure P (fun n x => X n x (φ + ψ)) atTop (fun x => L φ x + L ψ x) := by
      have heq : (fun n x => X n x (φ + ψ)) = fun n x => X n x φ + X n x ψ := by
        funext n x; simp [map_add]
      rw [heq]; exact (hLim φ).add (hLim ψ)
    exact h1.ae_eq h2
  have hLsmul : ∀ (c : ℝ) (φ : Test b.U), L (c • φ) =ᵐ[P] fun x => c * L φ x := fun c φ => by
    have h1 : TendstoInMeasure P (fun n x => X n x (c • φ)) atTop (L (c • φ)) := hLim (c • φ)
    have h2 : TendstoInMeasure P (fun n x => X n x (c • φ)) atTop (fun x => c * L φ x) := by
      have heq : (fun n x => X n x (c • φ)) = fun n x => c • X n x φ := by
        funext n x; simp [map_smul]
      rw [heq]; exact (hLim φ).const_smul c
    exact h1.ae_eq h2
  have hChar_L : ∀ (B : Set Ω), MeasurableSet[G] B → ∀ φ : Test b.U,
      (∫ x in B, cis (L φ x) ∂P) = ∫ x in B, charGaussian 0 (greenCov (points (A x)) φ φ) ∂P := by
    intro B hBG φ
    obtain ⟨ns, hns_mono, hns_ae⟩ := (hLim φ).exists_seq_tendsto_ae
    have hL_lim : Tendsto (fun k => ∫ x in B, cis (X (ns k) x φ) ∂P) atTop (𝓝 (∫ x in B, cis (L φ x) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => ((continuous_cis.measurable.comp (measurable_distOn_apply φ)).comp_aemeasurable (hX_aem (ns k))).aestronglyMeasurable.restrict)
        (integrable_const 1)
        (fun _ => ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
        (ae_restrict_of_ae (hns_ae.mono fun x hx => (continuous_cis.tendsto _).comp hx))
    have hR_lim : Tendsto (fun k => ∫ x in B, charGaussian 0 (greenCov (points (V_of (O (ns k) x))) φ φ) ∂P)
        atTop (𝓝 (∫ x in B, charGaussian 0 (greenCov (points (A x)) φ φ) ∂P)) := by
      have hcov_tend : ∀ᵐ x ∂P, Tendsto (fun n => greenCov (points (V_of (O n x))) φ φ) atTop
          (𝓝 (greenCov (points (A x)) φ φ)) := by
        filter_upwards [hV_exhaust, ae_all_iff.2 hO_anti, hAU, hAdmA] with x hexh hanti _ hAdmAx
        have hVmono : Monotone (fun n => points (V_of (O n x))) :=
          monotone_nat_of_le_succ fun n z ⟨hzU, hzn⟩ => ⟨hzU, fun hcl => hzn (closure_mono (hanti n) hcl)⟩
        have hfin_pos := LQGMetric.MarkovAdm.dualNormSq_testMeasPos_lt_top hAdmAx φ.continuous φ.hasCompactSupport
        have hfin_neg := LQGMetric.MarkovAdm.dualNormSq_testMeasNeg_lt_top hAdmAx φ.continuous φ.hasCompactSupport
        have hfin_add : ∀ {μ ν : Measure ℂ},
            dualNormSq (points (A x)) (zeroSpace (points (A x))) μ < ⊤ →
            dualNormSq (points (A x)) (zeroSpace (points (A x))) ν < ⊤ →
            dualNormSq (points (A x)) (zeroSpace (points (A x))) (μ + ν) < ⊤ := fun {μ ν} hμ hν =>
          lt_of_le_of_lt (K3.dualNormSq_add_le _ _ _ _) (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨hμ, hν⟩))
        simpa only [greenCov, hexh] using tendsto_zeroGFFTestCov_iUnion_of_adm (fun n => (V_of (O n x)).isOpen) hVmono
          (ρ := φ) (σ := φ) (hexh ▸ hfin_pos) (hexh ▸ hfin_neg) (hexh ▸ hfin_pos) (hexh ▸ hfin_neg)
          (hexh ▸ hfin_add hfin_pos hfin_pos) (hexh ▸ hfin_add hfin_pos hfin_neg)
          (hexh ▸ hfin_add hfin_neg hfin_pos) (hexh ▸ hfin_add hfin_neg hfin_neg)
      have hR_m : ∀ k, AEStronglyMeasurable (fun x => charGaussian 0 (greenCov (points (V_of (O (ns k) x))) φ φ)) (P.restrict B) := fun k => by
        -- Countable partition on `S_act (ns k)`!
        by_cases hne : (S_act (ns k)).Nonempty
        · obtain ⟨Wseq, hWseq⟩ := (hS_act_count (ns k)).exists_eq_range hne
          choose E hEm hEae using fun j : ℕ => by
            obtain ⟨E, hEm, hEae⟩ := hO_Z (ns k) (Wseq j) (hWseq ▸ mem_range_self j).1
            exact ⟨E, (N21_1Pair.readSigma_le P _) _ hEm, hEae⟩
          let D (j : ℕ) := E j \ ⋃ i ∈ Finset.range j, E i
          have hDm (j : ℕ) : MeasurableSet (D j) := (hEm j).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ => hEm i)
          let kOf (x : Ω) := sInf {j : ℕ | x ∈ D j}
          have hkOf_m : Measurable kOf := measurable_to_countable fun j₀ => by
            by_cases hj0 : j₀ = 0
            · subst hj0; have heq : kOf ⁻¹' {0} = D 0 ∪ ⋂ j : ℕ, (D j)ᶜ := by
                ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
                by_cases hex : ∃ j, x ∈ D j
                · exact ⟨fun h0 => Or.inl (h0 ▸ Nat.sInf_mem hex), fun h => h.elim (fun h0 => Nat.eq_zero_of_le_zero (Nat.sInf_le h0))
                    (fun hall => hex.elim fun j hj => absurd hj (hall j))⟩
                · push_neg at hex; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hex j]; simp [hemp, hex]
              rw [heq]; exact (hDm 0).union (MeasurableSet.iInter fun j => (hDm j).compl)
            · have heq : kOf ⁻¹' {j₀} = D j₀ ∩ ⋂ j ∈ Finset.range j₀, (D j)ᶜ := by
                ext x; simp only [kOf, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
                constructor
                · intro hm; have hex : ∃ j, x ∈ D j := by by_contra hn; have hemp : {j : ℕ | x ∈ D j} = ∅ := by ext j; simp [hn]; rw [hemp, Nat.sInf_empty] at hm; exact hj0 hm.symm
                  exact ⟨hm ▸ Nat.sInf_mem hex, fun j hjm hj => not_le.2 hjm (hm ▸ Nat.sInf_le hj)⟩
                · rintro ⟨hm, hprev⟩; refine le_antisymm (Nat.sInf_le hm) ?_; by_contra hlt; push_neg at hlt; exact hprev _ hlt (Nat.sInf_mem ⟨j₀, hm⟩)
              rw [heq]; exact (hDm j₀).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hDm j).compl)
          refine (AEMeasurable.aestronglyMeasurable ⟨fun x => charGaussian 0 (greenCov (points (V_of (Wseq (kOf x)))) φ φ),
            (measurable_of_countable _).comp hkOf_m, ?_⟩).restrict
          filter_upwards [hO_act (ns k), ae_all_iff.2 hEae] with x hxA hxE
          have hexE : ∃ j, x ∈ E j := by rw [hWseq] at hxA; obtain ⟨j, hj⟩ := hxA; exact ⟨j, (hxE j).mp hj.symm⟩
          set j₀ := Nat.find hexE
          have hj₀D : x ∈ D j₀ := ⟨Nat.find_spec hexE, by simp only [mem_iUnion, Finset.mem_range, not_exists]; intro j hjk hjE; exact Nat.find_min hexE hjk hjE⟩
          have hkOf_eq : kOf x = j₀ := le_antisymm (Nat.sInf_le hj₀D) (le_csInf ⟨j₀, hj₀D⟩ fun j hj => Nat.find_min' hexE hj.1)
          have hOW : O (ns k) x = Wseq j₀ := (hxE j₀).mpr (Nat.find_spec hexE)
          simp [hkOf_eq, hOW]
        · exact (AEMeasurable.aestronglyMeasurable ⟨fun _ => 0, measurable_const, (hO_act (ns k)).mono fun x hx => (hne ⟨O (ns k) x, hx⟩).elim⟩).restrict
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hR_m (integrable_const 1)
        (fun k => ae_restrict_of_ae ((hO_act (ns k)).mono fun x hx => by
          have hAdmW := hAdm_V (ns k) (O (ns k) x) hx.1 hx.2
          have hGsp := hG_map_spec (O (ns k) x) hx.1 hAdmW.1 hAdmW.2.2
          have hnn : 0 ≤ greenCov (points (V_of (O (ns k) x))) φ φ := by
            change 0 ≤ zeroGFFTestCov (V_of (O (ns k) x)) φ φ
            rw [← hGsp.2.1.covariance_eq' φ φ, covariance_self (hGsp.2.1.gaussian.hasGaussianLaw_eval φ).aemeasurable]
            exact variance_nonneg _ _
          unfold charGaussian; rw [Complex.norm_exp]
          simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re]
          exact Real.exp_le_one_iff.2 (by linarith)))
        (ae_restrict_of_ae (hcov_tend.mono fun x hx => by
          have hcont_ch : Continuous (fun v : ℝ => charGaussian 0 v) := by
            unfold charGaussian; fun_prop
          exact (hcont_ch.tendsto _).comp (hx.comp hns_mono.tendsto_atTop)))
    have hG_le_Hn : ∀ k, G ≤ H_n (ns k) := fun k => hH_iInf_eq_G ▸ iInf_le H_n (ns k)
    exact tendsto_nhds_unique (hL_lim.congr fun k => hChar_n (ns k) B (hG_le_Hn k B hBG) φ) hR_lim
  have hG_le_mΩ : G ≤ mΩ := (iInf_le G_n 0).trans (N21_1Pair.readSigma_le P _)
  have hZ_le_G : readSigma P Z ≤ G := le_iInf fun n => N21_1Pair.readSigma_mono P (N21_1Pair.observed_comp_le measurable_fst)
  have hAG : ∀ B : Set Window, MeasurableSet B → Known P G (A ⁻¹' B) := fun B hB => by
    obtain ⟨_, fA, hfAm, hfAae⟩ := hRecA
    obtain ⟨E_B, hEB_m, hEB_ae⟩ := known_readSigma_preimage hZ (hfAm hB)
    refine ⟨E_B, hZ_le_G _ hEB_m, ?_⟩
    filter_upwards [hfAae, hEB_ae] with x hx hEx
    have hEx' : (fA (Z x) ∈ B) ↔ x ∈ E_B := hEx
    exact propext (by simp [hx, hEx'])
  obtain ⟨X_inf, hX_inf_m, hX_inf_ae⟩ :=
    exists_dist_version_of_greenChar hb hG_le_mΩ hAm hAG hAU hAdmA hcov_meas L hLm hLadd hLsmul hChar_L
  -- Step 5: Define `M x := h' x - X_inf x` and verify `HarmonicDist`, `Recorded P G (b.gauge.pin ∘ M)`, `GreenGiven`!
  let M : Ω → Fld b.U := fun x => h' x - X_inf x
  have hM_m : Measurable M := measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp hh'm).sub ((measurable_distOn_apply φ).comp hX_inf_m)
  -- Step 5a: `∀ᵐ x ∂P, HarmonicDist (M x) (points (A x))` via `MarkovAsm.exists_harmonic_of_laplacian_eq_zero`!
  have hM_harm : ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x)) := by
    -- For every `n : ℕ`, every `W ∈ S_act n`, and every `j : ℕ × ℕ`:
    -- on `{O n x = W}`, `M x (testIncl (V_of W) b.U (cmTestOn (MarkovAsm.toZs (distGen (V_of W) j)))) = 0` a.s.!
    have hzero_gen : ∀ (n : ℕ) (W : S_act n) (j : ℕ × ℕ),
        ∀ᵐ x ∂P, O n x = W.1 →
          M x (testIncl (V_of W.1) b.U (cmTestOn (MarkovAsm.toZs (distGen (V_of W.1) j)))) = 0 := by
      intro n W j
      let φ := testIncl (V_of W.1) b.U (cmTestOn (MarkovAsm.toZs (distGen (V_of W.1) j)))
      obtain ⟨ns, hns_mono, hns_ae⟩ := (hLim φ).exists_seq_tendsto_ae
      -- For every `k` with `n ≤ ns k`, on `{O n x = W.1}`, `V_of W.1 ≤ V_of (O (ns k) x)`,
      -- so `HarmonicDist (M_n (ns k) x) (points (V_of (O (ns k) x)))` gives `M_n (ns k) x φ = 0`!
      have hMn_zero : ∀ k : ℕ, n ≤ ns k → ∀ᵐ x ∂P, O n x = W.1 → M_n (ns k) x φ = 0 := fun k hnk => by
        have hanti_all : ∀ᵐ x ∂P, O (ns k) x ≤ O n x :=
          (ae_all_iff.2 hO_anti).mono fun x hx => (antitone_nat_of_succ_le hx) hnk
        -- Wait: `HarmonicDist (h' x - G_map W' (h' x)) (points (V_of W'))` holds a.s. for each `W' ∈ S_act (ns k)`!
        letI : Countable (S_act (ns k)) := (hS_act_count (ns k)).to_subtype
        have hHarm_all : ∀ᵐ x ∂P, ∀ W' : S_act (ns k), HarmonicDist (h' x - G_map W'.1 (h' x)) (points (V_of W'.1)) :=
          ae_all_iff.2 fun W' => (hG_map_spec W'.1 W'.2.1 (hAdm_V (ns k) W'.1 W'.2.1 W'.2.2).1
            (hAdm_V (ns k) W'.1 W'.2.1 W'.2.2).2.2).2.2.2.2
        filter_upwards [hO_act (ns k), hanti_all, hHarm_all] with x hxA hle hHall hOW
        have hH := hHall ⟨O (ns k) x, hxA⟩
        obtain ⟨g, hg, hrep⟩ := hH
        have hVW_sub : V_of W.1 ≤ V_of (O (ns k) x) := fun z ⟨hzU, hzn⟩ =>
          ⟨hzU, fun hcl => hzn (closure_mono (hOW ▸ hle) hcl)⟩
        have hsupp : tsupport (φ : ℂ → ℝ) ⊆ points (V_of (O (ns k) x)) := by
          rw [show (φ : ℂ → ℝ) = cmTestOn (MarkovAsm.toZs (distGen (V_of W.1) j)) from coe_testIncl (hV_le_U W.1) _]
          exact (cmTestOn _).tsupport_subset.trans hVW_sub
        change (h' x - G_map (O (ns k) x) (h' x)) φ = 0
        rw [hrep φ hsupp]
        let f₂ : zsSub (points (V_of (O (ns k) x))) :=
          ⟨(distGen (V_of W.1) j : ℂ → ℝ), (distGen (V_of W.1) j).contDiff,
            (distGen (V_of W.1) j).hasCompactSupport, (distGen (V_of W.1) j).tsupport_subset.trans hVW_sub⟩
        have hcm_f : (φ : ℂ → ℝ) = fun z => -(2 * Real.pi)⁻¹ * Laplacian.laplacian f₂.1 z :=
          funext fun z => by rw [congrFun (coe_testIncl (hV_le_U W.1) _) z, cmTestOn_apply, cmTest_apply]; rfl
        rw [hcm_f]
        have hpull : (fun z => g z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian f₂.1 z)) =
            fun z => -(2 * Real.pi)⁻¹ * (g z * Laplacian.laplacian f₂.1 z) := by funext z; ring
        rw [hpull, integral_const_mul,
          LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic (V_of (O (ns k) x)).isOpen hg
            (f₂.2.1.of_le (by norm_num)) f₂.2.2.1 f₂.2.2.2, mul_zero]
      obtain ⟨K₀, hK₀⟩ := (hns_mono.tendsto_atTop.eventually (eventually_ge_atTop n)).exists
      have hzero_tail : ∀ᵐ x ∂P, ∀ k ≥ K₀, O n x = W.1 → M_n (ns k) x φ = 0 :=
        ae_all_iff.2 fun k => by
          by_cases hk : K₀ ≤ k
          · exact (hMn_zero k (hK₀.trans (hns_mono.monotone hk))).mono fun x hx _ => hx
          · exact ae_of_all _ fun _ h => absurd h hk
      filter_upwards [hX_inf_ae φ, hns_ae, hzero_tail] with x hXae hlim hzt hOW
      have hM_lim : Tendsto (fun k => M_n (ns k) x φ) atTop (𝓝 (M x φ)) := by
        have h1 : Tendsto (fun k => h' x φ - X (ns k) x φ) atTop (𝓝 (h' x φ - L φ x)) :=
          tendsto_const_nhds.sub hlim
        simpa [M_n, M, hXae] using h1
      have h0_lim : Tendsto (fun k => M_n (ns k) x φ) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨K₀, fun k hk => (hzt k hk hOW).symm⟩)
      exact tendsto_nhds_unique hM_lim h0_lim
    have hall_n : ∀ n : ℕ, ∀ᵐ x ∂P, ∀ W : S_act n, ∀ j : ℕ × ℕ,
        O n x = W.1 → M x (testIncl (V_of W.1) b.U (cmTestOn (MarkovAsm.toZs (distGen (V_of W.1) j)))) = 0 := fun n => by
      letI : Countable (S_act n) := (hS_act_count n).to_subtype
      exact ae_all_iff.2 fun W => ae_all_iff.2 fun j => hzero_gen n W j
    filter_upwards [ae_all_iff.2 hall_n, ae_all_iff.2 hO_act, hV_exhaust, ae_all_iff.2 hO_anti, hAU] with x hgen hact hexh hanti hAUx
    -- Apply `exists_harmonic_of_laplacian_eq_zero` to `restrictDist (A x) (M x)`!
    have hlap0 : ∀ f : zsSub (points (A x)), restrictDist (A x) (M x) (cmTestOn f) = 0 := fun f => by
      have hdir : Directed (· ⊆ ·) (fun n => points (V_of (O n x))) :=
        (monotone_nat_of_le_succ fun n z ⟨hzU, hzn⟩ => ⟨hzU, fun hcl => hzn (closure_mono (hanti n) hcl)⟩).directed_le
      obtain ⟨n, hn⟩ := f.2.2.1.isCompact.elim_directed_cover _ (fun n => (V_of (O n x)).isOpen) (hexh.symm ▸ f.2.2.2) hdir
      let W : S_act n := ⟨O n x, hact n⟩
      let T_W : DistOn (V_of W.1) := restrictDist (V_of W.1) (M x)
      have hTW0 : T_W.comp (MarkovAsm.lapV (V_of W.1)) = 0 := by
        apply MarkovAsm.injective_distOn_pairings (V_of W.1)
        funext j
        show T_W (MarkovAsm.lapV (V_of W.1) (distGen (V_of W.1) j)) = 0
        rw [← MarkovAsm.cmTestOn_toZs]
        exact hgen n W j rfl
      let fW : zsSub (points (V_of W.1)) := ⟨f.1, f.2.1, f.2.2.1, hn⟩
      have h1 : T_W (cmTestOn fW) = 0 := by
        rw [← MarkovAsm.toZs_ofZs fW, MarkovAsm.cmTestOn_toZs]
        exact congrArg (fun S : DistOn (V_of W.1) => S (MarkovAsm.ofZs fW)) hTW0
      have htest_eq : testIncl (A x) b.U (cmTestOn f) = testIncl (V_of W.1) b.U (cmTestOn fW) := by
        ext z; rw [coe_testIncl hAUx, coe_testIncl (hV_le_U W.1)]; rfl
      change M x (testIncl (A x) b.U (cmTestOn f)) = 0
      rw [htest_eq]; exact h1
    obtain ⟨g, hg, hrep⟩ := exists_harmonic_of_laplacian_eq_zero (restrictDist (A x) (M x)) hlap0
    refine ⟨g, hg, fun φ hφA => ?_⟩
    let φA : TestOn (A x) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφA⟩
    have hti : testIncl (A x) b.U φA = φ := by ext z; exact coe_testIncl hAUx φA
    rw [← hti, ← restrictDist_apply (A x), hrep φA]
    refine integral_congr_ae (ae_of_all _ fun z => by rw [← hti, coe_testIncl hAUx])
  -- Step 5b: `Recorded P G (b.gauge.pin ∘ M)`!
  have hM_rec : Recorded P G (fun x => b.gauge.pin (M x)) := by
    -- Suffices to show for every `φ : Test b.U`, `x ↦ b.gauge.pin (M x) φ` is `G`-measurable (as a `Known` real RV),
    -- because `Fld b.U` is generated by `T ↦ T φ`!
    -- Better: build a `G`-measurable version `M_pin_G : Ω → Fld b.U` with `M_pin_G =ᵐ[P] b.gauge.pin ∘ M` via `pairJInv`!
    have hcoord_G : ∀ φ : Test b.U, ∃ Fφ : Ω → ℝ, Measurable[G] Fφ ∧ (fun x => b.gauge.pin (M x) φ) =ᵐ[P] Fφ := by
      -- Helper: any limit in probability of `H_n k`-measurable functions is a.e. equal to a `G`-measurable function!
      have hlim_G_real' : ∀ (fn : ℕ → Ω → ℝ) (f : Ω → ℝ),
          (∀ n, ∃ g : Ω → ℝ, Measurable[H_n n] g ∧ fn n =ᵐ[P] g) →
          TendstoInMeasure P fn atTop f →
          ∃ g : Ω → ℝ, Measurable[G] g ∧ f =ᵐ[P] g := by
        intro fn f hfn_H hconv
        choose gn hgn_m hgn_ae using hfn_H
        obtain ⟨ns, hns_mono, hns_ae⟩ := hconv.exists_seq_tendsto_ae
        let g_lim (x : Ω) : ℝ := limsup (fun k => gn (ns k) x) atTop
        have hH_le_any : ∀ N m : ℕ, max N 2 ≤ m → H_n m ≤ H_n N := fun N m hm =>
          (hH_le_G m ((le_max_right N 2).trans hm)).trans ((hG_anti (by omega)).trans (hG_le_H N))
        have hg_lim_m : Measurable[G] g_lim := by
          rw [← hH_iInf_eq_G]
          intro s hs
          refine MeasurableSpace.measurableSet_iInf.2 fun N => ?_
          obtain ⟨K₀, hK₀⟩ := (hns_mono.tendsto_atTop.eventually (eventually_ge_atTop (max N 2))).exists
          have heq_shift : g_lim = fun x => limsup (fun k => gn (ns (k + K₀)) x) atTop :=
            funext fun x => (Filter.limsup_comp_add_atTop (fun k => gn (ns k) x) K₀).symm
          rw [heq_shift]
          have hm_k : ∀ k : ℕ, Measurable[H_n N] (gn (ns (k + K₀))) := fun k =>
            (hgn_m (ns (k + K₀))).mono (hH_le_any N (ns (k + K₀)) (hK₀.trans (hns_mono.monotone (Nat.le_add_left K₀ k)))) le_rfl
          have hlim_m : Measurable[H_n N] (fun x => limsup (fun k => gn (ns (k + K₀)) x) atTop) := by
            letI : MeasurableSpace Ω := H_n N
            exact Measurable.limsup hm_k
          exact hlim_m hs
        refine ⟨g_lim, hg_lim_m, ?_⟩
        filter_upwards [hns_ae, ae_all_iff.2 hgn_ae] with x hx1 hx2
        exact (hx1.congr fun k => hx2 (ns k)).limsup_eq.symm
      -- Now split proper vs plane!
      by_cases htop : b.U = ⊤
      · obtain ⟨r, hr, hgr⟩ := hplane htop
        intro φ
        -- Helper: for ANY `ψ` with `∫ ψ = 0`, `M_n n · ψ = b.gauge.pin (M_n n ·) ψ` is `H_n n`-measurable and converges in probability to `M · ψ = b.gauge.pin (M ·) ψ`!
        have hzero_mass : ∀ ψ : Test b.U, (∫ z, (ψ : ℂ → ℝ) z) = 0 →
            ∃ Fψ : Ω → ℝ, Measurable[G] Fψ ∧ (fun x => b.gauge.pin (M x) ψ) =ᵐ[P] Fψ := fun ψ hψ0 => by
          have hpin_eq : ∀ T : Fld b.U, b.gauge.pin T ψ = T ψ := fun T => by
            rw [hgr, N25_2Pin.pin_turns hU_ne hr, N25_2Pin.canon, N25_2Pin.shift_apply]
            change T ψ + _ * (∫ z, (ψ : ℂ → ℝ) z) = T ψ
            rw [hψ0, mul_zero, add_zero]
          have hconv : TendstoInMeasure P (fun n x => b.gauge.pin (M_n n x) ψ) atTop (fun x => b.gauge.pin (M x) ψ) := by
            simp_rw [hpin_eq]
            have h1 : TendstoInMeasure P (fun n x => h' x ψ - X n x ψ) atTop (fun x => h' x ψ - L ψ x) :=
              tendstoInMeasure_const.sub (hLim ψ)
            exact h1.congr EventuallyEq.rfl ((hX_inf_ae ψ).symm.mono fun x hx => by simp [M, hx])
          refine hlim_G_real' (fun n x => b.gauge.pin (M_n n x) ψ) (fun x => b.gauge.pin (M x) ψ) (fun n => ?_) hconv
          exact aemeasurable_comp_readSigma (hH_aem n) ((measurable_distOn_apply ψ).comp measurable_snd)
        -- For `φ₀ := unitTest b.U` (`∫ φ₀ = 1`): recover `b.gauge.pin (M x) φ₀ = r * fractFromCis (cis ((2*π/r) * b.gauge.pin (M x) φ₀))`!
        let φ₀ : Test b.U := N25_2Pin.unitTest b.U
        have hφ₀_mass : (∫ z, (φ₀ : ℂ → ℝ) z) = 1 := N25_2Pin.mass_unitTest hU_ne
        have hcis_eq : ∀ T : Fld b.U, cis ((2 * π / r) * b.gauge.pin T φ₀) = cis ((2 * π / r) * T φ₀) := fun T => by
          rw [hgr, N25_2Pin.pin_turns hU_ne hr, N25_2Pin.canon, N25_2Pin.shift_apply, hφ₀_mass, mul_one]
          unfold cis
          rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
          have h1 : Complex.exp (Complex.I * (((2 * π / r) * ((-(⌊T φ₀ / r⌋ : ℤ) : ℝ) * r) : ℝ) : ℂ)) = 1 := by
            have he : Complex.I * (((2 * π / r) * ((-(⌊T φ₀ / r⌋ : ℤ) : ℝ) * r) : ℝ) : ℂ) =
                (-(⌊T φ₀ / r⌋ : ℤ) : ℤ) * (2 * π * Complex.I) := by
              have : (2 * π / r) * ((-(⌊T φ₀ / r⌋ : ℤ) : ℝ) * r) = (-(⌊T φ₀ / r⌋ : ℤ) : ℝ) * (2 * π) := by
                field_simp [hr.ne']
              rw [this]; push_cast; ring
            rw [he]; exact Complex.exp_int_mul_two_pi_mul_I _
          rw [h1, mul_one]
        have hRe_G : ∃ F_re : Ω → ℝ, Measurable[G] F_re ∧
            (fun x => (cis ((2 * π / r) * b.gauge.pin (M x) φ₀)).re) =ᵐ[P] F_re := by
          have hconv : TendstoInMeasure P (fun n x => (cis ((2 * π / r) * b.gauge.pin (M_n n x) φ₀)).re) atTop
              (fun x => (cis ((2 * π / r) * b.gauge.pin (M x) φ₀)).re) := by
            simp_rw [hcis_eq]
            have h1 : TendstoInMeasure P (fun n x => h' x φ₀ - X n x φ₀) atTop (fun x => M x φ₀) :=
              (tendstoInMeasure_const.sub (hLim φ₀)).congr EventuallyEq.rfl ((hX_inf_ae φ₀).symm.mono fun x hx => by simp [M, hx])
            have huc : UniformContinuous (fun u : ℝ => (cis ((2 * π / r) * u)).re) := by
              have : (fun u : ℝ => (cis ((2 * π / r) * u)).re) = fun u => Real.cos ((2 * π / r) * u) := by
                funext u; unfold cis; rw [mul_comm Complex.I, Complex.exp_mul_I]; simp
              rw [this]; exact Real.lipschitzWith_cos.uniformContinuous.comp (LipschitzWith.const_mul _).uniformContinuous
            exact huc.comp_tendstoInMeasure h1
          refine hlim_G_real' _ _ (fun n => aemeasurable_comp_readSigma (hH_aem n)
            (Complex.continuous_re.measurable.comp (continuous_cis.measurable.comp
              (measurable_const.mul ((measurable_distOn_apply φ₀).comp measurable_snd))))) hconv
        have hIm_G : ∃ F_im : Ω → ℝ, Measurable[G] F_im ∧
            (fun x => (cis ((2 * π / r) * b.gauge.pin (M x) φ₀)).im) =ᵐ[P] F_im := by
          have hconv : TendstoInMeasure P (fun n x => (cis ((2 * π / r) * b.gauge.pin (M_n n x) φ₀)).im) atTop
              (fun x => (cis ((2 * π / r) * b.gauge.pin (M x) φ₀)).im) := by
            simp_rw [hcis_eq]
            have h1 : TendstoInMeasure P (fun n x => h' x φ₀ - X n x φ₀) atTop (fun x => M x φ₀) :=
              (tendstoInMeasure_const.sub (hLim φ₀)).congr EventuallyEq.rfl ((hX_inf_ae φ₀).symm.mono fun x hx => by simp [M, hx])
            have huc : UniformContinuous (fun u : ℝ => (cis ((2 * π / r) * u)).im) := by
              have : (fun u : ℝ => (cis ((2 * π / r) * u)).im) = fun u => Real.sin ((2 * π / r) * u) := by
                funext u; unfold cis; rw [mul_comm Complex.I, Complex.exp_mul_I]; simp
              rw [this]; exact Real.lipschitzWith_sin.uniformContinuous.comp (LipschitzWith.const_mul _).uniformContinuous
            exact huc.comp_tendstoInMeasure h1
          refine hlim_G_real' _ _ (fun n => aemeasurable_comp_readSigma (hH_aem n)
            (Complex.continuous_im.measurable.comp (continuous_cis.measurable.comp
              (measurable_const.mul ((measurable_distOn_apply φ₀).comp measurable_snd))))) hconv
        obtain ⟨F_re, hFre_m, hFre_ae⟩ := hRe_G
        obtain ⟨F_im, hFim_m, hFim_ae⟩ := hIm_G
        let F₀ : Ω → ℝ := fun x => r * fractFromCis ⟨F_re x, F_im x⟩
        have hF₀_m : Measurable[G] F₀ :=
          measurable_const.mul (measurable_fractFromCis.comp
            (Complex.measurable_ofReal.comp hFre_m |>.add ((Complex.measurable_ofReal.comp hFim_m).mul measurable_const)) |> fun hm => by
              have heq : (fun x => (⟨F_re x, F_im x⟩ : ℂ)) = fun x => (F_re x : ℂ) + (F_im x : ℂ) * Complex.I :=
                funext fun x => (Complex.re_add_im ⟨F_re x, F_im x⟩).symm
              simpa [heq] using hm)
        have hF₀_ae : (fun x => b.gauge.pin (M x) φ₀) =ᵐ[P] F₀ := by
          filter_upwards [hFre_ae, hFim_ae] with x h1 h2
          have hcx : (⟨F_re x, F_im x⟩ : ℂ) = cis ((2 * π / r) * M x φ₀) := by
            rw [← h1, ← h2, hcis_eq (M x)]
          dsimp only [F₀]; rw [hcx, fractFromCis_cis hr (M x φ₀)]
          rw [hgr, N25_2Pin.pin_turns hU_ne hr, N25_2Pin.canon, N25_2Pin.shift_apply, hφ₀_mass, mul_one]
          unfold Int.fract; field_simp [hr.ne']; ring
        -- Decompose arbitrary `φ = (φ - (∫ φ) • φ₀) + (∫ φ) • φ₀`!
        let mφ : ℝ := ∫ z, (φ : ℂ → ℝ) z
        let ψ : Test b.U := φ - mφ • φ₀
        have hψ0 : (∫ z, (ψ : ℂ → ℝ) z) = 0 := by
          have hint1 : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
          have hint2 : Integrable (fun z => mφ * (φ₀ : ℂ → ℝ) z) :=
            (φ₀.continuous.integrable_of_hasCompactSupport φ₀.hasCompactSupport).const_mul mφ
          change (∫ z, ((φ : ℂ → ℝ) z - mφ * (φ₀ : ℂ → ℝ) z)) = 0
          rw [integral_sub hint1 hint2, integral_const_mul, hφ₀_mass, mul_one, sub_self]
        obtain ⟨Fψ, hFψ_m, hFψ_ae⟩ := hzero_mass ψ hψ0
        refine ⟨fun x => Fψ x + mφ * F₀ x, hFψ_m.add (measurable_const.mul hF₀_m), ?_⟩
        filter_upwards [hFψ_ae, hF₀_ae] with x h1 h2
        have hsplit : φ = ψ + mφ • φ₀ := by dsimp only [ψ]; abel
        conv_lhs => rw [hsplit]
        rw [map_add, map_smul, smul_eq_mul, h1, h2]
      · -- Proper domain (`b.gauge = .absolute`, so `b.gauge.pin T = T`)!
        have hbg := hb.resolve_right fun h => htop h.1
        intro φ
        have hpin_id : ∀ T : Fld b.U, b.gauge.pin T = T := fun T => by rw [hbg.2.2.2]; rfl
        simp_rw [hpin_id]
        have hconv : TendstoInMeasure P (fun n x => M_n n x φ) atTop (fun x => M x φ) :=
          (tendstoInMeasure_const.sub (hLim φ)).congr EventuallyEq.rfl ((hX_inf_ae φ).symm.mono fun x hx => by simp [M, hx])
        refine hlim_G_real' (fun n x => M_n n x φ) (fun x => M x φ) (fun n => ?_) hconv
        obtain ⟨f, hfm, hfae⟩ := aemeasurable_comp_readSigma (hH_aem n) ((measurable_distOn_apply φ).comp measurable_snd)
        exact ⟨f, hfm, hfae.mono fun x hx => by simpa [hpin_id] using hx⟩
    -- Assemble `G`-measurable `M_pin_G : Ω → Fld b.U` via `pairJInv`!
    choose Fc hFcm hFcae using fun c : CoordJ => hcoord_G (comb b.U c)
    let M_pin_G : Ω → Fld b.U := fun x => pairJInv b.U (fun c => Fc c x)
    have hMpinG_m : Measurable[G] M_pin_G :=
      (measurable_pairJInv b.U).comp (@measurable_pi_iff _ _ _ G _ _ |>.2 hFcm)
    have hMpinG_ae : (fun x => b.gauge.pin (M x)) =ᵐ[P] M_pin_G := by
      filter_upwards [ae_all_iff.2 hFcae] with x hx
      have hp : (fun c => Fc c x) = pairJ b.U (b.gauge.pin (M x)) := funext fun c => (hx c).symm
      change b.gauge.pin (M x) = pairJInv b.U (fun c => Fc c x)
      rw [hp, pairJInv_pairJ]
    refine ⟨(hpin_m.comp hM_m).aemeasurable, fun B hB => ?_⟩
    refine ⟨M_pin_G ⁻¹' B, hMpinG_m hB, ?_⟩
    filter_upwards [hMpinG_ae] with x hx; exact propext (by simp [hx])
  -- Step 5c: `GreenGiven P G' (h - M) 0 (points ∘ A)` for any `G' ≤ G` recording `A`!
  have hGreen_of_sub : ∀ (G' : MeasurableSpace Ω), G' ≤ G → (∀ B : Set Window, MeasurableSet B → Known P G' (A ⁻¹' B)) →
      GreenGiven P G' (fun x => h x - M x) (fun _ _ => 0) (fun x => points (A x)) := by
    intro G' hG'G hAG'
    have hG'le : G' ≤ mΩ := hG'G.trans hG_le_mΩ
    have hsub_ae : (fun x => h x - M x) =ᵐ[P] X_inf := by
      filter_upwards [hh.1.ae_eq_mk] with x hx; dsimp only [M]; rw [hx]; abel
    refine ⟨hX_inf_m.aemeasurable.congr hsub_ae.symm, hAG', fun φ => ?_⟩
    have hLHS_int : Integrable (fun x => cis ((h x - M x) φ)) P :=
      integrable_of_norm_le ((continuous_cis.measurable.comp (measurable_distOn_apply φ)).comp_aemeasurable
        (hX_inf_m.aemeasurable.congr hsub_ae.symm)).aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis, Complex.norm_exp])
    -- Build a `G'`-measurable version of `fun x => charGaussian 0 (greenCov (points (A x)) φ φ)`!
    let f_cov : Window → ℝ := (hcov_meas φ).mk _
    have hf_cov_m : Measurable f_cov := (hcov_meas φ).measurable_mk
    have hf_cov_ae : (fun x => greenCov (points (A x)) φ φ) =ᵐ[P] fun x => f_cov (A x) :=
      ae_of_ae_map hAm (hcov_meas φ).ae_eq_mk
    -- Since `A ⁻¹' B` is `Known P G'` for all measurable `B`, `f_cov ∘ A` has a `G'`-measurable version `g_cov`!
    -- Even simpler: by `Known P G'`, every sublevel `{f_cov (A x) ≤ q}` (`q : ℚ`) has a `G'`-measurable version `E_q`,
    -- and `g_cov x := (⨅ q : ℚ, if x ∈ E_q then (q : EReal) else ⊤).toReal` is `G'`-measurable and equals `f_cov (A x)` a.e.!
    have hEq_ex : ∀ q : ℚ, ∃ E : Set Ω, MeasurableSet[G'] E ∧ {x | f_cov (A x) ≤ (q : ℝ)} =ᵐ[P] E := fun q =>
      hAG' (f_cov ⁻¹' Iic (q : ℝ)) (hf_cov_m measurableSet_Iic)
    choose Eq hEq_m hEq_ae using hEq_ex
    let g_cov (x : Ω) : ℝ := (⨅ q : ℚ, if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤).toReal
    have hg_cov_m : Measurable[G'] g_cov := by
      letI : MeasurableSpace Ω := G'
      exact EReal.measurable_toReal.comp (Measurable.iInf fun q =>
        Measurable.ite (hEq_m q) measurable_const measurable_const)
    have hg_cov_ae : (fun x => greenCov (points (A x)) φ φ) =ᵐ[P] g_cov := by
      filter_upwards [hf_cov_ae, ae_all_iff.2 hEq_ae] with x hfx hqx
      rw [hfx]
      have hinf : (⨅ q : ℚ, if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤) = (f_cov (A x) : EReal) := by
        refine le_antisymm ?_ (le_iInf fun q => by
          split_ifs with hq
          · exact EReal.coe_le_coe_iff.2 ((hqx q).mpr hq)
          · exact le_top)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (f_cov (A x)) hε)
        calc (⨅ q' : ℚ, if x ∈ Eq q' then ((q' : ℝ) : EReal) else ⊤)
            ≤ if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤ := iInf_le _ q
          _ = ((q : ℝ) : EReal) := if_pos ((hqx q).mp hq1.le)
          _ ≤ ((f_cov (A x) + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hq2.le
      dsimp only [g_cov]; rw [hinf, EReal.toReal_coe]
    let g_ch (x : Ω) : ℂ := charGaussian 0 (g_cov x)
    have hg_ch_m : StronglyMeasurable[G'] g_ch := by
      have hcont : Continuous (fun v : ℝ => charGaussian 0 v) := by unfold charGaussian; fun_prop
      exact (hcont.measurable.comp hg_cov_m).stronglyMeasurable
    have hg_ch_ae : (fun x => charGaussian 0 (greenCov (points (A x)) φ φ)) =ᵐ[P] g_ch :=
      hg_cov_ae.mono fun x hx => by dsimp only [g_ch]; rw [hx]
    have hRHS_ae_eq : (fun x => charGaussian 0 (greenCov (points (A x)) φ φ)) =ᵐ[P] P[fun x => cis ((h x - M x) φ) | G'] := by
      refine hg_ch_ae.trans (ae_eq_condExp_of_forall_setIntegral_eq hG'le hLHS_int
        (fun s _ _ => (integrable_of_norm_le hg_ch_m.aestronglyMeasurable (by
          filter_upwards [hg_cov_ae, hAU, hAdmA] with x hgx hWU hWadm
          have hnn : 0 ≤ greenCov (points (A x)) φ φ := by
            obtain ⟨G_A, _, hGAsp⟩ := exists_bg_markovMap b hb hplane (A x) hWU hWadm
            change 0 ≤ zeroGFFTestCov (A x) φ φ
            rw [← (hGAsp hh).1.covariance_eq' φ φ, covariance_self ((hGAsp hh).1.gaussian.hasGaussianLaw_eval φ).aemeasurable]
            exact variance_nonneg _ _
          dsimp only [g_ch, charGaussian]; rw [← hgx, Complex.norm_exp]
          simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re]
          exact Real.exp_le_one_iff.2 (by linarith))).integrableOn)
        (fun s hs _ => ?_) hg_ch_m.aestronglyMeasurable)
      rw [setIntegral_congr_ae (hG'le s hs) (hg_ch_ae.symm.mono fun x hx _ => hx),
        ← hChar_L s (hG'G s hs) φ]
      exact setIntegral_congr_ae (hG'le s hs) ((hX_inf_ae φ).symm.trans (hsub_ae.symm.mono fun x hx => by rw [hx]) |>.mono fun x hx _ => by rw [hx])
    exact hRHS_ae_eq.symm
  -- Step 6: Conclude both conjuncts of `GermMean`!
  let G_fin : MeasurableSpace Ω := readSigma P (fun x => (Z x, b.gauge.pin (M x)))
  have hGfin_le_G : G_fin ≤ G := by
    intro B hBm
    obtain ⟨B₀, ⟨S, hSm, rfl⟩, hBB₀⟩ := N30_2ReadIndependence.known_of_readSigma _ hBm
    -- Both `Z` and `b.gauge.pin ∘ M` are `Known` in `G`, so `(Z, b.gauge.pin ∘ M) ⁻¹' S` is `Known` in `G`!
    -- Wait: `G = ⨅ n, G_n n`, and `G_n n` is `P`-complete, so `G` IS `P`-complete!
    have hG_comp : ∀ {E₁ E₂ : Set Ω}, MeasurableSet E₂ → MeasurableSet[G] E₁ → E₁ =ᵐ[P] E₂ → MeasurableSet[G] E₂ :=
      fun {E₁ E₂} hE₂m h1 h12 => MeasurableSpace.measurableSet_iInf.2 fun n => by
        obtain ⟨U₀, hU₀m, hU₀ae⟩ := N30_2ReadIndependence.known_of_readSigma _ ((iInf_le G_n n) E₁ h1)
        exact readSigma_of_known _ hE₂m ⟨U₀, hU₀m, h12.symm.trans hU₀ae⟩
    obtain ⟨Z_G, hZG_m, hZG_ae⟩ := aemeasurable_comp_readSigma hZ measurable_id
    have hZ_G_m : Measurable[G] Z_G := hZG_m.mono hZ_le_G le_rfl
    -- Extract a `G`-measurable version of `b.gauge.pin ∘ M` from `hM_rec`!
    have hM_G_ver : ∃ F_M : Ω → Fld b.U, Measurable[G] F_M ∧ (fun x => b.gauge.pin (M x)) =ᵐ[P] F_M := by
      have hcoord : ∀ c : CoordJ, ∃ Fc : Ω → ℝ, Measurable[G] Fc ∧ (fun x => b.gauge.pin (M x) (comb b.U c)) =ᵐ[P] Fc := fun c => by
        have hEq : ∀ q : ℚ, ∃ E : Set Ω, MeasurableSet[G] E ∧ {x | b.gauge.pin (M x) (comb b.U c) ≤ (q : ℝ)} =ᵐ[P] E := fun q =>
          hM_rec.2 ((measurable_distOn_apply (comb b.U c)) measurableSet_Iic)
        choose Eq hEqm hEqae using hEq
        let Fc (x : Ω) : ℝ := (⨅ q : ℚ, if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤).toReal
        have hFcm : Measurable[G] Fc := by
          letI : MeasurableSpace Ω := G
          exact EReal.measurable_toReal.comp (Measurable.iInf fun q =>
            Measurable.ite (hEqm q) measurable_const measurable_const)
        refine ⟨Fc, hFcm, ?_⟩
        filter_upwards [ae_all_iff.2 hEqae] with x hqx
        have hinf : (⨅ q : ℚ, if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤) = (b.gauge.pin (M x) (comb b.U c) : EReal) := by
          refine le_antisymm ?_ (le_iInf fun q => by
            split_ifs with hq
            · exact EReal.coe_le_coe_iff.2 ((hqx q).mpr hq)
            · exact le_top)
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (b.gauge.pin (M x) (comb b.U c)) hε)
          calc (⨅ q' : ℚ, if x ∈ Eq q' then ((q' : ℝ) : EReal) else ⊤)
              ≤ if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤ := iInf_le _ q
            _ = ((q : ℝ) : EReal) := if_pos ((hqx q).mp hq1.le)
            _ ≤ ((b.gauge.pin (M x) (comb b.U c) + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hq2.le
        dsimp only [Fc]; rw [hinf, EReal.toReal_coe]
      choose Fc hFcm hFcae using hcoord
      refine ⟨fun x => pairJInv b.U (fun c => Fc c x),
        (measurable_pairJInv b.U).comp (@measurable_pi_iff _ _ _ G _ _ |>.2 hFcm), ?_⟩
      filter_upwards [ae_all_iff.2 hFcae] with x hx
      have hp : (fun c => Fc c x) = pairJ b.U (b.gauge.pin (M x)) := funext fun c => (hx c).symm
      change b.gauge.pin (M x) = pairJInv b.U (fun c => Fc c x)
      rw [hp, pairJInv_pairJ]
    obtain ⟨F_M, hFM_m, hFM_ae⟩ := hM_G_ver
    have hE1_m : MeasurableSet[G] ((fun x => (Z_G x, F_M x)) ⁻¹' S) := (hZ_G_m.prodMk hFM_m) hSm
    have hE1_ae : ((fun x => (Z_G x, F_M x)) ⁻¹' S : Set Ω) =ᵐ[P] B := by
      filter_upwards [hZG_ae, hFM_ae, hBB₀] with x hxZ hx1 hx2
      have h1 : (Z_G x, F_M x) ∈ S ↔ (Z x, b.gauge.pin (M x)) ∈ S := by rw [← hxZ, ← hx1]
      exact propext (h1.trans hx2.symm)
    exact hG_comp ((N21_1Pair.readSigma_le P _) B hBm) hE1_m hE1_ae
  have hAG_fin : ∀ B : Set Window, MeasurableSet B → Known P G_fin (A ⁻¹' B) := fun B hB => by
    obtain ⟨_, fA, hfAm, hfAae⟩ := hRecA
    have hZ_le_fin : readSigma P Z ≤ G_fin := N21_1Pair.readSigma_mono P (N21_1Pair.observed_comp_le measurable_fst)
    obtain ⟨E_B, hEB_m, hEB_ae⟩ := known_readSigma_preimage hZ (hfAm hB)
    refine ⟨E_B, hZ_le_fin _ hEB_m, ?_⟩
    filter_upwards [hfAae, hEB_ae] with x hx hEx
    have hEx' : (fA (Z x) ∈ B) ↔ x ∈ E_B := hEx
    exact propext (by simp [hx, hEx'])
  have hM_rec_fin : Recorded P G_fin (fun x => b.gauge.pin (M x)) :=
    ⟨(hpin_m.comp hM_m).aemeasurable, fun B hB => by
      obtain ⟨E_B, hEB_m, hEB_ae⟩ := known_readSigma_preimage (hZ.prodMk (hpin_m.comp hM_m).aemeasurable) (measurable_snd hB)
      exact ⟨E_B, hEB_m, hEB_ae⟩⟩
  refine ⟨M, ?_, ?_⟩
  · exact ⟨⟨hAm, hAG⟩, hM_m.aemeasurable, hM_rec, hM_harm, hGreen_of_sub G le_rfl hAG⟩
  · exact ⟨⟨hAm, hAG_fin⟩, hM_m.aemeasurable, hM_rec_fin, hM_harm, hGreen_of_sub G_fin hGfin_le_G hAG_fin⟩

end IGBlueprint.Lib.N25_1
