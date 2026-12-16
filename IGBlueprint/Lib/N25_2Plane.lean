import IGBlueprint.Lib.N25_2Cut
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N25_2CM
import LQGMetric.Field.MarkovFinal
import LQGMetric.Field.ZeroBoundaryAffine

/-!
# Node 25.2, (R2): the plane side of clause one, and clause one

* `split_equiv_ref`: a zero-boundary field on `W` plus an independent, almost surely harmonic
  field, seen in `V` (`closure V` compact in `W`), is equivalent to the Dirichlet field on `W` seen
  in `V` (the argument of `N25_2.proper_equiv_ref` for any such pair).
* `exists_plane_split`: on a bounded window `W` a whole-plane field is a zero-boundary field on `W`
  plus an independent harmonic part (Leo's `MarkovFinal.lmLem2_1` for the normalized field, on a
  translate of `W` that misses the unit circle).
* `wpField_eq_model`, `planeLaw_eq`: the plane law of a plane gauge is the law of
  `pin (shift (h|_V) (r u))`, `h` a whole-plane field, `u` an independent uniform on `[0,1]`.
* `equivalent_mixture`, `ref_shift_equiv`: a uniform constant shift keeps the Dirichlet reference
  law equivalent.
* `clause_one`: clause one of node 25.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric InteractingSLE.GFF Laplacian

variable {V W : Window}

/-- **Cutting off an independent harmonic part.** -/
theorem split_equiv_ref (hW : ZBAdmissible W) (hWne : (points W).Nonempty)
    (hVc : IsCompact (closure (points V))) (hVW : closure (points V) ⊆ points W)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z K : Ω → Fld W}
    (hZ : Measurable Z) (hK : Measurable K) (hZg : IsZeroBoundaryGFF W Z P)
    (hind : IndepFun Z K P) (hharm : ∀ᵐ ω ∂P, HarmonicDist (K ω) (points W)) :
    Equivalent (P.map fun ω => restrictDist V (Z ω + K ω))
      ((gffLaw W fun _ => 0).map (restrictDist V)) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have : MeasurableAdd₂ (Fld V) := measurableAdd₂_fld
  set R : Fld W → Fld V := restrictDist V
  have hR : Measurable R := measurable_restrictDist V
  have e1 : P.map (fun ω => R (Z ω + K ω)) = P.map (fun ω => R (Z ω) + R (K ω)) := by
    simp only [R, restrictDist_add]
  have e3 : P.map (fun ω => R (Z ω)) = (gffLaw W fun _ => 0).map R := by
    show P.map (R ∘ Z) = _
    rw [← Measure.map_map hR hZ, map_eq_gffLaw_zero hW hZg]
  rw [e1, ← e3]
  refine equivalent_add_indep (hR.comp hZ) (hR.comp hK) (hind.comp hR hR) ?_
  filter_upwards [hharm] with ω hT
  obtain ⟨g, hg, hgT⟩ := hT
  obtain ⟨f, hf, hfg⟩ := exists_cutoff hVc hVW hg
  have hfloc : LocallyIntegrableOn f (points W) :=
    hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hKf : R (K ω) = R (regular W f) := fld_ext fun φ => by
    show K ω (testIncl V W φ) = regular W f (testIncl V W φ)
    rw [hgT _ (testIncl V W φ).tsupport_subset, regular_apply hfloc]
    congr 1
    funext z
    rw [coe_testIncl hVW']
    by_cases hz : z ∈ points V
    · rw [hfg z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero,
        mul_zero]
  rw [hKf, e3, Measure.map_map (measurable_add_fld _) hR]
  have e4 : (fun x => x + R (regular W f)) ∘ R = R ∘ (· + regular W f) := by
    funext x
    simp only [Function.comp_apply, R, restrictDist_add]
  rw [e4, ← Measure.map_map hR (measurable_add_fld _)]
  have hcm := equivalent_shift_zb hW hWne (isZeroBoundaryGFF_gffLaw_zero hW) ⟨f, hf⟩
  rw [Measure.map_id] at hcm
  exact equivalent_map hR hcm

/-! ### The plane Markov split on a bounded window -/

theorem harmonicAt_comp_add {g : ℂ → ℝ} {z x : ℂ}
    (hg : InnerProductSpace.HarmonicAt g (x + z)) :
    InnerProductSpace.HarmonicAt (fun y => g (y + z)) x := by
  refine ⟨?_, ?_⟩
  · exact hg.1.comp x (contDiffAt_id.add contDiffAt_const)
  · have e : Δ (fun y => g (y + z)) = fun y => (Δ g) (y + z) := by
      funext y
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [iteratedFDeriv_comp_add_right]
    rw [e]
    have ht : Tendsto (fun y : ℂ => y + z) (𝓝 x) (𝓝 (x + z)) :=
      (continuous_id.add continuous_const).tendsto x
    filter_upwards [ht.eventually hg.2] with y hy
    simpa using hy

/-- **The plane Markov split.** On a bounded window `W` some whole-plane field splits as a
zero-boundary field on `W` plus an independent field that is harmonic on `W` (Leo's LM Lemma 2.1
for the normalized field, applied on a translate of `W` away from the unit circle). -/
theorem exists_plane_split {W : Window} (hWb : Bornology.IsBounded (points W)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → Fld ⊤) (Z K : Ω → Fld W),
      IsWholePlaneGFF h P ∧ Measurable Z ∧ Measurable K ∧ IsZeroBoundaryGFF W Z P ∧
      IndepFun Z K P ∧ (∀ᵐ ω ∂P, HarmonicDist (K ω) (points W)) ∧
      ∀ ω, restrictDist W (h ω) = Z ω + K ω := by
  obtain ⟨Ω, mΩ, P, hP, hN, hhN⟩ := GFFExist.exists_normalizedWPGFF
  obtain ⟨ρ, hρ⟩ := hWb.subset_ball (0 : ℂ)
  set z : ℂ := ((|ρ| + 2 : ℝ) : ℂ) with hzdef
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  set W' : TopologicalSpace.Opens ℂ := affOpens 1 z W with hW'def
  have hW'mem : ∀ x, x ∈ (W' : Set ℂ) ↔ x - z ∈ points W := by
    intro x
    show affMap 1 z x ∈ (W : Set ℂ) ↔ _
    simp [affMap, sub_eq_add_neg, points]
  have hdisj : Disjoint (W' : Set ℂ) (Metric.sphere 0 1) := by
    rw [Set.disjoint_left]
    intro x hx hs
    rw [hW'mem] at hx
    have h2 := hρ hx
    rw [Metric.mem_ball, dist_zero_right] at h2
    rw [mem_sphere_zero_iff_norm] at hs
    have hz : ‖z‖ = |ρ| + 2 := by
      rw [hzdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc ‖z‖ = ‖x - (x - z)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
    linarith [le_abs_self ρ]
  obtain ⟨hh, hz, hsum, hharm, -, hind, hzb, -, -⟩ :=
    MarkovFinal.lmLem2_1 P hN hhN W' hdisj
  set A : Fld ⊤ → Fld W := fun T => restrictDist W (affineComp 1 z T) with hAdef
  have hA_apply : ∀ (T : Fld ⊤) (φ : Test W), A T φ = restrictTo W' T (zbPull 1 z h1 φ) := by
    intro T φ
    show affineComp 1 z T (testIncl W ⊤ φ) =
      T (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (zbPull 1 z h1 φ))
    rw [GFFInv.affineComp_apply, one_pow, inv_one, one_mul]
    congr 1
    ext x
    rw [testAffinePull_apply 1 z h1, coe_testIncl le_top, TestFunction.monoCLM_apply]
    simp [affMap, sub_eq_add_neg]
  have hA : Measurable A := measurable_distOn_iff.2 fun φ => by
    have e : (fun T : Fld ⊤ => A T φ) = fun T => restrictTo W' T (zbPull 1 z h1 φ) :=
      funext fun T => hA_apply T φ
    rw [e]
    exact (measurable_distOn_apply _).comp (measurable_restrictTo W')
  have hAadd : ∀ S T : Fld ⊤, A (S + T) = A S + A T := fun S T => by
    simp only [hAdef]
    rw [show affineComp 1 z (S + T) = affineComp 1 z S + affineComp 1 z T from
      fld_ext fun φ => by
        simp only [GFFInv.affineComp_apply, add_apply]
        ring]
    exact restrictDist_add _ _
  have hZm : Measurable fun ω => A (hz ω) := measurable_distOn_iff.2 fun φ => by
    have e : (fun ω => A (hz ω) φ) = fun ω => restrictTo W' (hz ω) (zbPull 1 z h1 φ) :=
      funext fun ω => hA_apply (hz ω) φ
    rw [e]
    exact (measurable_distOn_apply _).comp hzb.measurable
  have hKm : Measurable fun ω => A (hh ω) := measurable_distOn_iff.2 fun φ => by
    have e : (fun ω => A (hh ω) φ) = fun ω => A (hN ω) φ - A (hz ω) φ := by
      funext ω
      rw [hsum ω, hAadd]
      simp
    rw [e]
    exact ((measurable_distOn_apply φ).comp (hA.comp hhN.1.measurable)).sub
      ((measurable_distOn_apply φ).comp hZm)
  refine ⟨Ω, mΩ, P, hP, fun ω => affineComp 1 z (hN ω), fun ω => A (hz ω),
    fun ω => A (hh ω), hhN.1.affineComp one_pos z, hZm, hKm, ⟨hZm, ?_⟩,
    hind.symm.comp hA hA, ?_, fun ω => ?_⟩
  · have := hzb.process.affine (r := 1) (z := z) h1
    convert this using 3 with φ ω
    rw [hA_apply]
    simp
  · filter_upwards [hharm] with ω hω
    obtain ⟨g, hg, hgrep⟩ := hω
    refine ⟨fun y => g (y + z), fun y hy => ?_, fun φ _ => ?_⟩
    · apply harmonicAt_comp_add
      apply hg
      rw [hW'mem]
      simpa using hy
    · rw [hA_apply, hgrep]
      have e := integral_add_right_eq_self (μ := (volume : Measure ℂ))
        (fun x => g x * zbPull 1 z h1 φ x) z
      rw [← e]
      congr 1
      funext y
      simp [zbPull_apply, affMap]
  · show A (hN ω) = _
    rw [hsum ω, hAadd, add_comm]

/-! ### The plane law through a model -/

/-- The model of the plane field modulo `r`: a whole-plane field plus `r` times a uniform. -/
def model {Ω : Type} (r : ℝ) (h : Ω → Fld ⊤) (x : Ω × ℝ) : Fld ⊤ :=
  LQGMetric.addConst (h x.1) (r * x.2)

theorem isProb_unif : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

theorem measurable_model {Ω : Type} [MeasurableSpace Ω] (r : ℝ) {h : Ω → Fld ⊤}
    (hh : Measurable h) : Measurable (model r h) :=
  GFFInv.measurable_distC_iff.2 fun φ => by
    simp only [model, GFFInv.addConst_apply]
    exact ((GFFInv.measurable_pair φ).comp (hh.comp measurable_fst)).add
      (measurable_const.mul (measurable_const.mul measurable_snd))

theorem isWPField_model {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld ⊤} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) :
    IsWPField ((P.prod (volume.restrict (Icc (0 : ℝ) 1))).map (reduceField r ∘ model r h)) := by
  haveI := isProb_unif
  have hR : Measurable (reduceField r ∘ model r h) :=
    (N21_2.measurable_reduce r).comp (measurable_model r hh.measurable)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance, ?_⟩
  intro φ hφ
  rw [integral_map hR.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  simp only [Function.comp_apply, N21_2.character_reduce hr hφ, model, GFFInv.addConst_apply,
    N21_2.cis_add]
  rw [integral_prod_mul (f := fun ω => cis (h ω φ)) (g := fun u => cis ((∫ x, φ x) * (r * u)))]
  obtain ⟨n, hn⟩ := hφ
  split_ifs with hm
  · rw [N21_2.gff_char hh φ hm]
    have hm' : (∫ x, φ x) = 0 := hm
    simp [hm', cis]
  · have hn0 : n ≠ 0 := by
      rintro rfl
      apply hm
      have : r * mass φ = 0 := by rw [hn]; simp
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hr.ne'
      · exact h0
    have e : (fun u : ℝ => cis ((∫ x, φ x) * (r * u))) =
        fun u : ℝ => Complex.exp ((2 * π * n * Complex.I) * u) := by
      funext u
      unfold cis
      congr 1
      have : (∫ x, φ x) * (r * u) = (r * mass φ) * u := by unfold mass; ring
      rw [this, hn]
      push_cast
      ring
    rw [e]
    rw [N21_2.phase_integral n hn0, mul_zero]

theorem wpField_eq_model {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld ⊤} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) :
    wpField r = (P.prod (volume.restrict (Icc (0 : ℝ) 1))).map (reduceField r ∘ model r h) :=
  N21_2.isWPField_unique hr (Classical.epsilon_spec ⟨_, isWPField_model hh hr⟩)
    (isWPField_model hh hr)

/-- The period used by `planeLaw`. -/
def period (g : Gauge) : ℝ :=
  match g with
  | .turns r => r
  | _ => 1

theorem period_pos {g : Gauge} (hg : g.plane) : 0 < period g := by
  cases g with
  | absolute => exact absurd hg id
  | constants => exact one_pos
  | turns r => exact hg

theorem mass_testIncl {V : Window} (φ : Test V) : mass (testIncl V ⊤ φ) = mass φ := by
  unfold mass
  rw [coe_testIncl le_top]

theorem restrictField_shift {V : Window} (T : Fld ⊤) (c : ℝ) :
    restrictField V (shift T c) = shift (restrictField V T) c := by
  rw [restrictField_eq le_top, restrictField_eq le_top]
  exact N25_2Pin.fld_ext fun φ => by
    rw [N25_2Pin.shift_apply, restrictDist_apply, restrictDist_apply, N21_2.shift_apply,
      mass_testIncl]

theorem model_eq_shift {Ω : Type} (r : ℝ) (h : Ω → Fld ⊤) (x : Ω × ℝ) :
    model r h x = shift (h x.1) (r * x.2) :=
  N21_2.field_ext fun φ => by
    rw [N21_2.shift_apply, model, GFFInv.addConst_apply]
    unfold mass
    ring

theorem pin_shift_int {V : Window} (hV : (points V).Nonempty) {g : Gauge} (hg : g.plane)
    (f : Fld V) (j : ℤ) : g.pin (shift f (j * period g)) = g.pin f := by
  cases g with
  | absolute => exact absurd hg id
  | constants => exact N25_2Pin.pin_constants_shift hV f _
  | turns r => exact N25_2Pin.pin_turns_shift hV hg f j

theorem shift_fld_shift {V : Window} (f : Fld V) (a b : ℝ) :
    shift (shift f a) b = shift f (a + b) := N25_2Pin.shift_shift f a b

theorem measurable_shiftMap {V : Window} :
    Measurable fun p : Fld V × ℝ => shift p.1 p.2 :=
  measurable_distOn_iff.2 fun φ => by
    have e : (fun p : Fld V × ℝ => shift p.1 p.2 φ) = fun p => p.1 φ + p.2 * mass φ :=
      funext fun p => N25_2Pin.shift_apply _ _ _
    rw [e]
    exact ((measurable_distOn_apply φ).comp measurable_fst).add (measurable_snd.mul_const _)

/-- **The plane law through the model.** -/
theorem planeLaw_eq {V : Window} (hV : (points V).Nonempty) {g : Gauge} (hg : g.plane)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld ⊤}
    (hh : IsWholePlaneGFF h P) :
    g.planeLaw V = (((P.map fun ω => restrictDist V (h ω)).prod
      (volume.restrict (Icc (0 : ℝ) 1))).map fun p => g.pin (shift p.1 (period g * p.2))) := by
  haveI := isProb_unif
  have hr := period_pos hg
  have hpin := N25_2Pin.measurable_pin hV hg
  have hres : Measurable (restrictDist (D := ⊤) V) := measurable_restrictDist V
  have hRV : Measurable fun ω => restrictDist V (h ω) := hres.comp hh.measurable
  have hloc : Measurable fun x : WPField (period g) => g.localize V x.rep :=
    hpin.comp ((measurable_restrictField le_top).comp (N21_2.measurable_rep hr))
  have hR : Measurable (reduceField (period g) ∘ model (period g) h) :=
    (N21_2.measurable_reduce _).comp (measurable_model _ hh.measurable)
  have hΨ : Measurable fun p : Fld V × ℝ => g.pin (shift p.1 (period g * p.2)) :=
    hpin.comp (measurable_shiftMap.comp (measurable_fst.prodMk (measurable_snd.const_mul _)))
  have e0 : g.planeLaw V = (wpField (period g)).map fun x => g.localize V x.rep := by
    cases g <;> rfl
  rw [e0, wpField_eq_model hh hr, Measure.map_map hloc hR]
  have e1 : (P.map fun ω => restrictDist V (h ω)).prod (volume.restrict (Icc (0 : ℝ) 1)) =
      (P.prod (volume.restrict (Icc (0 : ℝ) 1))).map
        (Prod.map (fun ω => restrictDist V (h ω)) id) := by
    rw [← Measure.map_prod_map _ _ hRV measurable_id, Measure.map_id]
  rw [e1, Measure.map_map hΨ (hRV.prodMap measurable_id)]
  congr 1
  funext x
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Gauge.localize]
  rw [N21_2.rep_reduce hr]
  unfold N21_2.canon
  rw [model_eq_shift, restrictField_shift, restrictField_shift, restrictField_eq le_top]
  exact pin_shift_int hV hg _ _

/-! ### Mixtures over an independent constant -/

theorem equivalent_prod_map {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] {μ₁ μ₂ : Measure X} [SFinite μ₁] [SFinite μ₂] {ν : Measure Y}
    [SFinite ν] {F : X × Y → E} (hF : Measurable F) (h : Equivalent μ₁ μ₂) :
    Equivalent ((μ₁.prod ν).map F) ((μ₂.prod ν).map F) :=
  equivalent_map hF ⟨h.1.prod Measure.AbsolutelyContinuous.rfl,
    h.2.prod Measure.AbsolutelyContinuous.rfl⟩

/-- A mixture of laws each equivalent to `μ` is equivalent to `μ`. -/
theorem equivalent_mixture {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {S : X × Y → X} (hS : Measurable S)
    (h : ∀ y, Equivalent (μ.map fun x => S (x, y)) μ) :
    Equivalent ((μ.prod ν).map S) μ := by
  have hSy : ∀ y, Measurable fun x => S (x, y) := fun y => hS.comp measurable_prodMk_right
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply hS hA, Measure.prod_apply_symm (hS hA)]
    have hz : ∀ y, μ ((fun x => (x, y)) ⁻¹' (S ⁻¹' A)) = 0 := fun y => by
      have := (h y).1 h0
      rwa [Measure.map_apply (hSy y) hA] at this
    simp [hz]
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply hS hA, Measure.prod_apply_symm (hS hA),
      lintegral_eq_zero_iff (measurable_measure_prodMk_right (hS hA))] at h0
    obtain ⟨y, hy⟩ := h0.exists
    apply (h y).2
    rw [Measure.map_apply (hSy y) hA]
    exact hy

/-- The Dirichlet field on `W`, seen in `V`, keeps an equivalent law under a constant shift. -/
theorem ref_shift_equiv (hW : ZBAdmissible W) (hWne : (points W).Nonempty)
    (hVc : IsCompact (closure (points V))) (hVW : closure (points V) ⊆ points W) (c : ℝ) :
    Equivalent (((gffLaw W fun _ => 0).map (restrictDist V)).map fun f => shift f c)
      ((gffLaw W fun _ => 0).map (restrictDist V)) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have : MeasurableAdd₂ (Fld V) := measurableAdd₂_fld
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have hR : Measurable (restrictDist (D := W) V) := measurable_restrictDist V
  have hharm : Harmonic (points W) (fun _ => c) := by
    intro x _
    exact InnerProductSpace.harmonicAt_const c
  obtain ⟨f, hf, hfg⟩ := exists_cutoff hVc hVW hharm
  have hfloc : LocallyIntegrableOn f (points W) :=
    hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hsh : Measurable fun f : Fld V => shift f c :=
    measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  have e4 : (fun x => shift x c) ∘ restrictDist (D := W) V =
      restrictDist V ∘ (· + regular W f) := by
    funext T
    refine N25_2Pin.fld_ext fun φ => ?_
    simp only [Function.comp_apply]
    rw [N25_2Pin.shift_apply, restrictDist_add, add_apply, restrictDist_apply,
      restrictDist_apply, regular_apply hfloc]
    congr 1
    unfold mass
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [coe_testIncl hVW']
    by_cases hz : z ∈ points V
    · rw [hfg z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero,
        mul_zero]
  rw [Measure.map_map hsh hR, e4, ← Measure.map_map hR (measurable_add_fld _)]
  have hcm := equivalent_shift_zb hW hWne (isZeroBoundaryGFF_gffLaw_zero hW) ⟨f, hf⟩
  rw [Measure.map_id] at hcm
  exact equivalent_map hR hcm

/-! ### Clause one -/

theorem subsingleton_fld (hV : ¬ (points V).Nonempty) : Subsingleton (Fld V) := by
  refine ⟨fun a b => ContinuousLinearMap.ext fun φ => ?_⟩
  have hφ : φ = 0 := TestFunction.ext fun x => by
    simpa using image_eq_zero_of_notMem_tsupport (fun hx => hV ⟨x, φ.tsupport_subset hx⟩)
  subst hφ
  exact (map_zero a).trans (map_zero b).symm

theorem eq_of_subsingleton {X : Type} [MeasurableSpace X] [Subsingleton X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext A hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have : A = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    simp [this]

/-- **Clause one of node 25.2.** -/
theorem clause_one {g : Gauge} (hg : g.plane) {U V : Window} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hVU : insideCompactly V U) :
    Equivalent (g.properLaw U m V) (g.planeLaw V) := by
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  haveI := isProbabilityMeasure_gffLaw hU.2 hml
  haveI := isProb_unif
  have hr := period_pos hg
  by_cases hV : (points V).Nonempty
  swap
  · haveI := subsingleton_fld hV
    have hP : IsProbabilityMeasure (g.properLaw U m V) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_of_subsingleton_codomain _).aemeasurable).2 inferInstance
    obtain ⟨ν, hν⟩ := N21_2.exists_isWPField hr
    have hw : IsWPField (wpField (period g)) := Classical.epsilon_spec ⟨ν, hν⟩
    haveI := hw.1
    have hQ : IsProbabilityMeasure (g.planeLaw V) := by
      have e0 : g.planeLaw V = (wpField (period g)).map fun x => g.localize V x.rep := by
        cases g <;> rfl
      rw [e0]
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_of_subsingleton_codomain _).aemeasurable).2 inferInstance
    rw [eq_of_subsingleton (μ := g.properLaw U m V) (ν := g.planeLaw V)]
    exact equivalent_refl _
  obtain ⟨hVc, hVUs⟩ := hVU
  obtain ⟨W0, hW0o, hVW0, hW0U, hW0c⟩ :=
    exists_open_between_and_isCompact_closure hVc U.isOpen hVUs
  set W : Window := ⟨W0, hW0o⟩
  have hVW : closure (points V) ⊆ points W := hVW0
  have hWU : W ≤ U := fun z hz => hW0U (subset_closure hz)
  have hWb : Bornology.IsBounded (points W) := hW0c.isBounded.subset subset_closure
  have hW : ZBAdmissible W := zbAdmissible_of_isBounded hWb
  have hWne : (points W).Nonempty := hV.mono (subset_closure.trans hVW)
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have hpin := N25_2Pin.measurable_pin hV hg
  set ref := (gffLaw W fun _ => 0).map (restrictDist (D := W) V) with href
  haveI : IsProbabilityMeasure ref :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist V).aemeasurable).2
      inferInstance
  -- the proper side
  have hprop : Equivalent (g.properLaw U m V) (ref.map g.pin) := by
    have h1 := proper_equiv_ref hU.2 hm hWU hVc hVW hWne
    have e1 : (gffLaw W fun _ => 0).map (restrictField (U := W) V) = ref := by
      rw [href]
      congr 1
      funext T
      exact restrictField_eq hVW' T
    rw [e1] at h1
    have e2 : g.properLaw U m V = ((gffLaw U m).map (restrictField (U := U) V)).map g.pin := by
      rw [Measure.map_map hpin (measurable_restrictField (hVW'.trans hWU))]
      rfl
    rw [e2]
    exact equivalent_map hpin h1
  -- the plane side
  obtain ⟨Ω, mΩ, P, hP, h, Z, K, hh, hZ, hK, hZg, hind, hharm, hsplit⟩ := exists_plane_split hWb
  have hplane : Equivalent (g.planeLaw V) (ref.map g.pin) := by
    rw [planeLaw_eq hV hg hh]
    have hS : Measurable fun p : Fld V × ℝ => shift p.1 (period g * p.2) :=
      measurable_shiftMap.comp (measurable_fst.prodMk (measurable_snd.const_mul _))
    have e1 : (P.map fun ω => restrictDist V (h ω)) =
        P.map fun ω => restrictDist V (Z ω + K ω) := by
      congr 1
      funext ω
      rw [← hsplit ω, restrictDist_restrictDist hVW' le_top]
    rw [e1]
    have h1 := split_equiv_ref hW hWne hVc hVW hZ hK hZg hind hharm
    have h2 := equivalent_prod_map (ν := volume.restrict (Icc (0 : ℝ) 1)) (hpin.comp hS) h1
    refine equivalent_trans h2 ?_
    rw [← Measure.map_map hpin hS]
    refine equivalent_map hpin (equivalent_mixture hS fun u => ?_)
    exact ref_shift_equiv hW hWne hVc hVW (period g * u)
  exact clause_one_of hprop hplane

end IGBlueprint.Lib.N25_2
