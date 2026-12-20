import IGBlueprint.Lib.N25_2Cut
import IGBlueprint.Lib.N22_1PlaneModel
import IGBlueprint.Lib.N22_1PlaneSplit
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

/-! ### The plane law through a model -/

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
