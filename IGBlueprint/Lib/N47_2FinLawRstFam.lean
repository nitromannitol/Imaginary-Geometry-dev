import IGBlueprint.Lib.N47_2FinLawRstBas
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N47_2FinWalWrd
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N42_1FinWMean

/-!
# Node 47.2, step `RestStep`: the field and the piece of the path for a measurable family of codes

For a measurable family of codes of cells the field in the cell (`meas_actF`) and the relation `Drm` between the piece of the path and
the field (`meas_drmF`) are jointly measurable in the parameter and the field. `meas_good`: for a measurable family of laws the
condition `law` of `GoodAt` is a Borel condition on the parameter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq)

variable {K : ℝ} {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {p : Ω → Word × ℝ} {L R : Ω → Curve} {c : Ω → Cod}

theorem meas_signed (k : ℝ) : Measurable (signedIn k) := by
  rw [funext (N42_3Fin.signedIn_eq k)]
  exact InteractingSLE.Sec7.StripSysField.measurable_returnField _ _

theorem meas_cf (hc : Measurable c) {z : ℂ} (hz : z ∈ closure H) : Measurable fun ω => (c ω).f z := by
  have e : (fun ω => (c ω).f z) = fun ω => (c ω).1.2 ⟨z, hz⟩ := funext fun ω => dite_eq_left hz
  rw [e]
  exact (ContinuousMap.measurable_eval (⟨z, hz⟩ : Ch)).comp hc.fst.snd

theorem meas_car (hc : Measurable c) {z : ℂ} (hz : z ∈ H) : Measurable fun ω => (c ω).ar z := by
  have e : (fun ω => (c ω).ar z) = fun ω => (c ω).2.1.2 ⟨z, hz⟩ := funext fun ω => ext0_eq _ hz
  rw [e]
  exact (ContinuousMap.measurable_eval (⟨z, hz⟩ : Hs)).comp hc.snd.fst.snd

theorem meas_csp (hc : Measurable c) (z : Sph) : Measurable fun ω => (c ω).sp z := by
  by_cases hz : z ∈ closure half
  · have e : (fun ω => (c ω).sp z) = fun ω => (c ω).1.1 ⟨z, hz⟩ := funext fun ω => dite_eq_left hz
    rw [e]
    exact (ContinuousMap.measurable_eval (⟨z, hz⟩ : Cp)).comp hc.fst.fst
  · have e : (fun ω => (c ω).sp z) = fun _ => pole := funext fun ω => dite_eq_right hz
    rw [e]
    exact measurable_const

/-- **The field in the cell is jointly measurable in the code and the field.** -/
theorem meas_actF (hc : Measurable c) (h : ∀ ω, Rel K (p ω) (L ω) (R ω) n (c ω)) : Measurable fun z : Ω × HField => (c z.1).act K z.2 := by
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Ω) (U := hWin) (V := hWin) (fun ω => (c ω).f) (fun ω z => -chi (dual K) * (c ω).ar z)
    (fun ω => (h ω).hol) (fun ω => (h ω).geom.ginj.mono subset_closure) (fun ω => (h ω).up) (fun z hz => meas_cf hc (subset_closure hz))
    (fun ω => continuousOn_const.mul (c ω).ar_cont) fun z hz => (meas_car hc hz).const_mul _
  exact (meas_signed _).comp (h1.comp measurable_swap)

theorem meas_outF (hK : 4 < K) (hp : Measurable p) : Measurable fun z : Ω × HField => out K (p z.1) z.2 := by
  have h1 : Measurable fun z : Ω × HField => jointGraph ((K, (tipB K (p z.1)).innerWord K), signedIn (dual K) z.2) :=
    Wal.jointGraph_spec.1.comp ((measurable_const.prodMk ((Wal.measurable_inner hK).comp (hp.comp measurable_fst))).prodMk
      ((meas_signed _).comp measurable_snd))
  exact (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp h1

theorem meas_between {A : Ω → Curve} {x y : Ω → Sph} (hA : Measurable A) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ω => (A ω).between (x ω) (y ω) :=
  CurveMeas.measurable_part.comp (hA.prodMk ((N14_1.measurable_firstTime_point.comp (hA.prodMk hx)).prodMk
    (N14_1.measurable_firstTime_point.comp (hA.prodMk hy))))

/-- The reversal of the closed half of the sphere. -/
def exC : C(Cp, Cp) := ⟨fun z => ⟨exchange z, N17_2Raw.mapsTo_exchange z.2⟩,
  (N17_2Rev.continuous_exchange.comp continuous_subtype_val).subtype_mk _⟩

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem meas_mapF (hc : Measurable c) {G : Ω → Curve} (hG : Measurable G) :
    Measurable fun ω => mapOn ((c ω).sp ∘ exchange) (closure half) (G ω) := by
  classical
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hS : MeasurableSet {ω | (G ω).trace ⊆ closure half} := meas_half.preimage hG
  have h1 : Measurable fun ω => (c ω).1.1.comp exC := (ContinuousMap.continuous_precomp exC).measurable.comp hc.fst.fst
  have h2 := (CurveBorel.continuous_ofRaw.measurable.comp (N4_6RandomMap.measurable_rawImage hK ⟨pt 0, N9_8.realPt_mem_closure_half 0⟩)).comp
    (h1.prodMk hG)
  have h3 := @Measurable.ite Ω Curve _ _ _ _ _ (fun _ => Classical.propDecidable _) hS h2 hG
  convert h3 using 2 with ω
  unfold mapOn
  split_ifs with h
  · refine (N4_6RandomMap.rawImage_eq hK ((sp_cont (c ω)).comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange) (fun z => ?_) h).symm
    show (c ω).1.1 ⟨exchange z, N17_2Raw.mapsTo_exchange z.2⟩ = (c ω).sp (exchange z)
    unfold Cod.sp
    rw [dite_eq_left (N17_2Raw.mapsTo_exchange z.2)]
  · rfl

end

/-- **The relation of the piece of the path and the field in the cell is jointly Borel.** -/
theorem meas_drmF (hK : 4 < K) (hp : Measurable p) (hc : Measurable c) (h : ∀ ω, Rel K (p ω) (L ω) (R ω) n (c ω)) :
    MeasurableSet {z : Ω × HField | Drm K (p z.1) (c z.1) z.2} := by
  have hc' : Measurable fun z : Ω × HField => c z.1 := hc.comp measurable_fst
  refine measurableSet_eq_fun ?_ ?_
  · exact meas_between (meas_outF hK hp) (meas_csp hc' _) (meas_csp hc' _)
  · exact meas_mapF hc' (Wal.jointGraph_spec.1.comp ((measurable_const.prodMk hc'.snd.snd.fst).prodMk (meas_actF hc h)))

/-- **The law of the field in a cell and the piece of the path: a Borel condition on the parameter.** -/
theorem meas_good (hK : 4 < K) (hp : Measurable p) (hc : Measurable c) (h : ∀ ω, Rel K (p ω) (L ω) (R ω) n (c ω)) (κ : Kernel Ω HField)
    [IsMarkovKernel κ] :
    MeasurableSet {ω | HasLawOn (κ ω) ((c ω).act K) ((c ω).v.field K) ∧ ∀ᵐ g ∂κ ω, Drn K (p ω) (c ω) g} := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := meas_law κ (A := fun ω g => (c ω).act K g) (meas_actF hc h) (ν := fun ω => (c ω).v.field K) ((N42_1Fin.measurable_wfield K).comp hc.snd.snd.fst)
  have h2 : MeasurableSet {ω | κ ω {g | (ω, g) ∈ {z : Ω × HField | Drm K (p z.1) (c z.1) z.2}ᶜ} = 0} :=
    measurableSet_eq_fun (meas_sec κ (meas_drmF hK hp hc h).compl) measurable_const
  convert h1.inter h2 using 1
  ext ω
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨h3.2, ae_iff.1 ?_⟩
    filter_upwards [(h ω).drm_iff (by linarith) h3, h4] with g h5 h6 using h5.2 h6
  · rintro ⟨h3, h4⟩
    have h5 : HasLawOn (κ ω) ((c ω).act K) ((c ω).v.field K) := ⟨(h ω).meas_act.aemeasurable, h3⟩
    have h6 : ∀ᵐ g ∂κ ω, Drm K (p ω) (c ω) g := ae_iff.2 h4
    refine ⟨h5, ?_⟩
    filter_upwards [(h ω).drm_iff (by linarith) h5, h6] with g h7 h8 using h7.1 h8

end IGBlueprint.Lib.N47_2FinLaw
