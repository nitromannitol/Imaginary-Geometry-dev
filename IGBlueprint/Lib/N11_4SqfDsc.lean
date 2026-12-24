import IGBlueprint.Lib.N11_4RfcLus
import InteractingSLE.Spec.Exist.Param12LimitGiry

/-! # Node 11.4, `RecStep`: a law which is a function of a reading is a Borel function of it

`exists_desc`: a Borel function which on an analytic set depends on `ρ` only is a Borel function of `ρ` there. `exists_ref`: the same for finite kernels. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rfc

variable {Z X W Y : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace W] [StandardBorelSpace W]
  [MeasurableSpace Y] [StandardBorelSpace Y]

theorem exists_desc [Nonempty W] {V : Set Z} (hV : Ana V) {ρ : Z → X} (mρ : Measurable ρ) {f : Z → W} (mf : Measurable f)
    (h : ∀ q ∈ V, ∀ q' ∈ V, ρ q = ρ q' → f q = f q') : ∃ F : X → W, Measurable F ∧ ∀ q ∈ V, F (ρ q) = f q := by
  let U : Set X := {x | ∃ q, (x, q) ∈ {p : X × Z | p.2 ∈ V ∧ p.1 = ρ p.2}}
  have aU : Ana U := ((hV.preimage measurable_snd).inter (measurableSet_eq_fun measurable_fst (mρ.comp measurable_snd)).ana).proj
  let R₀ : Set (X × W) := {x | ∃ q, (x, q) ∈ {p : (X × W) × Z | p.2 ∈ V ∧ (p.1.1 = ρ p.2 ∧ p.1.2 = f p.2)}}
  have aR : Ana R₀ := ((hV.preimage measurable_snd).inter ((measurableSet_eq_fun measurable_fst.fst (mρ.comp measurable_snd)).inter
    (measurableSet_eq_fun measurable_fst.snd (mf.comp measurable_snd))).ana).proj
  let g : U → W := fun x => f x.2.choose
  have hg : Measurable g := by
    refine meas_graph aU (R := (fun p : U × W => (p.1.1, p.2)) ⁻¹' R₀) (aR.preimage (measurable_fst.subtype_val.prodMk measurable_snd)) fun x w => ?_
    have hx := x.2.choose_spec
    constructor
    · rintro ⟨q, h1, h2, h3⟩
      exact h3.trans (h q h1 _ hx.1 (h2.symm.trans hx.2))
    · exact fun e => ⟨_, hx.1, hx.2, e⟩
  have hg' : Measurable[MeasurableSpace.comap (Subtype.val : U → X) inferInstance] g := hg
  obtain ⟨F, mF, eF⟩ := hg'.exists_eq_measurable_comp
  refine ⟨F, mF, fun q hq => ?_⟩
  have hx : ρ q ∈ U := ⟨q, hq, rfl⟩
  have h1 : g ⟨ρ q, hx⟩ = F (ρ q) := congrFun eF ⟨ρ q, hx⟩
  rw [← h1]
  exact h _ hx.choose_spec.1 q hq hx.choose_spec.2.symm

theorem exists_ref [Nonempty Y] {V : Set Z} (hV : Ana V) {ρ : Z → X} (mρ : Measurable ρ) (K : Kernel Z Y) [IsFiniteKernel K]
    (h : ∀ q ∈ V, ∀ q' ∈ V, ρ q = ρ q' → K q = K q') : ∃ R : Kernel X Y, IsFiniteKernel R ∧ ∀ q ∈ V, R (ρ q) = K q := by
  have : StandardBorelSpace (ProbabilityMeasure Y) := InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  let y₀ : Y := Classical.arbitrary Y
  have : Nonempty (ProbabilityMeasure Y) := ⟨⟨Measure.dirac y₀, inferInstance⟩⟩
  let m : Z → ℝ≥0∞ := fun q => K q univ
  have mm : Measurable m := K.measurable_coe MeasurableSet.univ
  let ν : Z → Measure Y := fun q => if m q = 0 then Measure.dirac y₀ else (m q)⁻¹ • K q
  have pν : ∀ q, IsProbabilityMeasure (ν q) := fun q => by
    by_cases h0 : m q = 0
    · show IsProbabilityMeasure (if _ then _ else _)
      rw [ite_eq_left h0]; infer_instance
    · show IsProbabilityMeasure (if _ then _ else _)
      rw [ite_eq_right h0]
      exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)⟩
  have mν : Measurable ν := by
    refine Measurable.ite (mm (measurableSet_singleton 0)) measurable_const ?_
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mm.inv.mul (K.measurable_coe hs)
  let P : Z → ProbabilityMeasure Y := fun q => ⟨ν q, pν q⟩
  have mP : Measurable P := mν.subtype_mk
  have em : ∀ q ∈ V, ∀ q' ∈ V, ρ q = ρ q' → m q = m q' := fun q hq q' hq' e => by show K q univ = K q' univ; rw [h q hq q' hq' e]
  obtain ⟨M, mM, eM⟩ := exists_desc hV mρ (f := fun q => (m q).toReal) mm.ennreal_toReal fun q hq q' hq' e => congrArg ENNReal.toReal (em q hq q' hq' e)
  obtain ⟨F, mF, eF⟩ := exists_desc (W := ProbabilityMeasure Y) hV mρ (f := P) mP fun q hq q' hq' e => by
    refine Subtype.ext ?_
    show (if _ then _ else _) = (if _ then _ else _)
    rw [em q hq q' hq' e, h q hq q' hq' e]
  let C : ℝ≥0∞ := K.bound
  let R : X → Measure Y := fun x => min (ENNReal.ofReal (M x)) C • (F x : Measure Y)
  have mR : Measurable R := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [R, Measure.smul_apply, smul_eq_mul]
    exact (mM.ennreal_ofReal.min measurable_const).mul ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp mF))
  refine ⟨⟨R, mR⟩, ⟨C, K.bound_lt_top, fun x => ?_⟩, fun q hq => ?_⟩
  · show (min (ENNReal.ofReal (M x)) C • (F x : Measure Y)) univ ≤ C
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact min_le_right _ _
  · show min (ENNReal.ofReal (M (ρ q))) C • (F (ρ q) : Measure Y) = K q
    rw [eM q hq, eF q hq]
    show min (ENNReal.ofReal (m q).toReal) C • ν q = K q
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _), min_eq_left (K.measure_le_bound q univ)]
    by_cases h0 : m q = 0
    · rw [show K q univ = 0 from h0, zero_smul]; exact (Measure.measure_univ_eq_zero.1 h0).symm
    · show m q • (if _ then _ else _) = _
      rw [ite_eq_right h0, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]

end IGBlueprint.Lib.N11_4Sqf
