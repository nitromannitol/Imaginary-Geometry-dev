import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# The radial processes (text §4.1, (4.1) `eq:firstgauge`, and §4.2 `eq:excursion`)

`R^{v,d}` is Brownian motion of variance rate `v` and drift `d ≥ 0` conditioned to stay positive,
started at zero. The text: "From zero one can realize this process as the norm of a three-dimensional
Brownian motion of coordinate variance `v` with a fixed drift vector of length `d`." This is taken as
the definition; it has a meaning for all `d ≥ 0`, also at the critical weight `d = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

abbrev HalfPath : Type := C(ℝ≥0, ℝ)

/-- `μ` is the law of standard Brownian motion on the space of continuous paths. -/
def IsWiener (μ : Measure HalfPath) : Prop := IsBrownianReal (fun t (b : HalfPath) => b t) μ

theorem ae_iff_exists_measurableSet_conull {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set Ω, (∀ ω ∈ G, p ω) ∧ MeasurableSet G ∧ ∀ᵐ ω ∂P, ω ∈ G := by
  obtain ⟨T, hT, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Tᶜ, fun ω hω => ?_, hm.compl, measure_eq_zero_iff_ae_notMem.1 h0⟩
  by_contra hp
  exact hω (hT hp)

theorem exists_isWiener : ∃ μ : Measure HalfPath, IsProbabilityMeasure μ ∧ IsWiener μ := by
  obtain ⟨B, hB⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
  set P := LQGDimension.ExistAsm.stdP
  have hm : ∀ t, AEMeasurable (B t) P := fun t => hB.toIsPreBrownianReal.aemeasurable t
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hae : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ ∀ n, B (q n) ω = (hm (q n)).mk _ ω :=
    hB.cont.and (ae_all_iff.2 fun n => (hm (q n)).ae_eq_mk)
  obtain ⟨G, hG, hGm, hG0⟩ := (ae_iff_exists_measurableSet_conull hae)
  let Φ : (ℕ → ℝ) → HalfPath := fun ω =>
    if h : ω ∈ G then ⟨fun t => B t ω, (hG ω h).1⟩ else 0
  have hΦ (t : ℝ≥0) (ω : ℕ → ℝ) : Φ ω t = G.indicator (B t) ω := by
    by_cases h : ω ∈ G <;> simp [Φ, h]
  have hΦm : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1
      ((TopologicalSpace.denseRange_denseSeq ℝ≥0) t)
    choose n hn using hu
    refine measurable_of_tendsto_metrizable
      (f := fun j ω => G.indicator ((hm (q (n j))).mk _) ω)
      (fun j => (hm _).measurable_mk.indicator hGm) (tendsto_pi_nhds.2 fun ω => ?_)
    rw [hΦ]
    by_cases h : ω ∈ G
    · simp only [indicator_of_mem h]
      have hc := ((hG ω h).1.tendsto t).comp hut
      refine hc.congr fun j => ?_
      rw [← (hG ω h).2 (n j)]
      show B (u j) ω = _
      rw [← hn j]
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  have hΦe (t : ℝ≥0) : B t =ᵐ[P] fun ω => Φ ω t := by
    filter_upwards [hG0] with ω h
    rw [hΦ, indicator_of_mem h]
  refine ⟨P.map Φ, inferInstance, ?_⟩
  have hpre := hB.toIsPreBrownianReal.congr hΦe
  refine { toIsPreBrownianReal := ⟨fun I => ⟨?_, ?_⟩⟩, cont := ae_of_all _ fun b => b.continuous }
  · exact (measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _).aemeasurable
  · have hr : Measurable fun b : HalfPath => I.restrict fun t => b t :=
      measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _
    rw [← (hpre.hasLaw I).map_eq]
    exact Measure.map_map hr hΦm

/-- Wiener measure. -/
def wiener : Measure HalfPath := exists_isWiener.choose

instance : IsProbabilityMeasure wiener := exists_isWiener.choose_spec.1

theorem isWiener_wiener : IsWiener wiener := exists_isWiener.choose_spec.2

/-- `R^{v,d}` at time `t`, from three Brownian motions. -/
def condPos (v d : ℝ) (b : Fin 3 → HalfPath) (t : ℝ≥0) : ℝ :=
  Real.sqrt ((Real.sqrt v * b 0 t + d * t) ^ 2 + v * b 1 t ^ 2 + v * b 2 t ^ 2)

/-- The Brownian motions behind one two-sided path. -/
abbrev TwoSided : Type := HalfPath × (Fin 3 → HalfPath) × (Fin 3 → HalfPath)

def twoSided : Measure TwoSided :=
  wiener.prod ((Measure.pi fun _ => wiener).prod (Measure.pi fun _ => wiener))

instance : IsProbabilityMeasure twoSided := by unfold twoSided; infer_instance

/-- Text `eq:firstgauge`, the first-hit chart: `X(-t) = -R^{v,d}_t`, `X(t) = √v B_t + d t`. The radial
part of the wedge (`v = 2`) and of the cone (`v = 1`), critical weight included. -/
def firstHit (v d : ℝ) (b : TwoSided) (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.sqrt v * b.1 x.toNNReal + d * x else -condPos v d b.2.1 (-x).toNNReal

/-- Text §4.2: the excursion with maximum `0` at time `0`: "given `H = m` put the maximum at zero and
use two independent copies of `m - R^{v,c}` away from it". The maximum is added later. -/
def hat (v c : ℝ) (b : TwoSided) (x : ℝ) : ℝ :=
  if 0 ≤ x then -condPos v c b.2.2 x.toNNReal else -condPos v c b.2.1 (-x).toNNReal

theorem condPos_nonneg (v d : ℝ) (b : Fin 3 → HalfPath) (t : ℝ≥0) : 0 ≤ condPos v d b t :=
  Real.sqrt_nonneg _

theorem hat_nonpos (v c : ℝ) (b : TwoSided) (x : ℝ) : hat v c b x ≤ 0 := by
  unfold hat; split_ifs <;> simpa using condPos_nonneg _ _ _ _

theorem continuous_condPos (v d : ℝ) (b : Fin 3 → HalfPath) : Continuous (condPos v d b) := by
  unfold condPos; fun_prop

/-- Joint measurability of a path read at a random time. -/
theorem measurable_eval_path : Measurable fun p : HalfPath × ℝ≥0 => p.1 p.2 :=
  (continuous_eval : Continuous fun p : HalfPath × ℝ≥0 => p.1 p.2).measurable

theorem measurable_condPos (v d : ℝ) :
    Measurable fun p : (Fin 3 → HalfPath) × ℝ≥0 => condPos v d p.1 p.2 := by
  have h (i : Fin 3) : Measurable fun p : (Fin 3 → HalfPath) × ℝ≥0 => p.1 i p.2 := by
    have hg : Measurable fun p : (Fin 3 → HalfPath) × ℝ≥0 => (p.1 i, p.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact measurable_eval_path.comp hg
  have ht : Measurable fun p : (Fin 3 → HalfPath) × ℝ≥0 => (p.2 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_snd
  unfold condPos
  exact ((((((h 0).const_mul _).add (ht.const_mul d)).pow_const 2).add
    (((h 1).pow_const 2).const_mul v)).add (((h 2).pow_const 2).const_mul v)).sqrt

theorem measurable_firstHit (v d : ℝ) :
    Measurable fun p : TwoSided × ℝ => firstHit v d p.1 p.2 := by
  unfold firstHit
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ ?_
  · exact ((measurable_eval_path.comp (measurable_fst.fst.prodMk
      measurable_snd.real_toNNReal)).const_mul _).add (measurable_snd.const_mul d)
  · exact ((measurable_condPos v d).comp (measurable_fst.snd.fst.prodMk
      measurable_snd.neg.real_toNNReal)).neg

theorem measurable_hat (v c : ℝ) : Measurable fun p : TwoSided × ℝ => hat v c p.1 p.2 := by
  unfold hat
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ ?_
  · exact ((measurable_condPos v c).comp (measurable_fst.snd.snd.prodMk
      measurable_snd.real_toNNReal)).neg
  · exact ((measurable_condPos v c).comp (measurable_fst.snd.fst.prodMk
      measurable_snd.neg.real_toNNReal)).neg

end MoT
