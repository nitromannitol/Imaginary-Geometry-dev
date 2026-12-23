import IGBlueprint.Lib.N21_3FinPath
import IGBlueprint.Lib.N21_3Global
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 21.3: the centre value is a two-sided Brownian motion

The centre value `N_s = C + d U_s + u X_s + b s - πσ` is continuous (the separator is, by
`continuous_X`), so it is its own lift, and its increments are Gaussian and independent of the
record at every pair of real times (`noise_char`). -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

/-- The coefficient of the driver in the centre value. -/
def dco (p : Seed) : ℝ := (p.ρ + 2) / (2 * Real.sqrt p.q)

/-- The coefficient of the separator gap in the centre value. -/
def uco (p : Seed) : ℝ := p.ρ / (2 * Real.sqrt p.q)

theorem dco_pos {p : Seed} (hp : p.good) : 0 < dco p := by
  have h1 := Real.sqrt_pos.2 hp.1
  have h2 := hp.2
  unfold dco
  exact div_pos (by linarith) (by positivity)

theorem r_pos {p : Seed} (hp : p.good) : 0 < p.r := by
  have h2 := hp.2
  have h1 := Real.sqrt_pos.2 hp.1
  unfold Seed.r lam
  exact mul_pos (by linarith) (div_pos Real.pi_pos h1)

theorem centerValue_eq (e : PlaneRay) (p : Seed) (s : ℝ) :
    centerValue e p s = p.C + dco p * e.U s + uco p * e.X s + p.b * s - π * p.σ := by
  unfold centerValue PlaneRay.lifted
  rw [harmonic_reciprocal_zero]
  unfold dco uco PlaneRay.V
  by_cases h : Real.sqrt p.q = 0
  · simp [h]
  · field_simp; ring

/-- The good rays for the centre value. -/
def contRay (e : PlaneRay) : Prop := Continuous e.U ∧ Continuous e.X

theorem measurable_planeX' : Measurable fun a : PlaneRay => a.X :=
  measurable_fst.comp (measurable_snd.comp measurable_planeObs)

open Classical in
/-- The centre value on continuous rays, zero elsewhere. -/
def noiseN (p : Seed) (s : ℝ) (e : PlaneRay) : ℝ :=
  if (Continuous e.U ∧ Continuous e.η) ∧ Continuous e.X then centerValue e p s else 0

theorem measurableSet_good :
    MeasurableSet {e : PlaneRay | (Continuous e.U ∧ Continuous e.η) ∧ Continuous e.X} := by
  classical
  have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_planeObs)))
  have h2 : Measurable fun a : PlaneRay => decide (Continuous a.X) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_planeObs)))
  have h3 := (h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton true))
  convert h3 using 1
  ext e; simp

theorem measurable_noiseN (p : Seed) (s : ℝ) : Measurable (noiseN p s) := by
  classical
  refine Measurable.ite measurableSet_good ?_ measurable_const
  simp_rw [centerValue_eq]
  have h1 : Measurable fun e : PlaneRay => e.U s := (measurable_pi_apply s).comp measurable_planeU
  have h2 : Measurable fun e : PlaneRay => e.X s := (measurable_pi_apply s).comp measurable_planeX'
  fun_prop

theorem continuous_noiseN (p : Seed) (e : PlaneRay) : Continuous fun s => noiseN p s e := by
  classical
  unfold noiseN
  by_cases h : (Continuous e.U ∧ Continuous e.η) ∧ Continuous e.X
  · simp only [ite_eq_left h, centerValue_eq]
    have := h.1.1; have := h.2
    fun_prop
  · simp only [ite_eq_right h]; exact continuous_const

/-- The facts used of an admissible ray. -/
theorem admissible_cont {e : PlaneRay} (he : e.admissible) :
    (Continuous e.U ∧ Continuous e.η) ∧ Continuous e.X := by
  have hg : e.generated := fun T => (he.2 T).1
  have hU := continuous_of_generated hg
  have hη : Continuous e.η := continuous_iff_continuousAt.2 fun s =>
    ((hg (s + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))
  exact ⟨⟨hU, hη⟩, continuous_X hU (fun t => ((hg t).2.2.2 t le_rfl).1) fun T => (he.2 T).2⟩

theorem noiseN_eq {e : PlaneRay} (he : e.admissible) (p : Seed) (s : ℝ) :
    noiseN p s e = centerValue e p s := by
  classical
  unfold noiseN; rw [ite_eq_left (admissible_cont he)]

theorem X_mem {e : PlaneRay} (he : e.admissible) (t : ℝ) : e.X t ∈ Icc 0 (2 * π) :=
  (((he.2 t).1).2.2.2 t le_rfl).1

theorem aesm_of_tendsto {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable[m] (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    AEStronglyMeasurable[m] g μ := by
  refine ⟨fun x => limUnder atTop (fun n => (hf n).mk _ x),
    ?_, ?_⟩
  · exact @StronglyMeasurable.limUnder _ _ _ m _ _ _ _ _ _ _ fun n =>
      (hf n).stronglyMeasurable_mk
  filter_upwards [hlim, ae_all_iff.2 fun n => (hf n).ae_eq_mk] with x hx he
  refine (Tendsto.limUnder_eq ?_).symm
  exact hx.congr fun n => he n

theorem aesm_sum {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable[m] (f n) μ) (k : ℕ) :
    AEStronglyMeasurable[m] (fun x => ∑ i ∈ Finset.range k, f i x) μ := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact aestronglyMeasurable_const
  | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (hf k)

section Law

variable {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hp hJ

/-- **The centre value has independent Gaussian increments at all real times.** -/
theorem noise_char {s t : ℝ} (hst : s ≤ t) (l : ℝ) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) :
    ∫ x in A, cexp (I * ((l * (noiseN p t x.1 - noiseN p s x.1) : ℝ) : ℂ)) ∂J =
      J.real A * ((Real.exp (-(l ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  have : IsProbabilityMeasure J := hJ.1
  have hr := r_pos hp
  have : Fact (0 < p.r) := ⟨hr⟩
  exact setIntegral_exp_lift (r := p.r) (P := J) (𝓖 := fun u => recFilt J p.ρ u)
    (N := fun u x => centerValue x.1 p u) (T := t) (L := fun u x => noiseN p u x.1)
    (fun _ _ h => (recFilt J p.ρ).mono h) (recFilt J p.ρ).le
    (fun u _ => aestronglyMeasurable_coe_center_all hJ hr u)
    (fun n a b hab _ A hA => setIntegral_exp_center_all hJ hr n hab hA)
    (fun u => (measurable_noiseN p u).comp measurable_fst) hst le_rfl
    (fun x => (continuous_noiseN p x.1).continuousOn)
    (fun u _ => by filter_upwards [hJ.2.2.1] with x he using by rw [noiseN_eq he]) l hA

/-- The increments of the centre value are read from the record. -/
theorem measurable_noise_incr {s t : ℝ} (hst : s ≤ t) :
    Measurable[recFilt J p.ρ t] fun x : PlanePair p => noiseN p t x.1 - noiseN p s x.1 := by
  have : IsProbabilityMeasure J := hJ.1
  have hr := r_pos hp
  have : Fact (0 < p.r) := ⟨hr⟩
  have hm : ∀ u, Measurable fun x : PlanePair p => noiseN p u x.1 := fun u =>
    (measurable_noiseN p u).comp measurable_fst
  refine measurable_readSigma_of_ae J _ ((hm t).sub (hm s)) ?_
  have hcirc : ∀ u ≤ t, AEStronglyMeasurable[recFilt J p.ρ t]
      (fun x : PlanePair p => ((noiseN p u x.1 : ℝ) : AddCircle p.r)) J := fun u hu => by
    refine ((aestronglyMeasurable_coe_center_all hJ hr u).mono
      ((recFilt J p.ρ).mono hu)).congr ?_
    filter_upwards [hJ.2.2.1] with x he using by rw [noiseN_eq he]
  have hsum : ∀ m : ℕ, AEStronglyMeasurable[recFilt J p.ρ t] (fun x : PlanePair p =>
      ∑ i ∈ Finset.range m, circRep p.r
        ((noiseN p (min (tgrid s t m (i + 1)) t) x.1 -
          noiseN p (min (tgrid s t m i) t) x.1 : ℝ) : AddCircle p.r)) J := fun m => by
    have : ∀ i, AEStronglyMeasurable[recFilt J p.ρ t] (fun x : PlanePair p => circRep p.r
        ((noiseN p (min (tgrid s t m (i + 1)) t) x.1 -
          noiseN p (min (tgrid s t m i) t) x.1 : ℝ) : AddCircle p.r)) J := fun i => by
      have h1 := (hcirc _ (min_le_right (tgrid s t m (i + 1)) t)).sub
        (hcirc _ (min_le_right (tgrid s t m i) t))
      have h2 := ((measurable_circRep p.r).comp
        h1.stronglyMeasurable_mk.measurable).stronglyMeasurable
      refine h2.aestronglyMeasurable.congr ?_
      filter_upwards [h1.ae_eq_mk] with x hx
      rw [Function.comp_apply, ← hx, AddCircle.coe_sub]; rfl
    exact aesm_sum this m
  refine aesm_of_tendsto hsum (Eventually.of_forall fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_sum_rep_eq (r := p.r) hst (continuous_noiseN p x.1).continuousOn,
    eventually_gt_atTop 0] with m hm hm0
  rw [← hm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ m := Finset.mem_range.1 hi
  rw [min_eq_left (tgrid_le s t hst hi' hm0), min_eq_left (tgrid_le s t hst (by omega) hm0)]

end Law

/-- The record filtration from the cut `S`. -/
def recFrom {p : Seed} (J : Measure (PlanePair p)) (ρ S : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlanePair p)) where
  seq t := recFilt J ρ (S + t)
  mono' _ _ h := (recFilt J ρ).mono (add_le_add_right (NNReal.coe_le_coe.2 h) S)
  le' _ := (recFilt J ρ).le _

/-- **From every cut the centre value is a Brownian motion of the record filtration.** -/
theorem noise_brownian {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (S : ℝ) :
    InteractingSLE.IsFilteredBrownianReal (recFrom J p.ρ S)
      (fun (t : ℝ≥0) x => noiseN p (S + t) x.1 - noiseN p S x.1) J := by
  have : IsProbabilityMeasure J := hJ.1
  refine Semimart.isFilteredBrownianReal_of_char (fun t => ?_)
    (Eventually.of_forall fun ω => by simp) (Eventually.of_forall fun ω => ?_)
    fun ξ s t hst A hA => ?_
  · exact measurable_noise_incr hp hJ (by simp)
  · exact ((continuous_noiseN p ω.1).comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const
  · have h := noise_char hp hJ (s := S + s) (t := S + t)
      (add_le_add_right (NNReal.coe_le_coe.2 hst) S) ξ hA
    convert h using 2
    · ext ω; congr 1; push_cast; ring
    · push_cast; ring_nf

end IGBlueprint.Lib.N21_3Fin
