import MoT.Sk15Def
import MoT.S11GA

/-!
# 15.A61 (b): the germ at the label `0` of the Poisson chain is trivial

`poissonSeq` takes a Poisson number of points from each of countably many finite pieces of the intensity, independently. Finitely many pieces have
finitely many points, all with positive label. So a germ event is, up to a null set, read from the pieces after the `m`-th one, for every `m`, and
Kolmogorov's law applies. No increments of the process are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Sk15

section Germ

variable {Y : Type} [MeasurableSpace Y] [Inhabited Y]

/-- The points of the pieces from the `m`-th one on; the others are erased. -/
def late (m : ℕ) (ω : PoissonSample Y) (n : ℕ) : Option Y := if (Nat.unpair n).1 < m then none else samplePoints ω n

/-- What is read from the pieces from the `m`-th one on. -/
@[instance_reducible] def lateσ (m : ℕ) : MeasurableSpace (PoissonSample Y) :=
  ⨆ i, ⨆ (_ : m ≤ i), MeasurableSpace.comap (fun ω : PoissonSample Y => ω i) inferInstance

omit [Inhabited Y] in
theorem lateσ_anti : Antitone (lateσ (Y := Y)) := fun _ _ h => iSup_mono fun _ => iSup_mono' fun h' => ⟨h.trans h', le_rfl⟩

omit [Inhabited Y] in
theorem measurable_late (m : ℕ) : Measurable[lateσ m] (late m : PoissonSample Y → ℕ → Option Y) := by
  let _ : MeasurableSpace (PoissonSample Y) := lateσ m
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : (Nat.unpair n).1 < m
  · simp only [late, h, ite_true]; exact measurable_const
  · have h1 : Measurable fun ω : PoissonSample Y => ω (Nat.unpair n).1 :=
      measurable_iff_comap_le.2 (le_iSup₂_of_le (f := fun i (_ : m ≤ i) => MeasurableSpace.comap (fun ω : PoissonSample Y => ω i) inferInstance)
        (Nat.unpair n).1 (not_lt.1 h) le_rfl)
    simp only [late, h, ite_false]
    exact Measurable.ite (measurableSet_lt measurable_const h1.fst) (measurable_some.comp ((measurable_pi_apply _).comp h1.snd)) measurable_const

/-- The points are in every set of full intensity. -/
theorem ae_points {μ : Measure Y} [SFinite μ] {S : Set Y} (h0 : μ Sᶜ = 0) :
    ∀ᵐ ω ∂poissonSample μ, ∀ n y, samplePoints ω n = some y → y ∈ S := by
  have key : ∀ i j, ∀ᵐ ω ∂poissonSample μ, j < (ω i).1 → (ω i).2 j ∈ S := fun i j => by
    have hp : MeasurePreserving (fun ω : PoissonSample Y => ω i) (poissonSample μ)
        ((poissonMeasure (sfiniteSeq μ i univ).toNNReal).prod (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i))) :=
      measurePreserving_eval_infinitePi _ i
    refine hp.quasiMeasurePreserving.ae (p := fun q : ℕ × (ℕ → Y) => j < q.1 → q.2 j ∈ S) ?_
    by_cases hz : sfiniteSeq μ i univ = 0
    · rw [hz]
      have h1 : ∀ᵐ m ∂poissonMeasure (0 : ℝ≥0∞).toNNReal, m = 0 := by
        rw [ae_iff_of_countable]
        intro m hm
        by_contra h
        simp [poissonMeasure_singleton, h] at hm
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with q hq h
      omega
    · have h2 : prb (sfiniteSeq μ i) Sᶜ = 0 := by
        have h3 : sfiniteSeq μ i Sᶜ = 0 := le_antisymm ((sfiniteSeq_le μ i _).trans h0.le) zero_le
        rw [prb, ite_eq_right (by simp [hz])]
        simp [h3]
      have h4 := (measurePreserving_eval_infinitePi (fun _ : ℕ => prb (sfiniteSeq μ i)) j).quasiMeasurePreserving.ae
        (p := fun y => y ∈ S) (by rwa [ae_iff])
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h4] with q hq _
      exact hq
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with ω h n y hy
  unfold samplePoints at hy
  split_ifs at hy with h1
  obtain rfl := Option.some.inj hy
  exact h _ _ h1

/-- Kolmogorov's law for the pieces. -/
theorem late_trivial (μ : Measure Y) [SFinite μ] {A : Set (PoissonSample Y)}
    (hA : ∀ m, ∃ B, MeasurableSet[lateσ m] B ∧ A =ᵐ[poissonSample μ] B) : poissonSample μ A = 0 ∨ poissonSample μ A = 1 := by
  obtain ⟨D, hD, hAD⟩ := S11G.exists_iInf_ae_eq lateσ_anti hA
  rw [measure_congr hAD]
  have hind : iIndep (fun i => MeasurableSpace.comap (fun ω : PoissonSample Y => ω i) inferInstance) (poissonSample μ) :=
    iIndepFun_infinitePi (P := fun i => (poissonMeasure (sfiniteSeq μ i univ).toNNReal).prod
      (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i))) (X := fun _ q => q) fun _ => measurable_id
  refine measure_zero_or_one_of_measurableSet_limsup_atTop (fun i => (measurable_pi_apply i).comap_le) hind ?_
  rw [limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSpace.measurableSet_iInf.2 hD

end Germ

/-- An entry is erased or kept according to its own label. -/
theorem labelsBelow_congr {δ : ℝ} {r s : RawChain HField} {n : ℕ} (h : r n = s n) : labelsBelow δ r n = labelsBelow δ s n := by
  unfold labelsBelow lab
  rw [h]

/-- **(b)** for any intensity on positive labels. -/
theorem label_germ {μ : Measure (ℝ × HField)} [SFinite μ] (hμ : μ {p | p.1 ≤ 0} = 0) :
    IsTrivialSigma (⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap (labelsBelow δ.1) inferInstance) (poissonSeq μ) := by
  intro A hA
  have hA' := fun n : ℕ => MeasurableSpace.measurableSet_iInf.1 hA ⟨1 / ((n : ℝ) + 1), by positivity⟩
  choose E hE hEA using hA'
  have hlb : ∀ δ : ℝ, Measurable (labelsBelow δ) := fun δ => by
    refine measurable_pi_iff.2 fun n => ?_
    have h1 : Measurable fun o : Option (ℝ × HField) => (o.map Prod.fst).getD 0 := by
      have h2 : Measurable fun o : Option ℝ => o.getD 0 := by
        refine fun B hB => ?_
        have e : (fun o : Option ℝ => o.getD 0) ⁻¹' B = some '' B ∪ if (0 : ℝ) ∈ B then {none} else ∅ := by
          ext o; cases o <;> by_cases h : (0 : ℝ) ∈ B <;> simp [h]
        rw [e]
        refine (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)).union ?_
        split_ifs
        exacts [MeasurableSpace.measurableSet_generateFrom (Or.inl rfl), .empty]
      exact h2.comp (measurable_option_map measurable_fst)
    exact Measurable.ite (measurableSet_lt (h1.comp (measurable_pi_apply n)) measurable_const) (measurable_pi_apply n) measurable_const
  have hAm : MeasurableSet A := by rw [← hEA 0]; exact hlb _ (hE 0)
  rw [poissonSeq, Measure.map_apply measurable_samplePoints hAm]
  refine late_trivial μ fun m => ⟨{ω | ∃ᶠ n : ℕ in atTop, late m ω ∈ labelsBelow (1 / ((n : ℝ) + 1)) ⁻¹' E n}, ?_, ?_⟩
  · have e : {ω : PoissonSample (ℝ × HField) | ∃ᶠ n : ℕ in atTop, late m ω ∈ labelsBelow (1 / ((n : ℝ) + 1)) ⁻¹' E n} =
        ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), late m ⁻¹' (labelsBelow (1 / ((n : ℝ) + 1)) ⁻¹' E n) := by
      ext ω; simp [frequently_atTop]
    rw [e]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurable_late m (hlb _ (hE n))
  · filter_upwards [ae_points (S := {p : ℝ × HField | p.1 ≤ 0}ᶜ) (by rwa [compl_compl])] with ω hω
    refine propext ?_
    have hev : ∀ᶠ n : ℕ in atTop, labelsBelow (1 / ((n : ℝ) + 1)) (samplePoints ω) = labelsBelow (1 / ((n : ℝ) + 1)) (late m ω) := by
      have hf : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range (ω i).1, ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ((ω i).2 j).1 := by
        intro i _ j hj
        have h1 := hω (Nat.pair i j) ((ω i).2 j) (by simp [samplePoints, Finset.mem_range.1 hj])
        exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iic_mem_nhds (show 0 < ((ω i).2 j).1 from not_le.1 h1))
      have hf' := (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 (hf i hi)
      filter_upwards [hf'] with n hn
      funext a
      by_cases ha : (Nat.unpair a).1 < m
      · have h1 : late m ω a = none := by simp [late, ha]
        have h2 : labelsBelow (1 / ((n : ℝ) + 1)) (late m ω) a = none := by simp [labelsBelow, h1]
        rw [h2]
        by_cases hb : (Nat.unpair a).2 < (ω (Nat.unpair a).1).1
        · have h3 := hn _ (Finset.mem_range.2 ha) _ (Finset.mem_range.2 hb)
          have h4 : samplePoints ω a = some ((ω (Nat.unpair a).1).2 (Nat.unpair a).2) := by simp [samplePoints, hb]
          refine ite_eq_right ?_
          simp only [lab, h4, Option.map_some, Option.getD_some]
          exact not_lt.2 h3
        · have h4 : samplePoints ω a = none := by simp [samplePoints, hb]
          simp [labelsBelow, h4]
      · exact labelsBelow_congr (by simp [late, ha])
    have h5 : ∀ n, samplePoints ω ∈ A ↔ labelsBelow (1 / ((n : ℝ) + 1)) (samplePoints ω) ∈ E n := fun n => by rw [← hEA n]; rfl
    show samplePoints ω ∈ A ↔ ∃ᶠ n : ℕ in atTop, labelsBelow (1 / ((n : ℝ) + 1)) (late m ω) ∈ E n
    constructor
    · intro h
      refine Eventually.frequently ?_
      filter_upwards [hev] with n hn
      rw [← hn]; exact (h5 n).1 h
    · intro h
      obtain ⟨n, h6, h7⟩ := (h.and_eventually hev).exists
      exact (h5 n).2 (h7 ▸ h6)

/-- **(b)** The germ at the label `0` of the Poisson chain is trivial. -/
theorem thin_germ (γ w : ℝ) :
    IsTrivialSigma (⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap (labelsBelow δ.1) inferInstance) (thinRaw γ w) := by
  refine label_germ ?_
  have e : {p : ℝ × HField | p.1 ≤ 0} = Iic 0 ×ˢ univ := by ext; simp
  rw [e, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty, zero_mul]

end MoT.S15A6
