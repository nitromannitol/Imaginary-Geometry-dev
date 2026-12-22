import IGBlueprint.Lib.N24_3FinStop
import IGBlueprint.Lib.N24_3FinWin

/-! # Node 24.3: the past of an exit law is right continuous

If the exit prescription has only one solution, an event known from the history at every time after
`t` is known from the history at `t` (`right_cont`): otherwise the density
`1 + (1_A - P(A | past at t))/2` gives a second solution. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric

variable {U V : Window} {p : Seed} {J : Measure (ExitPair U)}

/-- The history at a stop, completed. -/
abbrev sg (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) : MeasurableSpace (ExitPair U) := readSigma J (rec τ)

/-- The deterministic time capped by the exit. -/
def cap (V : Window) (t : ℝ) (e : PlaneRay) : ℝ := min t (e.exitTime V)

section
variable (hJ : ∀ᵐ x ∂J, Adm p V x.1)
include hJ

theorem mem_cap {t : ℝ} {A : Set (ExitPair U)} (hA : MeasurableSet A)
    (h : ∃ D, MeasurableSet D ∧ ∀ᵐ x ∂J, x ∈ A ↔ x.1.absolute t ∈ D) : MeasurableSet[sg J (cap V t)] A := by
  obtain ⟨D,hD,h⟩ := h
  refine mem_readSigma.2 ⟨hA,Prod.snd ⁻¹' D,measurable_snd hD,?_⟩
  filter_upwards [h,hJ] with x h1 h2
  rw [h1,abs_frozen h2 t]; rfl

theorem cap_mono {t s : ℝ} (hts : t ≤ s) : sg J (cap V t) ≤ sg J (cap V s) := by
  intro A hA
  obtain ⟨h1,D,hD,h2⟩ := mem_readSigma.1 hA
  refine mem_readSigma.2 ⟨h1,(fun y : ℝ × PlaneRay => (min t y.1,onGood (fun e => e.absolute t) y.2)) ⁻¹' D,
    ((measurable_const.min measurable_fst).prodMk ((measurable_onGood (measurable_absolute t)).comp measurable_snd)) hD,?_⟩
  filter_upwards [h2,hJ] with x h3 h4
  rw [h3]
  have e1 : min t (cap V s x.1) = cap V t x.1 := by unfold cap; rw [← min_assoc,min_eq_left hts]
  have e2 : (x.1.absolute (cap V s x.1)).absolute t = x.1.absolute (cap V t x.1) := by
    rw [absolute_absolute_min,e1]
  show (cap V t x.1,x.1.absolute (cap V t x.1)) ∈ D ↔ (min t (cap V s x.1),onGood _ (x.1.absolute (cap V s x.1))) ∈ D
  rw [onGood_eq (good_absolute h4.good _),e1,e2]

variable {τ : PlaneRay → ℝ} (hτ : exitStop V J τ) {t : ℝ} {E : Set (ExitPair U)} (hE : MeasurableSet E)
  (hEt : ∀ᵐ x ∂J, x ∈ E ↔ τ x.1 ≤ t)
include hτ hE hEt

theorem before {S : Set (ExitPair U)} (hS : MeasurableSet[sg J τ] S) : MeasurableSet[sg J (cap V t)] (S ∩ E) := by
  obtain ⟨h1,D,hD,h2⟩ := mem_readSigma.1 hS
  obtain ⟨C,hC,h3⟩ := known_iff.1 (hτ.1.2 t)
  obtain ⟨g,hg,h4⟩ := min_read hJ hτ t
  refine mem_cap hJ (h1.inter hE) ⟨C ∩ (fun e => (g e,onGood (fun e => e.absolute (g e)) e)) ⁻¹' D,
    hC.inter ((hg.prodMk (abs_read hg)) hD),?_⟩
  filter_upwards [h2,ae_fst h3,h4,hEt,hJ] with x h2 h3 h4 h5 h6
  rw [mem_inter_iff,h5,h2]
  have h3' : τ x.1 ≤ t ↔ x.1.absolute t ∈ C := h3
  by_cases h7 : τ x.1 ≤ t
  · rw [min_eq_left h7] at h4
    simp only [h7,and_true,mem_inter_iff,h3'.1 h7,true_and,mem_preimage]
    rw [onGood_eq (good_absolute h6.good _),← h4,absolute_absolute x.1 h7]
    rfl
  · simp only [h7,and_false,mem_inter_iff,mt h3'.2 h7,false_and]

omit hτ in
theorem after (hle : ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) {S : Set (ExitPair U)} (hS : MeasurableSet[sg J (cap V t)] S) :
    MeasurableSet[sg J τ] (S ∩ Eᶜ) := by
  obtain ⟨h1,D,hD,h2⟩ := mem_readSigma.1 hS
  refine mem_readSigma.2 ⟨h1.inter hE.compl,{y : ℝ × PlaneRay | t < y.1} ∩ (fun y => (t,onGood (fun e => e.absolute t) y.2)) ⁻¹' D,
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurable_const.prodMk ((measurable_onGood (measurable_absolute t)).comp measurable_snd)) hD),?_⟩
  filter_upwards [h2,hEt,hJ,hle] with x h2 h5 h6 h7
  rw [mem_inter_iff,mem_compl_iff,h5,not_le,h2,and_comm]
  refine and_congr_right fun h8 => ?_
  have e1 : cap V t x.1 = t := min_eq_left (h8.le.trans h7)
  show (cap V t x.1,x.1.absolute (cap V t x.1)) ∈ D ↔ (t,onGood _ (x.1.absolute (τ x.1))) ∈ D
  rw [onGood_eq (good_absolute h6.good _),absolute_absolute x.1 h8.le,e1]

omit hτ in
theorem after_right {A : Set (ExitPair U)} (hA : MeasurableSet A)
    (h : ∀ s, t < s → ∃ D, MeasurableSet D ∧ ∀ᵐ x ∂J, x ∈ A ↔ x.1.absolute s ∈ D) : MeasurableSet[sg J τ] (A ∩ Eᶜ) := by
  have hs : ∀ n : ℕ, t < t+1/((n:ℝ)+1) := fun n => lt_add_of_pos_right _ (by positivity)
  choose D hD h using fun n : ℕ => h _ (hs n)
  refine mem_readSigma.2 ⟨hA.inter hE.compl,⋃ n : ℕ, {y : ℝ × PlaneRay | t+1/((n:ℝ)+1) ≤ y.1} ∩
    (fun y => onGood (fun e => e.absolute (t+1/((n:ℝ)+1))) y.2) ⁻¹' D n,MeasurableSet.iUnion fun n =>
    (measurableSet_le measurable_const measurable_fst).inter (((measurable_onGood (measurable_absolute _)).comp measurable_snd) (hD n)),?_⟩
  filter_upwards [ae_all_iff.2 h,hEt,hJ] with x h2 h5 h6
  rw [mem_inter_iff,mem_compl_iff,h5,not_le,mem_iUnion]
  have key : ∀ n : ℕ, t+1/((n:ℝ)+1) ≤ τ x.1 → (x ∈ A ↔
      onGood (fun e => e.absolute (t+1/((n:ℝ)+1))) (x.1.absolute (τ x.1)) ∈ D n) := fun n hn => by
    rw [onGood_eq (good_absolute h6.good _),absolute_absolute x.1 hn,h2 n]
  constructor
  · rintro ⟨h8,h9⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 h9)
    have h10 : t+1/((n:ℝ)+1) ≤ τ x.1 := by linarith
    exact ⟨n,h10,(key n h10).1 h8⟩
  · rintro ⟨n,h10,h11⟩
    exact ⟨(key n h10).2 h11,(hs n).trans_le h10⟩

end

end IGBlueprint.Lib.N24_3Fin
