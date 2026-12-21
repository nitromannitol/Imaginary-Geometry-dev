import InteractingSLE.Spec.ZhanGT4.A1RectMeasHeight

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The native random-hull MarkSeq can read an arbitrary measurable
real mark of the frozen chart, including the actual flowed force
point. Dense selection uses only chart values and hull membership. -/
theorem exists_random_frozen_markSeq {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω→Set ℂ} {φ : Ω→ℂ→ℂ} {ζ : Ω→ℝ} {G : Set Ω}
    (hG : MeasurableSet G) (hζ : Measurable ζ)
    (hA : ∀ z∈H,MeasurableSet {ω|z∈A ω})
    (hφ : ∀ z,Measurable (fun ω=>φ ω z))
    (hMap : ∀ ω,IsMapOut (A ω) (φ ω))
    (hOpen : ∀ ω,IsOpen (H\A ω)) :
    ∃ q : ℕ→Ω→ℂ,MarkSeq A φ G ζ q := by
  classical
  let Sel (n : ℕ) (ω : Ω) (j : ℕ) : Prop :=
    TopologicalSpace.denseSeq ℂ j∈H ∧ TopologicalSpace.denseSeq ℂ j∉A ω ∧
      dist (φ ω (TopologicalSpace.denseSeq ℂ j)) ((ζ ω:ℂ)+stepC n*Complex.I)<1/((n:ℝ)+1)
  have hExists (n : ℕ) (ω : Ω) : ∃ j,Sel n ω j := by
    have hy : (ζ ω:ℂ)+stepC n*Complex.I∈H := FrzMeas.markArg_mem_H _ n
    obtain ⟨z,hz,hzy⟩ := (hMap ω).1.2.surjOn hy
    have hcont := (hMap ω).1.1.continuousOn
    have hr : (0:ℝ)<1/((n:ℝ)+1) := by positivity
    have hUo := hcont.isOpen_inter_preimage (hOpen ω)
      (isOpen_ball (x:=(ζ ω:ℂ)+stepC n*Complex.I) (ε:=1/((n:ℝ)+1)))
    have hzU : z∈(H\A ω)∩φ ω ⁻¹' ball ((ζ ω:ℂ)+stepC n*Complex.I) (1/((n:ℝ)+1)) :=
      ⟨hz,by rw [mem_preimage,hzy];exact mem_ball_self hr⟩
    obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hUo ⟨z,hzU⟩
    exact ⟨j,hj.1.1,hj.1.2,hj.2⟩
  have hSel (n j : ℕ) : MeasurableSet {ω|Sel n ω j} := by
    by_cases hj : TopologicalSpace.denseSeq ℂ j∈H
    · have hEq : {ω|Sel n ω j}={ω|TopologicalSpace.denseSeq ℂ j∈A ω}ᶜ∩
          {ω|dist (φ ω (TopologicalSpace.denseSeq ℂ j)) ((ζ ω:ℂ)+stepC n*Complex.I)<1/((n:ℝ)+1)} := by
        ext ω;simp [Sel,hj]
      rw [hEq]
      exact (hA _ hj).compl.inter (measurableSet_lt
        ((hφ _).dist ((Complex.measurable_ofReal.comp hζ).add measurable_const)) measurable_const)
    · have he : {ω|Sel n ω j}=∅ := by ext ω;simp [Sel,hj]
      rw [he];exact MeasurableSet.empty
  let N (n : ℕ) (ω : Ω) := Nat.find (hExists n ω)
  let q (n : ℕ) (ω : Ω) := TopologicalSpace.denseSeq ℂ (N n ω)
  have hN (n : ℕ) : Measurable (N n) := measurable_find (hExists n) (hSel n)
  have hq (n : ℕ) (ω : Ω) : Sel n ω (N n ω) := Nat.find_spec (hExists n ω)
  refine ⟨q,⟨fun ω _ n=>(hq n ω).1,?_,fun ω _=>Eventually.of_forall fun n=>(hq n ω).2.1,
    fun n=>measurable_from_nat.comp (hN n),?_,?_⟩⟩
  · intro n
    have he : {ω|q n ω∈A ω}=∅ := by
      ext ω;simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact (hq n ω).2.1
    rw [he];exact MeasurableSet.empty
  · intro n
    let Φ (x : Ω×ℕ) := φ x.1 (TopologicalSpace.denseSeq ℂ x.2)
    have hm : Measurable Φ := measurable_from_prod_countable_left fun j=>hφ _
    exact (hm.comp (measurable_id.prodMk (hN n))).indicator hG
  · intro ω hω
    have hc : Tendsto (fun n=>(ζ ω:ℂ)+stepC n*Complex.I) atTop (𝓝 (ζ ω:ℂ)) := by
      simpa using tendsto_const_nhds.add (tendsto_stepC.mul_const Complex.I)
    refine tendsto_of_tendsto_of_dist hc (squeeze_zero (fun n=>dist_nonneg) (fun n=>?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_comm]
    exact (hq n ω).2.2.le

end IGBlueprint.Lib.N3_2
