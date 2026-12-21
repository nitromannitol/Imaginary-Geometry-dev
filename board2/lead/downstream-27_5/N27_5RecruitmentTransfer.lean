import IGBlueprint.Lib.N27_5RecruitmentRead
import IGBlueprint.Capacity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-! The failure of an area-integrated recruitment test forces a
deterministic dense list with zero conditional success probabilities.
Conversely, area-class transport of the compact kernels transfers a
positive reading even when the successful target window depends on the
seed. No joint measurability of arbitrary index choices is needed. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5RecruitmentTransfer
open N27_5RecruitmentRead

/-- If all compact-cover chances vanish for almost every seed on the
failure event, a deterministic countable dense list in the entire
ambient window has the same property simultaneously. -/
theorem exists_dense_zero_list {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {ν : Measure ℂ} [SFinite ν] [ν.IsOpenPosMeasure]
    {U : Window} (hU : (points U).Nonempty) (F : Set Ω) (hF : MeasurableSet F)
    (f : ℕ→Ω×ℂ→ℝ≥0∞) (hf : ∀ i,Measurable (f i))
    (h0 : ∀ᵐ ω∂P.restrict F,∀ i,∀ᵐ z∂ν,f i (ω,z)=0) :
    ∃ a : ℕ→ℂ,denseList U a ∧ ∀ᵐ ω∂P.restrict F,∀ n i,f i (ω,a n)=0 := by
  have hOne (i : ℕ) : ∀ᵐ z∂ν,∀ᵐ ω∂P.restrict F,f i (ω,z)=0 :=
    (Measure.ae_ae_comm (measurableSet_eq_fun (hf i) measurable_const)).1
      (h0.mono fun ω h=>h i)
  let G := {z : ℂ | ∀ i,∀ᵐ ω∂P.restrict F,f i (ω,z)=0}
  have hd : Dense G := Measure.dense_of_ae (ae_all_iff.2 hOne)
  let E := points U∩G
  have hEs : points U⊆closure E := hd.open_subset_closure_inter U.isOpen
  obtain ⟨K,hK,hKE,hEK⟩ := exists_countable_dense_subset E
  have hUcl : points U⊆closure K := hEs.trans (closure_minimal hEK isClosed_closure)
  have hKn : K.Nonempty := by
    rcases hU with ⟨z,hz⟩
    exact closure_nonempty_iff.1 ⟨z,hUcl hz⟩
  obtain ⟨a,ha⟩ := hK.exists_surjective hKn
  let z (n : ℕ) : ℂ := a n
  have hRange : range z=K := by
    ext w
    constructor
    · rintro ⟨n,rfl⟩
      exact (a n).2
    · intro hw
      obtain ⟨n,hn⟩ := ha ⟨w,hw⟩
      exact ⟨n,congrArg Subtype.val hn⟩
  refine ⟨z,⟨?_,?_⟩,ae_all_iff.2 (fun n=>ae_all_iff.2 (fun i=>?_))⟩
  · rw [hRange]
    exact hKE.trans inter_subset_left
  · rwa [hRange]
  · exact (hKE (a n).2).2 i

/-- A zero observed recruitment integral gives the required vanishing
in area, simultaneously for every enumerated compact record. -/
theorem ae_zero_probability_of_zero_recruitment {F : Type} [MeasurableSpace F]
    {X : ℕ→Type} [∀ i,MeasurableSpace (X i)] {ν : Measure ℂ}
    (K : ∀ i,Kernel (X i) Curve) [∀ i,IsMarkovKernel (K i)]
    (read : ∀ i,F×ℂ→X i) (hr : ∀ i,Measurable (read i))
    (eligible : ℕ→Set (F×ℂ)) (he : ∀ i,MeasurableSet (eligible i)) (p : F×Curve)
    (h0 : recruitment ν K read eligible p=0) :
    ∀ i,∀ᵐ z∂ν,seedProbability K read eligible i (p,z)=0 := by
  intro i
  have h : ¬∃ j,0<ν {z | 0<seedProbability K read eligible j (p,z)} := by
    rw [←positive_recruitment_iff ν K read hr eligible he p,h0]
    exact lt_irrefl _
  have hz : ν {z | 0<seedProbability K read eligible i (p,z)}=0 :=
    nonpos_iff_eq_zero.1 (le_of_not_gt (fun hi=>h ⟨i,hi⟩))
  rw [ae_iff]
  convert hz using 1
  ext z
  simp [pos_iff_ne_zero]

/-- For an absolutely continuous change of the area variable, a
positive-area chance at one source window implies a positive-area
chance at some target window, provided the actual compact-kernel
comparison preserves positive covering probability almost everywhere. -/
theorem positive_seed_area_transfer {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} {F : A→B} (hF : Measurable F)
    (hAC : ν.map F≪μ) (p : ℕ→A→ℝ≥0∞) (q : ℕ→B→ℝ≥0∞)
    (hLocal : ∀ᵐ z∂ν,∀ i,0<p i z→∃ j,0<q j (F z))
    (hpos : ∃ i,0<ν {z | 0<p i z}) :
    ∃ j,0<μ {w | 0<q j w} := by
  by_contra h
  have hq (j : ℕ) : ∀ᵐ w∂μ,q j w=0 := by
    have he : μ {w | 0<q j w}=0 := nonpos_iff_eq_zero.1
      (le_of_not_gt fun hj=>h ⟨j,hj⟩)
    rw [ae_iff]
    convert he using 1
    ext w
    simp [pos_iff_ne_zero]
  have hPull : ∀ᵐ z∂ν,∀ j,q j (F z)=0 :=
    ae_of_ae_map hF.aemeasurable (hAC.ae_le (ae_all_iff.2 hq))
  obtain ⟨i,hi⟩ := hpos
  have hP : ∀ᵐ z∂ν,¬0<p i z := by
    filter_upwards [hLocal,hPull] with z hl hp
    intro hz
    obtain ⟨j,hj⟩ := hl i hz
    rw [hp j] at hj
    exact lt_irrefl _ hj
  rw [ae_iff] at hP
  simp only [not_not] at hP
  exact hi.ne' hP

end IGBlueprint.Lib.N27_5RecruitmentTransfer

#print axioms IGBlueprint.Lib.N27_5RecruitmentTransfer.exists_dense_zero_list
#print axioms IGBlueprint.Lib.N27_5RecruitmentTransfer.ae_zero_probability_of_zero_recruitment
#print axioms IGBlueprint.Lib.N27_5RecruitmentTransfer.positive_seed_area_transfer
