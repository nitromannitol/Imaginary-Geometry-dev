import IGBlueprint.Lib.N76_1VagueCertificate
import QuantumZipper.Proofs.LQG.Measurability

/-! The selected local vague measure is jointly measurable on the
existence certificate and with zero default elsewhere. This uses actual
measure evaluations on arbitrary Borel sets. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1VagueReader

open N76_1VagueLocal N76_1VagueCertificate QuantumZipper.LQGMeas

variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [NoncompactSpace X]

/-- On a local vague limit the real integral is the measurable scalar
limit of the actual approximating integrals. -/
theorem measurable_local_integral {A : Type*} [MeasurableSpace A]
    {U : Set X} {m : ℕ → A → Measure X} {μ : A → Measure X}
    (hμ : ∀ a, LocalVague U (fun n=>m n a) (μ a))
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f⊆U)
    (hm : ∀ n,Measurable fun a => ∫ z,f z∂m n a) :
    Measurable fun a => ∫ z,f z∂μ a := by
  have he : (fun a => ∫ z,f z∂μ a) = fun a => limUnder atTop (fun n => ∫ z,f z∂m n a) :=
    funext fun a => ((hμ a).2.2.2 f hf hfc hfU).limUnder_eq.symm
  rw [he]
  exact (StronglyMeasurable.limUnder fun n=>(hm n).stronglyMeasurable).measurable

/-- Giry measurability on the existence event. Exhaustion by open
relatively compact sets gives measurable mass of every Borel set. -/
theorem measurable_local_reader {A : Type*} [MeasurableSpace A]
    {U : Set X} (hU : IsOpen U) {m : ℕ → A → Measure X} {μ : A → Measure X}
    (hμ : ∀ a, LocalVague U (fun n=>m n a) (μ a))
    (hI : ∀ f : X → ℝ,Continuous f → HasCompactSupport f → tsupport f⊆U →
      ∀ n,Measurable fun a => ∫ z,f z∂m n a) : Measurable μ := by
  obtain ⟨K,hK,hKU,hKm,hi,hUnion,hCover⟩ := exists_compact_cover hU
  let V (n : ℕ) := interior (K n)
  refine measurable_measure_of_open μ V (fun _=>isOpen_interior.measurableSet)
    (fun n j hnj=>interior_mono (hKm hnj)) (fun a=>by rw [show (⋃ n,V n)=U from hUnion]; exact (hμ a).1)
    (fun a n=>ne_top_of_le_ne_top ((hμ a).2.1 (K n) (hKU n) (hK n)).ne (measure_mono interior_subset)) ?_
  intro O n hO
  let B := O∩V n
  have hBo : IsOpen B := hO.inter isOpen_interior
  have hBK : B⊆K n := inter_subset_right.trans interior_subset
  have hBU : B⊆U := hBK.trans (hKU n)
  have hBc : Bᶜ.Nonempty := by
    by_contra hn
    have he : B=univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      exact hn ⟨x,hx⟩
    have hKe : K n=univ := eq_univ_iff_forall.2 fun z=>hBK (by rw [he]; exact mem_univ z)
    exact noncompact_univ X (hKe ▸ hK n)
  have hBb : Bornology.IsBounded B := (hK n).isBounded.subset hBK
  have he : (fun a=>μ a B) = fun a=> ⨆ j : ℕ,ENNReal.ofReal (∫ z,openBump B j z∂μ a) := by
    funext a
    rw [measure_open_eq_iSup _ hBo hBc]
    congr 1
    funext j
    rw [ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun z=>openBump_nonneg B j z)]
    have hc := hasCompactSupport_openBump hBb j
    exact integrable_of_testFun (continuous_openBump B j) hc
      ((hμ a).2.1 _ ((tsupport_openBump_subset B j).trans hBU) hc)
  change Measurable fun a=>μ a B
  rw [he]
  exact Measurable.iSup fun j=>ENNReal.measurable_ofReal.comp
    (measurable_local_integral hμ (continuous_openBump B j) (hasCompactSupport_openBump hBb j)
      ((tsupport_openBump_subset B j).trans hBU)
      (hI _ (continuous_openBump B j) (hasCompactSupport_openBump hBb j) ((tsupport_openBump_subset B j).trans hBU)))

/-- The exact epsilon-selected local dyadic measure is Borel, with its
specified zero value on samples without a local limit. -/
theorem measurable_measure_choice {A : Type*} [MeasurableSpace A]
    {U : Set X} (hU : IsOpen U) {m : ℕ → A → Measure X}
    (hm : ∀ n,Measurable (m n))
    (hI : ∀ f : X → ℝ,Continuous f → HasCompactSupport f → tsupport f⊆U →
      ∀ n,Measurable fun a => ∫ z,f z∂m n a) :
    Measurable fun a => if h : ∃ μ,LocalVague U (fun n=>m n a) μ then h.choose else 0 := by
  let E : Set A := {a | ∃ μ,LocalVague U (fun n=>m n a) μ}
  have hE : MeasurableSet E := measurableSet_exists_localVague hU hm hI
  let μ (a : E) : Measure X := a.2.choose
  have hμ (a : E) : LocalVague U (fun n=>m n a.1) (μ a) := a.2.choose_spec
  have hM : Measurable μ := measurable_local_reader hU hμ
    (fun f hf hfc hfU n=>(hI f hf hfc hfU n).comp measurable_subtype_coe)
  exact Measurable.dite hE hM measurable_const

end IGBlueprint.Lib.N76_1VagueReader

#print axioms IGBlueprint.Lib.N76_1VagueReader.measurable_local_integral
#print axioms IGBlueprint.Lib.N76_1VagueReader.measurable_local_reader
#print axioms IGBlueprint.Lib.N76_1VagueReader.measurable_measure_choice
