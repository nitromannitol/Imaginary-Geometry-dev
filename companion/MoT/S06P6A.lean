import Mathlib

/-!
# P6, part A: maximal couplings of two kernels, and gluing of a coupling of two images
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S06P6

/-- **Maximal coupling, measurable in the parameter.** Two Markov kernels have a joint kernel with these marginals, which differ with probability at
most their distance in total variation. -/
theorem exists_max_coupling {E G : Type} [MeasurableSpace E] [MeasurableSpace G] [StandardBorelSpace G]
    (κ η : Kernel E G) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ∃ θ : Kernel E (G × G), IsMarkovKernel θ ∧ (∀ e, (θ e).map Prod.fst = κ e) ∧ (∀ e, (θ e).map Prod.snd = η e) ∧
      ∀ e (t : ℝ≥0∞), (∀ B, MeasurableSet B → κ e B ≤ η e B + t) → θ e {p | p.1 ≠ p.2} ≤ t := by
  set ρ : Kernel E G := κ + η with hρ
  set f := Kernel.rnDeriv κ ρ with hf
  set g := Kernel.rnDeriv η ρ with hg
  have mf : Measurable (Function.uncurry f) := Kernel.measurable_rnDeriv κ ρ
  have mg : Measurable (Function.uncurry g) := Kernel.measurable_rnDeriv η ρ
  set h : E → G → ℝ≥0∞ := fun e x => min (f e x) (g e x) with hh
  have mh : Measurable (Function.uncurry h) := mf.min mg
  have mf' : Measurable (Function.uncurry fun e x => f e x - h e x) := mf.sub mh
  have mg' : Measurable (Function.uncurry fun e x => g e x - h e x) := mg.sub mh
  have ef : ∀ e, (ρ e).withDensity (f e) = κ e := fun e => by
    have h1 : κ e ≪ ρ e := Measure.absolutelyContinuous_of_le (by rw [hρ, add_apply]; exact Measure.le_add_right le_rfl)
    have h2 := Kernel.withDensity_rnDeriv_eq h1
    rwa [Kernel.withDensity_apply _ mf] at h2
  have eg : ∀ e, (ρ e).withDensity (g e) = η e := fun e => by
    have h1 : η e ≪ ρ e := Measure.absolutelyContinuous_of_le (by rw [hρ, add_apply]; exact Measure.le_add_left le_rfl)
    have h2 := Kernel.withDensity_rnDeriv_eq h1
    rwa [Kernel.withDensity_apply _ mg] at h2
  set ν := ρ.withDensity h with hν
  set κ' := ρ.withDensity (fun e x => f e x - h e x) with hκ'
  set η' := ρ.withDensity (fun e x => g e x - h e x) with hη'
  have sκ : ∀ e, ν e + κ' e = κ e := fun e => by
    rw [hν, hκ', Kernel.withDensity_apply _ mh, Kernel.withDensity_apply _ mf', ← withDensity_add_left mh.of_uncurry_left, ← ef e]
    congr 1; funext x; exact add_tsub_cancel_of_le (min_le_left _ _)
  have sη : ∀ e, ν e + η' e = η e := fun e => by
    rw [hν, hη', Kernel.withDensity_apply _ mh, Kernel.withDensity_apply _ mg', ← withDensity_add_left mh.of_uncurry_left, ← eg e]
    congr 1; funext x; exact add_tsub_cancel_of_le (min_le_right _ _)
  have uκ : ∀ e, ν e univ + κ' e univ = 1 := fun e => by rw [← Measure.add_apply, sκ]; exact measure_univ
  have uη : ∀ e, ν e univ + η' e univ = 1 := fun e => by rw [← Measure.add_apply, sη]; exact measure_univ
  have nf : ∀ e, ν e univ ≠ ⊤ := fun e => ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans (uκ e).le)
  have eqm : ∀ e, κ' e univ = η' e univ := fun e =>
    (ENNReal.add_right_inj (nf e)).1 ((uκ e).trans (uη e).symm)
  have k1 : ∀ e, κ' e univ ≤ 1 := fun e => le_add_self.trans (uκ e).le
  have k2 : ∀ e, η' e univ ≤ 1 := fun e => le_add_self.trans (uη e).le
  have : IsFiniteKernel κ' := ⟨⟨1, ENNReal.one_lt_top, k1⟩⟩
  have : IsFiniteKernel η' := ⟨⟨1, ENNReal.one_lt_top, k2⟩⟩
  have mw : Measurable (Function.uncurry fun (e : E) (_ : G × G) => (κ' e univ)⁻¹) :=
    ((Kernel.measurable_coe κ' MeasurableSet.univ).inv).comp measurable_fst
  have md : Measurable fun x : G => (x, x) := measurable_id.prodMk measurable_id
  set θ := ν.map (fun x => (x, x)) + (κ' ×ₖ η').withDensity (fun e _ => (κ' e univ)⁻¹) with hθ
  have eθ : ∀ e, θ e = (ν e).map (fun x => (x, x)) + (κ' e univ)⁻¹ • (κ' e).prod (η' e) := fun e => by
    rw [hθ, add_apply, Kernel.map_apply _ md, Kernel.withDensity_apply _ mw, withDensity_const, Kernel.prod_apply]
  have ma : ∀ e, (θ e).map Prod.fst = κ e := fun e => by
    rw [eθ, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst md, Measure.map_smul, Measure.map_fst_prod, smul_smul, ← eqm e]
    have h1 : (Prod.fst ∘ fun x : G => (x, x)) = id := rfl
    rw [h1, Measure.map_id, ← sκ e]
    congr 1
    by_cases h0 : κ' e univ = 0
    · rw [Measure.measure_univ_eq_zero.1 h0, smul_zero]
    · rw [ENNReal.inv_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top (k1 e)), one_smul]
    case hf => exact measurable_fst.aemeasurable
  have mb : ∀ e, (θ e).map Prod.snd = η e := fun e => by
    rw [eθ, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd md, Measure.map_smul, Measure.map_snd_prod, smul_smul]
    have h1 : (Prod.snd ∘ fun x : G => (x, x)) = id := rfl
    rw [h1, Measure.map_id, ← sη e]
    congr 1
    by_cases h0 : κ' e univ = 0
    · rw [Measure.measure_univ_eq_zero.1 ((eqm e).symm.trans h0), smul_zero]
    · rw [ENNReal.inv_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top (k1 e)), one_smul]
    case hf => exact measurable_snd.aemeasurable
  refine ⟨θ, ⟨fun e => ⟨?_⟩⟩, ma, mb, fun e t ht => ?_⟩
  · have h1 := congrArg (fun μ => μ univ) (ma e)
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ] at h1
    exact h1
  · have mne : MeasurableSet {p : G × G | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have h1 : θ e {p | p.1 ≠ p.2} ≤ κ' e univ := by
      rw [eθ, Measure.add_apply, Measure.map_apply md mne]
      have h2 : (fun x : G => (x, x)) ⁻¹' {p | p.1 ≠ p.2} = ∅ := by ext x; simp
      rw [h2, measure_empty, zero_add, Measure.smul_apply, smul_eq_mul]
      calc _ ≤ (κ' e univ)⁻¹ * (κ' e).prod (η' e) univ := by gcongr; exact subset_univ _
        _ = (κ' e univ)⁻¹ * κ' e univ * κ' e univ := by rw [← univ_prod_univ, Measure.prod_prod, ← eqm e, mul_assoc]
        _ ≤ 1 * κ' e univ := by gcongr; exact ENNReal.inv_mul_le_one _
        _ = _ := one_mul _
    refine h1.trans ?_
    set B : Set G := {x | g e x < f e x} with hB
    have mB : MeasurableSet B := measurableSet_lt mg.of_uncurry_left mf.of_uncurry_left
    have h3 : κ' e Bᶜ = 0 := by
      rw [hκ', Kernel.withDensity_apply _ mf', withDensity_apply _ mB.compl]
      refine (setLIntegral_congr_fun mB.compl fun x hx => ?_).trans lintegral_zero
      have : f e x ≤ g e x := not_lt.1 hx
      show f e x - min (f e x) (g e x) = 0
      rw [min_eq_left this, tsub_self]
    have h4 : ν e B = η e B := by
      rw [hν, Kernel.withDensity_apply _ mh, ← eg e, withDensity_apply _ mB, withDensity_apply _ mB]
      refine setLIntegral_congr_fun mB fun x hx => ?_
      exact min_eq_right (le_of_lt hx)
    have h5 : κ' e univ = κ' e B := by
      rw [← measure_add_measure_compl mB, h3, add_zero]
    have h6 := ht B mB
    rw [← sκ e, Measure.add_apply, h4, ← h5] at h6
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 h6

/-- **Gluing.** A coupling of two images comes from a coupling. -/
theorem exists_glue {X Y G : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace G] [StandardBorelSpace G] {P : Measure X} {R : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {g : X → G} {h : Y → G} (mg : Measurable g) (mh : Measurable h) {l : Measure (G × G)} [IsProbabilityMeasure l]
    (h1 : l.map Prod.fst = P.map g) (h2 : l.map Prod.snd = R.map h) :
    ∃ q : Measure (X × Y), IsProbabilityMeasure q ∧ q.map Prod.fst = P ∧ q.map Prod.snd = R ∧ q.map (Prod.map g h) = l := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  have : Nonempty Y := nonempty_of_isProbabilityMeasure R
  let K₁ := condDistrib id g P
  let K₂ := condDistrib id h R
  let Θ : Kernel (G × G) (X × Y) := (K₁.comap Prod.fst measurable_fst) ×ₖ (K₂.comap Prod.snd measurable_snd)
  set J := l ⊗ₘ Θ with hJ
  have eΘ : ∀ u, Θ u = (K₁ u.1).prod (K₂ u.2) := fun u => by
    show ((K₁.comap Prod.fst measurable_fst) ×ₖ (K₂.comap Prod.snd measurable_snd)) u = _
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  have m1 : Measurable fun p : (G × G) × (X × Y) => (p.1.1, p.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  have m2 : Measurable fun p : (G × G) × (X × Y) => (p.1.2, p.2.2) := measurable_fst.snd.prodMk measurable_snd.snd
  have c1 : J.map (fun p => (p.1.1, p.2.1)) = P.map fun x => (g x, x) := by
    rw [show (P.map fun x => (g x, x)) = (P.map g) ⊗ₘ K₁ from (compProd_map_condDistrib mg.aemeasurable aemeasurable_id).symm, ← h1]
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have i1 : Measurable fun u => ∫⁻ x, F (u, x) ∂K₁ u := mF.lintegral_kernel_prod_right'
    have mFm : Measurable fun p : (G × G) × (X × Y) => F (p.1.1, p.2.1) := mF.comp m1
    rw [lintegral_map mF m1, hJ, Measure.lintegral_compProd mFm, Measure.lintegral_compProd mF, lintegral_map i1 measurable_fst]
    refine lintegral_congr fun u => ?_
    have mF' : Measurable fun x => F (u.1, x) := mF.comp measurable_prodMk_left
    rw [eΘ, ← lintegral_map (f := fun x => F (u.1, x)) (g := Prod.fst) mF' measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have c2 : J.map (fun p => (p.1.2, p.2.2)) = R.map fun x => (h x, x) := by
    rw [show (R.map fun x => (h x, x)) = (R.map h) ⊗ₘ K₂ from (compProd_map_condDistrib mh.aemeasurable aemeasurable_id).symm, ← h2]
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have i1 : Measurable fun u => ∫⁻ x, F (u, x) ∂K₂ u := mF.lintegral_kernel_prod_right'
    have mFm : Measurable fun p : (G × G) × (X × Y) => F (p.1.2, p.2.2) := mF.comp m2
    rw [lintegral_map mF m2, hJ, Measure.lintegral_compProd mFm, Measure.lintegral_compProd mF, lintegral_map i1 measurable_snd]
    refine lintegral_congr fun u => ?_
    have mF' : Measurable fun x => F (u.2, x) := mF.comp measurable_prodMk_left
    rw [eΘ, ← lintegral_map (f := fun x => F (u.2, x)) (g := Prod.snd) mF' measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have mg' : Measurable fun x => (g x, x) := mg.prodMk measurable_id
  have mh' : Measurable fun x => (h x, x) := mh.prodMk measurable_id
  have a1 : ∀ᵐ p ∂J, p.1.1 = g p.2.1 := by
    refine ae_of_ae_map m1.aemeasurable (p := fun q : G × X => q.1 = g q.2) ?_
    rw [c1]
    exact (ae_map_iff (mg.prodMk measurable_id).aemeasurable (measurableSet_eq_fun measurable_fst (mg.comp measurable_snd))).2
      (Eventually.of_forall fun _ => rfl)
  have a2 : ∀ᵐ p ∂J, p.1.2 = h p.2.2 := by
    refine ae_of_ae_map m2.aemeasurable (p := fun q : G × Y => q.1 = h q.2) ?_
    rw [c2]
    exact (ae_map_iff (mh.prodMk measurable_id).aemeasurable (measurableSet_eq_fun measurable_fst (mh.comp measurable_snd))).2
      (Eventually.of_forall fun _ => rfl)
  refine ⟨J.map Prod.snd, inferInstance, ?_, ?_, ?_⟩
  · have h3 := congrArg (Measure.map Prod.snd) c1
    rw [Measure.map_map measurable_snd m1, Measure.map_map measurable_snd mg'] at h3
    rw [Measure.map_map measurable_fst measurable_snd]
    exact h3.trans Measure.map_id
  · have h3 := congrArg (Measure.map Prod.snd) c2
    rw [Measure.map_map measurable_snd m2, Measure.map_map measurable_snd mh'] at h3
    rw [Measure.map_map measurable_snd measurable_snd]
    exact h3.trans Measure.map_id
  · rw [Measure.map_map (mg.prodMap mh) measurable_snd]
    have h3 : (Prod.map g h ∘ Prod.snd) =ᵐ[J] Prod.fst := by
      filter_upwards [a1, a2] with p h4 h5
      exact (Prod.ext h4 h5).symm
    rw [Measure.map_congr h3]
    exact Measure.fst_compProd l Θ

end MoT.S06P6
