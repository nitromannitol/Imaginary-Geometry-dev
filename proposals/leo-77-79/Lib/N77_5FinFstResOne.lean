import IGBlueprint.Laws
import IGBlueprint.Lib.N77_1FinMixAna
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Node 77.5, support of the first path: one variable is drawn anew

`indep_rest`: one member of an independent family is independent of all the others, from the independence of the finite subfamilies.
`redraw_prod`: under a product law, if the event `x ∈ O` does not occur for data `(g x, r)` in a Borel set, then the conditional law of `x` given
`g x` does not charge `O` for almost every such datum. `redraw_one`: outside a null set of `ω`, if this conditional law charges `O`, there is a
point `ω₁` outside a given null set with the same data as `ω` and with `z ω₁ ∈ O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib.N77_1Fin

variable {Ω S D T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace D] [MeasurableSpace T]

theorem iIndep_of_fin {ι : Type} {z : ι → Ω → S} {μ : Measure Ω}
    (h : ∀ (n : ℕ) (k : Fin n → ι), Function.Injective k → iIndepFun (fun j => z (k j)) μ) : iIndepFun z μ := by
  rw [iIndepFun_iff_finset]
  intro s
  have h1 := h s.card (fun j => (s.equivFin.symm j : ι)) (Subtype.val_injective.comp s.equivFin.symm.injective)
  exact (iIndepFun_precomp_of_bijective (f := s.restrict z) s.equivFin.symm.bijective).1 h1

/-- One variable and all the others. -/
theorem indep_rest {ι : Type} {z : ι → Ω → S} {μ : Measure Ω} (hz : ∀ i, Measurable (z i)) (h : iIndepFun z μ) (i : ι) :
    IndepFun (z i) (fun ω (j : {j // j ≠ i}) => z j ω) μ := by
  rw [IndepFun_iff_Indep]
  have h1 := indep_iSup_of_disjoint (fun j => (hz j).comap_le) h.iIndep (S := {i}) (T := {i}ᶜ) disjoint_compl_right
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
  · rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ ({i}ᶜ : Set ι)) => MeasurableSpace.comap (z j) inferInstance) j.1 j.2 le_rfl
  · exact le_iSup₂_of_le (f := fun j (_ : j ∈ ({i} : Set ι)) => MeasurableSpace.comap (z j) inferInstance) i rfl le_rfl

theorem redraw_prod {ν : Measure S} [IsFiniteMeasure ν] {ρ : Measure T} [IsFiniteMeasure ρ] {E O : Set S} (hE : MeasurableSet E)
    (hO : MeasurableSet O) {g : S → D} (hg : Measurable g) {K : D → Measure S} (hK : Measurable K)
    (hG : ∀ A : Set D, MeasurableSet A → ν.restrict E {x | g x ∈ A ∧ x ∈ O} = ∫⁻ x in g ⁻¹' A, K (g x) O ∂ν.restrict E)
    {B : Set (D × T)} (hB : MeasurableSet B) (h0 : ∀ᵐ u ∂ρ.prod ν, ¬ (u.2 ∈ E ∧ u.2 ∈ O ∧ (g u.2,u.1) ∈ B)) :
    ∀ᵐ u ∂ρ.prod ν, u.2 ∈ E → (g u.2,u.1) ∈ B → K (g u.2) O = 0 := by
  have mK : Measurable fun w => K w O := (Measure.measurable_coe hO).comp hK
  have mB : MeasurableSet {u : T × S | (g u.2,u.1) ∈ B} := ((hg.comp measurable_snd).prodMk measurable_fst) hB
  have mm : MeasurableSet {u : T × S | u.2 ∈ E → (g u.2,u.1) ∈ B → K (g u.2) O = 0} := by
    have e : {u : T × S | u.2 ∈ E → (g u.2,u.1) ∈ B → K (g u.2) O = 0} =
        (Prod.snd ⁻¹' E)ᶜ ∪ ({u : T × S | (g u.2,u.1) ∈ B}ᶜ ∪ (fun u : T × S => K (g u.2) O) ⁻¹' {0}) := by
      ext u
      simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage,mem_singleton_iff]
      tauto
    rw [e]
    exact (measurable_snd hE).compl.union (mB.compl.union ((mK.comp (hg.comp measurable_snd)) (measurableSet_singleton 0)))
  refine (Measure.ae_prod_iff_ae_ae mm).2 ((Measure.ae_ae_of_ae_prod h0).mono fun r hr => ?_)
  have hA : MeasurableSet {w | (w,r) ∈ B} := (measurable_id.prodMk measurable_const) hB
  have h1 := hG _ hA
  have h2 : ν.restrict E {x | g x ∈ {w | (w,r) ∈ B} ∧ x ∈ O} = 0 := by
    rw [Measure.restrict_apply' hE]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hr)
    exact not_not.2 ⟨hx.2,hx.1.2,hx.1.1⟩
  rw [h2] at h1
  have h3 := (lintegral_eq_zero_iff (mK.comp hg)).1 h1.symm
  have h4 := (ae_restrict_iff' hE).1 ((ae_restrict_iff' (hg hA)).1 h3)
  exact h4.mono fun x hx a b => hx a b

variable [StandardBorelSpace Ω] [StandardBorelSpace D] [StandardBorelSpace T]

/-- **One variable is drawn anew.** -/
theorem redraw_one {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → S} {R : Ω → T} (hz : Measurable z) (hR : Measurable R)
    (hi : IndepFun z R μ) {E O : Set S} (hE : MeasurableSet E) (hO : MeasurableSet O) {g : S → D} (hg : Measurable g) {K : D → Measure S}
    (hG : Given ((μ.map z).restrict E) g id K) {N : Set Ω} (hN : μ N = 0) :
    ∀ᵐ ω ∂μ, z ω ∈ E → K (g (z ω)) O ≠ 0 → ∃ ω₁ ∉ N, R ω₁ = R ω ∧ z ω₁ ∈ E ∧ g (z ω₁) = g (z ω) ∧ z ω₁ ∈ O := by
  have : IsProbabilityMeasure (μ.map z) := (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  -- a measurable version of the kernel
  set K' := hG.2.2.1.mk K with hK'
  have hKe : ∀ᵐ x ∂(μ.map z).restrict E, K (g x) = K' (g x) := ae_of_ae_map hg.aemeasurable hG.2.2.1.ae_eq_mk
  have hG' : ∀ A : Set D, MeasurableSet A →
      (μ.map z).restrict E {x | g x ∈ A ∧ x ∈ O} = ∫⁻ x in g ⁻¹' A, K' (g x) O ∂(μ.map z).restrict E := fun A hA => by
    refine (hG.2.2.2.2 A O hA hO).trans (lintegral_congr_ae ?_)
    exact (ae_restrict_of_ae hKe).mono fun x hx => by simp only [hx]
  -- the good data
  let N' := toMeasurable μ N
  have hN' : μ N' = 0 := (measure_toMeasurable N).trans hN
  let P : D × T → Prop := fun u => ∃ ω, ω ∉ N' ∧ z ω ∈ E ∧ z ω ∈ O ∧ (g (z ω),R ω) = u
  have hP : Ana P := by
    refine Ana.ex (P := fun v : (D × T) × Ω => v.2 ∉ N' ∧ z v.2 ∈ E ∧ z v.2 ∈ O ∧ (g (z v.2),R v.2) = v.1) (Ana.of_meas ?_)
    have m1 : Measurable fun v : (D × T) × Ω => z v.2 := hz.comp measurable_snd
    refine measurableSet_setOfPred.1 ?_
    exact (measurable_snd (measurableSet_toMeasurable μ N)).compl.inter ((m1 hE).inter ((m1 hO).inter
      (measurableSet_eq_fun ((hg.comp m1).prodMk (hR.comp measurable_snd)) measurable_fst)))
  have mD : Measurable fun ω => (g (z ω),R ω) := (hg.comp hz).prodMk hR
  obtain ⟨B,hBs,hB,hBe⟩ := (hP.null (μ.map fun ω => (g (z ω),R ω))).compl.exists_measurable_subset_ae_eq
  have hBe' := ae_of_ae_map mD.aemeasurable hBe
  have hlaw : μ.map (fun ω => (R ω,z ω)) = (μ.map R).prod (μ.map z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hz.aemeasurable).1 hi.symm
  have mp : Measurable fun ω => (R ω,z ω) := hR.prodMk hz
  have h0 : ∀ᵐ u ∂(μ.map R).prod (μ.map z), ¬ (u.2 ∈ E ∧ u.2 ∈ O ∧ (g u.2,u.1) ∈ B) := by
    rw [←hlaw]
    refine (ae_map_iff mp.aemeasurable ?_).2 ?_
    · exact ((measurable_snd hE).inter ((measurable_snd hO).inter
        (((hg.comp measurable_snd).prodMk measurable_fst) hB))).compl
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN'] with ω hω
      rintro ⟨h1,h2,h3⟩
      exact hBs h3 ⟨ω,hω,h1,h2,rfl⟩
  have h1 := redraw_prod hE hO hg hG.2.2.1.measurable_mk hG' hB h0
  rw [←hlaw] at h1
  have h2 := ae_of_ae_map mp.aemeasurable h1
  have h3 := ae_of_ae_map hz.aemeasurable ((ae_restrict_iff' hE).1 hKe)
  filter_upwards [h2,h3,hBe'] with ω a1 a2 a3 b1 b2
  by_contra hc
  have h4 : (g (z ω),R ω) ∈ {u | P u}ᶜ := by
    rintro ⟨ω₁,c1,c2,c3,c4⟩
    exact hc ⟨ω₁,fun h => c1 (subset_toMeasurable μ N h),congrArg Prod.snd c4,c2,congrArg Prod.fst c4,c3⟩
  have h5 : (g (z ω),R ω) ∈ B := (iff_of_eq a3).2 h4
  exact b2 (by rw [a2 b1]; exact a1 b1 h5)

end IGBlueprint.Lib.N77_5FinFst
