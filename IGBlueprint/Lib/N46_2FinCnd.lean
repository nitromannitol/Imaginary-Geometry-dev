import IGBlueprint.Lib.N46_2FinPin
import IGBlueprint.Lib.N34_5FinPrjCnd

/-!
# Node 46.2: the projection test from an observation which does not see the directions

`cond_abs`: from integrals over the events of an observation to conditional means under a restricted law. `rem_add`: the remainder does not see a
combination of the tests. `known_alg`: the sets which are known from an observation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5FinPrj (cmb cmb_sq int_cmb dirPair_eq reg_test T_cmb known_inter known_congr rem_eq)

section Alg
variable {Ω X Y : Type} {K K' A B : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}

/-- The sets which are known from `K`. -/
@[instance_reducible] def knownAlg {Ω : Type} (K : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' D := Known P K D
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ K, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl _ hD := N32_3FinSp.known_compl hD
  measurableSet_iUnion f hf := by
    have hf' : ∀ i, ∃ C : Set Ω, MeasurableSet[K] C ∧ ∀ᵐ x ∂P, x ∈ f i ↔ x ∈ C := hf
    choose C hC h using hf'
    refine ⟨⋃ i, C i, @MeasurableSet.iUnion _ _ K _ _ hC, ?_⟩
    filter_upwards [ae_all_iff.2 h] with x hx
    rw [mem_iUnion, mem_iUnion]; exact exists_congr hx

theorem known_trans (h : ∀ D, MeasurableSet[K] D → Known P K' D) {D : Set Ω}
    (hD : Known P K D) : Known P K' D := by
  obtain ⟨C, hC, h1⟩ := hD
  exact known_congr (h C hC) h1

/-- What is read from a function of `Ψ` is known from `Ψ`. -/
theorem read_known {F : Ω → X} {Ψ : Ω → Y} {φ : Y → X} (hφ : Measurable φ) (h : ∀ᵐ x ∂P, F x = φ (Ψ x)) :
    ∀ D, MeasurableSet[readSigma P F] D → Known P (observed Ψ) D := by
  have h1 : readSigma P F ≤ knownAlg (observed Ψ) P := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro D ⟨-, C, ⟨B, hB, rfl⟩, h2⟩
    refine ⟨Ψ ⁻¹' (φ ⁻¹' B), ⟨_, hφ hB, rfl⟩, ?_⟩
    filter_upwards [h, h2] with x a b
    rw [b]; show F x ∈ B ↔ φ (Ψ x) ∈ B; rw [a]
  exact h1

theorem sup_known (hA : ∀ D, MeasurableSet[A] D → Known P K D)
    (hB : ∀ D, MeasurableSet[B] D → Known P K D) : ∀ D, MeasurableSet[A ⊔ B] D → Known P K D := by
  have h : A ⊔ B ≤ knownAlg K P := sup_le hA hB
  exact h

/-- An event read from an almost everywhere measurable function. -/
theorem mem_read {F : Ω → X} (hF : AEMeasurable F P) {S : Set X} (hS : MeasurableSet S) : Known P (readSigma P F) (F ⁻¹' S) := by
  refine ⟨hF.mk F ⁻¹' S, MeasurableSpace.measurableSet_generateFrom ⟨hF.measurable_mk hS, F ⁻¹' S, ⟨S, hS, rfl⟩, ?_⟩, ?_⟩
  · filter_upwards [hF.ae_eq_mk] with x hx
    show hF.mk F x ∈ S ↔ F x ∈ S; rw [hx]
  · filter_upwards [hF.ae_eq_mk] with x hx
    show F x ∈ S ↔ hF.mk F x ∈ S; rw [hx]

/-- **A conditional mean which is constant on an event**, from integrals over the events of one observation. -/
theorem cond_abs [IsFiniteMeasure P] {E : Set Ω} (hE : NullMeasurableSet E P) {Ψ : Ω → Y} {S : Set Y}
    (hS : MeasurableSet S) (hSE : ∀ᵐ g ∂P, Ψ g ∈ S → g ∈ E) {Z : Ω → ℂ} (hint : Integrable Z P) {c : ℂ}
    (hc : ∀ B : Set Y, MeasurableSet B → B ⊆ S → ∫ g in Ψ ⁻¹' B, Z g ∂P = c * P.real (Ψ ⁻¹' B))
    (hK : K ≤ mΩ) (hKΨ : ∀ D, MeasurableSet[K] D → Known (P.restrict E) (observed Ψ) D)
    {T : Set Ω} (hT : Known (P.restrict E) K T) (hTK : ∀ᵐ g ∂P.restrict E, g ∈ T ↔ Ψ g ∈ S) {Y' : Ω → ℂ}
    (hY : ∀ᵐ g ∂P.restrict E, Y' g = Z g) : ∀ᵐ g ∂P.restrict E, g ∈ T → ((P.restrict E)[Y' | K]) g = c := by
  obtain ⟨T₀, hT₀, hTe⟩ := hT
  have hYQ := hint.restrict (s := E)
  have hd : Integrable (Z - fun _ => c) (P.restrict E) := hYQ.sub (integrable_const c)
  have key : ∀ D, MeasurableSet[K] D → ∫ x in D, T₀.indicator (Z - fun _ => c) x ∂P.restrict E = 0 := fun D hD => by
    rw [setIntegral_indicator (hK _ hT₀)]
    have hDT := @MeasurableSet.inter _ K _ _ hD hT₀
    obtain ⟨_, ⟨B, hB, rfl⟩, he⟩ := hKΨ _ hDT
    have h1 : ((D ∩ T₀) ∩ E : Set Ω) =ᵐ[P] Ψ ⁻¹' (B ∩ S) := by
      filter_upwards [hSE, (ae_restrict_iff'₀ hE).1 he, (ae_restrict_iff'₀ hE).1 hTe, (ae_restrict_iff'₀ hE).1 hTK]
        with g a1 a2 a3 a4
      refine propext ⟨fun ⟨h, hgE⟩ => ⟨(a2 hgE).1 h, (a4 hgE).1 ((a3 hgE).2 h.2)⟩, fun h => ?_⟩
      have hgE := a1 h.2
      exact ⟨(a2 hgE).2 h.1, hgE⟩
    rw [Measure.restrict_restrict (hK _ hDT), setIntegral_congr_set h1]
    show ∫ x in Ψ ⁻¹' (B ∩ S), (Z x - c) ∂P = 0
    rw [integral_sub hint.integrableOn (integrable_const c).integrableOn, hc _ (hB.inter hS) inter_subset_right,
      setIntegral_const, Complex.real_smul, mul_comm, sub_self]
  have h1 : (P.restrict E)[T₀.indicator (Z - fun _ => c) | K] =ᵐ[P.restrict E] 0 :=
    (ae_eq_condExp_of_forall_setIntegral_eq hK (hd.indicator (hK _ hT₀)) (fun _ _ _ => integrableOn_zero)
      (fun D hD _ => (integral_zero _ _).trans (key D hD).symm) aestronglyMeasurable_zero).symm
  have h2 := condExp_indicator hd hT₀
  have h3 := condExp_sub hYQ (integrable_const c) K
  have h4 : (P.restrict E)[fun _ : Ω => c | K] = fun _ => c := condExp_const hK c
  have h5 : (P.restrict E)[Y' | K] =ᵐ[P.restrict E] (P.restrict E)[Z | K] := condExp_congr_ae hY
  filter_upwards [h1, h2, h3, h5, hTe] with x a1 a2 a3 a4 a5 hx
  rw [a2, indicator_of_mem (a5.1 hx), a3, Pi.sub_apply, h4] at a1
  rw [a4]; exact sub_eq_zero.1 a1

end Alg

theorem int_crd {r : ℝ} (hr : 0 < r) (ψ : PlaneTest) : Integrable (fun g : WPField r => cis (crd ψ g)) (wpField r) :=
  have := (N22_1Fin.isWPField_wpField hr).1
  Integrable.of_bound (N25_1Fin.measurable_cis.comp (measurable_crd hr ψ)).aestronglyMeasurable 1
    (ae_of_all _ fun g => by unfold cis; exact (Complex.norm_exp_ofReal_mul_I _).le)

/-! ### Orthonormal tests -/

variable {r : ℝ} {n : ℕ} {v : Fin n → PlaneTest}

theorem enr_cmb (hv : OrthonormalTests v) (u : Fin n → ℝ) : enr (cmb v u) = ∑ i, u i ^ 2 := by
  rw [← cmb_sq v hv, N34_5FinPrj.int_dir, real_inner_self_eq_norm_sq, N25_1Fin.norm_gd_sq]
  rfl

theorem tsupport_cmb {A : Set ℂ} (hv : ∀ i, tsupport (v i) ⊆ A) (u : Fin n → ℝ) : tsupport (cmb v u) ⊆ A := by
  have h : tsupport (cmb v u) ⊆ ⋃ i, tsupport (v i) := by
    refine closure_minimal (fun z hz => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    by_contra hc
    rw [mem_iUnion, not_exists] at hc
    refine hz ?_
    unfold cmb
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    show u i * v i z = 0
    rw [image_eq_zero_of_notMem_tsupport (hc i), mul_zero]
  exact h.trans (iUnion_subset hv)

/-- The remainder does not see a combination of the tests. -/
theorem rem_add (hv : OrthonormalTests v) (u : Fin n → ℝ) (T : PlaneField) :
    remainder v 0 (T + regular ⊤ (cmb v u)) = remainder v 0 T := by
  refine N25_2.fld_ext fun φ => ?_
  have ho : ∀ i, ∫ z, cmb v u z * dirTest (v i) z = u i := fun i => by
    rw [int_cmb]
    have : ∀ j, ∫ z, v j z * dirTest (v i) z = if j = i then 1 else 0 := fun j => by rw [← dirPair_eq]; exact hv j i
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [rem_eq, rem_eq]
  have e : ∀ χ : PlaneTest, (T + regular ⊤ (cmb v u)) χ = T χ + ∫ z, cmb v u z * χ z := fun χ => by
    rw [← reg_test]; rfl
  simp only [e, ho, add_mul, Finset.sum_add_distrib, int_cmb]
  ring

end IGBlueprint.Lib.N46_2Fin
