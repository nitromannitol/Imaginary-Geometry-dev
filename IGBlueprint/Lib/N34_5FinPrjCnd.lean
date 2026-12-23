import IGBlueprint.Lib.N34_5FinPrjTst
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N30_2FinB1Move
import IGBlueprint.Lib.N22_1FinMeas

/-!
# Node 34.5: translations of tests, and conditional means on an event

`rem_move`, `coeff_move`: the coefficients and the remainder of a translated field. `cond_transfer`: a conditional mean which is constant
on an event passes to the law on a larger event and to a smaller σ-algebra.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5FinPrj
open IGBlueprint IGBlueprint.Lib.N28_2Fin

section Move

variable {u : ℂ}

theorem top_maps : ∀ w ∈ points (⊤ : Window), w + u ∈ points (⊤ : Window) := fun _ _ => mem_univ _

/-- The test moved to the point `u`. -/
def tr (u : ℂ) (φ : PlaneTest) : PlaneTest := bk u top_maps φ

theorem tr_apply (φ : PlaneTest) (w : ℂ) : tr u φ w = φ (w - u) := rfl

theorem tsupport_tr (φ : PlaneTest) : tsupport (tr u φ : ℂ → ℝ) = (· - u) ⁻¹' tsupport (φ : ℂ → ℝ) := by
  have := N30_2Around.tsupport_translate (φ : ℂ → ℝ) (-u)
  simp only [← sub_eq_add_neg] at this
  exact this

theorem move_apply (h : PlaneField) (φ : PlaneTest) : moveField ⊤ u 0 h φ = h (tr u φ) := by
  rw [moveField_apply top_maps, zero_mul, add_zero]; rfl

theorem meas_move : Measurable (moveField ⊤ u 0 : PlaneField → PlaneField) := measurable_moveField top_maps

theorem dir_tr (φ : PlaneTest) : dirTest (tr u φ) = tr u (dirTest φ) := by
  refine N26_1Fin.test_ext fun z => ?_
  have h : ∀ ψ : PlaneTest, ∀ z, dirTest ψ z = negLap ψ z := fun ψ z => congrFun (N26_1Fin.coe_cmTestOn (dz ψ) ▸ congrArg _ (N26_1Fin.asTest_negLap (dz ψ))) z
  rw [h, tr_apply, h]
  have := N30_2FinB1.negLap_shift (φ : ℂ → ℝ) (-u) z
  simp only [← sub_eq_add_neg] at this
  exact this

theorem int_tr (φ ψ : PlaneTest) : ∫ z, tr u φ z * tr u ψ z = ∫ z, φ z * ψ z :=
  integral_sub_right_eq_self (fun w => φ w * ψ w) u

variable {n : ℕ} {v : Fin n → PlaneTest}

theorem orth_tr (hv : OrthonormalTests v) : OrthonormalTests fun i => tr u (v i) := fun i j => by
  rw [dirPair_eq, dir_tr, int_tr, ← dirPair_eq]; exact hv i j

theorem coeff_move (h : PlaneField) (i : Fin n) :
    coefficients v 0 (moveField ⊤ u 0 h) i = coefficients (fun i => tr u (v i)) 0 h i := by
  rw [coeff_eq, coeff_eq, move_apply, dir_tr]

theorem rem_move (h : PlaneField) : remainder v 0 (moveField ⊤ u 0 h) = moveField ⊤ u 0 (remainder (fun i => tr u (v i)) 0 h) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [move_apply, rem_eq, rem_eq, move_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [move_apply, dir_tr, int_tr]

end Move

section Cond

variable {Ω : Type} {K J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem known_inter {A B : Set Ω} (hA : Known P K A) (hB : Known P K B) : Known P K (A ∩ B) := by
  obtain ⟨C, hC, h1⟩ := hA
  obtain ⟨D, hD, h2⟩ := hB
  exact ⟨C ∩ D, @MeasurableSet.inter _ K _ _ hC hD, by filter_upwards [h1, h2] with x a b using and_congr a b⟩

theorem known_congr {A B : Set Ω} (hA : Known P K A) (h : ∀ᵐ x ∂P, x ∈ B ↔ x ∈ A) : Known P K B := by
  obtain ⟨C, hC, h1⟩ := hA
  exact ⟨C, hC, by filter_upwards [h, h1] with x a b using a.trans b⟩

/-- The sets which are known on the event `S`. -/
@[instance_reducible] def onEvent {S : Set Ω} (hS : Known P K S) : MeasurableSpace Ω where
  MeasurableSet' D := Known P K (D ∩ S)
  measurableSet_empty := by rw [empty_inter]; exact ⟨∅, @MeasurableSet.empty _ K, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl D hD := by
    refine known_congr (known_inter hS (N32_3FinSp.known_compl hD)) (ae_of_all _ fun x => ?_)
    show x ∉ D ∧ x ∈ S ↔ x ∈ S ∧ ¬ (x ∈ D ∧ x ∈ S)
    tauto
  measurableSet_iUnion f hf := by
    have hf' : ∀ i, ∃ C : Set Ω, MeasurableSet[K] C ∧ ∀ᵐ x ∂P, x ∈ f i ∩ S ↔ x ∈ C := hf
    choose C hC h using hf'
    refine ⟨⋃ i, C i, @MeasurableSet.iUnion _ _ K _ _ hC, ?_⟩
    filter_upwards [ae_all_iff.2 h] with x hx
    rw [iUnion_inter, mem_iUnion, mem_iUnion]; exact exists_congr hx

/-- **A conditional mean which is constant on an event.** -/
theorem cond_transfer [IsFiniteMeasure P] {S : Set Ω} (hK : K ≤ mΩ) (hJ : J ≤ mΩ) (hS : NullMeasurableSet S P)
    (hJK : ∀ D, MeasurableSet[J] D → Known P K (D ∩ S)) {Y Y' : Ω → ℂ} (hY : Integrable Y P) (hYY : ∀ᵐ x ∂P.restrict S, Y' x = Y x)
    {c : ℂ} {T : Set Ω} (hT : Known (P.restrict S) J T) (h : ∀ᵐ x ∂P, x ∈ S → x ∈ T → (P[Y | K]) x = c) :
    ∀ᵐ x ∂P.restrict S, x ∈ T → ((P.restrict S)[Y' | J]) x = c := by
  obtain ⟨T₀, hT₀, hTe⟩ := hT
  have hYQ : Integrable Y (P.restrict S) := hY.restrict
  have hd : Integrable (Y - fun _ => c) (P.restrict S) := hYQ.sub (integrable_const c)
  have key : ∀ D, MeasurableSet[J] D → ∫ x in D, T₀.indicator (Y - fun _ => c) x ∂P.restrict S = 0 := fun D hD => by
    rw [setIntegral_indicator (hJ _ hT₀)]
    have hE := @MeasurableSet.inter _ J _ _ hD hT₀
    obtain ⟨E₀, hE₀, he⟩ := hJK _ hE
    rw [Measure.restrict_restrict (hJ _ hE), setIntegral_congr_set (he.mono fun _ h => propext h)]
    show ∫ x in E₀, (Y x - c) ∂P = 0
    rw [integral_sub hY.integrableOn (integrable_const c).integrableOn, ← setIntegral_condExp hK hY hE₀, sub_eq_zero]
    refine setIntegral_congr_ae (hK _ hE₀) ?_
    filter_upwards [h, he, (ae_restrict_iff'₀ hS).1 hTe] with x h1 h2 h3 h4
    obtain ⟨⟨-, h5⟩, h6⟩ := h2.2 h4
    exact h1 h6 ((h3 h6).2 h5)
  have h1 : (P.restrict S)[T₀.indicator (Y - fun _ => c) | J] =ᵐ[P.restrict S] 0 :=
    (ae_eq_condExp_of_forall_setIntegral_eq hJ (hd.indicator (hJ _ hT₀)) (fun _ _ _ => integrableOn_zero)
      (fun D hD _ => (integral_zero _ _).trans (key D hD).symm) aestronglyMeasurable_zero).symm
  have h2 := condExp_indicator hd hT₀
  have h3 := condExp_sub hYQ (integrable_const c) J
  have h4 : (P.restrict S)[fun _ : Ω => c | J] = fun _ => c := condExp_const hJ c
  have h5 : (P.restrict S)[Y' | J] =ᵐ[P.restrict S] (P.restrict S)[Y | J] := condExp_congr_ae hYY
  filter_upwards [h1, h2, h3, h5, hTe] with x a1 a2 a3 a4 a5 hx
  rw [a2, indicator_of_mem (a5.1 hx), a3, Pi.sub_apply, h4] at a1
  rw [a4]; exact sub_eq_zero.1 a1

end Cond

end IGBlueprint.Lib.N34_5FinPrj
