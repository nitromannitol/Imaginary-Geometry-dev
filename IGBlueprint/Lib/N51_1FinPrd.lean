import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N21_2FinCE
import IGBlueprint.Lib.AeFactor

/-!
# Node 51.1: a conditional product from its one-step form

`one_step`: the record of `i` reads each event of `B` and of variables which are not related to `i`, so `X i` has the law `κ (s i B)` on
such an event. `box`: the joint law of `B` and of a list of pairwise unrelated variables on boxes, by induction on the list. `fibre_box`:
the same under the conditional law given `B`. `kernStep`: the step `KernStep`. The tools are in the namespace `Prd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib

namespace Prd

variable {Ω T Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace T] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {B B' : Ω → T} {X X' : ℕ → Ω → Y} {s : ℕ → T → Side} {κ : Side → Measure Y}
  {E : T → ℕ → ℕ → Prop}

/-- A standard space is its own code. -/
theorem std_self {S : Type} [MeasurableSpace S] [StandardBorelSpace S] (μ : Measure S) : N22_1Fin.StdAe μ :=
  ⟨S, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- The record of `i` as in `KernStep`. -/
def Rcd (P : Measure Ω) (B : Ω → T) (X : ℕ → Ω → Y) (s : ℕ → T → Side) (κ : Side → Measure Y) (E : T → ℕ → ℕ → Prop) (i : ℕ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ζ : Ω → Z) (σ : Z → Side) (D : Set Ω), Measurable σ ∧
    Given P ζ (X i) (fun z => κ (σ z)) ∧ (∀ᵐ x ∂P, x ∈ D) ∧ ∀ x ∈ D, σ (ζ x) = s i (B x) ∧ ∀ y ∈ D, ζ x = ζ y →
      B x = B y ∧ ∀ j, ¬ E (B x) i j → X j x = X j y

/-- **One step.** `B'`, `X'` are measurable versions. -/
theorem one_step (hB' : Measurable B') (hX' : ∀ i, Measurable (X' i)) (hB : B =ᵐ[P] B') (hX : ∀ i, X i =ᵐ[P] X' i) {i : ℕ}
    (hR : Rcd P B X s κ E i) {n : ℕ} (l : Fin n → ℕ) {M : Set T} (hM : MeasurableSet M) {A : Fin n → Set Y}
    (hA : ∀ j, MeasurableSet (A j)) {A₀ : Set Y} (hA₀ : MeasurableSet A₀) (hE : ∀ᵐ x ∂P, B' x ∈ M → ∀ j, ¬ E (B' x) i (l j)) :
    P {x | (B' x ∈ M ∧ ∀ j, X' (l j) x ∈ A j) ∧ X' i x ∈ A₀} =
      ∫⁻ x in {x | B' x ∈ M ∧ ∀ j, X' (l j) x ∈ A j}, κ (s i (B' x)) A₀ ∂P := by
  obtain ⟨Z, _, _, ζ, σ, D, hσ, hG, hD, h⟩ := hR
  set C : Set Ω := {x | B' x ∈ M ∧ ∀ j, X' (l j) x ∈ A j} with hC
  have hCm : MeasurableSet C := by
    have e : C = B' ⁻¹' M ∩ ⋂ j, X' (l j) ⁻¹' A j := by ext x; simp [hC]
    rw [e]
    exact (hB' hM).inter (MeasurableSet.iInter fun j => hX' _ (hA j))
  have hg : Measurable fun x => decide (x ∈ C) := measurable_to_bool (by
    have : (fun x => decide (x ∈ C)) ⁻¹' {true} = C := by ext x; simp
    rw [this]; exact hCm)
  obtain ⟨-, f, hf, hfe⟩ := N32_3Fin.recovers_std (std_self P) hG.1 hg.aemeasurable
    (D := {x | x ∈ D ∧ B x = B' x ∧ (∀ j, X j x = X' j x) ∧ (B' x ∈ M → ∀ j, ¬ E (B' x) i (l j))}) (by
      filter_upwards [hD, hB, ae_all_iff.2 hX, hE] with x a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩) (by
      rintro x ⟨a1, a2, a3, a4⟩ y ⟨b1, b2, b3, b4⟩ hxy
      obtain ⟨c1, c2⟩ := (h x a1).2 y b1 hxy
      have c3 : B' x = B' y := by rw [← a2, ← b2, c1]
      refine decide_eq_decide.2 ?_
      show (_ ∧ _) ↔ (_ ∧ _)
      rw [← c3]
      refine and_congr_right fun hx => forall_congr' fun j => ?_
      rw [← a3, ← b3, c2 (l j) (by rw [a2]; exact a4 hx j)])
  have hk := hG.2.2.2.2 (f ⁻¹' {true}) A₀ (hf (measurableSet_singleton _)) hA₀
  have hset : ζ ⁻¹' (f ⁻¹' {true}) =ᵐ[P] C := by
    filter_upwards [hfe] with x hx
    refine propext ?_
    show f (ζ x) = true ↔ x ∈ C
    rw [hx, decide_eq_true_iff]
  have e1 : P {x | x ∈ C ∧ X' i x ∈ A₀} = P {x | ζ x ∈ f ⁻¹' {true} ∧ X i x ∈ A₀} := by
    refine measure_congr ?_
    filter_upwards [hset, hX i] with x a1 a2
    refine propext ?_
    show (x ∈ C ∧ X' i x ∈ A₀) ↔ (ζ x ∈ f ⁻¹' {true} ∧ X i x ∈ A₀)
    rw [a2]
    exact and_congr_left fun _ => (iff_of_eq a1).symm
  refine e1.trans (hk.trans ((setLIntegral_congr hset).trans (setLIntegral_congr_fun_ae hCm ?_)))
  filter_upwards [hD, hB] with x a1 a2 _
  rw [(h x a1).1, a2]

/-- **The law on boxes.** -/
theorem box (hB' : Measurable B') (hX' : ∀ i, Measurable (X' i)) (hB : B =ᵐ[P] B') (hX : ∀ i, X i =ᵐ[P] X' i)
    (hs : ∀ i, Measurable (s i)) (hR : ∀ i, Rcd P B X s κ E i) :
    ∀ (n : ℕ) (l : Fin n → ℕ) (A : Fin n → Set Y), (∀ j, MeasurableSet (A j)) → ∀ M : Set T, MeasurableSet M →
      (∀ᵐ x ∂P, B' x ∈ M → ∀ i j, i ≠ j → ¬ E (B' x) (l i) (l j)) →
      P {x | B' x ∈ M ∧ ∀ j, X' (l j) x ∈ A j} = ∫⁻ t in M, ∏ j, κ (s (l j) t) (A j) ∂P.map B' := by
  have hm : ∀ (i : ℕ) (A : Set Y), Measurable fun t => κ (s i t) A := fun i A =>
    (measurable_from_top (f := fun a : Side => κ a A)).comp (hs i)
  intro n
  induction n with
  | zero =>
    intro l A _ M hM _
    simp [Measure.map_apply hB' hM, preimage]
  | succ n ih =>
    intro l A hA M hM hE
    let h : T → ℝ≥0∞ := fun t => ∏ j : Fin n, κ (s (l j.succ) t) (A j.succ)
    have hh : Measurable h := Finset.measurable_fun_prod _ fun j _ => hm _ _
    set C : Set Ω := {x | ∀ j : Fin n, X' (l j.succ) x ∈ A j.succ} with hC
    have hCm : MeasurableSet C := by
      have e : C = ⋂ j : Fin n, X' (l j.succ) ⁻¹' A j.succ := by ext x; simp [hC]
      rw [e]; exact MeasurableSet.iInter fun j => hX' _ (hA _)
    -- the rest of the list, as an equality of two measures
    have hν : ((P.restrict C).map B').restrict M = ((P.map B').restrict M).withDensity h := by
      ext N hN
      rw [Measure.restrict_apply hN, Measure.map_apply hB' (hN.inter hM), Measure.restrict_apply (hB' (hN.inter hM)),
        withDensity_apply _ hN, Measure.restrict_restrict hN]
      refine Eq.trans ?_ (ih (fun j => l j.succ) (fun j => A j.succ) (fun j => hA _) (N ∩ M) (hN.inter hM) ?_)
      · rfl
      · filter_upwards [hE] with x hx hxM i j hij
        exact hx hxM.2 _ _ fun e => hij (Fin.succ_injective _ e)
    have h1 := one_step (i := l 0) hB' hX' hB hX (hR _) (fun j : Fin n => l j.succ) hM (A := fun j => A j.succ) (fun j => hA _) (hA 0)
      (hE.mono fun x hx hxM j => hx hxM _ _ (Fin.succ_ne_zero j).symm)
    have e1 : {x | B' x ∈ M ∧ ∀ j, X' (l j) x ∈ A j} =
        {x | (B' x ∈ M ∧ ∀ j : Fin n, X' (l j.succ) x ∈ A j.succ) ∧ X' (l 0) x ∈ A 0} := by
      ext x
      simp only [mem_ofPred_eq, Fin.forall_fin_succ]
      tauto
    have e2 : ∫⁻ x in {x | B' x ∈ M ∧ ∀ j : Fin n, X' (l j.succ) x ∈ A j.succ}, κ (s (l 0) (B' x)) (A 0) ∂P =
        ∫⁻ t, κ (s (l 0) t) (A 0) ∂((P.restrict C).map B').restrict M := by
      rw [setLIntegral_map hM (hm _ _) hB', Measure.restrict_restrict (hB' hM)]
      rfl
    rw [e1, h1, e2, hν, lintegral_withDensity_eq_lintegral_mul _ hh (hm _ _)]
    refine lintegral_congr fun t => ?_
    rw [Fin.prod_univ_succ, mul_comm]
    rfl

/-- **The law on boxes under the conditional law.** -/
theorem fibre_box (hB' : Measurable B') (hX' : ∀ i, Measurable (X' i)) (hB : B =ᵐ[P] B') (hX : ∀ i, X i =ᵐ[P] X' i)
    (hs : ∀ i, Measurable (s i)) (hκ : ∀ a, IsProbabilityMeasure (κ a)) (hR : ∀ i, Rcd P B X s κ E i)
    {K : T → Measure Ω} (hK : Given P B' id K) (hKm : Measurable K) {n : ℕ} (l : Fin n → ℕ)
    {A : Fin n → Set Y} (hA : ∀ j, MeasurableSet (A j)) {G : Set T} (hG : MeasurableSet G)
    (hE : ∀ᵐ x ∂P, B' x ∈ G → ∀ i j, i ≠ j → ¬ E (B' x) (l i) (l j)) :
    ∀ᵐ t ∂P.map B', t ∈ G → K t {x | ∀ j, X' (l j) x ∈ A j} = ∏ j, κ (s (l j) t) (A j) := by
  have hCm : MeasurableSet {x | ∀ j, X' (l j) x ∈ A j} := by
    have e : {x | ∀ j, X' (l j) x ∈ A j} = ⋂ j, X' (l j) ⁻¹' A j := by ext x; simp
    rw [e]; exact MeasurableSet.iInter fun j => hX' _ (hA _)
  have m1 : Measurable fun t => K t {x | ∀ j, X' (l j) x ∈ A j} := (Measure.measurable_coe hCm).comp hKm
  have m2 : Measurable fun t => ∏ j, κ (s (l j) t) (A j) := Finset.measurable_fun_prod _ fun j _ =>
    (measurable_from_top (f := fun a : Side => κ a (A j))).comp (hs _)
  refine (ae_restrict_iff' hG).1 ?_
  refine (AEMeasurable.ae_eq_of_forall_setLIntegral_eq m2.aemeasurable m1.aemeasurable ?_ ?_ fun M hM _ => ?_).symm
  · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun t => ?_) (by simp))
    exact Finset.prod_le_one fun j _ => prob_le_one
  · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp))
    exact ae_restrict_of_ae (hK.2.2.2.1.mono fun t h => prob_le_one)
  · rw [Measure.restrict_restrict hM, ← box hB' hX' hB hX hs hR n l A hA (M ∩ G) (hM.inter hG) (hE.mono fun x h1 h2 => h1 h2.2),
      setLIntegral_map (hM.inter hG) m1 hB']
    exact hK.2.2.2.2 (M ∩ G) _ (hM.inter hG) hCm

end Prd

open Prd in
/-- **The conditional product.** -/
theorem kernStep : KernStep := by
  intro Ω T Y _ _ _ _ _ _ _ P _ B X s κ E hB hX hs hκ hE hR Q hQ
  have hBe := hB.ae_eq_mk
  have hXe := fun i => (hX i).ae_eq_mk
  set B' := hB.mk B with hB'
  set X' : ℕ → Ω → Y := fun i => (hX i).mk (X i) with hX'd
  have mB : Measurable B' := hB.measurable_mk
  have mX : ∀ i, Measurable (X' i) := fun i => (hX i).measurable_mk
  have hmap : P.map B = P.map B' := Measure.map_congr hBe
  let K : T → Measure Ω := condDistrib id B' P
  have mK : Measurable K := (condDistrib id B' P).measurable
  have pK : ∀ t, IsProbabilityMeasure (K t) := fun t => inferInstanceAs (IsProbabilityMeasure (condDistrib id B' P t))
  have hK' : Given P B' id K := N22_1Fin.given_condDistrib mB.aemeasurable aemeasurable_id
  have hK : Given P B id K := by
    refine ⟨hB, hK'.2.1, hmap ▸ hK'.2.2.1, hmap ▸ hK'.2.2.2.1, fun A C hA hC => ?_⟩
    have e0 : B ⁻¹' A =ᵐ[P] B' ⁻¹' A := hBe.mono fun x hx => by
      refine propext ?_
      show B x ∈ A ↔ B' x ∈ A
      rw [hx]
    have e1 : P {x | B x ∈ A ∧ id x ∈ C} = P {x | B' x ∈ A ∧ id x ∈ C} := measure_congr (hBe.mono fun x hx => by
      refine propext ?_
      show (B x ∈ A ∧ _) ↔ (B' x ∈ A ∧ _)
      rw [hx])
    rw [e1, hK'.2.2.2.2 A C hA hC, setLIntegral_congr e0]
    exact lintegral_congr_ae (ae_restrict_of_ae (hBe.mono fun x hx => by show K (B' x) C = K (B x) C; rw [hx]))
  refine ⟨K, hK, ?_⟩
  rw [hmap]
  -- a sure property is sure in almost every fibre
  have fib : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ t ∂P.map B', ∀ᵐ x ∂K t, q x := fun hq =>
    AeFactor.ae_map_of_ae mB (N27_1Fin.fibre_ae hK' hq)
  have hQ' : ∀ᵐ t ∂P.map B', ∀ᵐ x ∂K t, Q t x := by
    refine AeFactor.ae_map_of_ae mB (p := fun t => ∀ᵐ x ∂K t, Q t x) ?_
    have h1 := N27_1Fin.fibre_ae hK' (q := fun x => Q (B' x) x) (hQ.mp (hBe.mono fun x h h' => by rwa [h] at h'))
    have h2 : ∀ᵐ x ∂P, ∀ᵐ x' ∂K (B' x), B' x' = B' x := N27_1Fin.fibre_record (κ := condDistrib id B' P) mB.aemeasurable
      (N21_2Fin.givenL_of_given hK' (ae_of_all _ fun _ => rfl)) (std_self _)
    filter_upwards [h1, h2] with x a1 a2
    filter_upwards [a1, a2] with x' b1 b2
    rwa [b2] at b1
  choose M hM hME using hE
  obtain ⟨𝒞, hcount, hπ, huniv, hCm, hgen⟩ := N21_2Fin.exists_countable_pi Y
  have := hcount.to_subtype
  have hall : ∀ᵐ t ∂P.map B', ∀ (n : ℕ) (l : Fin n → ℕ) (A : Fin n → 𝒞), (∀ i j, i ≠ j → t ∉ M (l i) (l j)) →
      K t {x | ∀ j, X' (l j) x ∈ (A j : Set Y)} = ∏ j, κ (s (l j) t) (A j) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun l => ae_all_iff.2 fun A => ?_
    have hG : MeasurableSet {t | ∀ i j, i ≠ j → t ∉ M (l i) (l j)} := by
      have e : {t | ∀ i j, i ≠ j → t ∉ M (l i) (l j)} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (M (l i) (l j))ᶜ := by ext t; simp
      rw [e]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hM _ _).compl
    refine fibre_box mB mX hBe hXe hs hκ hR hK' mK l (fun j => hCm _ (A j).2) hG ?_
    filter_upwards [hBe, ae_all_iff.2 fun i => ae_all_iff.2 (hME i)] with x a1 a2 h i j hij h'
    rw [a1] at a2
    exact h i j hij ((a2 _ _).2 h')
  have hMt : ∀ᵐ t ∂P.map B', ∀ i j, t ∈ M i j ↔ E t i j := AeFactor.ae_map_of_ae mB (by
    filter_upwards [hBe, ae_all_iff.2 fun i => ae_all_iff.2 (hME i)] with x a1 a2
    rwa [a1] at a2)
  filter_upwards [hQ', hall, hMt, fib (ae_all_iff.2 hXe)] with t a1 a2 a3 a4
  have hXt : ∀ i, X i =ᵐ[K t] X' i := fun i => a4.mono fun x hx => hx i
  -- the joint law of an unrelated list
  have joint : ∀ (n : ℕ) (l : Fin n → ℕ), (∀ i j, i ≠ j → ¬ E t (l i) (l j)) →
      Measure.pi (fun j => κ (s (l j) t)) = (K t).map fun x j => X' (l j) x := fun n l hl => by
    refine Measure.pi_eq_generateFrom (C := fun _ => 𝒞) (fun _ => hgen.symm) (fun _ => hπ)
      (fun _ => ⟨fun _ => univ, fun _ => huniv, fun _ => measure_lt_top _ _, iUnion_const _⟩) fun A hA => ?_
    rw [Measure.map_apply (measurable_pi_iff.2 fun j => mX _) (MeasurableSet.univ_pi fun j => hCm _ (hA j)),
      ← a2 n l (fun j => ⟨A j, hA j⟩) fun i j hij h => hl i j hij ((a3 _ _).1 h)]
    refine congrArg (K t) (ext fun x => ?_)
    show (∀ j ∈ univ, X' (l j) x ∈ A j) ↔ ∀ j, X' (l j) x ∈ A j
    exact ⟨fun h j => h j (mem_univ j), fun h j _ => h j⟩
  have one : ∀ i, (K t).map (X' i) = κ (s i t) := fun i => by
    have h1 := joint 1 (fun _ => i) fun a b hab => absurd (Subsingleton.elim a b) hab
    have h2 := congrArg (Measure.map (Function.eval (0 : Fin 1))) h1
    rw [Measure.map_map (measurable_pi_apply _) (measurable_pi_iff.2 fun j => mX _),
      (measurePreserving_eval (fun _ : Fin 1 => κ (s i t)) 0).map_eq] at h2
    exact h2.symm
  refine ⟨a1, fun i => ⟨(mX i).aemeasurable.congr (hXt i).symm, (Measure.map_congr (hXt i)).trans (one i)⟩, fun n l hl => ?_⟩
  refine (iIndepFun_congr (g := fun j => X' (l j)) fun j => hXt (l j)).2 ?_
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j => (mX _).aemeasurable, ← joint n l hl]
  congr 1
  funext j
  exact (one _).symm

end IGBlueprint.Lib.N51_1Fin
