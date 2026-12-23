import IGBlueprint.Lib.N21_2FinLaw
import IGBlueprint.Lib.N21_2FinCut
import IGBlueprint.Lib.N21_2FinDecode

/-! # Node 21.2: reflecting a field in its conditional means

`Z` is the record and `μ n` are the conditional means on growing windows which exhaust the
punctured plane. The field reflected in the means has the law of the field (`refl_law`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

section CE

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]

theorem CE.unique' {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X} (hH : AEMeasurable H P)
    {f : Ω → ℂ} {g g' : X → ℂ} (hg : Measurable g) (hg' : Measurable g')
    (hb : ∀ᵐ x ∂P, ‖g (H x)‖ ≤ 1) (hb' : ∀ᵐ x ∂P, ‖g' (H x)‖ ≤ 1) (h : CE P H f g) (h' : CE P H f g') :
    ∀ᵐ x ∂P, g (H x) = g' (H x) := by
  let k : X → ℂ := fun x => if ‖g x‖ ≤ 1 then g x else 0
  have hk : Measurable k := Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const
  have hkg : ∀ᵐ x ∂P, g (H x) = k (H x) := hb.mono fun x hx => by
    show _ = if _ then _ else _
    rw [ite_eq_left hx]
  have h1 := CE.unique hH hk hg' (fun x => by
    show ‖if _ then _ else _‖ ≤ 1
    split_ifs with hx
    · exact hx
    · simp) hb' (h.congr_right hkg) h'
  filter_upwards [h1, hkg] with x h1 h2
  rw [h2, h1]

end CE

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem sum_test_apply {V : Window} {ι : Type} (s : Finset ι) (f : ι → Test V) (z : ℂ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- A test of the plane inside a window. -/
def toWin {V : Window} (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points V) : Test V :=
  ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, h⟩

theorem toWin_coe {V : Window} (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points V) :
    (toWin ψ h : ℂ → ℝ) = ψ := rfl

/-- A test of a window as a test of the plane. -/
def liftTest {V : Window} (φ : Test V) : PlaneTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ _ => trivial⟩

theorem liftTest_coe {V : Window} (φ : Test V) : (liftTest φ : ℂ → ℝ) = φ := rfl

theorem tsupport_liftTest {V : Window} (φ : Test V) : tsupport (liftTest φ : ℂ → ℝ) ⊆ points V := φ.tsupport_subset

theorem mass_liftTest {V : Window} (φ : Test V) : mass (liftTest φ) = mass φ := rfl

theorem mass_toWin {V : Window} (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points V) : mass (toWin ψ h) = mass ψ := rfl

/-- The part of mass zero of a test. -/
def zp (ψ : PlaneTest) : PlaneTest := ψ - mass ψ • refTest

theorem mass_zp (ψ : PlaneTest) : mass (zp ψ) = 0 := by
  unfold zp; rw [mass_sub_smul, mass_refTest, mul_one, sub_self]

theorem tsupport_zp {V : Window} {ψ : PlaneTest} (h : tsupport (ψ : ℂ → ℝ) ⊆ points V)
    (hr : tsupport (refTest : ℂ → ℝ) ⊆ points V) : tsupport (zp ψ : ℂ → ℝ) ⊆ points V := by
  have h1 : zp ψ = liftTest (toWin ψ h - mass ψ • toWin refTest hr) := DFunLike.ext _ _ fun _ => rfl
  rw [h1]; exact tsupport_liftTest _

/-- Conditional means of a field on growing windows. -/
structure MeanData {Z : Type} [MeasurableSpace Z] (r : ℝ) (Λ : Measure (Z × PlaneField)) (V : ℕ → Window)
    (μ : ∀ n, Z → Fld (V n)) (G : Z → (ℂ → ℝ) → ℝ) : Prop where
  prob : IsProbabilityMeasure Λ
  mono : ∀ m n, m ≤ n → V m ≤ V n
  ref : ∀ n, tsupport (refTest : ℂ → ℝ) ⊆ points (V n)
  rest : ∀ (φ : PlaneTest) (k : ℕ), ∃ n, tsupport ((φ - cutPart φ k : PlaneTest) : ℂ → ℝ) ⊆ points (V n)
  wp : ∀ φ : PlaneTest, mass φ = 0 → ∫ x, cis (x.2 φ) ∂Λ = charGaussian 0 (planeCov φ φ)
  meas : ∀ n, Measurable (μ n)
  gmeas : ∀ f, Measurable fun z => G z f
  gneg : ∀ z f, G z (-f) = G z f
  gnn : ∀ᵐ x ∂Λ, ∀ φ : PlaneTest, 0 ≤ G x.1 φ
  char : ∀ (n : ℕ) (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (V n)), resonant r ψ →
    CE Λ Prod.fst (fun x => cis (x.2 ψ)) fun z => charGaussian (μ n z (toWin ψ h)) (G z ψ)
  glim : ∀ᵐ x ∂Λ, ∀ φ : PlaneTest,
    Tendsto (fun k => G x.1 ((φ - cutPart φ k : PlaneTest) : ℂ → ℝ)) atTop (𝓝 (G x.1 φ))

theorem norm_charGaussian_le {m v : ℝ} (hv : 0 ≤ v) : ‖charGaussian m v‖ ≤ 1 := by
  rw [norm_charGaussian, Real.exp_le_one_iff]; linarith

theorem resonant_of_mass {W : Window} {r : ℝ} {φ : Test W} (h : mass φ = 0) : resonant r φ := ⟨0, by rw [h]; simp⟩

theorem measurable_cis_pair' (φ : PlaneTest) {Z : Type} [MeasurableSpace Z] :
    Measurable fun x : Z × PlaneField => cis (x.2 φ) :=
  N21_2FinK.measurable_test measurable_snd φ

namespace MeanData

variable {Z : Type} [MeasurableSpace Z] {r : ℝ} {Λ : Measure (Z × PlaneField)} {V : ℕ → Window}
  {μ : ∀ n, Z → Fld (V n)} {G : Z → (ℂ → ℝ) → ℝ} (D : MeanData r Λ V μ G)
include D

theorem measurable_char (n : ℕ) (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (V n)) :
    Measurable fun z => charGaussian (μ n z (toWin ψ h)) (G z ψ) :=
  N21_2FinK.continuous_charGaussian.measurable.comp
    (((LQGMetric.measurable_distOn_apply _).comp (D.meas n)).prodMk (D.gmeas ψ))

theorem consist {m n : ℕ} {ψ : PlaneTest} (hm : tsupport (ψ : ℂ → ℝ) ⊆ points (V m))
    (hn : tsupport (ψ : ℂ → ℝ) ⊆ points (V n)) (hψ : resonant r ψ) :
    ∀ᵐ x ∂Λ, cis (μ m x.1 (toWin ψ hm)) = cis (μ n x.1 (toWin ψ hn)) := by
  have := D.prob
  have h := CE.unique' (P := Λ) (H := Prod.fst) measurable_fst.aemeasurable (D.measurable_char m ψ hm)
    (D.measurable_char n ψ hn) (D.gnn.mono fun x hx => norm_charGaussian_le (hx ψ))
    (D.gnn.mono fun x hx => norm_charGaussian_le (hx ψ)) (D.char m ψ hm hψ) (D.char n ψ hn hψ)
  exact h.mono fun x hx => charGaussian_inj hx

theorem consist0 {m n : ℕ} {ψ : PlaneTest} (hm : tsupport (ψ : ℂ → ℝ) ⊆ points (V m))
    (hn : tsupport (ψ : ℂ → ℝ) ⊆ points (V n)) (hψ : mass ψ = 0) :
    ∀ᵐ x ∂Λ, μ m x.1 (toWin ψ hm) = μ n x.1 (toWin ψ hn) := by
  have hs : ∀ (N : ℕ) {k : ℕ}, tsupport (ψ : ℂ → ℝ) ⊆ points (V k) →
      tsupport ((((N : ℝ) + 1)⁻¹ • ψ : PlaneTest) : ℂ → ℝ) ⊆ points (V k) := fun N k hk => by
    have h1 : ((N : ℝ) + 1)⁻¹ • ψ = liftTest (((N : ℝ) + 1)⁻¹ • toWin ψ hk) := DFunLike.ext _ _ fun _ => rfl
    rw [h1]; exact tsupport_liftTest _
  have h : ∀ᵐ x ∂Λ, ∀ N : ℕ, cis (μ m x.1 (toWin (((N : ℝ) + 1)⁻¹ • ψ) (hs N hm))) =
      cis (μ n x.1 (toWin (((N : ℝ) + 1)⁻¹ • ψ) (hs N hn))) := ae_all_iff.2 fun N =>
    D.consist (hs N hm) (hs N hn) (resonant_of_mass (by
      have h0 : mass (((N : ℝ) + 1)⁻¹ • ψ) = ((N : ℝ) + 1)⁻¹ * mass ψ := integral_const_mul _ _
      rw [h0, hψ, mul_zero]))
  filter_upwards [h] with x hx
  refine cis_ratio fun N => ?_
  have e : ∀ {k : ℕ} (hk : tsupport (ψ : ℂ → ℝ) ⊆ points (V k)),
      μ k x.1 (toWin (((N : ℝ) + 1)⁻¹ • ψ) (hs N hk)) = ((N : ℝ) + 1)⁻¹ * μ k x.1 (toWin ψ hk) := fun {k} hk => by
    rw [← smul_eq_mul, ← map_smul]; rfl
  rw [← e hm, ← e hn]
  exact hx N

/-- **The field reflected in its conditional means has the law of the field.** -/
theorem refl_law {ι : Type} (d : ι → PlaneTest) (hd0 : ∀ i, mass (d i) = 0) (N : ι → ℕ)
    (hd : ∀ i, tsupport (d i : ℂ → ℝ) ⊆ points (V (N i))) :
    Λ.map (fun x i => 2 * μ (N i) x.1 (toWin (d i) (hd i)) - x.2 (d i)) = Λ.map (fun x i => x.2 (d i)) := by
  have := D.prob
  have hm1 : Measurable fun (x : Z × PlaneField) i => 2 * μ (N i) x.1 (toWin (d i) (hd i)) - x.2 (d i) :=
    Measurable.of_eval fun i => ((((LQGMetric.measurable_distOn_apply _).comp (D.meas _)).comp measurable_fst).const_mul 2).sub
      ((LQGMetric.measurable_distOn_apply (d i)).comp measurable_snd)
  have hm2 : Measurable fun (x : Z × PlaneField) i => x.2 (d i) :=
    Measurable.of_eval fun i => (LQGMetric.measurable_distOn_apply (d i)).comp measurable_snd
  have := (Measure.isProbabilityMeasure_map_iff (μ := Λ) hm1.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := Λ) hm2.aemeasurable).2 inferInstance
  refine pi_law fun J u => ?_
  have hF : Measurable fun x : ι → ℝ => cis (∑ j : J, u j * x j) :=
    N21_2.continuous_cis.measurable.comp (Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (measurable_pi_apply (j : ι)))
  rw [integral_map hm1.aemeasurable hF.aestronglyMeasurable, integral_map hm2.aemeasurable hF.aestronglyMeasurable]
  set K : ℕ := J.sup N with hK
  have hdK : ∀ j : J, tsupport (d j : ℂ → ℝ) ⊆ points (V K) := fun j =>
    (hd j).trans (show points (V (N j)) ⊆ points (V K) from D.mono _ _ (Finset.le_sup (f := N) j.2))
  let E' : Test (V K) := ∑ j : J, u j • toWin (d j) (hdK j)
  let E : PlaneTest := liftTest E'
  have hE : E = ∑ j : J, u j • d j := DFunLike.ext _ _ fun z => by
    show E' z = _
    simp only [E', sum_test_apply]
    rfl
  have hEs : tsupport (E : ℂ → ℝ) ⊆ points (V K) := tsupport_liftTest E'
  have hE0 : mass E = 0 := by
    have h1 : mass E = ∑ j : J, u j * mass (d j) := by
      unfold mass
      rw [hE]
      simp only [sum_test_apply]
      rw [integral_finsetSum _ fun j _ => (test_integrable (u j • d j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact integral_const_mul _ _
    rw [h1]; simp [hd0]
  have hnE : tsupport ((-E : PlaneTest) : ℂ → ℝ) ⊆ points (V K) := by
    have h1 : -E = liftTest (-E') := DFunLike.ext _ _ fun _ => rfl
    rw [h1]; exact tsupport_liftTest _
  have hnE0 : mass (-E) = 0 := by
    have h1 : mass (-E) = -mass E := integral_neg _
    rw [h1, hE0, neg_zero]
  have hG : ∀ z, G z ((-E : PlaneTest) : ℂ → ℝ) = G z E := fun z => D.gneg z E
  have hμE : ∀ z, μ K z (toWin E hEs) = ∑ j : J, u j * μ K z (toWin (d j) (hdK j)) := fun z => by
    have h1 : toWin E hEs = E' := rfl
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have hμn : ∀ z, μ K z (toWin (-E) hnE) = -μ K z (toWin E hEs) := fun z => by rw [← map_neg]; rfl
  have hcons : ∀ᵐ x ∂Λ, ∀ j : J, μ (N j) x.1 (toWin (d j) (hd j)) = μ K x.1 (toWin (d j) (hdK j)) :=
    ae_all_iff.2 fun j => D.consist0 (hd j) (hdK j) (hd0 j)
  have hcm : Measurable fun z => cis (2 * μ K z (toWin E hEs)) :=
    N21_2.continuous_cis.measurable.comp (((LQGMetric.measurable_distOn_apply _).comp (D.meas K)).const_mul 2)
  have hint : ∀ ψ : PlaneTest, Integrable (fun x : Z × PlaneField => cis (x.2 ψ)) Λ := fun ψ =>
    Integrable.of_bound (measurable_cis_pair' ψ).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (norm_cis _).le)
  have hgi : ∀ (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (V K)),
      Integrable (fun x : Z × PlaneField => charGaussian (μ K x.1 (toWin ψ h)) (G x.1 ψ)) Λ := fun ψ h =>
    Integrable.of_bound ((D.measurable_char K ψ h).comp measurable_fst).aestronglyMeasurable 1
      (D.gnn.mono fun x hx => norm_charGaussian_le (hx ψ))
  have h1 := CE.mul (H := Prod.fst) measurable_fst.aemeasurable (hint (-E)) (D.measurable_char K (-E) hnE) (hgi _ _)
    (D.char K (-E) hnE (resonant_of_mass hnE0)) hcm fun z => (norm_cis _).le
  have h2 := D.char K E hEs (resonant_of_mass hE0) univ MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at h2
  calc ∫ x, cis (∑ j : J, u j * (2 * μ (N j) x.1 (toWin (d j) (hd j)) - x.2 (d j))) ∂Λ
      = ∫ x, cis (2 * μ K x.1 (toWin E hEs)) * cis (x.2 (-E)) ∂Λ := by
        refine integral_congr_ae ?_
        filter_upwards [hcons] with x hx
        have e1 : x.2 E = ∑ j : J, u j * x.2 (d j) := by
          rw [hE, map_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        rw [← N21_2.cis_add, map_neg, e1, hμE, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hx j]; ring
    _ = ∫ x, cis (2 * μ K x.1 (toWin E hEs)) * charGaussian (μ K x.1 (toWin (-E) hnE)) (G x.1 ((-E : PlaneTest) : ℂ → ℝ)) ∂Λ := h1
    _ = ∫ x, charGaussian (μ K x.1 (toWin E hEs)) (G x.1 E) ∂Λ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show _ * _ = _
        rw [hG, cis_charGaussian, hμn]
        congr 1; ring
    _ = ∫ x, cis (∑ j : J, u j * x.2 (d j)) ∂Λ := by
        rw [← h2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show cis (x.2 E) = _
        rw [hE, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

end MeanData

end IGBlueprint.Lib.N21_2Fin
