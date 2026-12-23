import IGBlueprint.Lib.N49_2FinTop
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N30_2FinA2
import IGBlueprint.Lib.N34_5FinAsmO

/-!
# Node 49.2: the clauses of the statement from the steps

`heights`, `word_ok`: the clauses about numbers. `rooted_of`: the clauses about the graph. `repaired`: the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (dense_visits)
open IGBlueprint.Lib.N49_1Fin (Cts Crd openH pt_inj ae_chart ae_chart2)

variable {K : ℝ} {s : Side}

/-! ### Numbers -/

theorem heights (hK : narrow K) : Side.left.rootHeight K = Side.right.rootHeight K ↔ K = 6 := by
  have h0 : 0 < K := by linarith [hK.1]
  have h1 : 0 < √K := Real.sqrt_pos.2 h0
  have h2 : √K * √K = K := Real.mul_self_sqrt h0.le
  have h3 : √(16 / K) = 4 / √K := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 * 4 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have h4 : period (dual K) = π / √K * (K - 4) := by
    show 2 * π * (2 / √(16 / K) - √(16 / K) / 2) = _
    rw [h3]
    field_simp
    rw [show √K ^ 2 = K by rw [sq, h2]]; ring
  show period (dual K) - π / √K = π / √K ↔ K = 6
  rw [h4]
  have h5 : 0 < π / √K := div_pos Real.pi_pos h1
  constructor
  · intro h
    have h6 : π / √K * (K - 6) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 h5.ne'
    · linarith
  · rintro rfl; ring

theorem word_ok (hK : narrow K) : (s.rootWord K).branching K ∧ (s.rootWord K).balance K = 0 := by
  obtain ⟨h1, h2⟩ := hK
  have ho : ∀ l r : ℝ, (Word.adjacent l r).ordered := fun l r => by
    have h0 : ∀ (a : ℝ) (i : Fin 1), (([(0,a)] : List (ℝ × ℝ)).get i).1 = 0 := fun a i => by fin_cases i; rfl
    exact ⟨fun i j _ => ((h0 l j).trans (h0 l i).symm).le, fun i => (h0 l i).le, fun i j _ => ((h0 r i).trans (h0 r j).symm).le,
      fun i => (h0 r i).ge⟩
  have hc : ∀ l r : ℝ, ∀ e : Side, ∀ x : ℝ, 0 ≤ x → (Word.adjacent l r).cum e x = e.select l r := fun l r e x hx => by
    cases e
    · show ∑ i : Fin 1, (if |(([(0,l)] : List (ℝ × ℝ)).get i).1| ≤ x then (([(0,l)] : List (ℝ × ℝ)).get i).2 else 0) = l
      rw [Fin.sum_univ_one]; simp [hx]
    · show ∑ i : Fin 1, (if |(([(0,r)] : List (ℝ × ℝ)).get i).1| ≤ x then (([(0,r)] : List (ℝ × ℝ)).get i).2 else 0) = r
      rw [Fin.sum_univ_one]; simp [hx]
  have ht : ∀ l r : ℝ, ∀ e : Side, (Word.adjacent l r).total e = e.select l r := fun l r e => by
    cases e
    · show ∑ i : Fin 1, (([(0,l)] : List (ℝ × ℝ)).get i).2 = l
      rw [Fin.sum_univ_one]; rfl
    · show ∑ i : Fin 1, (([(0,r)] : List (ℝ × ℝ)).get i).2 = r
      rw [Fin.sum_univ_one]; rfl
  cases s
  · refine ⟨⟨⟨ho _ _, fun e x hx => ?_⟩, fun e x hx => ?_⟩, ?_⟩
    · rw [show Side.left.rootWord K = Word.adjacent (K-6) 0 from rfl, hc _ _ e x hx]
      cases e
      · show -2 < K - 6; linarith
      · show (-2 : ℝ) < 0; norm_num
    · rw [show Side.left.rootWord K = Word.adjacent (K-6) 0 from rfl, hc _ _ e x hx]
      cases e
      · show K - 6 < K - 4; linarith
      · show 0 < K - 4; linarith
    · show K - 6 - (Word.adjacent (K-6) 0).total .left - (Word.adjacent (K-6) 0).total .right = 0
      rw [ht, ht]
      show K - 6 - (K - 6) - 0 = 0; ring
  · refine ⟨⟨⟨ho _ _, fun e x hx => ?_⟩, fun e x hx => ?_⟩, ?_⟩
    · rw [show Side.right.rootWord K = Word.adjacent 0 (K-6) from rfl, hc _ _ e x hx]
      cases e
      · show (-2 : ℝ) < 0; norm_num
      · show -2 < K - 6; linarith
    · rw [show Side.right.rootWord K = Word.adjacent 0 (K-6) from rfl, hc _ _ e x hx]
      cases e
      · show 0 < K - 4; linarith
      · show K - 6 < K - 4; linarith
    · show K - 6 - (Word.adjacent 0 (K-6)).total .left - (Word.adjacent 0 (K-6)).total .right = 0
      rw [ht, ht]
      show K - 6 - 0 - (K - 6) = 0; ring

/-! ### The change of the chart for almost every pair -/

theorem meas_bk (x : ℝ) : Measurable (bk x) := (measurable_id.sub_const _).inv.neg

/-- The rule in the chart at `x` as a measurable set. -/
def RS (K : ℝ) (s : Side) : Set ((ℂ × ℂ) × HField) :=
  {p | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RR K s p.1.1 p.2) ∧ RuleR K s p.1.1 p.1.2 p.2}

/-- **The rule does not depend on the chart, for almost every pair of points.** -/
theorem cov_ae (S : Steps) (hK : narrow K) (x : ℝ) : ∀ᵐ h ∂s.rootLaw K, ∀ᵐ p ∂HA.prod HA,
    (RuleR K s (bk x p.1) (bk x p.2) (rootSigned K x h) ↔ RuleR K s (bk 0 p.1) (bk 0 p.2) (rootSigned K 0 h)) := by
  have hl := (S.law K s hK).1
  have hp : IsProbabilityMeasure (s.rootLaw K) := by
    have h1 : IsProbabilityMeasure ((s.rootLaw K).map (rootSigned K x)) := by rw [(hl x).1.2]; exact prob_JR
    exact ⟨by rw [← h1.measure_univ, Measure.map_apply_of_aemeasurable (hl x).1.1 MeasurableSet.univ, preimage_univ]⟩
  set φ : ℝ → HField → HField := fun y => (hl y).1.1.mk _ with hφ
  have eφ : ∀ y, ∀ᵐ h ∂s.rootLaw K, rootSigned K y h = φ y h := fun y => (hl y).1.1.ae_eq_mk
  have mE : MeasurableSet (RS K s) := (S.rmeas K s hK).2
  have mP : ∀ y : ℝ, Measurable fun p : (ℂ × ℂ) × HField => ((bk y p.1.1, bk y p.1.2), φ y p.2) := fun y =>
    (((meas_bk y).comp measurable_fst.fst).prodMk ((meas_bk y).comp measurable_fst.snd)).prodMk ((hl y).1.1.measurable_mk.comp measurable_snd)
  set A : ℝ → Set ((ℂ × ℂ) × HField) := fun y => (fun p : (ℂ × ℂ) × HField => ((bk y p.1.1, bk y p.1.2), φ y p.2)) ⁻¹' RS K s with hA
  have mA : ∀ y, MeasurableSet (A y) := fun y => mP y mE
  set D : Set ((ℂ × ℂ) × HField) := {p | p.1 ∈ H ×ˢ H} ∩ (A x \ A 0 ∪ A 0 \ A x) with hD
  have mD : MeasurableSet D := (measurable_fst measHH).inter (((mA x).diff (mA 0)).union ((mA 0).diff (mA x)))
  have hc : ∀ y, ∀ v ∈ H, ∀ᵐ h ∂s.rootLaw K, Cts (RR K s (bk y v) (φ y h)) := fun y v hv => by
    have h1 : ∀ᵐ g ∂JR K s, Cts (RR K s (bk y v) g) := (S.fine K s hK _ (bk_mem hv y)).mono fun _ h => fineR_cts h
    rw [← (hl y).1.2] at h1
    filter_upwards [ae_of_ae_map (hl y).1.1 h1, eφ y] with h h2 h3
    rw [← h3]; exact h2
  have h1 := ae_swap (μ := HA.prod HA) (ν := s.rootLaw K) mD fun p => by
    by_cases hpH : p ∈ H ×ˢ H
    · filter_upwards [S.cov K s hK x p.1 hpH.1, eφ x, eφ 0, hc x _ hpH.1, hc 0 _ hpH.1] with h a b c d e hD'
      have h2 := a.1 _ hpH.2
      rw [b, c] at h2
      rcases hD'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h4 ⟨bk_mem hpH.1 0, bk_mem hpH.2 0, e, h2.1 h3.2.2.2⟩
      · exact h4 ⟨bk_mem hpH.1 x, bk_mem hpH.2 x, d, h2.2 h3.2.2.2⟩
    · exact ae_of_all _ fun h h' => hpH h'.1
  have hc' : ∀ y, ∀ᵐ h ∂s.rootLaw K, ∀ᵐ v ∂HA, Cts (RR K s (bk y v) (φ y h)) := fun y => by
    have h2 := cts_aeR (s := s) S.toRuleSteps hK
    rw [← (hl y).1.2] at h2
    filter_upwards [ae_of_ae_map (hl y).1.1 h2, eφ y] with h h3 h4
    rw [← h4]; exact ae_chart (mov_back y).crd h3
  filter_upwards [h1, hc' x, hc' 0, eφ x, eφ 0] with h a b c d e
  have h2 : ∀ᵐ p ∂HA.prod HA, p ∈ H ×ˢ H := by rw [HA2]; exact ae_restrict_mem measHH
  filter_upwards [a, h2, Measure.quasiMeasurePreserving_fst.ae b, Measure.quasiMeasurePreserving_fst.ae c] with p h3 h4 h5 h6
  rw [d, e]
  constructor
  · intro h7
    by_contra h8
    exact h3 ⟨h4, Or.inl ⟨⟨bk_mem h4.1 x, bk_mem h4.2 x, h5, h7⟩, fun h9 => h8 h9.2.2.2⟩⟩
  · intro h7
    by_contra h8
    exact h3 ⟨h4, Or.inr ⟨⟨bk_mem h4.1 0, bk_mem h4.2 0, h6, h7⟩, fun h9 => h8 h9.2.2.2⟩⟩

end IGBlueprint.Lib.N49_2Fin
