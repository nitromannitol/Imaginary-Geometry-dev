import IGBlueprint.Lib.N63_7FinDefs
import IGBlueprint.Lib.N57_1FinLaw
import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N47_2FinPieRay
import IGBlueprint.Lib.N42_1FinSkel
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N28_2P9Bnk

/-!
# Node 63.7: the outward data of the root words

`outer_value`: the outward data of a root word are constant off `0`. `root_range`: the root words are in the range of 63.6.
`out_signed`: the outward field of the signed field is a translate of the rooted field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N9_5Fin (J_bij arg_J)
open IGBlueprint.Lib.N7_1F (J)

variable {K : ℝ} {s : Side}

theorem pos_of (hK : narrow K) : 0 < K := by linarith [hK.1]

theorem flow_of (hK : narrow K) : flowing (dual K) := N56_9Fin.flowing_dual hK.1

theorem breaks_root (s : Side) (K : ℝ) : (s.rootWord K).breaks = {0} := by
  cases s <;> simp [Word.breaks, Side.rootWord, Side.select, Word.adjacent]

/-- The outward data have the only change `0`. -/
theorem outer_changes (s : Side) (K : ℝ) : ((s.rootWord K).outerSteps K).changes = {0} := by
  show insert 0 (Finset.image (fun x => -x⁻¹) (s.rootWord K).breaks) = {0}
  rw [breaks_root]; simp

/-- **The outward data of a root word are constant** off `0`. -/
theorem outer_value (hK : narrow K) (s : Side) {x : ℝ} (hx : x ≠ 0) :
    ((s.rootWord K).outerSteps K).value x = s.rootHeight K - π * chi (dual K) := by
  have hK0 := pos_of hK
  have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
  have h3 : period (dual K) = 2 * (π * chi (dual K)) := by unfold period; ring
  show -(s.rootWord K).heights K (-x⁻¹) + (if x < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) = _
  have e : ∀ l r y : ℝ, (Word.adjacent l r).heights K y = if y < 0 then -lam K * (1 + l) else lam K * (1 + r) := fun l r y =>
    N6_3Nest.adj_heights K l r y
  unfold crit at h2
  unfold Side.rootHeight Side.rootWord
  rw [h3]
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : ¬ -x⁻¹ < 0 := by have := inv_neg''.2 h; linarith
    cases s
    · show -(Word.adjacent (K-6) 0).heights K (-x⁻¹) + _ = (2 * (π * chi (dual K)) - lam K) - _
      rw [e, ite_eq_right h1, ite_eq_left h]; ring
    · show -(Word.adjacent 0 (K-6)).heights K (-x⁻¹) + _ = lam K - _
      rw [e, ite_eq_right h1, ite_eq_left h]; linear_combination 2 * h2
  · have h1 : -x⁻¹ < 0 := by have := inv_pos.2 h; linarith
    cases s
    · show -(Word.adjacent (K-6) 0).heights K (-x⁻¹) + _ = (2 * (π * chi (dual K)) - lam K) - _
      rw [e, ite_eq_left h1, ite_eq_right (not_lt.2 h.le)]; linear_combination (-2) * h2
    · show -(Word.adjacent 0 (K-6)).heights K (-x⁻¹) + _ = lam K - _
      rw [e, ite_eq_left h1, ite_eq_right (not_lt.2 h.le)]; ring

theorem adj_cum (l r : ℝ) (e : Side) {x : ℝ} (hx : 0 ≤ x) : (Word.adjacent l r).cum e x = e.select l r := by
  cases e
  · show ∑ i : Fin 1, (if |(([(0,l)] : List (ℝ × ℝ)).get i).1| ≤ x then (([(0,l)] : List (ℝ × ℝ)).get i).2 else 0) = l
    rw [Fin.sum_univ_one]; simp [hx]
  · show ∑ i : Fin 1, (if |(([(0,r)] : List (ℝ × ℝ)).get i).1| ≤ x then (([(0,r)] : List (ℝ × ℝ)).get i).2 else 0) = r
    rw [Fin.sum_univ_one]; simp [hx]

/-- **The root words are in the range.** -/
theorem root_range (hK : narrow K) (s : Side) : (s.rootWord K).returnRange K := by
  obtain ⟨h1, h2⟩ := hK
  refine ⟨(N49_2Fin.word_ok ⟨h1, h2⟩).1.1, fun e t ht => ?_⟩
  have : (s.rootWord K).cum e t = 0 ∨ (s.rootWord K).cum e t = K - 6 := by
    cases s <;> cases e
    · exact Or.inr (adj_cum (K-6) 0 .left ht)
    · exact Or.inl (adj_cum (K-6) 0 .right ht)
    · exact Or.inl (adj_cum 0 (K-6) .left ht)
    · exact Or.inr (adj_cum 0 (K-6) .right ht)
  unfold crit avoid
  rcases this with h | h <;> rw [h] <;> constructor <;> linarith

/-- **The outward field of the signed field.** -/
theorem out_signed (K : ℝ) (h : HField) : centeredOut (dual K) (rootSigned K 0 h) = shift h (-(π * chi (dual K))) := by
  have hJ : N42_1Fin.Conf J := ⟨J_bij.1, J_bij.2.injOn, J_bij.2.mapsTo⟩
  have harg : ContinuousOn Complex.arg H := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt
  have c1 : ContinuousOn (fun z : ℂ => 2 * chi (dual K) * z.arg - period (dual K)) H := (continuousOn_const.mul harg).sub continuousOn_const
  have c2 : ContinuousOn (fun z : ℂ => chi (dual K) * (2 * z.arg - π)) H :=
    continuousOn_const.mul ((continuousOn_const.mul harg).sub continuousOn_const)
  have e1 : -rootSigned K 0 h = pullAdd hWin J (fun z => 2 * chi (dual K) * z.arg - period (dual K)) h := by
    show - -(pullAdd hWin (fun z => ((0:ℝ) : ℂ) - z⁻¹) _ h) = _
    rw [neg_neg]
    exact N42_1Fin.pullAdd_congr (fun z _ => by show ((0:ℝ):ℂ) - z⁻¹ = -z⁻¹; simp) (fun z _ => rfl) h
  show pullAdd hWin J _ (-rootSigned K 0 h) = _
  rw [e1, hJ.pullAdd_comp hJ c1 c2]
  refine (N42_1Fin.pullAdd_congr (g := fun z => z) (b := fun _ => -(π * chi (dual K))) (fun z hz => ?_) (fun z hz => ?_) h).trans ?_
  · show -(-z⁻¹)⁻¹ = z
    rw [inv_neg, inv_inv, neg_neg]
  · show 2 * chi (dual K) * (J z).arg - period (dual K) + chi (dual K) * (2 * z.arg - π) = _
    rw [arg_J hz]; unfold period; ring
  · rw [← N27_5Fin.add_regular le_rfl continuousOn_const, N28_2Fin.restrict_self]; rfl

end IGBlueprint.Lib.N63_7Fin
