import IGBlueprint.Lib.N3_2Cancel
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.External.Zhan

/-! Two applications of cancellation, in opposite directions. Only the
positive one-sided starting laws use Zhan's one-force reversal theorem. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

theorem star_one {k r : ℝ} (hk : flowing k) (hr : 0 ≤ r) (s : Side) :
    let P := adjLaw k (s.select r 0) (s.select 0 r)
    P.map starPath = P := by
  have ho : (Word.one s 0 r).ordered := by
    rw [N7_1K.ordered_iff]
    cases s <;> simp [Word.one,Side.select]
  have he : adjLaw k (s.select r 0) (s.select 0 r) = chordal k (Word.one s 0 r) := by
    apply N14_1.chordal_eq_of_cum hk.1 (ordered_adj _ _) ho
    intro t x hx
    rw [cum_adjacent_side _ _ _ hx]
    symm
    cases t <;> cases s
    · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then r else 0) = r
      simp [hx]
    · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then r else 0) = r
      simp [hx]
  dsimp only
  rw [he,star_map]
  exact External.Zhan.reversal_one_force k r hk.1 hk.2 (by linarith [hk.2]) s

theorem star_of_branch {P Q M : Measure Curve} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : P.map starPath = P) (hq : Q.map starPath = Q)
    {B : Curve × Curve → Curve} (hb : Measurable B) (hl : (P.prod Q).map B = M)
    (he : ∀ᵐ x ∂P.prod Q, starPath (B x) = B (Prod.map starPath starPath x)) :
    M.map starPath = M := by
  have hh : (P.prod Q).map (Prod.map starPath starPath) = P.prod Q := by
    rw [← Measure.map_prod_map P Q measurable_starPath measurable_starPath,hp,hq]
  calc
    M.map starPath = (P.prod Q).map (starPath ∘ B) := by
      rw [← hl,Measure.map_map measurable_starPath hb]
    _ = (P.prod Q).map (B ∘ Prod.map starPath starPath) := Measure.map_congr he
    _ = M := by
      rw [← Measure.map_map hb (measurable_starPath.prodMap measurable_starPath),hh,hl]

/-- The positive one-force reversal input for the cancellation argument. -/
def PositiveOneForceStar (k : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ s : Side,
    (adjLaw k (s.select r 0) (s.select 0 r)).map starPath =
      adjLaw k (s.select r 0) (s.select 0 r)

theorem star_one_general_of {k b : ℝ} (hk : flowing k) (hb : -2 < b)
    (hOne : PositiveOneForceStar k)
    (W : Factorization (adjLaw k 0 (b+2)) (adjLaw k b 0) (adjLaw k (0+b+2) 0)) :
    (adjLaw k b 0).map starPath = adjLaw k b 0 := by
  haveI : IsProbabilityMeasure (adjLaw k 0 (b+2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (adjLaw k b 0) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hp : (adjLaw k 0 (b+2)).map starPath = adjLaw k 0 (b+2) :=
    hOne (b+2) (by linarith) .right
  have hr : (adjLaw k (0+b+2) 0).map starPath = adjLaw k (0+b+2) 0 :=
    hOne (0+b+2) (by linarith) .left
  exact (W.cancel_inputs hr).1 hp

theorem star_one_general {k b : ℝ} (hk : flowing k) (hb : -2 < b)
    (W : Factorization (adjLaw k 0 (b+2)) (adjLaw k b 0) (adjLaw k (0+b+2) 0)) :
    (adjLaw k b 0).map starPath = adjLaw k b 0 :=
  star_one_general_of hk hb (fun r hr s => star_one hk hr s) W

/-- First choose the separator, then vary the left margin. The input to
the last step reads only the single normalized branch at the mark minus one. -/
theorem star_general_of {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    (hOne : PositiveOneForceStar k)
    (hW : ∀ l r : ℝ, -2 < l → -2 < r →
      Nonempty (Factorization (adjLaw k l (r+2)) (adjLaw k r 0) (adjLaw k (l+r+2) 0)))
    {B : Curve × Curve → Curve} (hB : Measurable B)
    (hM : ((adjLaw k a (b+2)).prod (adjLaw k b 0)).map B = adjLaw k a b)
    (hE : ∀ᵐ x ∂(adjLaw k a (b+2)).prod (adjLaw k b 0),
      starPath (B x) = B (Prod.map starPath starPath x)) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b := by
  haveI : IsProbabilityMeasure (adjLaw k a (b+2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (adjLaw k b 0) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have h (r : ℝ) (hr : -2 < r) : (adjLaw k r 0).map starPath = adjLaw k r 0 :=
    star_one_general_of hk hr hOne (hW 0 r (by norm_num) hr).some
  have hq := h b hb
  have hp := ((hW a b ha hb).some.cancel_inputs (h _ (by linarith))).2 hq
  rw [← star_map]
  exact star_of_branch hp hq hB hM hE

theorem star_general {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    (hW : ∀ l r : ℝ, -2 < l → -2 < r →
      Nonempty (Factorization (adjLaw k l (r+2)) (adjLaw k r 0) (adjLaw k (l+r+2) 0)))
    {B : Curve × Curve → Curve} (hB : Measurable B)
    (hM : ((adjLaw k a (b+2)).prod (adjLaw k b 0)).map B = adjLaw k a b)
    (hE : ∀ᵐ x ∂(adjLaw k a (b+2)).prod (adjLaw k b 0),
      starPath (B x) = B (Prod.map starPath starPath x)) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b :=
  star_general_of hk ha hb (fun r hr s => star_one hk hr s) hW hB hM hE

end IGBlueprint.Lib.N3_2
