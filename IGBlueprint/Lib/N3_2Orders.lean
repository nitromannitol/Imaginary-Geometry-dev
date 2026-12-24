import IGBlueprint.Derivatives
import IGBlueprint.Lib.YuWays
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N5_3

/-! Tools for the unweighted rectangle identities of `N3_2OrdersYu`. No existence of the conditional holder laws or measurability
of their epsilon representatives is inferred from a rectangle identity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint YuWays

theorem zero_factor (l : Marks) (D : ℝ → ℝ) : yuFactor l (fun _ => 0) D = 1 := by
  simp [yuFactor]

theorem cum_add_root (w : Word) (b : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (tildeWord w b).cum s r = s.select (b+2) (-b-2) + w.cum s r := by
  have e (v : Word) : v.cum s r =
      ((v.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum :=
    Fin.sum_univ_fun_getElem (v.atSide s) (fun m => if |m.1| ≤ r then m.2 else 0)
  rw [e,e]
  cases s <;> simp [tildeWord,Word.atSide,Side.select,hr]

theorem ordered_add_root {w : Word} (hw : w.ordered) (b : ℝ) : (tildeWord w b).ordered := by
  obtain ⟨⟨hl,hL⟩,⟨hr,hR⟩⟩ := N7_1K.ordered_iff w |>.mp hw
  rw [N7_1K.ordered_iff]
  simp [tildeWord,List.pairwise_cons,hl,hL,hr,hR]
  exact ⟨fun a b h => hL (a,b) h,fun a b h => hR (a,b) h⟩

theorem same_shift {k d : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.legal)
    (h : DiffBy k d w v) :
    let b := d / lam k - 2
    (tildeWord w b).legal ∧ chordal k (tildeWord w b) = chordal k v := by
  intro b
  have he : ∀ s r, 0 ≤ r → (tildeWord w b).cum s r = v.cum s r := by
    intro s r hr
    rw [cum_add_root _ _ _ hr]
    obtain ⟨hR,hL⟩ := N5_3.cum_of_diffBy hk hw hv.1 h hr
    cases s <;> simp [Side.select,b,hR,hL] <;> ring
  have ho := ordered_add_root hw b
  exact ⟨⟨ho,fun s r hr => (he s r hr).symm ▸ hv.2 s r hr⟩,
    N14_1.chordal_eq_of_cum hk ho hv.1 he⟩

theorem cum_adjacent_side (a b : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (Word.adjacent a b).cum s r = s.select a b := by
  cases s
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ r then a else 0) = a
    simp [hr]
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ r then b else 0) = b
    simp [hr]

theorem shifted_adjacent {k a b : ℝ} (hk : 0 < k) (ha : -2 < a) (hb : -2 < b) :
    let w := tildeWord (Word.adjacent a (b+2)) b
    w.legal ∧ chordal k w = adjLaw k (a+b+2) 0 := by
  intro w
  have ho := ordered_add_root (ordered_adj a (b+2)) b
  have he : ∀ s r, 0 ≤ r → w.cum s r = (Word.adjacent (a+b+2) 0).cum s r := by
    intro s r hr
    dsimp only [w]
    rw [cum_add_root _ _ _ hr,cum_adjacent_side _ _ _ hr,cum_adjacent_side _ _ _ hr]
    cases s <;> simp [Side.select] <;> ring
  refine ⟨⟨ho,?_⟩,N14_1.chordal_eq_of_cum hk ho (ordered_adj _ _) he⟩
  intro s r hr
  rw [he _ _ hr,cum_adjacent_side _ _ _ hr]
  cases s <;> simp [Side.select] <;> linarith

/-- The rectangle identity needed for the two adjacent sampling orders. -/
def AdjacentRectangle (k a b : ℝ) : Prop :=
    ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
    (∫⁻ c in A, holderDraw k (tildeWord (Word.adjacent a (b+2)) b) .right b c B
      ∂adjLaw k a (b+2)) =
      ∫⁻ y in B, holderDraw k (Word.adjacent a (b+2)) .left b y A ∂adjLaw k (a+b+2) 0

end IGBlueprint.Lib.N3_2
