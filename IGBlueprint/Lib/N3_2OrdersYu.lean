import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.ExtYuFull

/-! The unweighted rectangle identities which rest on Yu's Proposition 2.1 (`ExtYu.prop_2_1`). They are apart from
`N3_2Orders` because the proof of that proposition uses the other lemmas of `N3_2Orders`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint YuWays

/-- The two orders, Yu Proposition 2.1 at zero powers. -/
theorem rectangle {k ρ : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hl : w.left.Pairwise (fun a b => b.1 < a.1)) (hr : w.right.Pairwise (fun a b => a.1 < b.1))
    (hρ : -2 < ρ) (ht : (tildeWord w ρ).legal)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k (tildeWord w ρ) .right ρ c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left ρ y A ∂chordal k (tildeWord w ρ) := by
  obtain ⟨h₁,h₂⟩ := ExtYu.prop_2_1 k ρ hk w hw.1 hl hr (fun _ => 0) (fun _ => 0)
    hρ hw.2 ht.2 A B hA hB
  simpa [firstWay,secondWay,zero_factor] using h₁.trans h₂.symm

theorem two_sampling_orders {k d : ℝ} (hk : flowing k) (hd : 0 < d) {w v : Word}
    (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    (hl : w.left.Pairwise (fun a b => b.1 < a.1)) (hr : w.right.Pairwise (fun a b => a.1 < b.1))
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let b := d / lam k - 2
    (∫⁻ c in A, holderDraw k (tildeWord w b) .right b c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left b y A ∂chordal k v := by
  obtain ⟨ht,he⟩ := same_shift hk.1 hw.1 hv h
  rw [← he]
  exact rectangle hk hw hl hr (N5_3.sep_weight_gt hk.1 hd) ht hA hB

theorem adjacent_rectangle {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k (tildeWord (Word.adjacent a (b+2)) b) .right b c B
      ∂adjLaw k a (b+2)) =
      ∫⁻ y in B, holderDraw k (Word.adjacent a (b+2)) .left b y A ∂adjLaw k (a+b+2) 0 := by
  have h : (Word.adjacent a (b+2)).legal := by
    refine ⟨ordered_adj _ _,fun s r hr => ?_⟩
    rw [cum_adjacent_side _ _ _ hr]
    cases s <;> simp [Side.select] <;> linarith
  obtain ⟨ht,he⟩ := shifted_adjacent hk.1 ha hb
  rw [← he]
  exact rectangle hk h (by simp [Word.adjacent]) (by simp [Word.adjacent]) hb ht hA hB

end IGBlueprint.Lib.N3_2
