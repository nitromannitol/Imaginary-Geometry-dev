import IGBlueprint.Lib.N6_1Setup
import IGBlueprint.Derivatives

/-!
# Node 6.1, item 3: the assembly

`n6_1_of_distortion`: the statement of node 6.1 under the distortion bound of item 2 (the only
remaining hypothesis). The energy `4 K m² δ² / q` of `girsanovSetup` is at most `K' δ²` for
limited words, since the total mass of two words with at most `n` marks of weight at most `B` is at
most `2 n B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N6_1

open IGBlueprint

theorem absMass_le {l : Marks} {B : ℝ} (hB : ∀ m ∈ l, |m.2| ≤ B) :
    absMass l ≤ l.length * B := by
  unfold absMass
  calc ∑ i : Fin l.length, |(l.get i).2| ≤ ∑ _i : Fin l.length, B :=
        Finset.sum_le_sum fun i _ => hB _ (List.get_mem l i)
    _ = l.length * B := by simp

theorem absMass_side {w : Word} {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hw : w.limited n B) :
    absMass w.left + absMass w.right ≤ n * B := by
  have hL : ∀ m ∈ w.left, |m.2| ≤ B := fun m hm => hw.2 .left m (by simpa [Word.atSide,
    Side.select] using hm)
  have hR : ∀ m ∈ w.right, |m.2| ≤ B := fun m hm => hw.2 .right m (by simpa [Word.atSide,
    Side.select] using hm)
  calc absMass w.left + absMass w.right ≤ w.left.length * B + w.right.length * B :=
        add_le_add (absMass_le hL) (absMass_le hR)
    _ = ((w.left.length + w.right.length : ℕ) : ℝ) * B := by push_cast; ring
    _ ≤ n * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hw.1) hB

theorem massTot_nonneg (w v : Word) : 0 ≤ massTot w v := by
  unfold massTot
  have := absMass_nonneg w.left; have := absMass_nonneg w.right
  have := absMass_nonneg v.left; have := absMass_nonneg v.right
  linarith

theorem massTot_le {w v : Word} {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hw : w.limited n B)
    (hv : v.limited n B) : massTot w v ≤ 2 * n * B := by
  have h1 := absMass_side hB hw
  have h2 := absMass_side hB hv
  unfold massTot
  linarith

/-- **Node 6.1 under the distortion bound (item 2).** -/
theorem n6_1_of_distortion (q : ℝ) (hq : 0 < q) {K : ℝ} (hK : Distortion K) :
    (∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped q w) (L.stopped q v)) ∧
    ∀ (n : ℕ) (B : ℝ), 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ → w.limited n B → v.limited n B →
        tv (L.stopped q w) (L.stopped q v) ≤ C*δ := by
  have hK0 := distortion_nonneg hK
  refine n6_1_of_setup q (fun _ w v δ => 4 * K * massTot w v ^ 2 * δ ^ 2 / q)
    (fun L w v δ h => girsanovSetup hq hK h) fun n B hB => ?_
  refine ⟨4 * K * (2 * n * B) ^ 2 / q, by positivity, fun L w v δ _ hw hv => ?_⟩
  have hm := massTot_le hB.le hw hv
  have hm0 := massTot_nonneg w v
  have hsq : massTot w v ^ 2 ≤ (2 * n * B) ^ 2 := pow_le_pow_left₀ hm0 hm 2
  rw [show 4 * K * (2 * n * B) ^ 2 / q * δ ^ 2 = 4 * K * (2 * n * B) ^ 2 * δ ^ 2 / q by ring]
  gcongr

end IGBlueprint.Lib.N6_1
