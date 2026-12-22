import IGBlueprint.Lib.N43_4FinJmp
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_3Hit
import IGBlueprint.Lib.N5_2FinC

/-!
# Node 43.4: the jumps of the heights of a word

`jump_right`, `jump_left`, `jump_zero`: the jump at a point below which there are no marks is the cumulative there, and at `0` it is
`2` more than the two cumulatives. (`jump_cut`, in `N43_4FinJct`: at the images of earlier contacts the jumps of the cut word are above `-2`.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq)

variable {k c x : ℝ} {v : Word}

/-- The jump at `x`, in units of `lam`. -/
def jmp (k : ℝ) (v : Word) (c x : ℝ) : ℝ :=
  (limR (fun y => v.heights k y + c) x - limL (fun y => v.heights k y + c) x) / lam k

theorem lam_sqrt (hk : 0 < k) : lam k = π / √k := rfl

theorem ev_marks (l : Marks) (F : Filter ℝ) (P : ℝ → ℝ × ℝ → Prop) (h : ∀ m ∈ l, ∀ᶠ z in F, P z m) : ∀ᶠ z in F, ∀ m ∈ l, P z m := by
  induction l with
  | nil => exact Eventually.of_forall fun z m hm => absurd hm List.not_mem_nil
  | cons a l ih =>
    filter_upwards [h a List.mem_cons_self, ih fun m hm => h m (List.mem_cons_of_mem _ hm)] with z h1 h2 m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact h2 m hm

theorem limR_right (hv : v.ordered) (hx : 0 ≤ x) : limR (fun y => v.heights k y + c) x = π / √k * (1 + v.cum .right x) + c := by
  refine limR_eq ?_
  have h1 := ev_marks v.right (𝓝[>] x) (fun z m => (m.1 ≤ z ↔ m.1 ≤ x)) fun m hm => by
    by_cases h : m.1 ≤ x
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hz)⟩
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h)] with z hz
      exact ⟨fun h2 => absurd h2 (not_le.2 hz.2), fun h2 => absurd h2 h⟩
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
  have hz0 : ¬ z < 0 := not_lt.2 (hx.trans (le_of_lt hz'))
  rw [N7_1H.heights_eq, if_neg hz0, N14_1.cum_list']
  congr 3
  show _ = (v.right.map _).sum
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  exact if_congr ((hz m hm).trans (by rw [abs_of_nonneg (N14_1.right_nonneg hv hm)])) rfl rfl

theorem limL_right (hx : 0 < x) (hm : ∀ m ∈ v.right, x ≤ m.1) : limL (fun y => v.heights k y + c) x = π / √k + c := by
  refine limL_eq ?_
  filter_upwards [Ioo_mem_nhdsLT hx] with z hz
  rw [N7_1H.heights_eq, if_neg (not_lt.2 hz.1.le)]
  have : (v.right.map fun m => if m.1 ≤ z then m.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hy
    exact if_neg (not_le.2 (hz.2.trans_le (hm m hm')))
  rw [this, add_zero, mul_one]

theorem limL_left (hv : v.ordered) (hx : x ≤ 0) : limL (fun y => v.heights k y + c) x = -(π / √k) * (1 + v.cum .left |x|) + c := by
  refine limL_eq ?_
  have h1 := ev_marks v.left (𝓝[<] x) (fun z m => (z < m.1 ↔ x ≤ m.1)) fun m hm => by
    by_cases h : x ≤ m.1
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨fun _ => h, fun _ => lt_of_lt_of_le hz h⟩
    · filter_upwards [Ioo_mem_nhdsLT (not_le.1 h)] with z hz
      exact ⟨fun h2 => absurd h2 (not_lt.2 hz.1.le), fun h2 => absurd h2 h⟩
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
  rw [N7_1H.heights_eq, if_pos (lt_of_lt_of_le hz' hx), N14_1.cum_list']
  congr 3
  show _ = (v.left.map _).sum
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  exact if_congr ((hz m hm).trans (by rw [abs_of_nonpos hx, abs_of_nonpos (N14_1.left_nonpos hv hm), neg_le_neg_iff])) rfl rfl

theorem limR_left (hx : x < 0) (hm : ∀ m ∈ v.left, m.1 ≤ x) : limR (fun y => v.heights k y + c) x = -(π / √k) + c := by
  refine limR_eq ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with z hz
  rw [N7_1H.heights_eq, if_pos hz.2]
  have : (v.left.map fun m => if z < m.1 then m.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hy
    exact if_neg (not_lt.2 ((hm m hm').trans hz.1.le))
  rw [this, add_zero, mul_one]

theorem lam_pos' (hk : 0 < k) : 0 < π / √k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

theorem jump_right (hk : 0 < k) (hv : v.ordered) (hx : 0 < x) (hm : ∀ m ∈ v.right, x ≤ m.1) (h : -2 < v.cum .right x) :
    -2 < jmp k v c x := by
  have h1 := lam_pos' hk
  unfold jmp
  rw [limR_right hv hx.le, limL_right hx hm, lam_sqrt hk, lt_div_iff₀ h1]
  nlinarith

theorem jump_left (hk : 0 < k) (hv : v.ordered) (hx : x < 0) (hm : ∀ m ∈ v.left, m.1 ≤ x) (h : -2 < v.cum .left |x|) :
    -2 < jmp k v c x := by
  have h1 := lam_pos' hk
  unfold jmp
  rw [limL_left hv hx.le, limR_left hx hm, lam_sqrt hk, lt_div_iff₀ h1]
  nlinarith

theorem jump_open (hk : 0 < k) (hv : v.ordered) (h : -2 < v.cum .left 0) (h' : -2 < v.cum .right 0) : -2 < jmp k v c 0 := by
  have h1 := lam_pos' hk
  unfold jmp
  rw [limL_left hv le_rfl, limR_right hv le_rfl, lam_sqrt hk, lt_div_iff₀ h1, abs_zero]
  nlinarith

end IGBlueprint.Lib.N43_4Fin
