import IGBlueprint.Boundary

/-! The step functions of node 78/79 are piecewise constant boundary data.

The first statement is for the outer datum given by a finite list of jumps (in the
new records `OuterObservation.boundary` is this function of `jumps`, so validity is
`valid_of_jumps M.jumps`). The second is for its reading through a change of
variable on one period, which is `AnnularCut.rightBank`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_2

open IGBlueprint

/-- The step function with the given places and sizes of jumps. -/
def jumpSteps (jumps : List (ℝ × ℝ)) : Steps where
  value := fun x => (jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum
  changes := (jumps.map Prod.fst).toFinset

theorem eventually_jumpSum (jumps : List (ℝ × ℝ)) {x : ℝ} (hx : ∀ m ∈ jumps, m.1 ≠ x) :
    ∀ᶠ z in 𝓝 x, (jumps.map fun m => if m.1 ≤ z then m.2 else 0).sum =
      (jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum := by
  induction jumps with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons a l ih =>
    have h1 : ∀ᶠ z in 𝓝 x, (if a.1 ≤ z then a.2 else 0) = (if a.1 ≤ x then a.2 else 0) := by
      rcases lt_or_gt_of_ne (hx a List.mem_cons_self) with h | h
      · filter_upwards [Ioi_mem_nhds h] with z hz
        rw [if_pos (le_of_lt hz), if_pos h.le]
      · filter_upwards [Iio_mem_nhds h] with z hz
        rw [if_neg (not_le.2 hz), if_neg (not_le.2 h)]
    filter_upwards [h1, ih fun m hm => hx m (List.mem_cons_of_mem _ hm)] with z hz hz'
    simp only [List.map_cons, List.sum_cons, hz, hz']

theorem valid_of_jumps (jumps : List (ℝ × ℝ)) : (jumpSteps jumps).valid := by
  intro x hx
  refine eventually_jumpSum jumps fun m hm h => hx ?_
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, h⟩)

theorem measurable_jumpSteps (jumps : List (ℝ × ℝ)) : Measurable (jumpSteps jumps).value := by
  change Measurable fun x : ℝ => (jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum
  induction jumps with
  | nil => exact measurable_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).add ih

theorem abs_jumpSteps_le (jumps : List (ℝ × ℝ)) (x : ℝ) :
    |(jumpSteps jumps).value x| ≤ (jumps.map fun m => |m.2|).sum := by
  change |(jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum| ≤ _
  induction jumps with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp

/-- The reading of `b` through `e` on the period `(0, T)`, with the change places
pulled back. This is the shape of `AnnularCut.rightBank`. -/
def readSteps (b : Steps) (e : ℝ → ℝ) (T : ℝ) : Steps where
  value := fun y => if y ∈ Ioo 0 T then b.value (e y) else 0
  changes := insert 0 (b.changes.image fun a =>
    Classical.epsilon fun y : ℝ => y ∈ Ico 0 T ∧ e y = a)

/-- Inside the period the reading is locally constant off its change places. (At the
end `T` it need not be: `T` is not a change place.) -/
theorem eventually_readSteps {b : Steps} (hb : b.valid) {e : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn e (Ioo 0 T)) (hi : InjOn e (Ico 0 T)) {y : ℝ} (hy : y ∈ Ioo 0 T)
    (hn : y ∉ (readSteps b e T).changes) :
    ∀ᶠ z in 𝓝 y, (readSteps b e T).value z = (readSteps b e T).value y := by
  have hy' : y ∈ Ico 0 T := ⟨hy.1.le, hy.2⟩
  have he : e y ∉ b.changes := by
    intro h
    refine hn (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e y, h, ?_⟩))
    have hex : ∃ z : ℝ, z ∈ Ico 0 T ∧ e z = e y := ⟨y, hy', rfl⟩
    have hz := Classical.epsilon_spec hex
    exact hi hz.1 hy' hz.2
  have hcy : ContinuousAt e y := hc.continuousAt (isOpen_Ioo.mem_nhds hy)
  filter_upwards [isOpen_Ioo.mem_nhds hy, hcy.eventually (hb _ he)] with z hz hz'
  change (if z ∈ Ioo 0 T then b.value (e z) else 0) = (if y ∈ Ioo 0 T then b.value (e y) else 0)
  rw [if_pos hz, if_pos hy, hz']

#print axioms valid_of_jumps
#print axioms eventually_readSteps

end IGBlueprint.Lib.N79_2
