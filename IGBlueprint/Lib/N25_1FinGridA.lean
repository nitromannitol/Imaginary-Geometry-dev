import IGBlueprint.Lib.N25_1FinDisc

/-!
# Node 25.1: grid neighbourhoods of a wall

`gset K n` is the closed set whose relative interior is the window `grid U K n` of the germ. It has
countably many values (`gset_eq`), decreases, and a neighbourhood of `gset K m` lies in the window
`grid U K n` for `n + 2 ≤ m` (`gset_thick`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

/-- The norm of the grid. -/
def sn (z : ℂ) : ℝ := max |z.re| |z.im|

theorem continuous_sn : Continuous sn :=
  (Complex.continuous_re.abs).max (Complex.continuous_im.abs)

theorem sn_nonneg (z : ℂ) : 0 ≤ sn z := le_max_of_le_left (abs_nonneg _)

theorem sn_le_norm (z : ℂ) : sn z ≤ ‖z‖ := max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem norm_le_sn (z : ℂ) : ‖z‖ ≤ 2 * sn z := by
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h1 : |z.re| ≤ sn z := le_max_left _ _
  have h2 : |z.im| ≤ sn z := le_max_right _ _
  linarith

theorem sn_add (z w : ℂ) : sn (z + w) ≤ sn z + sn w := by
  refine max_le ?_ ?_
  · rw [Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem sn_sub_le (z u w : ℂ) : sn (z - w) ≤ sn (z - u) + sn (u - w) := by
  have := sn_add (z - u) (u - w); rwa [sub_add_sub_cancel] at this

theorem sn_comm (z w : ℂ) : sn (z - w) = sn (w - z) := by
  unfold sn
  rw [Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im, abs_sub_comm,
    abs_sub_comm z.im]

/-- The closed set of the grid. -/
def gset (K : Set ℂ) (n : ℕ) : Set ℂ :=
  {z | ∃ i j : ℤ, z ∈ gridSquare n i j ∧
    ((∃ w ∈ gridSquare n i j, ∃ u ∈ K, sn (w - u) ≤ 2 / 2 ^ n) ∨
    (¬ IsBounded K ∧ ∀ w ∈ gridSquare n i j, (2 : ℝ) ^ n ≤ sn w))}

theorem grid_eq (U : Window) (K : Set ℂ) (n : ℕ) : grid U K n = win (points U ∩ gset K n) := rfl

theorem exists_cell (n : ℕ) (z : ℂ) : ∃ i j : ℤ, z ∈ gridSquare n i j :=
  ⟨⌊z.re * 2 ^ n⌋, ⌊z.im * 2 ^ n⌋, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

theorem cell_diam {n : ℕ} {i j : ℤ} {z w : ℂ} (hz : z ∈ gridSquare n i j)
    (hw : w ∈ gridSquare n i j) : sn (z - w) ≤ 1 / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have key : ∀ a b c : ℝ, a * 2 ^ n ∈ Icc c (c + 1) → b * 2 ^ n ∈ Icc c (c + 1) →
      |a - b| ≤ 1 / 2 ^ n := fun a b c ha hb => by
    have e : |a - b| * 2 ^ n = |(a - b) * 2 ^ n| := by rw [abs_mul, abs_of_pos h2]
    rw [le_div_iff₀ h2, e, abs_le]
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  refine max_le ?_ ?_
  · rw [Complex.sub_re]; exact key _ _ _ hz.1 hw.1
  · rw [Complex.sub_im]; exact key _ _ _ hz.2 hw.2

/-- The points near `K`. -/
theorem mem_gset_of_near {K : Set ℂ} {n : ℕ} {z u : ℂ} (hu : u ∈ K) (h : sn (z - u) ≤ 2 / 2 ^ n) :
    z ∈ gset K n := by
  obtain ⟨i, j, hij⟩ := exists_cell n z
  exact ⟨i, j, hij, Or.inl ⟨z, hij, u, hu, h⟩⟩

/-- Far points lie in far cells. -/
theorem exists_far_cell {n : ℕ} {z : ℂ} (h : (2 : ℝ) ^ n ≤ sn z) :
    ∃ i j : ℤ, z ∈ gridSquare n i j ∧ ∀ w ∈ gridSquare n i j, (2 : ℝ) ^ n ≤ sn w := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  -- one coordinate
  have key : ∀ a : ℝ, (2 : ℝ) ^ n ≤ |a| → ∃ i : ℤ, a * 2 ^ n ∈ Icc (i : ℝ) (i + 1) ∧
      ∀ b : ℝ, b * 2 ^ n ∈ Icc (i : ℝ) (i + 1) → (2 : ℝ) ^ n ≤ |b| := by
    intro a ha
    have hc : ((4 ^ n : ℤ) : ℝ) = (2 : ℝ) ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    rcases le_abs'.1 ha with h1 | h1
    · refine ⟨⌈a * 2 ^ n⌉ - 1, ⟨?_, ?_⟩, fun b hb => ?_⟩
      · push_cast; linarith [Int.ceil_lt_add_one (a * 2 ^ n)]
      · push_cast; linarith [Int.le_ceil (a * 2 ^ n)]
      · have h3 : ⌈a * 2 ^ n⌉ ≤ -(4 ^ n : ℤ) := by
          rw [Int.ceil_le]; push_cast [hc]; nlinarith
        have h4 : ((⌈a * 2 ^ n⌉ : ℤ) : ℝ) ≤ -((4 ^ n : ℤ) : ℝ) := by exact_mod_cast h3
        have h5 := hb.2
        push_cast at h5
        rw [hc] at h4
        refine le_trans ?_ (neg_le_abs b)
        nlinarith
    · refine ⟨⌊a * 2 ^ n⌋, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, fun b hb => ?_⟩
      have h3 : (4 ^ n : ℤ) ≤ ⌊a * 2 ^ n⌋ := by
        rw [Int.le_floor, hc]; nlinarith
      have h4 : ((4 ^ n : ℤ) : ℝ) ≤ ((⌊a * 2 ^ n⌋ : ℤ) : ℝ) := by exact_mod_cast h3
      rw [hc] at h4
      refine le_trans ?_ (le_abs_self b)
      nlinarith [hb.1]
  rcases le_max_iff.1 h with h1 | h1
  · obtain ⟨i, hi, hi'⟩ := key _ h1
    exact ⟨i, ⌊z.im * 2 ^ n⌋, ⟨hi, Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
      fun w hw => (hi' _ hw.1).trans (le_max_left _ _)⟩
  · obtain ⟨j, hj, hj'⟩ := key _ h1
    exact ⟨⌊z.re * 2 ^ n⌋, j, ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, hj⟩,
      fun w hw => (hj' _ hw.2).trans (le_max_right _ _)⟩

theorem mem_gset_of_far {K : Set ℂ} (hK : ¬ IsBounded K) {n : ℕ} {z : ℂ} (h : (2 : ℝ) ^ n ≤ sn z) :
    z ∈ gset K n := by
  obtain ⟨i, j, h1, h2⟩ := exists_far_cell h
  exact ⟨i, j, h1, Or.inr ⟨hK, h2⟩⟩

theorem gset_cases {K : Set ℂ} {n : ℕ} {z : ℂ} (h : z ∈ gset K n) :
    (∃ u ∈ K, sn (z - u) ≤ 3 / 2 ^ n) ∨ (¬ IsBounded K ∧ (2 : ℝ) ^ n ≤ sn z) := by
  obtain ⟨i, j, hz, ⟨w, hw, u, hu, h1⟩ | ⟨hK, h1⟩⟩ := h
  · refine Or.inl ⟨u, hu, (sn_sub_le z w u).trans ((add_le_add (cell_diam hz hw) h1).trans ?_)⟩
    rw [← add_div]; norm_num
  · exact Or.inr ⟨hK, h1 z hz⟩

theorem gset_anti (K : Set ℂ) : Antitone (gset K) := by
  refine antitone_nat_of_succ_le fun n z hz => ?_
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rcases gset_cases hz with ⟨u, hu, h⟩ | ⟨hK, h⟩
  · refine mem_gset_of_near hu (h.trans ?_)
    rw [pow_succ, div_le_div_iff₀ (by positivity) h2]; nlinarith
  · refine mem_gset_of_far hK (le_trans ?_ h)
    exact pow_le_pow_right₀ (by norm_num) n.le_succ

/-- **A neighbourhood of a finer grid set lies in the coarser window.** -/
theorem gset_thick (U : Window) (K : Set ℂ) {n m : ℕ} (h : n + 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ points U ∩ thickening ε (gset K m) ⊆ points (grid U K n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hm : (4 : ℝ) * 2 ^ n ≤ 2 ^ m := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h
    rw [pow_add] at this; linarith
  refine ⟨1 / (4 * 2 ^ n), by positivity, ?_⟩
  rintro z ⟨hzU, hz⟩
  obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
  rw [dist_eq_norm] at hzw
  have hzw' : sn (z - w) < 1 / (4 * 2 ^ n) := (sn_le_norm _).trans_lt hzw
  have key : ∀ S : Set ℂ, IsOpen S → z ∈ S → S ⊆ gset K n → z ∈ points (grid U K n) :=
    fun S hS hzS hSK => by
      rw [grid_eq]
      exact mem_interior.2 ⟨points U ∩ S, inter_subset_inter_right _ hSK, U.isOpen.inter hS, hzU, hzS⟩
  rcases gset_cases hw with ⟨u, hu, hwu⟩ | ⟨hK, hw'⟩
  · refine key {y | sn (y - u) < 2 / 2 ^ n}
      (isOpen_lt (continuous_sn.comp (continuous_id.sub continuous_const)) continuous_const) ?_
      fun y hy => mem_gset_of_near hu (le_of_lt hy)
    show sn (z - u) < 2 / 2 ^ n
    refine (sn_sub_le z w u).trans_lt ?_
    have e1 : 3 / (2 : ℝ) ^ m ≤ 3 / (4 * 2 ^ n) := by gcongr
    have e2 : 1 / (4 * (2 : ℝ) ^ n) + 3 / (4 * 2 ^ n) = 1 / 2 ^ n := by field_simp; norm_num
    have e3 : 1 / (2 : ℝ) ^ n < 2 / 2 ^ n := by gcongr; norm_num
    linarith
  · refine key {y | (2 : ℝ) ^ n < sn y} (isOpen_lt continuous_const continuous_sn) ?_
      fun y hy => mem_gset_of_far hK (le_of_lt hy)
    show (2 : ℝ) ^ n < sn z
    have h3 := sn_sub_le w z 0
    rw [sub_zero, sub_zero, sn_comm] at h3
    have h4 : 1 / (4 * (2 : ℝ) ^ n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)]

theorem sub_gset (K : Set ℂ) (n : ℕ) : K ⊆ gset K n := fun u hu =>
  mem_gset_of_near hu (by
    rw [sub_self, show sn 0 = 0 by unfold sn; simp]; positivity)

theorem sub_grid (U : Window) (K : Set ℂ) (n : ℕ) : points U ∩ K ⊆ points (grid U K n) := by
  obtain ⟨ε, hε, h⟩ := gset_thick U K (le_refl (n + 2))
  exact (inter_subset_inter_right _ ((sub_gset K _).trans (self_subset_thickening hε _))).trans h

theorem interior_gset {K : Set ℂ} (hK : K.Nonempty) (n : ℕ) : (interior (gset K n)).Nonempty := by
  obtain ⟨u, hu⟩ := hK
  refine ⟨u, mem_interior.2 ⟨{y | sn (y - u) < 2 / 2 ^ n}, fun y hy =>
    mem_gset_of_near hu (le_of_lt hy), isOpen_lt (continuous_sn.comp
    (continuous_id.sub continuous_const)) continuous_const, ?_⟩⟩
  show sn (u - u) < _
  rw [sub_self]
  have : sn 0 = 0 := by unfold sn; simp
  rw [this]; positivity

theorem gset_bounded (K : Set ℂ) (n : ℕ) : IsBounded (gset K n) ∨ IsBounded (gset K n)ᶜ := by
  by_cases hK : IsBounded K
  · left
    obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℂ)
    refine isBounded_closedBall (x := (0 : ℂ)) (r := R + 2 * (3 / 2 ^ n)) |>.subset fun z hz => ?_
    rcases gset_cases hz with ⟨u, hu, h⟩ | ⟨h, -⟩
    · have h1 := mem_closedBall_zero_iff.1 (hR hu)
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ = ‖u + (z - u)‖ := by rw [add_sub_cancel]
        _ ≤ ‖u‖ + ‖z - u‖ := norm_add_le _ _
        _ ≤ R + 2 * (3 / 2 ^ n) := add_le_add h1 ((norm_le_sn _).trans (by linarith))
    · exact absurd hK h
  · right
    refine isBounded_closedBall (x := (0 : ℂ)) (r := 2 * 2 ^ n) |>.subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (mem_gset_of_far hK (by linarith [norm_le_sn z]))

/-- The complements of the grid sets exhaust the complement of the closure. -/
theorem exists_notMem_gset {K : Set ℂ} {z : ℂ} (hz : z ∉ closure K) : ∃ n, z ∉ gset K n := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hz
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 6 / ε + sn z < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (6 / ε + sn z)
    exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨n, fun hz' => ?_⟩
  have h6 : 0 < 6 / ε := by positivity
  rcases gset_cases hz' with ⟨u, hu, hzu⟩ | ⟨-, h1⟩
  · refine h (?_ : u ∈ ball z ε) (subset_closure hu)
    rw [mem_ball, dist_comm, dist_eq_norm]
    refine (norm_le_sn _).trans_lt ?_
    have h3 : 6 / ε < 2 ^ n := by linarith [sn_nonneg z]
    have h4 : 6 / 2 ^ n < ε := by
      rw [div_lt_iff₀ h2]; rwa [div_lt_iff₀ hε, mul_comm] at h3
    have h5 : 2 * (3 / (2 : ℝ) ^ n) = 6 / 2 ^ n := by ring
    linarith
  · linarith

end IGBlueprint.Lib.N25_1Fin
