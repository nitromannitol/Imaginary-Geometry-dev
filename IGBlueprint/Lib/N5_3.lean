import IGBlueprint.Boundary

/-!
# Node 5.3: the lower word from the higher one

The printed proof (IG.tex 2083-2088) builds the `R` list from the `L` list: "Adding `D/λ` to the
left cumulatives and subtracting it on the right gives the `R` list." The separating weight of
4.5 is `-1-(λ-D)/λ = D/λ-2` (IG.tex 2078-2080). This file checks both facts for words related by
`DiffBy k d wL wR` (heights of `wL` = heights of `wR` + `d` off the marks):

* `heights_right`, `heights_left`: the heights of an ordered word through its cumulatives;
* `eventually_cum`, `eventually_nmem`: the cumulatives are right-continuous and finitely many marks
  are avoided just to the right of any point;
* `cum_of_diffBy`: for every `r ≥ 0`, `wR.cum .right r = wL.cum .right r - d/λ` and
  `wR.cum .left r = wL.cum .left r + d/λ`;
* `sep_weight`, `sep_weight_gt`: the separating weight `D/λ-2` and its admissibility.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_3

open IGBlueprint

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k :=
  div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- Heights on the right ray of an ordered word. -/
theorem heights_right {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    w.heights k x = lam k * (1 + w.cum .right x) := by
  have h : w.cum .right x = ∑ i : Fin w.right.length, if w.xR i ≤ x then w.ρR i else 0 := by
    show (∑ i : Fin w.right.length, if |w.xR i| ≤ x then w.ρR i else 0) = _
    exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hw.2.2.2 i)]
  rw [h]
  simp only [Word.heights, InteractingSLE.forceBoundaryData, if_neg (not_lt.2 hx),
    Finset.sum_filter, lam, InteractingSLE.sleLambda]

/-- Heights on the left ray of an ordered word, off the left marks. -/
theorem heights_left {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x < 0)
    (hm : ∀ i, w.xL i ≠ x) :
    w.heights k x = -lam k * (1 + w.cum .left |x|) := by
  have h : w.cum .left |x| = ∑ i : Fin w.left.length, if x < w.xL i then w.ρL i else 0 := by
    show (∑ i : Fin w.left.length, if |w.xL i| ≤ |x| then w.ρL i else 0) = _
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [abs_of_nonpos (hw.2.1 i), abs_of_neg hx]
    constructor
    · intro hle
      exact lt_of_le_of_ne (by linarith) (hm i).symm
    · intro hlt
      linarith
  rw [h]
  simp only [Word.heights, InteractingSLE.forceBoundaryData, if_pos hx,
    Finset.sum_filter, lam, InteractingSLE.sleLambda]

/-- The cumulatives are constant just to the right of any point. -/
theorem eventually_cum (w : Word) (s : Side) (r : ℝ) :
    ∀ᶠ r' in 𝓝[>] r, w.cum s r' = w.cum s r := by
  have h : ∀ a : ℝ, ∀ᶠ r' in 𝓝[>] r, (a ≤ r' ↔ a ≤ r) := by
    intro a
    rcases le_or_gt a r with ha | ha
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact ⟨fun _ => ha, fun _ => ha.trans (le_of_lt hr')⟩
    · filter_upwards [Ioo_mem_nhdsGT ha] with r' hr'
      exact ⟨fun h => absurd h (not_le.2 hr'.2), fun h => absurd h (not_le.2 ha)⟩
  have hall := Filter.eventually_all.2 fun i : Fin (w.atSide s).length =>
    h |((w.atSide s).get i).1|
  filter_upwards [hall] with r' hr'
  simp only [Word.cum]
  exact Finset.sum_congr rfl fun i _ => if_congr (hr' i) rfl rfl

/-- Finitely many points are avoided just to the right of any point. -/
theorem eventually_nmem {S : Set ℝ} (hS : S.Finite) (r : ℝ) : ∀ᶠ r' in 𝓝[>] r, r' ∉ S := by
  have h1 : (S \ {r})ᶜ ∈ 𝓝 r :=
    (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with r' h1 h2 hm
  exact h1 ⟨hm, ne_of_gt h2⟩

theorem marks_finite (w : Word) : w.marks.Finite :=
  ((Set.finite_range w.xL).union (Set.finite_range w.xR)).insert 0

/-- **The lower word from the higher one** (IG.tex 2086-2088): subtract `d/λ` from the right
cumulatives and add it to the left ones. -/
theorem cum_of_diffBy {k d : ℝ} (hk : 0 < k) {wL wR : Word} (hL : wL.ordered) (hR : wR.ordered)
    (hw : DiffBy k d wL wR) {r : ℝ} (hr : 0 ≤ r) :
    wR.cum .right r = wL.cum .right r - d / lam k ∧
      wR.cum .left r = wL.cum .left r + d / lam k := by
  have hl := lam_pos hk
  have hS : (wL.marks ∪ wR.marks).Finite := (marks_finite wL).union (marks_finite wR)
  have hS' : ((fun y : ℝ => -y) ⁻¹' (wL.marks ∪ wR.marks)).Finite :=
    Set.Finite.preimage (fun a _ b _ h => neg_injective h) hS
  have ev : ∀ᶠ r' in 𝓝[>] r, r < r' ∧ r' ∉ wL.marks ∪ wR.marks ∧
      -r' ∉ wL.marks ∪ wR.marks ∧
      wL.cum .right r' = wL.cum .right r ∧ wR.cum .right r' = wR.cum .right r ∧
      wL.cum .left r' = wL.cum .left r ∧ wR.cum .left r' = wR.cum .left r := by
    filter_upwards [self_mem_nhdsWithin, eventually_nmem hS r, eventually_nmem hS' r,
      eventually_cum wL .right r, eventually_cum wR .right r, eventually_cum wL .left r,
      eventually_cum wR .left r] with r' a b c e1 e2 e3 e4
    exact ⟨a, b, c, e1, e2, e3, e4⟩
  obtain ⟨r', hr', h1, h2, e1, e2, e3, e4⟩ := ev.exists
  have hr'0 : 0 < r' := lt_of_le_of_lt hr hr'
  constructor
  · have heq := hw r' h1
    rw [heights_right hL k hr'0.le, heights_right hR k hr'0.le] at heq
    have hd : d / lam k = wL.cum .right r' - wR.cum .right r' := by
      rw [div_eq_iff hl.ne']
      linear_combination (-1 : ℝ) * heq
    rw [← e1, ← e2, hd]
    ring
  · have heq := hw (-r') h2
    have hmL : ∀ i, wL.xL i ≠ -r' := fun i hi => h2 (Or.inl (Or.inr (Or.inl ⟨i, hi⟩)))
    have hmR : ∀ i, wR.xL i ≠ -r' := fun i hi => h2 (Or.inr (Or.inr (Or.inl ⟨i, hi⟩)))
    rw [heights_left hL k (neg_lt_zero.2 hr'0) hmL, heights_left hR k (neg_lt_zero.2 hr'0) hmR,
      abs_neg, abs_of_pos hr'0] at heq
    have hd : d / lam k = wR.cum .left r' - wL.cum .left r' := by
      rw [div_eq_iff hl.ne']
      linear_combination (-1 : ℝ) * heq
    rw [← e3, ← e4, hd]
    ring

/-- The separating weight of node 4.5 for a flank at height `λ-D` (IG.tex 2079-2080). -/
theorem sep_weight {k : ℝ} (hk : 0 < k) (d : ℝ) :
    -1 - (lam k - d) / lam k = d / lam k - 2 := by
  rw [sub_div, div_self (lam_pos hk).ne']
  ring

theorem sep_weight_gt {k d : ℝ} (hk : 0 < k) (hd : 0 < d) : -2 < d / lam k - 2 := by
  have := div_pos hd (lam_pos hk)
  linarith

/-! ### Constant data on each ray (the case `κ = 4`, IG.tex 2070-2073 and 2089-2094) -/

/-- With `Raywise` data the heights are constant on the right ray. -/
theorem heights_raywise_right {w : Word} (hw : w.ordered) (hr : Raywise w) (k : ℝ) {x : ℝ}
    (hx : 0 ≤ x) : w.heights k x = lam k * (1 + w.cum .right 0) := by
  rw [heights_right hw k hx, hr .right x hx]

/-- With `Raywise` data the heights are constant on the left ray, off the left marks. -/
theorem heights_raywise_left {w : Word} (hw : w.ordered) (hr : Raywise w) (k : ℝ) {x : ℝ}
    (hx : x < 0) (hm : ∀ i, w.xL i ≠ x) : w.heights k x = -lam k * (1 + w.cum .left 0) := by
  rw [heights_left hw k hx hm, hr .left |x| (abs_nonneg x)]

/-- At `κ = 4` the height difference is read at the root: `d = λ (cum_L - cum_R)` on the right ray
and `d = λ (cum_R - cum_L)` on the left ray. -/
theorem diff_at_root {k d : ℝ} (hk : 0 < k) {wL wR : Word} (hL : wL.ordered) (hR : wR.ordered)
    (hw : DiffBy k d wL wR) :
    d = lam k * (wL.cum .right 0 - wR.cum .right 0) ∧
      d = lam k * (wR.cum .left 0 - wL.cum .left 0) := by
  have hl := (lam_pos hk).ne'
  obtain ⟨h1, h2⟩ := cum_of_diffBy hk hL hR hw le_rfl
  constructor
  · rw [h1, sub_sub_cancel]
    field_simp
  · rw [h2, add_sub_cancel_left]
    field_simp


end IGBlueprint.Lib.N5_3
