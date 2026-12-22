import IGBlueprint.Fields
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.MetricSpace.Thickening

/-! Pure geometric properties of dyadic grid neighborhoods (used for the
exact frozen `gridSquare` and `grid` in `S25Germ.lean` without creating
any duplicate definitions or import cycles).

Every theorem is formulated directly in terms of the exact `Icc` / `win`
expressions so it applies by `rfl` inside `S25Germ.lean`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_1

/-- Local shorthand only (private, not exported) matching `gridSquare` by `rfl`. -/
private abbrev sq (n : ℕ) (i j : ℤ) : Set ℂ :=
  let d := (2 : ℝ) ^ n
  {z : ℂ | z.re * d ∈ Icc (i : ℝ) (i + 1) ∧ z.im * d ∈ Icc (j : ℝ) (j + 1)}

/-- Local shorthand only (private, not exported) matching the square-union in `grid` by `rfl`. -/
private abbrev sel (K : Set ℂ) (n : ℕ) (i j : ℤ) : Prop :=
  let d := (2 : ℝ) ^ n
  (∃ w ∈ sq n i j, ∃ u ∈ K, max |w.re - u.re| |w.im - u.im| ≤ 2 / d) ∨
  (¬ Bornology.IsBounded K ∧ ∀ w ∈ sq n i j, d ≤ max |w.re| |w.im|)

private abbrev rawGrid (K : Set ℂ) (n : ℕ) : Set ℂ :=
  {z : ℂ | ∃ i j : ℤ, z ∈ sq n i j ∧ sel K n i j}

theorem exists_dyadic_square (n : ℕ) (z : ℂ) : ∃ i j : ℤ, z ∈ sq n i j := by
  refine ⟨⌊z.re * (2 : ℝ) ^ n⌋, ⌊z.im * (2 : ℝ) ^ n⌋, ?_⟩
  exact ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

theorem dyadic_square_coord_dist {n : ℕ} {i j : ℤ} {z w : ℂ}
    (hz : z ∈ sq n i j) (hw : w ∈ sq n i j) :
    max |z.re - w.re| |z.im - w.im| ≤ 1 / (2 : ℝ) ^ n := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases hz with ⟨⟨hzr₁, hzr₂⟩, ⟨hzi₁, hzi₂⟩⟩
  rcases hw with ⟨⟨hwr₁, hwr₂⟩, ⟨hwi₁, hwi₂⟩⟩
  refine max_le ?_ ?_
  · rw [abs_le, le_div_iff₀ hd, show -(1 / (2 : ℝ) ^ n) = (-1) / (2 : ℝ) ^ n by ring,
      div_le_iff₀ hd]
    constructor <;> nlinarith
  · rw [abs_le, le_div_iff₀ hd, show -(1 / (2 : ℝ) ^ n) = (-1) / (2 : ℝ) ^ n by ring,
      div_le_iff₀ hd]
    constructor <;> nlinarith

theorem dyadic_square_child_subset (n : ℕ) (i j : ℤ) :
    sq (n + 1) i j ⊆ sq n (i / 2) (j / 2) := by
  intro z ⟨⟨hr₁, hr₂⟩, ⟨hi₁, hi₂⟩⟩
  have hre : (i / 2 : ℤ) * 2 ≤ i ∧ i + 1 ≤ ((i / 2 : ℤ) + 1) * 2 := by omega
  have him : (j / 2 : ℤ) * 2 ≤ j ∧ j + 1 ≤ ((j / 2 : ℤ) + 1) * 2 := by omega
  have hre' : ((i / 2 : ℤ) : ℝ) * 2 ≤ (i : ℝ) ∧ (i : ℝ) + 1 ≤ (((i / 2 : ℤ) : ℝ) + 1) * 2 := by
    exact_mod_cast hre
  have him' : ((j / 2 : ℤ) : ℝ) * 2 ≤ (j : ℝ) ∧ (j : ℝ) + 1 ≤ (((j / 2 : ℤ) : ℝ) + 1) * 2 := by
    exact_mod_cast him
  have hp : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ (2 : ℝ) n
  rw [hp] at hr₁ hr₂ hi₁ hi₂
  constructor <;> constructor <;> linarith

/-- Every point of `points U ∩ K` lies in the open grid window `win (points U ∩ rawGrid K n)`. -/
theorem inter_subset_rawGrid_win (U : Window) (K : Set ℂ) (n : ℕ) :
    points U ∩ K ⊆ points (win (points U ∩ rawGrid K n)) := by
  intro u ⟨huU, huK⟩
  have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let Q : Set ℂ := points U ∩ {z : ℂ | max |z.re - u.re| |z.im - u.im| < 2 / (2 : ℝ) ^ n}
  have hQopen : IsOpen Q := U.isOpen.inter <|
    isOpen_lt (Continuous.max ((Complex.continuous_re.sub continuous_const).abs)
      ((Complex.continuous_im.sub continuous_const).abs)) continuous_const
  have huQ : u ∈ Q := ⟨huU, by simp [show (0 : ℝ) < 2 / (2 : ℝ) ^ n by positivity]⟩
  have hQsub : Q ⊆ points U ∩ rawGrid K n := by
    intro z ⟨hzU, hzmax⟩
    obtain ⟨i, j, hzij⟩ := exists_dyadic_square n z
    exact ⟨hzU, i, j, hzij, Or.inl ⟨z, hzij, u, huK, hzmax.le⟩⟩
  exact interior_maximal hQsub hQopen huQ

/-- `rawGrid K (n + 1) ⊆ rawGrid K n` by the parent-square rule. -/
theorem rawGrid_succ_subset (K : Set ℂ) (n : ℕ) : rawGrid K (n + 1) ⊆ rawGrid K n := by
  intro z ⟨i, j, hzij, hsel⟩
  have hsub := dyadic_square_child_subset n i j
  refine ⟨i / 2, j / 2, hsub hzij, ?_⟩
  rcases hsel with ⟨w, hw, u, hu, hwu⟩ | ⟨hunb, hall⟩
  · refine Or.inl ⟨w, hsub hw, u, hu, hwu.trans ?_⟩
    have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [pow_succ]
    field_simp
    linarith
  · refine Or.inr ⟨hunb, fun w' hw' => ?_⟩
    have hzw := dyadic_square_coord_dist (hsub hzij) hw'
    have hzb : (2 : ℝ) ^ (n + 1) ≤ max |z.re| |z.im| := hall z hzij
    have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hinv : 1 / (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      nlinarith
    have hdiff : max |z.re| |z.im| ≤ max |w'.re| |w'.im| + max |z.re - w'.re| |z.im - w'.im| := by
      refine max_le ?_ ?_
      · have h1 : |z.re| ≤ |w'.re| + |z.re - w'.re| := by
          simpa [add_sub_cancel] using abs_add_le w'.re (z.re - w'.re)
        linarith [le_max_left |w'.re| |w'.im|, le_max_left |z.re - w'.re| |z.im - w'.im|]
      · have h2 : |z.im| ≤ |w'.im| + |z.im - w'.im| := by
          simpa [add_sub_cancel] using abs_add_le w'.im (z.im - w'.im)
        linarith [le_max_right |w'.re| |w'.im|, le_max_right |z.re - w'.re| |z.im - w'.im|]
    have hp : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by rw [pow_succ]; ring
    linarith

theorem rawGrid_win_antitone (U : Window) (K : Set ℂ) :
    Antitone (fun n => win (points U ∩ rawGrid K n)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  exact interior_mono (inter_subset_inter_right _ (rawGrid_succ_subset K n))

/-- Uniform `l∞`-separation for `n ≥ 1` (and for `n ≥ 2` in the unbounded case):
any point within `l∞`-distance `1 / 2^n` of `rawGrid K n` lies in `rawGrid K (n - 1)` when `n ≥ 2`. -/
theorem rawGrid_thickening_subset (K : Set ℂ) {n : ℕ} (hn : 2 ≤ n) {z z' : ℂ}
    (hz : z ∈ rawGrid K n) (hdist : max |z'.re - z.re| |z'.im - z.im| ≤ 1 / (2 : ℝ) ^ n) :
    z' ∈ rawGrid K (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  obtain ⟨i, j, hzij, hsel⟩ := hz
  obtain ⟨i', j', hz'ij⟩ := exists_dyadic_square m z'
  refine ⟨i', j', hz'ij, ?_⟩
  rcases hsel with ⟨w, hw, u, hu, hwu⟩ | ⟨hunb, hall⟩
  · refine Or.inl ⟨z', hz'ij, u, hu, ?_⟩
    have hzw := dyadic_square_coord_dist hzij hw
    have htri : max |z'.re - u.re| |z'.im - u.im| ≤
        max |z'.re - z.re| |z'.im - z.im| + max |z.re - w.re| |z.im - w.im| +
          max |w.re - u.re| |w.im - u.im| := by
      refine max_le ?_ ?_
      · have h1 : |z'.re - u.re| ≤ |z'.re - z.re| + |z.re - w.re| + |w.re - u.re| := by
          have : z'.re - u.re = ((z'.re - z.re) + (z.re - w.re)) + (w.re - u.re) := by ring
          rw [this]
          linarith [abs_add_le ((z'.re - z.re) + (z.re - w.re)) (w.re - u.re),
            abs_add_le (z'.re - z.re) (z.re - w.re)]
        linarith [le_max_left |z'.re - z.re| |z'.im - z.im|,
          le_max_left |z.re - w.re| |z.im - w.im|, le_max_left |w.re - u.re| |w.im - u.im|]
      · have h2 : |z'.im - u.im| ≤ |z'.im - z.im| + |z.im - w.im| + |w.im - u.im| := by
          have : z'.im - u.im = ((z'.im - z.im) + (z.im - w.im)) + (w.im - u.im) := by ring
          rw [this]
          linarith [abs_add_le ((z'.im - z.im) + (z.im - w.im)) (w.im - u.im),
            abs_add_le (z'.im - z.im) (z.im - w.im)]
        linarith [le_max_right |z'.re - z.re| |z'.im - z.im|,
          le_max_right |z.re - w.re| |z.im - w.im|, le_max_right |w.re - u.re| |w.im - u.im|]
    have h4 : 1 / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ (m + 1) + 2 / (2 : ℝ) ^ (m + 1) =
        2 / (2 : ℝ) ^ m := by
      rw [pow_succ]; field_simp; ring
    linarith
  · refine Or.inr ⟨hunb, fun w' hw' => ?_⟩
    have hz'w' := dyadic_square_coord_dist hz'ij hw'
    have hzb : (2 : ℝ) ^ (m + 1) ≤ max |z.re| |z.im| := hall z hzij
    have hdiff : max |z.re| |z.im| ≤
        max |w'.re| |w'.im| + max |z'.re - w'.re| |z'.im - w'.im| +
          max |z'.re - z.re| |z'.im - z.im| := by
      refine max_le ?_ ?_
      · have h1 : |z.re| ≤ |w'.re| + |z'.re - w'.re| + |z'.re - z.re| := by
          have heq : z.re = (w'.re + (z'.re - w'.re)) - (z'.re - z.re) := by ring
          calc |z.re| = |(w'.re + (z'.re - w'.re)) - (z'.re - z.re)| := congrArg abs heq
            _ ≤ |w'.re + (z'.re - w'.re)| + |z'.re - z.re| := abs_sub _ _
            _ ≤ |w'.re| + |z'.re - w'.re| + |z'.re - z.re| := by linarith [abs_add_le w'.re (z'.re - w'.re)]
        linarith [le_max_left |w'.re| |w'.im|, le_max_left |z'.re - w'.re| |z'.im - w'.im|,
          le_max_left |z'.re - z.re| |z'.im - z.im|]
      · have h2 : |z.im| ≤ |w'.im| + |z'.im - w'.im| + |z'.im - z.im| := by
          have heq : z.im = (w'.im + (z'.im - w'.im)) - (z'.im - z.im) := by ring
          calc |z.im| = |(w'.im + (z'.im - w'.im)) - (z'.im - z.im)| := congrArg abs heq
            _ ≤ |w'.im + (z'.im - w'.im)| + |z'.im - z.im| := abs_sub _ _
            _ ≤ |w'.im| + |z'.im - w'.im| + |z'.im - z.im| := by linarith [abs_add_le w'.im (z'.im - w'.im)]
        linarith [le_max_right |w'.re| |w'.im|, le_max_right |z'.re - w'.re| |z'.im - w'.im|,
          le_max_right |z'.re - z.re| |z'.im - z.im|]
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
    have hinv : 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ m := by
      have hd : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [pow_succ, show 1 / (2 : ℝ) ^ m + 1 / ((2 : ℝ) ^ m * 2) = 3 / (2 * (2 : ℝ) ^ m) by
        field_simp; ring, div_le_iff₀ (by positivity)]
      nlinarith
    have hp : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by rw [pow_succ]; ring
    linarith

/-- `rawGrid K n` is a closed subset of `ℂ` (locally finite union of closed dyadic squares). -/
theorem isClosed_rawGrid (K : Set ℂ) (n : ℕ) : IsClosed (rawGrid K n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Any point within 1/(2 * 2^n) of z only meets squares already containing z, wait:
  -- actually finitely many squares meet closedBall z 1!
  let R : ℤ := ⌈(max |z.re| |z.im| + 2) * (2 : ℝ) ^ n⌉
  let F : Finset (ℤ × ℤ) := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R
  have hsqClosed : ∀ p : ℤ × ℤ, IsClosed (sq n p.1 p.2) := fun p =>
    (isClosed_Icc.preimage (Complex.continuous_re.mul continuous_const)).inter
      (isClosed_Icc.preimage (Complex.continuous_im.mul continuous_const))
  let bad := ⋃ p ∈ F.filter (fun p => sel K n p.1 p.2), sq n p.1 p.2
  have hbadClosed : IsClosed bad :=
    (Finset.finite_toSet _).isClosed_biUnion fun p _ => hsqClosed p
  have hzNotBad : z ∉ bad := by
    intro hzb
    simp only [bad, mem_iUnion, Finset.mem_filter] at hzb
    obtain ⟨p, ⟨_, hsel⟩, hzp⟩ := hzb
    exact hz ⟨p.1, p.2, hzp, hsel⟩
  refine Filter.mem_of_superset
    (Filter.inter_mem (Metric.ball_mem_nhds z zero_lt_one) (hbadClosed.isOpen_compl.mem_nhds hzNotBad)) ?_
  intro w ⟨hwball, hwnotbad⟩ hwgrid
  obtain ⟨i, j, hwij, hsel⟩ := hwgrid
  apply hwnotbad
  simp only [bad, mem_iUnion, Finset.mem_filter]
  refine ⟨(i, j), ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, hsel⟩, hwij⟩
  · have hre : |w.re| ≤ |z.re| + 1 := by
      have h1 : |w.re - z.re| < 1 := (Complex.abs_re_le_norm (w - z)).trans_lt (by simpa [dist_eq_norm] using hwball)
      have : w.re = z.re + (w.re - z.re) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have hbd : |w.re| * (2 : ℝ) ^ n ≤ (R : ℝ) - (2 : ℝ) ^ n := by
      have hR := Int.le_ceil ((max |z.re| |z.im| + 2) * (2 : ℝ) ^ n)
      have hmax : |z.re| ≤ max |z.re| |z.im| := le_max_left _ _
      nlinarith
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hre1 := hwij.1.1
    have hre2 := hwij.1.2
    have habs : |w.re * (2 : ℝ) ^ n| = |w.re| * (2 : ℝ) ^ n := by
      rw [abs_mul, abs_of_pos hd]
    have hlo : -(|w.re| * (2 : ℝ) ^ n) ≤ w.re * (2 : ℝ) ^ n := by
      rw [← habs]; exact neg_abs_le _
    have hhi : w.re * (2 : ℝ) ^ n ≤ |w.re| * (2 : ℝ) ^ n := by
      rw [← habs]; exact le_abs_self _
    have hi1 : (-R : ℝ) ≤ (i : ℝ) := by linarith
    have hi2 : (i : ℝ) ≤ (R : ℝ) := by linarith
    exact ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩
  · have him : |w.im| ≤ |z.im| + 1 := by
      have h1 : |w.im - z.im| < 1 := (Complex.abs_im_le_norm (w - z)).trans_lt (by simpa [dist_eq_norm] using hwball)
      have : w.im = z.im + (w.im - z.im) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have hbd : |w.im| * (2 : ℝ) ^ n ≤ (R : ℝ) - (2 : ℝ) ^ n := by
      have hR := Int.le_ceil ((max |z.re| |z.im| + 2) * (2 : ℝ) ^ n)
      have hmax : |z.im| ≤ max |z.re| |z.im| := le_max_right _ _
      nlinarith
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have him1 := hwij.2.1
    have him2 := hwij.2.2
    have habs : |w.im * (2 : ℝ) ^ n| = |w.im| * (2 : ℝ) ^ n := by
      rw [abs_mul, abs_of_pos hd]
    have hlo : -(|w.im| * (2 : ℝ) ^ n) ≤ w.im * (2 : ℝ) ^ n := by
      rw [← habs]; exact neg_abs_le _
    have hhi : w.im * (2 : ℝ) ^ n ≤ |w.im| * (2 : ℝ) ^ n := by
      rw [← habs]; exact le_abs_self _
    have hj1 : (-R : ℝ) ≤ (j : ℝ) := by linarith
    have hj2 : (j : ℝ) ≤ (R : ℝ) := by linarith
    exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩

/-- For `n ≥ 2`, `points U ∩ closure (points (win (points U ∩ rawGrid K n)))` is contained in
`points (win (points U ∩ rawGrid K (n - 1)))`. -/
theorem closure_rawGrid_win_subset (U : Window) (K : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    points U ∩ closure (points (win (points U ∩ rawGrid K n))) ⊆
      points (win (points U ∩ rawGrid K (n - 1))) := by
  intro z ⟨hzU, hzcl⟩
  have hzraw : z ∈ rawGrid K n :=
    (closure_minimal (interior_subset.trans inter_subset_right) (isClosed_rawGrid K n)) hzcl
  have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let Q : Set ℂ := points U ∩ {z' : ℂ | max |z'.re - z.re| |z'.im - z.im| < 1 / (2 : ℝ) ^ n}
  have hQopen : IsOpen Q := U.isOpen.inter <|
    isOpen_lt (Continuous.max ((Complex.continuous_re.sub continuous_const).abs)
      ((Complex.continuous_im.sub continuous_const).abs)) continuous_const
  have hzQ : z ∈ Q := ⟨hzU, by simp [show (0 : ℝ) < 1 / (2 : ℝ) ^ n by positivity]⟩
  have hQsub : Q ⊆ points U ∩ rawGrid K (n - 1) := fun z' ⟨hz'U, hz'd⟩ =>
    ⟨hz'U, rawGrid_thickening_subset K hn hzraw hz'd.le⟩
  exact interior_maximal hQsub hQopen hzQ

/-- The transition band `rawGrid K (n - 1) \ rawGrid K n` is ALWAYS bounded (both for bounded
and for unbounded `K`). -/
theorem isBounded_rawGrid_sdiff (K : Set ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Bornology.IsBounded (rawGrid K (n - 1) \ rawGrid K n) := by
  by_cases hKb : Bornology.IsBounded K
  · -- Bounded K: rawGrid K (n - 1) itself is bounded!
    obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : ℂ)
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := max R 0 + 6)).subset ?_
    intro z ⟨⟨i, j, hzij, hsel⟩, _⟩
    rcases hsel with ⟨w, hw, u, hu, hwu⟩ | ⟨hunb, _⟩
    · have hzw := dyadic_square_coord_dist hzij hw
      have huR : ‖u‖ ≤ max R 0 := by
        have := hR hu
        simp only [mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have h1 : 1 / (2 : ℝ) ^ (n - 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      have h2 : 2 / (2 : ℝ) ^ (n - 1) ≤ 2 := by
        rw [show (2 : ℝ) / (2 : ℝ) ^ (n - 1) = 2 * (1 / (2 : ℝ) ^ (n - 1)) by ring]
        linarith
      have hre : |z.re - u.re| ≤ 3 := by
        have : z.re - u.re = (z.re - w.re) + (w.re - u.re) := by ring
        rw [this]
        have h_1 : |z.re - w.re| ≤ 1 / (2 : ℝ) ^ (n - 1) := (le_max_left _ _).trans hzw
        have h_2 : |w.re - u.re| ≤ 2 / (2 : ℝ) ^ (n - 1) := (le_max_left _ _).trans hwu
        linarith [abs_add_le (z.re - w.re) (w.re - u.re)]
      have him : |z.im - u.im| ≤ 3 := by
        have : z.im - u.im = (z.im - w.im) + (w.im - u.im) := by ring
        rw [this]
        have h_1 : |z.im - w.im| ≤ 1 / (2 : ℝ) ^ (n - 1) := (le_max_right _ _).trans hzw
        have h_2 : |w.im - u.im| ≤ 2 / (2 : ℝ) ^ (n - 1) := (le_max_right _ _).trans hwu
        linarith [abs_add_le (z.im - w.im) (w.im - u.im)]
      simp only [mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖(z - u) + u‖ := by ring_nf
        _ ≤ ‖z - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ (|z.re - u.re| + |z.im - u.im|) + max R 0 :=
          add_le_add (by simpa using Complex.norm_le_abs_re_add_abs_im (z - u)) huR
        _ ≤ max R 0 + 6 := by linarith
    · exact (hunb hKb).elim
  · -- Unbounded K: every point with max |z.re| |z.im| ≥ 2^n + 1 lies in rawGrid K n!
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * ((2 : ℝ) ^ n + 1))).subset ?_
    intro z ⟨_, hzn⟩
    simp only [mem_closedBall, dist_zero_right]
    by_contra hgt
    push_neg at hgt
    apply hzn
    obtain ⟨i, j, hzij⟩ := exists_dyadic_square n z
    refine ⟨i, j, hzij, Or.inr ⟨hKb, fun w hw => ?_⟩⟩
    have hzw := dyadic_square_coord_dist hzij hw
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hmaxz : (2 : ℝ) ^ n + 1 < max |z.re| |z.im| := by
      have hnorm := Complex.norm_le_abs_re_add_abs_im z
      have hle : |z.re| + |z.im| ≤ 2 * max |z.re| |z.im| := by
        linarith [le_max_left |z.re| |z.im|, le_max_right |z.re| |z.im|]
      linarith
    have hdiff : max |z.re| |z.im| ≤ max |w.re| |w.im| + max |z.re - w.re| |z.im - w.im| := by
      refine max_le ?_ ?_
      · have : |z.re| ≤ |w.re| + |z.re - w.re| := by
          simpa [add_sub_cancel] using abs_add_le w.re (z.re - w.re)
        linarith [le_max_left |w.re| |w.im|, le_max_left |z.re - w.re| |z.im - w.im|]
      · have : |z.im| ≤ |w.im| + |z.im - w.im| := by
          simpa [add_sub_cancel] using abs_add_le w.im (z.im - w.im)
        linarith [le_max_right |w.re| |w.im|, le_max_right |z.re - w.re| |z.im - w.im|]
    linarith

/-- Smooth cutoff between `rawGrid K n` and `ℂ \ rawGrid K (n - 1)` for `n ≥ 2`:
`0 ≤ χ ≤ 1`, `tsupport χ ⊆ (rawGrid K n)ᶜ`, `tsupport (1 - χ) ⊆ interior (rawGrid K (n - 1))`,
and `fderiv ℝ χ` has compact support! -/
theorem exists_rawGrid_cutoff (K : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      tsupport χ ⊆ (rawGrid K n)ᶜ ∧
      tsupport (fun z => 1 - χ z) ⊆ interior (rawGrid K (n - 1)) ∧
      HasCompactSupport (fderiv ℝ χ) := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let δ : ℝ := 1 / (4 * (2 : ℝ) ^ n)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b : ContDiffBump (0 : ℂ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let ρ : ℂ → ℝ := b.normed volume
  let E : Set ℂ := (thickening (2 * δ) (rawGrid K n))ᶜ
  let χ : ℂ → ℝ := fun z => ∫ y, ρ (z - y) * E.indicator (fun _ => (1 : ℝ)) y
  have hρ_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := b.contDiff_normed
  have hρ_supp : tsupport ρ ⊆ closedBall (0 : ℂ) δ := by
    rw [b.tsupport_normed_eq]
  have hρ_nonneg : ∀ w, 0 ≤ ρ w := b.nonneg_normed
  have hρ_int : ∫ w, ρ w = 1 := b.integral_normed
  have hE_meas : MeasurableSet E := isOpen_thickening.isClosed_compl.measurableSet
  -- Express χ as convolution ρ ⋆ (E.indicator 1)
  have hχ_conv : χ = MeasureTheory.convolution ρ (E.indicator (fun _ => (1 : ℝ)))
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext z
    simp only [χ, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun t => ρ t * E.indicator (fun _ => (1 : ℝ)) (z - t)) volume z
    simpa [sub_sub_cancel] using hsub
  have hχ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := by
    rw [hχ_conv]
    have hloc : LocallyIntegrable (E.indicator (fun _ => (1 : ℝ))) volume :=
      (locallyIntegrable_const (1 : ℝ)).indicator hE_meas
    exact (b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) hρ_cont hloc
  have hχ_bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := by
    intro z
    have h_int_sub : Integrable (fun y => ρ (z - y)) volume :=
      (hρ_cont.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℂ))
        (b.hasCompactSupport_normed (μ := volume))).comp_sub_left z
    have h_int_prod : Integrable (fun y => ρ (z - y) * E.indicator (fun _ => (1 : ℝ)) y) volume := by
      refine h_int_sub.mono' (h_int_sub.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hE_meas)) ?_
      exact Eventually.of_forall fun y => by
        by_cases hy : y ∈ E
        · simp [hy, abs_of_nonneg (hρ_nonneg _)]
        · simp [hy, hρ_nonneg]
    constructor
    · refine integral_nonneg fun y => mul_nonneg (hρ_nonneg _) ?_
      by_cases hy : y ∈ E <;> simp [hy]
    · calc χ z ≤ ∫ y, ρ (z - y) := by
            refine integral_mono h_int_prod h_int_sub fun y => ?_
            by_cases hy : y ∈ E
            · simp [hy]
            · simp [hy, hρ_nonneg]
        _ = ∫ w, ρ w := MeasureTheory.integral_sub_left_eq_self ρ volume z
        _ = 1 := hρ_int
  have hχ_zero : ∀ z ∈ thickening δ (rawGrid K n), χ z = 0 := by
    intro z hz
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ E
    · have hnot : y ∉ thickening (2 * δ) (rawGrid K n) := hy
      have hgt : δ < dist z y := by
        obtain ⟨u, hu, hzu⟩ := mem_thickening_iff.1 hz
        by_contra hle
        push_neg at hle
        apply hnot
        exact mem_thickening_iff.2 ⟨u, hu, (dist_triangle_left y u z).trans_lt (by linarith)⟩
      have hρ0 : ρ (z - y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
        have hle := mem_closedBall_zero_iff.1 (hρ_supp hmem)
        rw [← dist_eq_norm] at hle
        linarith
      rw [hρ0, zero_mul]
      rfl
    · simp [hy]
  have hχ_one : ∀ z, z ∉ thickening (3 * δ) (rawGrid K n) → χ z = 1 := by
    intro z hz
    have heq : (fun y => ρ (z - y) * E.indicator (fun _ => (1 : ℝ)) y) = fun y => ρ (z - y) := by
      funext y
      by_cases hy : y ∈ E
      · simp [hy]
      · have hy' : y ∈ thickening (2 * δ) (rawGrid K n) := not_not.1 hy
        obtain ⟨u, hu, hyu⟩ := mem_thickening_iff.1 hy'
        have hgt : δ < dist z y := by
          by_contra hle
          push_neg at hle
          apply hz
          exact mem_thickening_iff.2 ⟨u, hu, (dist_triangle z y u).trans_lt (by linarith)⟩
        have hρ0 : ρ (z - y) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
          have hle := mem_closedBall_zero_iff.1 (hρ_supp hmem)
          rw [← dist_eq_norm] at hle
          linarith
        simp [hρ0]
    dsimp only [χ]
    rw [heq, MeasureTheory.integral_sub_left_eq_self ρ volume z, hρ_int]
  have hthick_sub : thickening (7 / 2 * δ) (rawGrid K n) ⊆ interior (rawGrid K (n - 1)) := by
    refine interior_maximal ?_ isOpen_thickening
    intro z hz
    obtain ⟨u, hu, hzu⟩ := mem_thickening_iff.1 hz
    refine rawGrid_thickening_subset K hn hu ?_
    have hre : |z.re - u.re| ≤ dist z u := by
      rw [dist_eq_norm]; exact Complex.abs_re_le_norm (z - u)
    have him : |z.im - u.im| ≤ dist z u := by
      rw [dist_eq_norm]; exact Complex.abs_im_le_norm (z - u)
    have h7 : 7 / 2 * δ ≤ 1 / (2 : ℝ) ^ n := by
      dsimp [δ]
      rw [show (7 : ℝ) / 2 * (1 / (4 * (2 : ℝ) ^ n)) = (7 / 8) * (1 / (2 : ℝ) ^ n) by ring]
      nlinarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ n by positivity]
    exact max_le (hre.trans (hzu.le.trans h7)) (him.trans (hzu.le.trans h7))
  have hsupp_χ' : tsupport χ ⊆ (rawGrid K n)ᶜ := by
    have hsub : Function.support χ ⊆ (thickening δ (rawGrid K n))ᶜ := fun z hz hmem =>
      hz (hχ_zero z hmem)
    exact (closure_minimal hsub isOpen_thickening.isClosed_compl).trans
      (compl_subset_compl.2 (self_subset_thickening hδ _))
  have hcth_sub : cthickening (3 * δ) (rawGrid K n) ⊆ thickening (7 / 2 * δ) (rawGrid K n) :=
    cthickening_subset_thickening' (by positivity) (by linarith) _
  have hsupp_one_sub : tsupport (fun z => 1 - χ z) ⊆ interior (rawGrid K (n - 1)) := by
    have hsub : Function.support (fun z => 1 - χ z) ⊆ cthickening (3 * δ) (rawGrid K n) := by
      intro z hz
      by_contra hnot
      have h1 := hχ_one z fun h => hnot (thickening_subset_cthickening _ _ h)
      exact hz (by simp [h1])
    have hcl : tsupport (fun z => 1 - χ z) ⊆ cthickening (3 * δ) (rawGrid K n) :=
      closure_minimal hsub isClosed_cthickening
    exact hcl.trans (hcth_sub.trans hthick_sub)
  have hsupp_fderiv : HasCompactSupport (fderiv ℝ χ) := by
    have hsub : Function.support (fderiv ℝ χ) ⊆
        cthickening (3 * δ) (rawGrid K n) \ thickening δ (rawGrid K n) := by
      intro z hz
      refine ⟨?_, ?_⟩
      · by_contra hnot
        have hev : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
          filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hnot] with w hw
          exact hχ_one w fun h => hw (thickening_subset_cthickening _ _ h)
        have hf0 : fderiv ℝ χ z = 0 := by
          rw [hev.fderiv_eq, fderiv_const_apply]
        exact hz hf0
      · intro hmem
        have hev : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_thickening.mem_nhds hmem] with w hw
          exact hχ_zero w hw
        have hf0 : fderiv ℝ χ z = 0 := by
          rw [hev.fderiv_eq, fderiv_const_apply]
        exact hz hf0
    have hsub2 : cthickening (3 * δ) (rawGrid K n) \ thickening δ (rawGrid K n) ⊆
        rawGrid K (n - 1) \ rawGrid K n := by
      intro z ⟨hz1, hz2⟩
      refine ⟨interior_subset (hthick_sub (hcth_sub hz1)),
        fun h => hz2 (self_subset_thickening hδ _ h)⟩
    have hbd : Bornology.IsBounded (Function.support (fderiv ℝ χ)) :=
      (isBounded_rawGrid_sdiff K (by omega)).subset (hsub.trans hsub2)
    rw [hasCompactSupport_def]
    exact isCompact_of_isClosed_isBounded isClosed_closure hbd.closure
  exact ⟨χ, hχ_smooth, hχ_bounds, hsupp_χ', hsupp_one_sub, hsupp_fderiv⟩

/-- The range of `K ↦ rawGrid K n` over all sets `K : Set ℂ` is countable! -/
theorem countable_range_rawGrid (n : ℕ) : (Set.range (fun K : Set ℂ => rawGrid K n)).Countable := by
  -- Every `rawGrid K n` is determined by the `Bool` flag `Bornology.IsBounded K` and a finite
  -- set of integer pairs `Finset (ℤ × ℤ)`:
  -- * if bounded: the finite set of selected squares;
  -- * if unbounded: the finite set of UNSELECTED squares (all squares outside `[-d-1, d+1]^2` are selected!).
  let d : ℝ := (2 : ℝ) ^ n
  let decode : Bool × Finset (ℤ × ℤ) → Set ℂ := fun p =>
    if p.1 then
      {z : ℂ | ∃ ij ∈ p.2, z ∈ sq n ij.1 ij.2}
    else
      {z : ℂ | ∃ i j : ℤ, z ∈ sq n i j ∧ (i, j) ∉ p.2}
  have hsub : Set.range (fun K : Set ℂ => rawGrid K n) ⊆ Set.range decode := by
    rintro _ ⟨K, rfl⟩
    by_cases hKb : Bornology.IsBounded K
    · obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : ℂ)
      let M : ℤ := ⌈(max R 0 + 4) * d⌉
      let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
      let F : Finset (ℤ × ℤ) := box.filter (fun ij => sel K n ij.1 ij.2)
      refine ⟨(true, F), ?_⟩
      ext z
      simp only [decode, ↓reduceIte, rawGrid, mem_setOf_eq, F, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨_, hsel⟩, hzij⟩
        exact ⟨i, j, hzij, hsel⟩
      · rintro ⟨i, j, hzij, hsel⟩
        refine ⟨(i, j), ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, hsel⟩, hzij⟩
        · rcases hsel with ⟨w, hw, u, hu, hwu⟩ | ⟨hunb, _⟩
          · have huR : ‖u‖ ≤ max R 0 := by
              have := hR hu; simp only [mem_closedBall, dist_zero_right] at this
              exact this.trans (le_max_left _ _)
            have h1 : 2 / d ≤ 2 := by
              rw [div_le_iff₀ (by positivity : 0 < d)]
              have : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
              linarith
            have hwre : |w.re| ≤ max R 0 + 2 := by
              have hure : |u.re| ≤ max R 0 := (Complex.abs_re_le_norm u).trans huR
              have : w.re = u.re + (w.re - u.re) := by ring
              rw [this]
              exact (abs_add_le _ _).trans (by linarith [le_max_left |w.re - u.re| |w.im - u.im|])
            have hM := Int.le_ceil ((max R 0 + 4) * d)
            have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
            have hw1 := hw.1.1; have hw2 := hw.1.2
            have habs : |w.re * d| = |w.re| * d := by rw [abs_mul, abs_of_pos (by positivity : 0 < d)]
            have hlo : -(|w.re| * d) ≤ w.re * d := by rw [← habs]; exact neg_abs_le _
            have hhi : w.re * d ≤ |w.re| * d := by rw [← habs]; exact le_abs_self _
            have hi1 : (-M : ℝ) ≤ (i : ℝ) := by nlinarith
            have hi2 : (i : ℝ) ≤ (M : ℝ) := by nlinarith
            exact ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩
          · exact (hunb hKb).elim
        · rcases hsel with ⟨w, hw, u, hu, hwu⟩ | ⟨hunb, _⟩
          · have huR : ‖u‖ ≤ max R 0 := by
              have := hR hu; simp only [mem_closedBall, dist_zero_right] at this
              exact this.trans (le_max_left _ _)
            have h1 : 2 / d ≤ 2 := by
              rw [div_le_iff₀ (by positivity : 0 < d)]
              have : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
              linarith
            have hwim : |w.im| ≤ max R 0 + 2 := by
              have huim : |u.im| ≤ max R 0 := (Complex.abs_im_le_norm u).trans huR
              have : w.im = u.im + (w.im - u.im) := by ring
              rw [this]
              exact (abs_add_le _ _).trans (by linarith [le_max_right |w.re - u.re| |w.im - u.im|])
            have hM := Int.le_ceil ((max R 0 + 4) * d)
            have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
            have hw1 := hw.2.1; have hw2 := hw.2.2
            have habs : |w.im * d| = |w.im| * d := by rw [abs_mul, abs_of_pos (by positivity : 0 < d)]
            have hlo : -(|w.im| * d) ≤ w.im * d := by rw [← habs]; exact neg_abs_le _
            have hhi : w.im * d ≤ |w.im| * d := by rw [← habs]; exact le_abs_self _
            have hj1 : (-M : ℝ) ≤ (j : ℝ) := by nlinarith
            have hj2 : (j : ℝ) ≤ (M : ℝ) := by nlinarith
            exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩
          · exact (hunb hKb).elim
    · let M : ℤ := ⌈(d + 2) * d⌉
      let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
      let F : Finset (ℤ × ℤ) := box.filter (fun ij => ¬ sel K n ij.1 ij.2)
      refine ⟨(false, F), ?_⟩
      ext z
      simp only [decode, Bool.false_eq_true, ↓reduceIte, rawGrid, mem_setOf_eq, F, Finset.mem_filter]
      refine ⟨fun ⟨i, j, hzij, hnot⟩ => ⟨i, j, hzij, ?_⟩,
              fun ⟨i, j, hzij, hsel⟩ => ⟨i, j, hzij, fun h => h.2 hsel⟩⟩
      by_contra hnsel
      apply hnot
      refine ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, hnsel⟩
      · have hnotext : ¬ (∀ w ∈ sq n i j, d ≤ max |w.re| |w.im|) := fun h => hnsel (Or.inr ⟨hKb, h⟩)
        push_neg at hnotext
        obtain ⟨w, hw, hwm⟩ := hnotext
        have hwre : |w.re| < d := (le_max_left _ _).trans_lt hwm
        have hM := Int.le_ceil ((d + 2) * d)
        have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
        have hw1 := hw.1.1; have hw2 := hw.1.2
        have habs : |w.re * d| = |w.re| * d := by rw [abs_mul, abs_of_pos (by positivity : 0 < d)]
        have hlo : -(|w.re| * d) ≤ w.re * d := by rw [← habs]; exact neg_abs_le _
        have hhi : w.re * d ≤ |w.re| * d := by rw [← habs]; exact le_abs_self _
        have hi1 : (-M : ℝ) ≤ (i : ℝ) := by nlinarith
        have hi2 : (i : ℝ) ≤ (M : ℝ) := by nlinarith
        exact ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩
      · have hnotext : ¬ (∀ w ∈ sq n i j, d ≤ max |w.re| |w.im|) := fun h => hnsel (Or.inr ⟨hKb, h⟩)
        push_neg at hnotext
        obtain ⟨w, hw, hwm⟩ := hnotext
        have hwim : |w.im| < d := (le_max_right _ _).trans_lt hwm
        have hM := Int.le_ceil ((d + 2) * d)
        have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
        have hw1 := hw.2.1; have hw2 := hw.2.2
        have habs : |w.im * d| = |w.im| * d := by rw [abs_mul, abs_of_pos (by positivity : 0 < d)]
        have hlo : -(|w.im| * d) ≤ w.im * d := by rw [← habs]; exact neg_abs_le _
        have hhi : w.im * d ≤ |w.im| * d := by rw [← habs]; exact le_abs_self _
        have hj1 : (-M : ℝ) ≤ (j : ℝ) := by nlinarith
        have hj2 : (j : ℝ) ≤ (M : ℝ) := by nlinarith
        exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩
  exact (Set.countable_range decode).mono hsub

/-- Consequently, `K ↦ win (points U ∩ rawGrid K n)` also has countable range! -/
theorem countable_range_rawGrid_win (U : Window) (n : ℕ) :
    (Set.range (fun K : Set ℂ => win (points U ∩ rawGrid K n))).Countable := by
  have h : Set.range (fun K : Set ℂ => win (points U ∩ rawGrid K n)) =
      (fun S => win (points U ∩ S)) '' Set.range (fun K : Set ℂ => rawGrid K n) := by
    ext W; simp
  rw [h]
  exact (countable_range_rawGrid n).image _

/-- Every compact subset `C ⊆ points U \ K` (where `points U \ K` is open) is eventually disjoint
from `closure (points (win (points U ∩ rawGrid K n)))` (in fact from `rawGrid K n`). -/
theorem exists_disjoint_rawGrid_of_compact {U : Window} {K C : Set ℂ}
    (hKopen : IsOpen (points U \ K)) (hC : IsCompact C) (hCU : C ⊆ points U \ K) :
    ∃ n : ℕ, Disjoint C (rawGrid K n) := by
  have hCK : C ⊆ (closure K)ᶜ := fun z hz hcl => by
    have := hKopen.inter_closure ⟨hCU hz, hcl⟩
    rw [sdiff_inter_self, closure_empty] at this
    exact this
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_thickening_subset_open isClosed_closure.isOpen_compl hCK
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : ℂ)
  have ht : Tendsto (fun n : ℕ => 6 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, mul_zero] using
      (tendsto_const_nhds (x := (6 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  have ht2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn1, hn2⟩ :=
    ((ht.eventually (gt_mem_nhds hδ)).and (ht2.eventually (eventually_gt_atTop (max R 0)))).exists
  refine ⟨n, Set.disjoint_left.2 fun z hzC hzG => ?_⟩
  obtain ⟨i, j, hzij, hsel⟩ := hzG
  rcases hsel with ⟨w, hw, u, hu, hwu⟩ | ⟨_, hall⟩
  · have hzw := dyadic_square_coord_dist hzij hw
    have hdist : dist u z < δ := by
      rw [dist_comm, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im (z - u)).trans_lt ?_
      have hre : |z.re - u.re| ≤ 3 / (2 : ℝ) ^ n := by
        have : z.re - u.re = (z.re - w.re) + (w.re - u.re) := by ring
        rw [this]
        have h1 := (abs_add_le (z.re - w.re) (w.re - u.re)).trans
          (add_le_add ((le_max_left _ _).trans hzw) ((le_max_left _ _).trans hwu))
        rwa [show (1 : ℝ) / (2 : ℝ) ^ n + 2 / (2 : ℝ) ^ n = 3 / (2 : ℝ) ^ n by ring] at h1
      have him : |z.im - u.im| ≤ 3 / (2 : ℝ) ^ n := by
        have : z.im - u.im = (z.im - w.im) + (w.im - u.im) := by ring
        rw [this]
        have h1 := (abs_add_le (z.im - w.im) (w.im - u.im)).trans
          (add_le_add ((le_max_right _ _).trans hzw) ((le_max_right _ _).trans hwu))
        rwa [show (1 : ℝ) / (2 : ℝ) ^ n + 2 / (2 : ℝ) ^ n = 3 / (2 : ℝ) ^ n by ring] at h1
      simp only [Complex.sub_re, Complex.sub_im]
      rw [show (6 : ℝ) / (2 : ℝ) ^ n = 3 / (2 : ℝ) ^ n + 3 / (2 : ℝ) ^ n by ring] at hn1
      linarith
    exact hsub (mem_thickening_iff.2 ⟨z, hzC, hdist⟩) (subset_closure hu)
  · have hzR : ‖z‖ ≤ max R 0 := by
      have := hR hzC; simp only [mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hmax : max |z.re| |z.im| ≤ ‖z‖ :=
      max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
    have hzb := hall z hzij
    linarith

/-- Consequently, `⋃ n, points U \ closure (points (win (points U ∩ rawGrid K n))) = points U \ K`
whenever `points U \ K` is open. -/
theorem iUnion_sdiff_closure_rawGrid_win {U : Window} {K : Set ℂ}
    (hKopen : IsOpen (points U \ K)) :
    (⋃ n : ℕ, points U \ closure (points (win (points U ∩ rawGrid K n)))) = points U \ K := by
  apply Subset.antisymm
  · refine iUnion_subset fun n z ⟨hzU, hzn⟩ => ⟨hzU, fun hzK => hzn ?_⟩
    exact subset_closure (inter_subset_rawGrid_win U K n ⟨hzU, hzK⟩)
  · intro z hz
    obtain ⟨n, hn⟩ := exists_disjoint_rawGrid_of_compact hKopen isCompact_singleton
      (singleton_subset_iff.2 hz)
    refine mem_iUnion.2 ⟨n, hz.1, fun hcl => ?_⟩
    have hraw : z ∈ rawGrid K n :=
      (closure_minimal (interior_subset.trans inter_subset_right) (isClosed_rawGrid K n)) hcl
    exact Set.disjoint_left.1 hn (mem_singleton z) hraw

end IGBlueprint.Lib.N25_1
