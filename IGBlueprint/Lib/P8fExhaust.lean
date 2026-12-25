import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.PrintedP8f

/-!
# One measurable exhaustion of the side of a line

For every window `D` and point `z` there are countably many windows `c j` and measurable indices `k y n` such that
`n ↦ c (k y n)` exhausts the component of `z` in the complement of the closure of the path `y` (seen from `z`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.P8f
open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV

/-- The complement in `D` of the closure of the path. -/
def lineCompl (D : Window) (y : OpenPath) : Set ℂ := points D \ closure (⋃ i, (y i).finiteTrace)

theorem isOpen_lineCompl (D : Window) (y : OpenPath) : IsOpen (lineCompl D y) :=
  D.isOpen.sdiff isClosed_closure

theorem points_win_open {S : Set ℂ} (h : IsOpen S) : points (win S) = S := h.interior_eq

theorem points_around_pre (U : Window) (z : ℂ) : points (around U z) = (fun w => w + z) ⁻¹' points U := by
  unfold around
  split_ifs with h
  · subst h
    exact (preimage_univ (f := fun w : ℂ => w + z)).symm
  · exact points_win_open (U.isOpen.preimage (continuous_add_const z))

theorem points_otherSide (D : Window) (z : ℂ) (y : OpenPath) :
    points (otherSide D z y) = connectedComponentIn (lineCompl D y) z :=
  points_win_open (isOpen_lineCompl D y).connectedComponentIn

/-! ## Polygonal paths -/

def poly : ℂ → List ℂ → ℂ → Set ℂ
  | a, [], w => segment ℝ a w
  | a, b :: l, w => segment ℝ a b ∪ poly b l w

theorem poly_facts (l : List ℂ) : ∀ a w : ℂ, a ∈ poly a l w ∧ w ∈ poly a l w ∧ IsPreconnected (poly a l w) ∧
    IsCompact (poly a l w) := by
  have seg (a w : ℂ) : IsPreconnected (segment ℝ a w) ∧ IsCompact (segment ℝ a w) := by
    refine ⟨(convex_segment a w).isPreconnected, ?_⟩
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  induction l with
  | nil => exact fun a w => ⟨left_mem_segment _ _ _, right_mem_segment _ _ _, (seg a w).1, (seg a w).2⟩
  | cons b l ih =>
    intro a w
    obtain ⟨h1, h2, h3, h4⟩ := ih b w
    exact ⟨Or.inl (left_mem_segment _ _ _), Or.inr h2,
      (seg a b).1.union b (right_mem_segment _ _ _) h1 h3, (seg a b).2.union h4⟩

theorem poly_snoc (l : List ℂ) : ∀ a d w : ℂ, poly a (l ++ [d]) w = poly a l d ∪ segment ℝ d w := by
  induction l with
  | nil => exact fun a d w => rfl
  | cons b l ih =>
    intro a d w
    show segment ℝ a b ∪ poly b (l ++ [d]) w = (segment ℝ a b ∪ poly b l d) ∪ segment ℝ d w
    rw [ih, union_assoc]

theorem segment_near {C : Set ℂ} (hC : IsOpen C) {a w : ℂ} (h : segment ℝ a w ⊆ C) :
    ∀ᶠ d in 𝓝 w, segment ℝ a d ⊆ C := by
  have hk : IsCompact (segment ℝ a w) := (poly_facts [] a w).2.2.2
  obtain ⟨δ, hδ, hs⟩ := hk.exists_cthickening_subset_open hC h
  filter_upwards [ball_mem_nhds w hδ] with d hd x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, hs01, rfl⟩ := hx
  refine hs (mem_cthickening_of_dist_le _ (AffineMap.lineMap a w s) δ _ ?_ ?_)
  · rw [segment_eq_image_lineMap]
    exact ⟨s, hs01, rfl⟩
  · have e : dist (AffineMap.lineMap a d s) (AffineMap.lineMap a w s) = s * dist d w := by
      rw [dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      have : (1 - s) • a + s • d - ((1 - s) • a + s • w) = s • (d - w) := by
        rw [smul_sub]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hs01.1]
    rw [e]
    have := mem_ball.1 hd
    calc s * dist d w ≤ 1 * dist d w := mul_le_mul_of_nonneg_right hs01.2 dist_nonneg
      _ ≤ δ := by rw [one_mul]; exact this.le

theorem poly_near {C : Set ℂ} (hC : IsOpen C) (l : List ℂ) :
    ∀ a w : ℂ, poly a l w ⊆ C → ∀ᶠ d in 𝓝 w, poly a l d ⊆ C := by
  induction l with
  | nil => exact fun a w h => segment_near hC h
  | cons b l ih =>
    intro a w h
    filter_upwards [ih b w (subset_union_right.trans h)] with d hd
    exact union_subset (subset_union_left.trans h) hd

/-- In an open connected set every two points are joined by a polygonal path with vertices in the dense sequence. -/
theorem exists_dense_poly {C : Set ℂ} (hC : IsOpen C) (hc : IsPreconnected C) {a w : ℂ} (ha : a ∈ C) (hw : w ∈ C) :
    ∃ l : List ℕ, poly a (l.map (TopologicalSpace.denseSeq ℂ)) w ⊆ C := by
  let R : Set ℂ := {w | ∃ l : List ℕ, poly a (l.map (TopologicalSpace.denseSeq ℂ)) w ⊆ C}
  have step : ∀ v w' : ℂ, ∀ ε > 0, ball v ε ⊆ C → w' ∈ R → w' ∈ ball v ε → v ∈ R := by
    rintro v w' ε hε hb ⟨l, hl⟩ hw'
    have h1 := poly_near hC _ a w' hl
    have h2 : ∀ᶠ d in 𝓝 w', d ∈ ball v ε := isOpen_ball.mem_nhds hw'
    obtain ⟨O, hO, hOo, hwO⟩ := _root_.eventually_nhds_iff.1 (h1.and h2)
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hOo ⟨w', hwO⟩
    refine ⟨l ++ [j], ?_⟩
    rw [List.map_append, List.map_singleton, poly_snoc]
    exact union_subset (hO _ hj).1
      (((convex_ball v ε).segment_subset (hO _ hj).2 (mem_ball_self hε)).trans hb)
  have haR : a ∈ R := ⟨[], by
    show segment ℝ a a ⊆ C
    rw [segment_same]; exact singleton_subset_iff.2 ha⟩
  have hRo : IsOpen (C ∩ R) := by
    refine isOpen_iff.2 fun v hv => ?_
    obtain ⟨ε, hε, hb⟩ := isOpen_iff.1 hC v hv.1
    refine ⟨ε / 2, half_pos hε, fun u hu => ?_⟩
    have huC : u ∈ C := hb (ball_subset_ball (half_le_self hε.le) hu)
    have hsub : ball u (ε / 2) ⊆ C := by
      refine (ball_subset_ball' ?_).trans hb
      have := mem_ball.1 hu
      linarith
    exact ⟨huC, step u v _ (half_pos hε) hsub hv.2 (by rw [mem_ball, dist_comm]; exact mem_ball.1 hu)⟩
  have hNo : IsOpen (C \ R) := by
    refine isOpen_iff.2 fun v hv => ?_
    obtain ⟨ε, hε, hb⟩ := isOpen_iff.1 hC v hv.1
    exact ⟨ε, hε, fun u hu => ⟨hb hu, fun huR => hv.2 (step v u ε hε hb huR hu)⟩⟩
  have hsub : C ⊆ C ∩ R := by
    refine hc.subset_left_of_subset_union hRo hNo (disjoint_sdiff_right.mono_left inter_subset_right)
      (fun x hx => ?_) ⟨a, ha, ha, haR⟩
    by_cases h : x ∈ R
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  exact (hsub hw).2

/-! ## Measurability -/

theorem measurableSet_subset_lineCompl (D : Window) {M : Set ℂ} (hM : IsCompact M) :
    MeasurableSet {y : OpenPath | M ⊆ lineCompl D y} := by
  have e : {y : OpenPath | M ⊆ lineCompl D y} = {_y : OpenPath | M ⊆ points D} ∩
      ⋃ m : ℕ, ⋂ i : ℕ, {y : OpenPath | Disjoint (y i).finiteTrace (cthickening (1 / (m + 1 : ℝ)) M)} := by
    ext y
    simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_iInter, lineCompl, subset_diff]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩
    · obtain ⟨δ, hδ, hd⟩ := h.exists_cthickenings hM isClosed_closure
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun i => ?_⟩
      refine (hd.symm.mono ?_ (cthickening_mono hm.le M))
      exact ((subset_iUnion (fun i => (y i).finiteTrace) i).trans subset_closure).trans
        (self_subset_cthickening _)
    · refine disjoint_left.2 fun w hw hc => ?_
      obtain ⟨s, hs, hsw⟩ := Metric.mem_closure_iff.1 hc (1 / (m + 1 : ℝ)) (by positivity)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hs
      exact disjoint_left.1 (hm i) hi
        (mem_cthickening_of_dist_le _ w _ _ hw (by rw [dist_comm]; exact hsw.le))
  rw [e]
  refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i => ?_)
  exact (N4_1.measurableSet_disjoint_finiteTrace isClosed_cthickening).preimage (measurable_pi_apply i)

theorem measurableSet_subset_side (D : Window) (z w : ℂ) {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hw : w ∈ K) : MeasurableSet {y : OpenPath | K ⊆ connectedComponentIn (lineCompl D y) z} := by
  have e : {y : OpenPath | K ⊆ connectedComponentIn (lineCompl D y) z} =
      ⋃ l : List ℕ, {y : OpenPath | poly z (l.map (TopologicalSpace.denseSeq ℂ)) w ∪ K ⊆ lineCompl D y} := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      have hwC := h hw
      have hz : z ∈ lineCompl D y := by
        by_contra hz
        rw [connectedComponentIn_eq_empty hz] at hwC
        exact hwC
      obtain ⟨l, hl⟩ := exists_dense_poly (isOpen_lineCompl D y).connectedComponentIn
        isPreconnected_connectedComponentIn (mem_connectedComponentIn hz) hwC
      exact ⟨l, union_subset (hl.trans (connectedComponentIn_subset _ _))
        (h.trans (connectedComponentIn_subset _ _))⟩
    · rintro ⟨l, hl⟩
      obtain ⟨h1, h2, h3, -⟩ := poly_facts (l.map (TopologicalSpace.denseSeq ℂ)) z w
      exact subset_union_right.trans ((h3.union w h2 hw hKc).subset_connectedComponentIn (Or.inl h1) hl)
  rw [e]
  exact MeasurableSet.iUnion fun l =>
    measurableSet_subset_lineCompl D (((poly_facts _ z w).2.2.2).union hK)

/-! ## The grid -/

def gp (n : ℕ) (t : ℤ × ℤ) : ℂ := ⟨t.1 / 2 ^ n, t.2 / 2 ^ n⟩

def gbox (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(4 ^ (n + 1) : ℤ)) (4 ^ (n + 1)) ×ˢ Finset.Icc (-(4 ^ (n + 1) : ℤ)) (4 ^ (n + 1))

def gU (n : ℕ) (T : Finset (ℤ × ℤ)) : Set ℂ := ⋃ t ∈ T, ball (gp n t) (1 / 2 ^ n)

def gV (n : ℕ) (T : Finset (ℤ × ℤ)) : Set ℂ := connectedComponentIn (gU n T) 0

theorem isOpen_gU (n : ℕ) (T : Finset (ℤ × ℤ)) : IsOpen (gU n T) :=
  isOpen_biUnion fun _ _ => isOpen_ball

theorem isOpen_gV (n : ℕ) (T : Finset (ℤ × ℤ)) : IsOpen (gV n T) := (isOpen_gU n T).connectedComponentIn

def gT (S : Set ℂ) (n : ℕ) : Finset (ℤ × ℤ) := (gbox n).filter fun t => closedBall (gp n t) (4 / 2 ^ n) ⊆ S

theorem near_gp (n : ℕ) (w : ℂ) : ∃ t : ℤ × ℤ, dist w (gp n t) < 1 / 2 ^ n ∧
    |(t.1 : ℝ) - w.re * 2 ^ n| ≤ 1 / 2 ∧ |(t.2 : ℝ) - w.im * 2 ^ n| ≤ 1 / 2 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hr (x : ℝ) : |(round x : ℝ) - x| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round x
  refine ⟨(round (w.re * 2 ^ n), round (w.im * 2 ^ n)), ?_, hr _, hr _⟩
  have key (x : ℝ) : |x - (round (x * 2 ^ n) : ℝ) / 2 ^ n| ≤ 1 / 2 / 2 ^ n := by
    have e : x - (round (x * 2 ^ n) : ℝ) / 2 ^ n = (x * 2 ^ n - round (x * 2 ^ n)) / 2 ^ n := by
      field_simp
    rw [e, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right (abs_sub_round _) h2.le
  have k1 := pow_le_pow_left₀ (abs_nonneg _) (key w.re) 2
  have k2 := pow_le_pow_left₀ (abs_nonneg _) (key w.im) 2
  rw [sq_abs] at k1 k2
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hp : (0 : ℝ) < (1 / 2 ^ n) ^ 2 := by positivity
  have e : (1 / 2 / 2 ^ n : ℝ) ^ 2 = (1 / 2 ^ n) ^ 2 / 4 := by ring
  rw [e] at k1 k2
  simp only [Complex.sub_re, Complex.sub_im, gp]
  nlinarith

theorem abs_coord_le {a b : ℂ} {r : ℝ} (h : dist a b ≤ r) : |a.re - b.re| ≤ r ∧ |a.im - b.im| ≤ r := by
  rw [dist_eq_norm] at h
  exact ⟨(Complex.abs_re_le_norm (a - b)).trans h, (Complex.abs_im_le_norm (a - b)).trans h⟩

/-- One grid step: a point of the closure at level `n` lies in the union at level `n + 1`. -/
theorem closure_gU_subset (S : Set ℂ) (n : ℕ) : closure (gU n (gT S n)) ⊆ gU (n + 1) (gT S (n + 1)) := by
  intro w hw
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hc : closure (gU n (gT S n)) ⊆ ⋃ t ∈ gT S n, closedBall (gp n t) (1 / 2 ^ n) := by
    refine closure_minimal (iUnion₂_mono fun _ _ => ball_subset_closedBall) ?_
    exact (gT S n).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall
  obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 (hc hw)
  obtain ⟨hbox, hS⟩ := Finset.mem_filter.1 ht
  obtain ⟨s, hs, -, -⟩ := near_gp (n + 1) w
  have ea : (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by rw [pow_succ]; ring
  have hd : dist (gp (n + 1) s) (gp n t) ≤ 1 / 2 ^ n / 2 + 1 / 2 ^ n := by
    refine (dist_triangle _ w _).trans (add_le_add ?_ (mem_closedBall.1 hwt))
    rw [dist_comm, ← ea]; exact hs.le
  refine mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨?_, ?_⟩, mem_ball.2 hs⟩
  · have hb : (4 : ℤ) ≤ 4 ^ (n + 1) := by
      calc (4 : ℤ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have coord (a b : ℤ) (ha : |a| ≤ 4 ^ (n + 1))
        (h : |(b : ℝ) / 2 ^ (n + 1) - (a : ℝ) / 2 ^ n| ≤ 1 / 2 ^ n / 2 + 1 / 2 ^ n) :
        |b| ≤ 4 ^ (n + 1 + 1) := by
      have e : (b : ℝ) / 2 ^ (n + 1) - (a : ℝ) / 2 ^ n = ((b : ℝ) - 2 * a) / 2 ^ (n + 1) := by
        rw [pow_succ]; field_simp
      have e' : (1 : ℝ) / 2 ^ n / 2 + 1 / 2 ^ n = 3 / 2 ^ (n + 1) := by
        rw [pow_succ]; field_simp; ring
      rw [e, e', abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1)),
        div_le_div_iff_of_pos_right (by positivity)] at h
      have h' : |b - 2 * a| ≤ 3 := by exact_mod_cast h
      have h4 : (4 : ℤ) ^ (n + 1 + 1) = 4 ^ (n + 1) * 4 := pow_succ _ _
      rw [abs_le] at h' ha ⊢
      constructor <;> omega
    obtain ⟨b1, b2⟩ := Finset.mem_product.1 hbox
    obtain ⟨c1, c2⟩ := abs_coord_le hd
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 (coord _ _ (abs_le.2 (Finset.mem_Icc.1 b1)) c1)),
      Finset.mem_Icc.2 (abs_le.1 (coord _ _ (abs_le.2 (Finset.mem_Icc.1 b2)) c2))⟩
  · refine (closedBall_subset_closedBall' ?_).trans hS
    have e4 : (4 : ℝ) / 2 ^ (n + 1) = 2 * (1 / 2 ^ n) := by rw [pow_succ]; field_simp; ring
    have e5 : (4 : ℝ) / 2 ^ n = 4 * (1 / 2 ^ n) := by ring
    have : (0 : ℝ) < 1 / 2 ^ n := by positivity
    rw [e4, e5]
    linarith

theorem gU_subset (S : Set ℂ) (n : ℕ) : gU n (gT S n) ⊆ S := by
  refine iUnion₂_subset fun t ht => ?_
  refine (ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)).trans (Finset.mem_filter.1 ht).2
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- A compact connected set through `0` in an open `S` is inside the component at all fine levels. -/
theorem compact_subset_gV {S K : Set ℂ} (hS : IsOpen S) (hK : IsCompact K) (hKc : IsPreconnected K)
    (h0 : (0 : ℂ) ∈ K) (hKS : K ⊆ S) : ∀ᶠ m in atTop, K ⊆ gV m (gT S m) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hS hKS
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have t2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [t2.eventually_ge_atTop (5 / δ), t2.eventually_ge_atTop (R + 1)] with m hm hmR
  refine hKc.subset_connectedComponentIn h0 fun k hk => ?_
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨s, hs, hs1, hs2⟩ := near_gp m k
  refine mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨?_, ?_⟩, mem_ball.2 hs⟩
  · have hk' : ‖k‖ ≤ R := by simpa using hR hk
    have coord (b : ℤ) (x : ℝ) (hx : |x| ≤ R) (h : |(b : ℝ) - x * 2 ^ m| ≤ 1 / 2) : |b| ≤ 4 ^ (m + 1) := by
      have h1 : |x * 2 ^ m| ≤ R * 2 ^ m := by
        rw [abs_mul, abs_of_pos h2]; exact mul_le_mul_of_nonneg_right hx h2.le
      have h3 : |(b : ℝ)| ≤ R * 2 ^ m + 1 := by
        have := abs_sub_abs_le_abs_sub (b : ℝ) (x * 2 ^ m); linarith
      have h4 : (4 : ℝ) ^ (m + 1) = 4 * (2 ^ m * 2 ^ m) := by
        rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      have h5 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      have h6 : |(b : ℝ)| ≤ (4 : ℝ) ^ (m + 1) := by
        rw [h4]; nlinarith [mul_le_mul_of_nonneg_right (show R ≤ 2 ^ m by linarith) h2.le]
      exact_mod_cast h6
    exact Finset.mem_product.2
      ⟨Finset.mem_Icc.2 (abs_le.1 (coord _ _ ((Complex.abs_re_le_norm k).trans hk') hs1)),
        Finset.mem_Icc.2 (abs_le.1 (coord _ _ ((Complex.abs_im_le_norm k).trans hk') hs2))⟩
  · refine fun x hx => hsub (mem_cthickening_of_dist_le x k δ K hk ?_)
    have h1 : dist x k ≤ 4 / 2 ^ m + 1 / 2 ^ m :=
      (dist_triangle x (gp m s) k).trans (add_le_add (mem_closedBall.1 hx) (by rw [dist_comm]; exact hs.le))
    refine h1.trans ?_
    rw [← add_div, div_le_iff₀ h2]
    rw [div_le_iff₀ hδ] at hm
    linarith

/-! ## The exhaustion -/

/-- The set `D`-component of `z`, seen from `z`. -/
def sideAt (D : Window) (z : ℂ) (y : OpenPath) : Set ℂ :=
  (fun w => w + z) ⁻¹' connectedComponentIn (lineCompl D y) z

theorem points_around_side (D : Window) (z : ℂ) (y : OpenPath) :
    points (around (otherSide D z y) z) = sideAt D z y := by
  rw [points_around_pre, points_otherSide]; rfl

theorem sideAt_eq (D : Window) (z : ℂ) (y : OpenPath) :
    sideAt D z y = (Homeomorph.addRight z) ⁻¹' connectedComponentIn (lineCompl D y) z := rfl

theorem isOpen_sideAt (D : Window) (z : ℂ) (y : OpenPath) : IsOpen (sideAt D z y) :=
  (isOpen_lineCompl D y).connectedComponentIn.preimage (continuous_add_const z)

theorem measurableSet_good (D : Window) (z : ℂ) (n : ℕ) (t : ℤ × ℤ) :
    MeasurableSet {y : OpenPath | closedBall (gp n t) (4 / 2 ^ n) ⊆ sideAt D z y} := by
  have hr : (0 : ℝ) ≤ 4 / 2 ^ n := by positivity
  have e : {y : OpenPath | closedBall (gp n t) (4 / 2 ^ n) ⊆ sideAt D z y} =
      {y | closedBall (gp n t + z) (4 / 2 ^ n) ⊆ connectedComponentIn (lineCompl D y) z} := by
    ext y
    simp only [mem_setOf_eq]
    have : (fun w => w + z) '' closedBall (gp n t) (4 / 2 ^ n) = closedBall (gp n t + z) (4 / 2 ^ n) :=
      (IsometryEquiv.addRight z).image_closedBall _ _
    rw [← this, image_subset_iff]; rfl
  rw [e]
  exact measurableSet_subset_side D z _ (isCompact_closedBall _ _) (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self hr)

def gidx (q : ℕ × Finset (ℤ × ℤ)) : ℕ := Encodable.encode q

def gwin (j : ℕ) : Window :=
  let q := (Encodable.decode (α := ℕ × Finset (ℤ × ℤ)) j).getD (0, ∅)
  win (gV q.1 q.2)

theorem points_gwin (q : ℕ × Finset (ℤ × ℤ)) : points (gwin (gidx q)) = gV q.1 q.2 := by
  simp only [gwin, gidx, Encodable.encodek, Option.getD_some]
  exact points_win_open (isOpen_gV _ _)

/-- **One exhaustion for all sides**, from countably many windows, chosen measurably in the path. -/
theorem exists_side_exhaustion (D : Window) (z : ℂ) :
    ∃ (c : ℕ → Window) (k : OpenPath → ℕ → ℕ), (∀ n, Measurable fun y => k y n) ∧
      SideExhausts D z (fun y n => c (k y n)) := by
  let T : OpenPath → ℕ → Finset (ℤ × ℤ) := fun y n => gT (sideAt D z y) n
  let N : OpenPath → ℕ := fun y => if h : ∃ N, (0 : ℂ) ∈ gU N (T y N) then Nat.find h else 0
  refine ⟨gwin, fun y n => gidx (N y + n, T y (N y + n)), fun n => ?_, ?_⟩
  · have hT (m : ℕ) (F : Finset (ℤ × ℤ)) : MeasurableSet {y : OpenPath | T y m = F} := by
      have e : {y : OpenPath | T y m = F} = ⋂ t, {y | t ∈ T y m ↔ t ∈ F} := by
        ext y; simp [Finset.ext_iff]
      rw [e]
      refine MeasurableSet.iInter fun t => ?_
      have ht : MeasurableSet {y : OpenPath | t ∈ T y m} := by
        have e' : {y : OpenPath | t ∈ T y m} =
            {_y | t ∈ gbox m} ∩ {y | closedBall (gp m t) (4 / 2 ^ m) ⊆ sideAt D z y} := by
          ext y; simp [T, gT]
        rw [e']
        exact (MeasurableSet.const _).inter (measurableSet_good D z m t)
      by_cases h : t ∈ F
      · simpa [h] using ht
      · have e' : {y : OpenPath | t ∈ T y m ↔ t ∈ F} = {y | t ∈ T y m}ᶜ := by
          ext y; simp [h]
        rw [e']; exact ht.compl
    have h0 (m : ℕ) : MeasurableSet {y : OpenPath | (0 : ℂ) ∈ gU m (T y m)} := by
      have e : {y : OpenPath | (0 : ℂ) ∈ gU m (T y m)} = ⋃ F : Finset (ℤ × ℤ), {y | T y m = F} ∩ {_y | (0 : ℂ) ∈ gU m F} := by
        ext y; simp
      rw [e]
      exact MeasurableSet.iUnion fun F => (hT m F).inter (MeasurableSet.const _)
    have hN : Measurable N := by
      refine measurable_to_countable' fun m => ?_
      have e : N ⁻¹' {m} = ({y | (0 : ℂ) ∈ gU m (T y m)} ∩ ⋂ i ∈ Finset.range m, {y | (0 : ℂ) ∈ gU i (T y i)}ᶜ) ∪
          ({_y | m = 0} ∩ ⋂ i, {y | (0 : ℂ) ∈ gU i (T y i)}ᶜ) := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq, mem_iInter,
          Finset.mem_range, mem_compl_iff, N]
        split_ifs with h
        · rw [Nat.find_eq_iff]
          exact ⟨fun h' => Or.inl h', fun h' => h'.resolve_right fun ⟨_, hn⟩ => h.elim hn⟩
        · push Not at h
          exact ⟨fun hm => Or.inr ⟨hm.symm, h⟩, fun h' => h'.elim (fun h'' => (h m h''.1).elim) fun h'' => h''.1.symm⟩
      rw [e]
      exact ((h0 m).inter (Finset.measurableSet_biInter _ fun i _ => (h0 i).compl)).union
        ((MeasurableSet.const _).inter (MeasurableSet.iInter fun i => (h0 i).compl))
    refine measurable_to_countable' fun j => ?_
    have e : (fun y => gidx (N y + n, T y (N y + n))) ⁻¹' {j} =
        ⋃ m : ℕ, ⋃ F : Finset (ℤ × ℤ), {_y | gidx (m, F) = j} ∩ (N ⁻¹' {a | a + n = m} ∩ {y | T y m = F}) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      constructor
      · exact fun h => ⟨N y + n, T y (N y + n), h, rfl, rfl⟩
      · rintro ⟨m, F, h, hm, hF⟩
        rw [hm, hF]; exact h
    rw [e]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun F =>
      (MeasurableSet.const _).inter ((hN (MeasurableSet.of_discrete)).inter (hT m F))
  · intro y hz
    have hzc : z ∈ connectedComponentIn (lineCompl D y) z := by rwa [points_otherSide] at hz
    have hzA : z ∈ lineCompl D y := connectedComponentIn_subset _ _ hzc
    let S := sideAt D z y
    have hSo : IsOpen S := isOpen_sideAt D z y
    have h0S : (0 : ℂ) ∈ S := by
      show 0 + z ∈ connectedComponentIn (lineCompl D y) z
      rwa [zero_add]
    have hSc : IsConnected S := by
      have h : IsConnected (connectedComponentIn (lineCompl D y) z) := isConnected_connectedComponentIn_iff.2 hzA
      show IsConnected (sideAt D z y)
      rw [sideAt_eq, ← (Homeomorph.addRight z).image_symm]
      exact h.image _ (Homeomorph.addRight z).symm.continuous.continuousOn
    have hex : ∃ N, (0 : ℂ) ∈ gU N (T y N) := by
      obtain ⟨m, hm⟩ := (compact_subset_gV hSo isCompact_singleton isPreconnected_singleton
        (mem_singleton 0) (singleton_subset_iff.2 h0S)).exists
      exact ⟨m, connectedComponentIn_subset _ _ (hm (mem_singleton 0))⟩
    have hstep (m : ℕ) : closure (gU m (T y m)) ⊆ gU (m + 1) (T y (m + 1)) := closure_gU_subset S m
    have h0 (n : ℕ) : (0 : ℂ) ∈ gU (N y + n) (T y (N y + n)) := by
      induction n with
      | zero =>
        have : N y = Nat.find hex := dif_pos hex
        rw [Nat.add_zero, this]; exact Nat.find_spec hex
      | succ n ih => exact hstep _ (subset_closure ih)
    have hV (n : ℕ) : closure (gV (N y + n) (T y (N y + n))) ⊆ gV (N y + (n + 1)) (T y (N y + (n + 1))) := by
      have hc : IsPreconnected (closure (gV (N y + n) (T y (N y + n)))) :=
        isPreconnected_connectedComponentIn.closure
      refine hc.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn (h0 n))) ?_
      exact (closure_mono (connectedComponentIn_subset _ _)).trans (hstep _)
    have hVS (n : ℕ) : gV (N y + n) (T y (N y + n)) ⊆ S :=
      (connectedComponentIn_subset _ _).trans (gU_subset S _)
    have hcS (n : ℕ) : closure (gV (N y + n) (T y (N y + n))) ⊆ S := (hV n).trans (hVS (n + 1))
    have hcK (n : ℕ) : IsCompact (closure (gV (N y + n) (T y (N y + n)))) := by
      refine Bornology.IsBounded.isCompact_closure ?_
      refine Bornology.IsBounded.subset ?_ (connectedComponentIn_subset _ _)
      exact (Bornology.isBounded_biUnion_finset _).2 fun _ _ => isBounded_ball
    have hS : points (around (otherSide D z y) z) = S := points_around_side D z y
    refine ⟨fun n => ?_, ?_⟩
    · simp only [exitWindow, insideCompactly, points_gwin, hS]
      exact ⟨⟨mem_connectedComponentIn (h0 n), isConnected_connectedComponentIn_iff.2 (h0 n), hcK n, hcS n⟩,
        hcK n, hV n⟩
    · simp only [points_gwin, hS]
      refine Subset.antisymm (iUnion_subset hVS) fun w hw => ?_
      have hp : IsPathConnected S := (hSo.isConnected_iff_isPathConnected).1 hSc
      obtain ⟨γ, hγ⟩ := hp.joinedIn 0 h0S w hw
      have hr : IsCompact (range γ) := isCompact_range γ.continuous
      have hrS : range γ ⊆ S := range_subset_iff.2 hγ
      obtain ⟨M, hM⟩ := eventually_atTop.1 (compact_subset_gV hSo hr
        (isPreconnected_range γ.continuous) ⟨0, γ.source⟩ hrS)
      exact mem_iUnion.2 ⟨M, hM (N y + M) (Nat.le_add_left _ _) ⟨1, γ.target⟩⟩

end IGBlueprint.Lib.P8f
