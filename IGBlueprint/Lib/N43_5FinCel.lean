import IGBlueprint.Lib.N43_5FinNea
import InteractingSLE.WangWu.NonBoundaryPartition

/-!
# Node 43.5, `FillStep`: the pieces of a test

A test `φ` is the sum of small pieces (`pouTest`). For two relatively closed sets which meet only at `z`, and for pieces which are
small enough: the pieces near `z` or near the first set have a sum of small variance off the first set, the pieces near the second set
and not near `z` have a sum of small variance off the second set, and no piece belongs to both groups (`geo`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint
open InteractingSLE.WangWu (pouTest pouSq pouIdx pouCentre pouCell pouTest_apply sum_pouTest testOn_sum_apply)

/-- The cell of a piece. -/
def cel (n : ℕ) (k : ℤ × ℤ) : Set ℂ := H ∩ ball (pouCentre n k) (2 / 2 ^ n)

theorem isOpen_cel (n : ℕ) (k : ℤ × ℤ) : IsOpen (cel n k) := QuantumZipper.isOpen_H.inter isOpen_ball

/-- The mesh. -/
def msh (n : ℕ) : ℝ := 4 / 2 ^ n

theorem msh_pos (n : ℕ) : 0 < msh n := by unfold msh; positivity

theorem dist_cel {n : ℕ} {k : ℤ × ℤ} {a b : ℂ} (ha : a ∈ cel n k) (hb : b ∈ cel n k) : dist a b < msh n := by
  have h := (dist_triangle_right a b (pouCentre n k)).trans_lt (add_lt_add (mem_ball.1 ha.2) (mem_ball.1 hb.2))
  have e : (2 : ℝ) / 2 ^ n + 2 / 2 ^ n = msh n := by unfold msh; ring
  rwa [e] at h

theorem tendsto_msh : Tendsto msh atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 4
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  unfold msh
  rw [one_div, inv_pow]
  rfl

theorem msh_anti : Antitone msh := fun n m h => by
  unfold msh
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem piece_cel (φ : HTest) (n : ℕ) (k : ℤ × ℤ) : tsupport (pouTest φ n k) ⊆ cel n k := fun w hw => by
  refine ⟨(pouTest φ n k).tsupport_subset hw, ?_⟩
  obtain ⟨h1, h2⟩ := (InteractingSLE.WangWu.tsupport_pouTest_subset φ n k hw).2
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have hab : ∀ x : ℝ, |x| * 2 ^ n = |x * 2 ^ n| := fun x => by rw [abs_mul, abs_of_pos h0]
  have e1 : |(w - pouCentre n k).re| ≤ 1 / 2 ^ n := by
    rw [Complex.sub_re, le_div_iff₀ h0, hab, sub_mul,
      show (pouCentre n k).re * 2 ^ n = k.1 by simp [pouCentre]]
    exact h1
  have e2 : |(w - pouCentre n k).im| ≤ 1 / 2 ^ n := by
    rw [Complex.sub_im, le_div_iff₀ h0, hab, sub_mul,
      show (pouCentre n k).im * 2 ^ n = k.2 by simp [pouCentre]]
    exact h2
  rw [mem_ball, dist_eq_norm]
  have h3 : ‖w - pouCentre n k‖ ^ 2 < (2 / 2 ^ n) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have a2 := mul_self_le_mul_self (abs_nonneg _) e1
    have a3 := mul_self_le_mul_self (abs_nonneg _) e2
    rw [abs_mul_abs_self] at a2 a3
    have h4 : (0 : ℝ) < 1 / 2 ^ n := by positivity
    have e : (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
    rw [e]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3

/-- A bound of the support. -/
theorem exists_rad (φ : HTest) : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  exact ⟨max R 1, lt_max_of_lt_right one_pos, hR.trans (ball_subset_ball (le_max_left _ _))⟩

def rad (φ : HTest) : ℝ := (exists_rad φ).choose

theorem rad_pos (φ : HTest) : 0 < rad φ := (exists_rad φ).choose_spec.1

theorem sub_rad (φ : HTest) : tsupport φ ⊆ ball 0 (rad φ) := (exists_rad φ).choose_spec.2

/-- The indices of the pieces which are not zero. -/
def ind (φ : HTest) (n : ℕ) : Finset (ℤ × ℤ) := (pouIdx ⌈rad φ * 2 ^ n⌉₊).filter fun k => pouTest φ n k ≠ 0

theorem sum_ind (φ : HTest) (n : ℕ) : ∑ k ∈ ind φ n, pouTest φ n k = φ := by
  rw [ind, Finset.sum_filter_ne_zero]
  exact sum_pouTest ((sub_rad φ).trans ball_subset_closedBall) (Nat.le_ceil _)

/-- A partial sum. -/
def par (φ : HTest) (n : ℕ) (Q : Finset (ℤ × ℤ)) : HTest := ∑ k ∈ Q, pouTest φ n k

theorem par_apply (φ : HTest) (n : ℕ) (Q : Finset (ℤ × ℤ)) (w : ℂ) : par φ n Q w = φ w * ∑ k ∈ Q, pouSq n k w := by
  rw [par, testOn_sum_apply, Finset.mul_sum]
  rfl

theorem par_bound {φ : HTest} {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : Q ⊆ ind φ n) (w : ℂ) : |par φ n Q w| ≤ |φ w| := by
  have h0 : ∀ k, 0 ≤ pouSq n k w := fun k => InteractingSLE.WangWu.pouSq_nonneg n k w
  have h1 : par φ n (pouIdx ⌈rad φ * 2 ^ n⌉₊) w = φ w := by
    rw [par, sum_pouTest ((sub_rad φ).trans ball_subset_closedBall) (Nat.le_ceil _)]
  by_cases hw : φ w = 0
  · rw [par_apply, hw, zero_mul]
  · rw [par_apply] at h1 ⊢
    have h2 : ∑ k ∈ pouIdx ⌈rad φ * 2 ^ n⌉₊, pouSq n k w = 1 := mul_left_cancel₀ hw (by rw [h1, mul_one])
    have h3 : ∑ k ∈ Q, pouSq n k w ≤ 1 := by
      rw [← h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hQ.trans (Finset.filter_subset _ _)) fun k _ _ => h0 k
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun k _ => h0 k)]
    exact mul_le_of_le_one_right (abs_nonneg _) h3

theorem par_ne {φ : HTest} {n : ℕ} {Q : Finset (ℤ × ℤ)} {w : ℂ} (h : par φ n Q w ≠ 0) : w ∈ tsupport φ ∧ ∃ k ∈ Q, w ∈ cel n k := by
  have h1 : ∃ k ∈ Q, pouTest φ n k w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    rw [par, testOn_sum_apply]
    exact Finset.sum_eq_zero hcon
  obtain ⟨k, hk, h2⟩ := h1
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul h2), k, hk, piece_cel φ n k (subset_tsupport _ h2)⟩

/-- The area near a relatively closed set, off this set, is small. -/
theorem area_near {S K : Set ℂ} (hS : IsOpen (H \ S)) (hK : IsCompact K) :
    Tendsto (fun n => volume.real ((H \ S) ∩ K ∩ thickening (msh n) (S ∩ H))) atTop (𝓝 0) := by
  set N : ℕ → Set ℂ := fun n => (H \ S) ∩ K ∩ thickening (msh n) (S ∩ H) with hN
  have h1 : ⋂ n, N n = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
    have hw' := mem_iInter.1 hw
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hS w (hw' 0).1.1
    obtain ⟨n, hn⟩ := (tendsto_msh.eventually (gt_mem_nhds hε)).exists
    obtain ⟨s, hs, h2⟩ := mem_thickening_iff.1 (hw' n).2
    exact (hb (mem_ball'.2 (h2.trans hn))).2 hs.1
  have h2 : Tendsto (fun n => volume (N n)) atTop (𝓝 (volume (⋂ n, N n))) :=
    tendsto_measure_iInter_atTop (fun n => ((hS.measurableSet.inter hK.measurableSet).inter isOpen_thickening.measurableSet).nullMeasurableSet)
      (fun n m h => inter_subset_inter_right _ (thickening_mono (msh_anti h) _))
      ⟨0, ((measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt hK.measure_lt_top).ne⟩
  rw [h1, measure_empty] at h2
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2

/-- The set `S` meets the cell. -/
def Tch (S : Set ℂ) (n : ℕ) (k : ℤ × ℤ) : Prop := ¬ Disjoint S (cel n k)

/-- The pieces near `z` or near `S₁`. -/
def grpA (φ : HTest) (z : ℂ) (ρ : ℝ) (n : ℕ) (S₁ : Set ℂ) : Finset (ℤ × ℤ) :=
  (ind φ n).filter fun k => Tch (ball z ρ) n k ∨ Tch S₁ n k

/-- The pieces near `S₂`, not near `z`. -/
def grpB (φ : HTest) (z : ℂ) (ρ : ℝ) (n : ℕ) (S₂ : Set ℂ) : Finset (ℤ × ℤ) :=
  (ind φ n).filter fun k => ¬ Tch (ball z ρ) n k ∧ Tch S₂ n k

/-- **The pieces.** -/
theorem geo (φ : HTest) (z : ℂ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ S₁ S₂ : Set ℂ, IsOpen (H \ S₁) → IsOpen (H \ S₂) →
    H ∩ S₁ ∩ S₂ ⊆ {z} → ∀ᶠ n in atTop, greenCov (H \ S₁) (par φ n (grpA φ z ρ n S₁)) (par φ n (grpA φ z ρ n S₁)) ≤ c ^ 2 ∧
      greenCov (H \ S₂) (par φ n (grpB φ z ρ n S₂)) (par φ n (grpB φ z ρ n S₂)) ≤ c ^ 2 ∧
      Disjoint (grpA φ z ρ n S₁) (grpB φ z ρ n S₂) := by
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  simp only [Real.norm_eq_abs] at hB
  set K := tsupport φ with hKd
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  have hKH : K ⊆ H := φ.tsupport_subset
  set C : ℝ := B ^ 2 * cst (rad φ) with hCd
  have hC : 0 ≤ C := by have := rad_pos φ; unfold C cst; positivity
  -- the radius
  have hr0 : Tendsto (fun ρ : ℝ => C * volume.real (ball z (2 * ρ))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => C * ((2 * ρ) ^ 2 * π)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun ρ : ℝ => C * ((2 * ρ) ^ 2 * π) := by fun_prop
      simpa using h.tendsto 0
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ' : (0 : ℝ) ≤ 2 * ρ := by have : (0 : ℝ) < ρ := hρ; linarith
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ']
    simp
  have hc2 : 0 < c ^ 2 / 2 := by positivity
  obtain ⟨ρ, hρs, hρ⟩ := ((hr0.eventually (gt_mem_nhds hc2)).and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  refine ⟨ρ, hρ, fun S₁ S₂ h1 h2 h12 => ?_⟩
  have small : ∀ {S : Set ℂ}, IsOpen (H \ S) → ∀ᶠ n in atTop, ∀ Q ⊆ ind φ n, (∀ k ∈ Q, Tch (ball z ρ) n k ∨ Tch S n k) →
      greenCov (H \ S) (par φ n Q) (par φ n Q) ≤ c ^ 2 := fun {S} hS => by
    have h3 := (area_near hS hK).const_mul C
    rw [mul_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds hc2), tendsto_msh.eventually (gt_mem_nhds hρ)] with n h4 h5 Q hQ hQt
    have h6 := green_small hS sdiff_subset (par φ n Q) (rad_pos φ) (fun w => (par_bound hQ w).trans (hB w))
      (fun w hw => by
        by_contra h
        exact hw (sub_rad φ (par_ne h).1))
    refine h6.trans ?_
    have h7 : (H \ S) ∩ {w | par φ n Q w ≠ 0} ⊆ ball z (2 * ρ) ∪ (H \ S) ∩ K ∩ thickening (msh n) (S ∩ H) := by
      rintro w ⟨hw1, hw2⟩
      obtain ⟨hwK, k, hk, hwk⟩ := par_ne hw2
      rcases hQt k hk with h | h
      · obtain ⟨a, ha1, ha2⟩ := not_disjoint_iff.1 h
        left
        have h8 := (dist_triangle w a z).trans_lt (add_lt_add (dist_cel hwk ha2) (mem_ball.1 ha1))
        exact mem_ball.2 (by linarith)
      · obtain ⟨a, ha1, ha2⟩ := not_disjoint_iff.1 h
        exact .inr ⟨⟨hw1, hwK⟩, mem_thickening_iff.2 ⟨a, ⟨ha1, ha2.1⟩, dist_cel hwk ha2⟩⟩
    have hfin : volume (ball z (2 * ρ) ∪ (H \ S) ∩ K ∩ thickening (msh n) (S ∩ H)) ≠ ⊤ :=
      (measure_union_lt_top measure_ball_lt_top
        ((measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt hK.measure_lt_top)).ne
    have h8 := (measureReal_mono h7 hfin).trans (measureReal_union_le _ _)
    have h9 := mul_le_mul_of_nonneg_left h8 hC
    rw [mul_add] at h9
    linarith
  -- the separation
  obtain ⟨r, hr, hrH⟩ := hK.exists_cthickening_subset_open QuantumZipper.isOpen_H hKH
  set K' := cthickening r K
  have hK' : IsCompact K' := hK.cthickening
  have hcp : ∀ {S : Set ℂ}, IsOpen (H \ S) → IsCompact (K' ∩ ((H \ S)ᶜ ∩ (ball z ρ)ᶜ)) := fun hS =>
    hK'.inter_right (hS.isClosed_compl.inter isOpen_ball.isClosed_compl)
  have hdj : Disjoint (K' ∩ ((H \ S₁)ᶜ ∩ (ball z ρ)ᶜ)) (K' ∩ ((H \ S₂)ᶜ ∩ (ball z ρ)ᶜ)) := by
    refine disjoint_left.2 fun w hw hw' => ?_
    have hwH : w ∈ H := hrH hw.1
    have a1 : w ∈ S₁ := by
      by_contra h
      exact hw.2.1 ⟨hwH, h⟩
    have a2 : w ∈ S₂ := by
      by_contra h
      exact hw'.2.1 ⟨hwH, h⟩
    have a3 : w = z := h12 ⟨⟨hwH, a1⟩, a2⟩
    exact hw.2.2 (a3 ▸ mem_ball_self hρ)
  obtain ⟨δ, hδ, hsep⟩ := hdj.exists_thickenings (hcp h1) (hcp h2).isClosed
  filter_upwards [small h1, small h2, tendsto_msh.eventually (gt_mem_nhds hr), tendsto_msh.eventually (gt_mem_nhds hδ)]
    with n a1 a2 a3 a4
  refine ⟨a1 _ (Finset.filter_subset _ _) fun k hk => (Finset.mem_filter.1 hk).2,
    a2 _ (Finset.filter_subset _ _) fun k hk => .inr (Finset.mem_filter.1 hk).2.2, ?_⟩
  refine Finset.disjoint_left.2 fun k hkA hkB => ?_
  obtain ⟨hkI, hkA⟩ := Finset.mem_filter.1 hkA
  obtain ⟨-, hkz, hkB⟩ := Finset.mem_filter.1 hkB
  obtain ⟨a, ha, ha'⟩ := not_disjoint_iff.1 (hkA.resolve_left hkz)
  obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 hkB
  have hne : pouTest φ n k ≠ 0 := (Finset.mem_filter.1 hkI).2
  obtain ⟨w, hw⟩ : ∃ w, pouTest φ n k w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext w; exact h w)
  have hwK : w ∈ K := subset_tsupport _ (left_ne_zero_of_mul hw)
  have hwc : w ∈ cel n k := piece_cel φ n k (subset_tsupport _ hw)
  have hin : ∀ {v}, v ∈ cel n k → v ∈ K' ∧ v ∉ ball z ρ := fun {v} hv =>
    ⟨thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨w, hwK, (dist_cel hv hwc).trans a3⟩),
      fun h => hkz (not_disjoint_iff.2 ⟨v, h, hv⟩)⟩
  have hb1 : b ∈ K' ∩ ((H \ S₂)ᶜ ∩ (ball z ρ)ᶜ) := ⟨(hin hb').1, fun h => h.2 hb, (hin hb').2⟩
  have ha1 : a ∈ K' ∩ ((H \ S₁)ᶜ ∩ (ball z ρ)ᶜ) := ⟨(hin ha').1, fun h => h.2 ha, (hin ha').2⟩
  exact disjoint_left.1 hsep (mem_thickening_iff.2 ⟨a, ha1, (dist_cel hb' ha').trans a4⟩) (self_subset_thickening hδ _ hb1)

end IGBlueprint.Lib.N43_5Fin
