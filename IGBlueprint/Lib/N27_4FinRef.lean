import IGBlueprint.Lib.N27_4FinTests
import IGBlueprint.Lib.N27_4FinExists
import InteractingSLE.Spec.Supplement.RLCFAvgDatum

/-!
# Node 27.4: the reference boundary data and the change of data

`refSteps` keeps the data near the two roots and is constant elsewhere, so that every line whose
angle is in the closed range has a legal word (`ref_left_legal`, `ref_right_legal`).
`exists_ref_worlds`: on an exhausting family of bounded windows the given field differs from a
field with the reference data by a fixed distribution, up to an equivalent change of measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE

/-- The reference data: `b` at the two roots, four constants elsewhere. -/
def refSteps (b : Steps) (k θ₁ θ₂ x₂ x₁ : ℝ) : Steps :=
  ⟨fun y => if y = x₂ ∨ y = x₁ then b.value y else RLC.g2Data k θ₁ θ₂ x₂ ((x₂ + x₁) / 2) x₁ y,
    {x₂, (x₂ + x₁) / 2, x₁}⟩

variable {b : Steps} {k θ₁ θ₂ x₂ x₁ : ℝ}

theorem ref_value {y : ℝ} (h2 : y ≠ x₂) (h1 : y ≠ x₁) : (refSteps b k θ₁ θ₂ x₂ x₁).value y =
    if y < x₂ then -lam k - θ₂ * chi k else if y < (x₂ + x₁) / 2 then lam k - θ₂ * chi k
      else if y < x₁ then -lam k - θ₁ * chi k else lam k - θ₁ * chi k := by
  show (if y = x₂ ∨ y = x₁ then b.value y else _) = _
  rw [ite_eq_right (by push Not; exact ⟨h2, h1⟩)]
  rfl

theorem ref_valid : (refSteps b k θ₁ θ₂ x₂ x₁).valid := by
  intro y hy
  have hy' : y ∉ ({x₂, (x₂ + x₁) / 2, x₁} : Finset ℝ) := hy
  have h := RLC.isPiecewiseConstant_g2Data k θ₁ θ₂ x₂ ((x₂ + x₁) / 2) x₁ y hy'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
  filter_upwards [h, eventually_ne_nhds hy'.1, eventually_ne_nhds hy'.2.2] with z h1 h2 h3
  show (if z = x₂ ∨ z = x₁ then b.value z else _) = (if y = x₂ ∨ y = x₁ then b.value y else _)
  rw [ite_eq_right (by push Not; exact ⟨h2, h3⟩), ite_eq_right (by push Not; exact ⟨hy'.1, hy'.2.2⟩)]
  exact h1

section Limits

variable (hx : x₂ < x₁)
include hx

theorem ref_limR {y : ℝ} (hy : x₂ ≤ y) : let v := limR (refSteps b k θ₁ θ₂ x₂ x₁).value y
    v = lam k - θ₂ * chi k ∨ v = -lam k - θ₁ * chi k ∨ v = lam k - θ₁ * chi k := by
  intro v
  rcases lt_or_ge y ((x₂ + x₁) / 2) with h | h
  · left
    refine limR_eq ?_
    filter_upwards [Ioo_mem_nhdsGT h] with z hz
    rw [ref_value (by linarith [hz.1]) (by linarith [hz.2]), ite_eq_right (by linarith [hz.1]), ite_eq_left hz.2]
  rcases lt_or_ge y x₁ with h' | h'
  · right; left
    refine limR_eq ?_
    filter_upwards [Ioo_mem_nhdsGT h'] with z hz
    rw [ref_value (by linarith [hz.1]) (by linarith [hz.2]), ite_eq_right (by linarith [hz.1]),
      ite_eq_right (by linarith [hz.1]), ite_eq_left hz.2]
  · right; right
    refine limR_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : y < z := hz
    rw [ref_value (by linarith) (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem ref_limR_right {y : ℝ} (hy : x₁ ≤ y) :
    limR (refSteps b k θ₁ θ₂ x₂ x₁).value y = lam k - θ₁ * chi k := by
  refine limR_eq ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : y < z := hz
  rw [ref_value (by linarith) (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem ref_limL {y : ℝ} (hy : y ≤ x₁) : let v := limL (refSteps b k θ₁ θ₂ x₂ x₁).value y
    v = -lam k - θ₂ * chi k ∨ v = lam k - θ₂ * chi k ∨ v = -lam k - θ₁ * chi k := by
  intro v
  rcases le_or_gt y x₂ with h | h
  · left
    refine limL_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z < y := hz
    rw [ref_value (by linarith) (by linarith), ite_eq_left (by linarith)]
  rcases le_or_gt y ((x₂ + x₁) / 2) with h' | h'
  · right; left
    refine limL_eq ?_
    filter_upwards [Ioo_mem_nhdsLT h] with z hz
    rw [ref_value (by linarith [hz.1]) (by linarith [hz.2]), ite_eq_right (by linarith [hz.1]),
      ite_eq_left (by linarith [hz.2])]
  · right; right
    refine limL_eq ?_
    filter_upwards [Ioo_mem_nhdsLT h'] with z hz
    rw [ref_value (by linarith [hz.1]) (by linarith [hz.2]), ite_eq_right (by linarith [hz.1]),
      ite_eq_right (by linarith [hz.1]), ite_eq_left (by linarith [hz.2])]

theorem ref_limL_left {y : ℝ} (hy : y ≤ x₂) :
    limL (refSteps b k θ₁ θ₂ x₂ x₁).value y = -lam k - θ₂ * chi k := by
  refine limL_eq ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z < y := hz
  rw [ref_value (by linarith) (by linarith), ite_eq_left (by linarith)]

/-- Words from the left root. -/
theorem ref_left_legal (hk : flowing k) {θ : ℝ} (h1 : θ₁ < θ) (h2 : θ ≤ θ₂)
    (h3 : (θ₂ - θ) * chi k < 2 * lam k) : ((refSteps b k θ₁ θ₂ x₂ x₁).word k x₂ θ).legal := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have m1 : 0 < (θ - θ₁) * chi k := mul_pos (sub_pos.2 h1) hχ
  have m2 : 0 ≤ (θ₂ - θ) * chi k := mul_nonneg (sub_nonneg.2 h2) hχ.le
  refine ⟨word_ordered _ _ _ _, fun s r hr => ?_⟩
  have h := cum_out hk.1 (ref_valid (b := b) (k := k) (θ₁ := θ₁) (θ₂ := θ₂) (x₂ := x₂) (x₁ := x₁)) x₂ θ s hr
  set c := ((refSteps b k θ₁ θ₂ x₂ x₁).word k x₂ θ).cum s r
  have key : -lam k < lam k * (1 + c) → -2 < c := fun h' => by
    have : 0 < lam k * (2 + c) := by linarith
    linarith [(mul_pos_iff_of_pos_left hl).1 this]
  apply key
  cases s
  · have e : outL (refSteps b k θ₁ θ₂ x₂ x₁).value .left (Side.left.sign * r + x₂) = -lam k - θ₂ * chi k :=
      ref_limL_left hx (by show -1 * r + x₂ ≤ x₂; linarith)
    rw [e, show Side.left.sign = -1 from rfl] at h
    linarith
  · have e := ref_limR (b := b) (k := k) (θ₁ := θ₁) (θ₂ := θ₂) hx (y := Side.right.sign * r + x₂)
      (by show x₂ ≤ 1 * r + x₂; linarith)
    have e' : outL (refSteps b k θ₁ θ₂ x₂ x₁).value .right (Side.right.sign * r + x₂) =
      limR (refSteps b k θ₁ θ₂ x₂ x₁).value (Side.right.sign * r + x₂) := rfl
    rw [e'] at h
    rw [show Side.right.sign = 1 from rfl] at h e
    rcases e with e | e | e <;> rw [e] at h <;> linarith

/-- Words from the right root. -/
theorem ref_right_legal (hk : flowing k) {θ : ℝ} (h1 : θ₁ ≤ θ) (h2 : θ < θ₂)
    (h3 : (θ - θ₁) * chi k < 2 * lam k) : ((refSteps b k θ₁ θ₂ x₂ x₁).word k x₁ θ).legal := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have m1 : 0 ≤ (θ - θ₁) * chi k := mul_nonneg (sub_nonneg.2 h1) hχ.le
  have m2 : 0 < (θ₂ - θ) * chi k := mul_pos (sub_pos.2 h2) hχ
  refine ⟨word_ordered _ _ _ _, fun s r hr => ?_⟩
  have h := cum_out hk.1 (ref_valid (b := b) (k := k) (θ₁ := θ₁) (θ₂ := θ₂) (x₂ := x₂) (x₁ := x₁)) x₁ θ s hr
  set c := ((refSteps b k θ₁ θ₂ x₂ x₁).word k x₁ θ).cum s r
  have key : -lam k < lam k * (1 + c) → -2 < c := fun h' => by
    have : 0 < lam k * (2 + c) := by linarith
    linarith [(mul_pos_iff_of_pos_left hl).1 this]
  apply key
  cases s
  · have e := ref_limL (b := b) (k := k) (θ₁ := θ₁) (θ₂ := θ₂) hx (y := Side.left.sign * r + x₁)
      (by show -1 * r + x₁ ≤ x₁; linarith)
    have e' : outL (refSteps b k θ₁ θ₂ x₂ x₁).value .left (Side.left.sign * r + x₁) =
      limL (refSteps b k θ₁ θ₂ x₂ x₁).value (Side.left.sign * r + x₁) := rfl
    rw [e'] at h
    rw [show Side.left.sign = -1 from rfl] at h e
    rcases e with e | e | e <;> rw [e] at h <;> linarith
  · have e : outL (refSteps b k θ₁ θ₂ x₂ x₁).value .right (Side.right.sign * r + x₁) = lam k - θ₁ * chi k :=
      ref_limR_right hx (by show x₁ ≤ 1 * r + x₁; linarith)
    rw [e, show Side.right.sign = 1 from rfl] at h
    linarith

end Limits

/-- The data near a root, as in `GatePair.freeAt`. -/
def FreeAt (b : Steps) (k x θ : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ioo (-r) r, u ≠ 0 → b.value (x + u) = (if u < 0 then -lam k else lam k) - θ * chi k

/-- The reference data agree with `b` near both roots. -/
theorem ref_agree (hx : x₂ < x₁) (f2 : FreeAt b k x₂ θ₂) (f1 : FreeAt b k x₁ θ₁) :
    ∃ ε > 0, ∀ y : ℝ, |y - x₂| < ε ∨ |y - x₁| < ε → b.value y = (refSteps b k θ₁ θ₂ x₂ x₁).value y := by
  obtain ⟨r2, hr2, h2⟩ := f2
  obtain ⟨r1, hr1, h1⟩ := f1
  refine ⟨min (min r2 r1) ((x₁ - x₂) / 2), lt_min (lt_min hr2 hr1) (by linarith), fun y hy => ?_⟩
  by_cases e2 : y = x₂
  · show b.value y = if y = x₂ ∨ y = x₁ then b.value y else _
    rw [ite_eq_left (Or.inl e2)]
  by_cases e1 : y = x₁
  · show b.value y = if y = x₂ ∨ y = x₁ then b.value y else _
    rw [ite_eq_left (Or.inr e1)]
  rw [ref_value e2 e1]
  rcases hy with hy | hy
  · have h3 := abs_lt.1 (lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _)))
    have h4 := abs_lt.1 (lt_of_lt_of_le hy (min_le_right _ _))
    have h5 := h2 (y - x₂) ⟨h3.1, h3.2⟩ (sub_ne_zero.2 e2)
    rw [add_sub_cancel] at h5
    rw [h5]
    rcases lt_or_gt_of_ne e2 with h | h
    · rw [ite_eq_left (by linarith), ite_eq_left h]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
  · have h3 := abs_lt.1 (lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_right _ _)))
    have h4 := abs_lt.1 (lt_of_lt_of_le hy (min_le_right _ _))
    have h5 := h1 (y - x₁) ⟨h3.1, h3.2⟩ (sub_ne_zero.2 e1)
    rw [add_sub_cancel] at h5
    rw [h5]
    rcases lt_or_gt_of_ne e1 with h | h
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith)]

/-- The windows. -/
def win (ε x₂ x₁ : ℝ) (j : ℕ) : Set ℂ :=
  Metric.ball 0 ((j : ℝ) + 1) ∩ ({z | 1 / ((j : ℝ) + 1) < z.im} ∪ (Metric.ball (x₂ : ℂ) ε ∪ Metric.ball (x₁ : ℂ) ε))

theorem win_open (ε x₂ x₁ : ℝ) (j : ℕ) : IsOpen (win ε x₂ x₁ j) :=
  Metric.isOpen_ball.inter ((isOpen_lt continuous_const Complex.continuous_im).union
    (Metric.isOpen_ball.union Metric.isOpen_ball))

theorem win_mono (ε x₂ x₁ : ℝ) : Monotone (win ε x₂ x₁) := by
  intro i j hij z hz
  have h : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
  refine ⟨Metric.ball_subset_ball h hz.1, hz.2.imp_left fun h1 => ?_⟩
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) h) h1

theorem win_covers {ε : ℝ} (hε : 0 < ε) (x₂ x₁ : ℝ) {S : Set ℂ} (hS : IsCompact S)
    (h : S ⊆ IGBlueprint.H ∪ {(x₂ : ℂ), (x₁ : ℂ)}) : ∃ j, S ⊆ win ε x₂ x₁ j := by
  refine hS.elim_directed_cover (win ε x₂ x₁) (win_open ε x₂ x₁) (fun z hz => ?_)
    (win_mono ε x₂ x₁).directed_le
  rw [mem_iUnion]
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  have hball : ∀ j : ℕ, n ≤ j → z ∈ Metric.ball (0 : ℂ) ((j : ℝ) + 1) := fun j hj => by
    rw [mem_ball_zero_iff]
    have : (n : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  rcases h hz with h1 | h1 | h1
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < z.im from h1)
    refine ⟨max n m, hball _ (le_max_left _ _), Or.inl ?_⟩
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hm
    have : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
    linarith
  · exact ⟨n, hball _ le_rfl, Or.inr (Or.inl (h1 ▸ Metric.mem_ball_self hε))⟩
  · exact ⟨n, hball _ le_rfl, Or.inr (Or.inr (h1 ▸ Metric.mem_ball_self hε))⟩

/-- **The reference worlds.** -/
theorem exists_ref_worlds (hk : flowing k) (hb : b.valid) (hx : x₂ < x₁) (f2 : FreeAt b k x₂ θ₂)
    (f1 : FreeAt b k x₁ θ₁) [IsProbabilityMeasure b.law] :
    ∃ ε > 0, ∀ j : ℕ, ∃ (Q : Measure HField) (T : HField), IsProbabilityMeasure Q ∧ Q ≪ b.law ∧ b.law ≪ Q ∧
      (∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, tsupport φ ⊆ win ε x₂ x₁ j → T φ = 0) ∧
      IsGFFWithBoundaryData Q (fun h : HField => h + T) (refSteps b k θ₁ θ₂ x₂ x₁).value
        (refSteps b k θ₁ θ₂ x₂ x₁).changes ∧
      ∀ (y θ : ℝ) (Γ α : HField → ℝ≥0 → ℂ) (U ζ : HField → ℝ≥0∞),
        IsFlowLine k b.value b.changes y θ b.law id Γ U →
        IsFlowLine k (refSteps b k θ₁ θ₂ x₂ x₁).value (refSteps b k θ₁ θ₂ x₂ x₁).changes y θ Q
          (fun h => h + T) α ζ →
        ∀ᵐ h ∂b.law, RLC.StoppedAgree (win ε x₂ x₁ j) (Γ h) (U h) (α h) (ζ h) := by
  obtain ⟨ε, hε, hag⟩ := ref_agree hx f2 f1
  refine ⟨ε / 2, half_pos hε, fun j => ?_⟩
  set O : Set ℝ := {y | |y - x₂| < ε ∨ |y - x₁| < ε} with hO
  have hc : ∀ x : ℝ, IsOpen {y : ℝ | |y - x| < ε} := fun x =>
    isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
  have hOo : IsOpen O := (hc x₂).union (hc x₁)
  refine exists_world hk.1 hk.2 hb ref_valid hOo (y₀ := x₂) (Or.inl (by simpa using hε)) hag
    (win_open _ _ _ j) (Metric.isBounded_ball.subset inter_subset_left) ?_ (gff_law hb)
  intro z hz him
  have h1 : closure (win (ε / 2) x₂ x₁ j) ⊆
      {z | 1 / ((j : ℝ) + 1) ≤ z.im} ∪ (Metric.closedBall (x₂ : ℂ) (ε / 2) ∪ Metric.closedBall (x₁ : ℂ) (ε / 2)) := by
    refine closure_minimal ?_ ((isClosed_le continuous_const Complex.continuous_im).union
      (Metric.isClosed_closedBall.union Metric.isClosed_closedBall))
    exact inter_subset_right.trans (union_subset_union (fun z (hz : 1 / ((j : ℝ) + 1) < z.im) => le_of_lt (α := ℝ) hz)
      (union_subset_union Metric.ball_subset_closedBall Metric.ball_subset_closedBall))
  have hre : z = (z.re : ℂ) := Complex.ext rfl him
  have hd : ∀ x : ℝ, z ∈ Metric.closedBall (x : ℂ) (ε / 2) → |z.re - x| < ε := by
    intro x hz
    rw [hre, Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hz
    linarith
  rcases h1 hz with h | h | h
  · have h' : 1 / ((j : ℝ) + 1) ≤ z.im := h
    rw [him] at h'
    exact absurd h' (not_le.2 (by positivity))
  · exact Or.inl (hd _ h)
  · exact Or.inr (hd _ h)

end IGBlueprint.Lib.N27_4Fin
