import IGBlueprint.Lib.N40_1FinLam
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N42_1FinGeo
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N2_9

/-!
# Node 40.1: continuity of the tested laws in the marks

`wd δ ρ x` is the word with the marks `x` of weights `ρ` and the two new marks `∓δ` at zero.
`lam_tendsto`: if the marks converge to nonzero marks and the history event keeps the trace off an
open set containing the limits, the tested laws converge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N2_2Integrand (meanD meanD_apply)

/-- The marks `x` with weights `ρ`. -/
def mk1 (ρ : List ℝ) (x : ℕ → ℝ) : Marks := List.ofFn fun i : Fin ρ.length => (x i, ρ.get i)

/-- The word of a turn: two new marks at zero and the marks `x`. -/
def wd (δ : ℝ) (ρ : Side → List ℝ) (x : Side → ℕ → ℝ) : Word :=
  ⟨(0, -δ) :: mk1 (ρ .left) (x .left), (0, δ) :: mk1 (ρ .right) (x .right)⟩

variable {δ : ℝ} {ρ : Side → List ℝ} {x : Side → ℕ → ℝ}

theorem atSide_wd (s : Side) : (wd δ ρ x).atSide s = (0, s.sign * δ) :: mk1 (ρ s) (x s) := by
  cases s <;> simp [wd, Word.atSide, Side.select, Side.sign]

theorem sum_mk1 {β : Type*} [AddCommMonoid β] (r : List ℝ) (y : ℕ → ℝ) (g : ℝ × ℝ → β) :
    ((mk1 r y).map g).sum = ∑ i : Fin r.length, g (y i, r.get i) := by
  unfold mk1
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem cum_eq_sum (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum :=
  Fin.sum_univ_fun_getElem (w.atSide s) fun m : ℝ × ℝ => if |m.1| ≤ r then m.2 else 0

theorem cum_wd (s : Side) {r : ℝ} (hr : 0 ≤ r) : (wd δ ρ x).cum s r =
    s.sign * δ + ∑ i : Fin (ρ s).length, if |x s i| ≤ r then (ρ s).get i else 0 := by
  rw [cum_eq_sum, atSide_wd, List.map_cons, List.sum_cons, sum_mk1]
  simp [hr]

theorem mem_mk1 {r : List ℝ} {y : ℕ → ℝ} {m : ℝ × ℝ} :
    m ∈ mk1 r y ↔ ∃ i : Fin r.length, (y i, r.get i) = m := by
  unfold mk1; rw [List.mem_ofFn]

theorem mem_marks_wd (z : ℝ) : z ∈ (wd δ ρ x).marks ↔
    z = 0 ∨ ∃ s, ∃ i : Fin (ρ s).length, x s i = z := by
  rw [N7_1H.mem_marks]
  have h : ∀ s, (∃ m ∈ (wd δ ρ x).atSide s, m.1 = z) ↔ z = 0 ∨ ∃ i : Fin (ρ s).length, x s i = z := by
    intro s
    rw [atSide_wd]
    simp only [List.mem_cons, mem_mk1]
    constructor
    · rintro ⟨m, h1 | ⟨i, rfl⟩, h2⟩
      · rw [h1] at h2; exact Or.inl h2.symm
      · exact Or.inr ⟨i, h2⟩
    · rintro (h1 | ⟨i, h1⟩)
      · exact ⟨_, Or.inl rfl, h1.symm⟩
      · exact ⟨_, Or.inr ⟨i, rfl⟩, h1⟩
  have e : ((∃ m ∈ (wd δ ρ x).left, m.1 = z) ∨ ∃ m ∈ (wd δ ρ x).right, m.1 = z) ↔
      ∃ s, ∃ m ∈ (wd δ ρ x).atSide s, m.1 = z := by
    constructor
    · rintro (h1 | h1)
      · exact ⟨.left, h1⟩
      · exact ⟨.right, h1⟩
    · rintro ⟨s, h1⟩
      cases s
      · exact Or.inl h1
      · exact Or.inr h1
  rw [e]
  simp only [h, exists_or]
  tauto

theorem sign_wd (ho : (wd δ ρ x).ordered) (s : Side) (i : Fin (ρ s).length) :
    0 ≤ s.sign * x s i := by
  have h := (N7_1K.ordered_iff _).1 ho
  have hm : (x s i, (ρ s).get i) ∈ (wd δ ρ x).atSide s := by
    rw [atSide_wd]
    exact List.mem_cons_of_mem _ (mem_mk1.2 ⟨i, rfl⟩)
  cases s
  · have := h.1.2 _ hm
    simp only [Side.sign] at this ⊢
    linarith
  · have := h.2.2 _ hm
    simp only [Side.sign] at this ⊢
    linarith

theorem ready_wd (hδ : |δ| < 2) (ho : (wd δ ρ x).ordered)
    (hx : ∀ s, ∀ i : Fin (ρ s).length, x s i ≠ 0) : (wd δ ρ x).ready := by
  refine N42_1Fin.ready_iff.2 ⟨ho, fun s => ?_⟩
  rw [cum_wd s le_rfl, Finset.sum_eq_zero (fun i _ => ite_eq_right (by simpa using hx s i)), add_zero]
  obtain ⟨h1, h2⟩ := abs_lt.1 hδ
  cases s <;> simp only [Side.sign] <;> linarith

/-! ### The boxes -/

/-- A common radius for finitely many nonzero marks inside an open set. -/
theorem exists_common (M : Finset ℝ) (h0 : ∀ m ∈ M, m ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hM : ∀ m ∈ M, (m : ℂ) ∈ U) : ∃ r : ℝ, 0 < r ∧ ∀ m ∈ M, r < |m| ∧
      Metric.closedBall (m : ℂ) r ⊆ U ∧ ∀ m' ∈ M, m ≠ m' → r + r < |m - m'| := by
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ m ∈ M, r < |m| ∧
      Metric.closedBall (m : ℂ) r ⊆ U ∧ ∀ m' ∈ M, m ≠ m' → r + r < |m - m'| := by
    refine (Finset.eventually_all M).2 fun m hm => ?_
    have a1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < |m| :=
      nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (h0 m hm)))
    have a2 : ∀ᶠ r : ℝ in 𝓝[>] 0, Metric.closedBall (m : ℂ) r ⊆ U := by
      obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hU _ (hM m hm)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr
      exact (Metric.closedBall_subset_ball hr).trans h2
    have a3 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ m' ∈ M, m ≠ m' → r + r < |m - m'| := by
      refine (Finset.eventually_all M).2 fun m' _ => ?_
      by_cases h : m = m'
      · exact Eventually.of_forall fun r h' => absurd h h'
      · have h3 : 0 < |m - m'| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 h))
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h3)] with r hr _
        have hr' : r < |m - m'| / 2 := hr
        linarith
    exact a1.and (a2.and a3)
  obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨r, h3, h2⟩

/-- The boxes of radius `r` centred at `M`. -/
def bxs (M : Finset ℝ) (r : ℝ) : Boxes := ⟨M.card, fun i => (M.equivFin.symm i : ℝ), fun _ => r⟩

theorem mem_bxs_union {M : Finset ℝ} {r : ℝ} {z : ℂ} (h : pt z ∈ (bxs M r).union) :
    ∃ m ∈ M, ‖z - (m : ℂ)‖ ≤ r := by
  obtain ⟨-, -, i, hi⟩ := h
  exact ⟨_, (M.equivFin.symm i).2, by simpa [bxs, value, pt] using hi⟩

theorem not_mem_bxs {M : Finset ℝ} {r y : ℝ} (h : realPt y ∉ (bxs M r).union) {m : ℝ}
    (hm : m ∈ M) : r < |y - m| := by
  by_contra h1
  refine h ⟨N2_9.realPt_mem_closure_half y, N42_1Fin.realPt_ne_pole y, M.equivFin ⟨m, hm⟩, ?_⟩
  have e : (((bxs M r).x (M.equivFin ⟨m, hm⟩) : ℝ) : ℂ) = (m : ℂ) := by simp [bxs]
  rw [e]
  show ‖((y : ℝ) : ℂ) - (m : ℂ)‖ ≤ r
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact not_lt.1 h1

variable {y : Side → ℕ → ℝ}

/-- **Near marks give a comparison.** -/
theorem comparison_wd {M : Finset ℝ} {r d : ℝ} (hr : 0 < r) (hδ : |δ| < 2)
    (hM : ∀ m ∈ M, r < |m| ∧ ∀ m' ∈ M, m ≠ m' → r + r < |m - m'|)
    (hxM : ∀ s, ∀ i : Fin (ρ s).length, x s i ∈ M)
    (ho : (wd δ ρ x).ordered) (hoy : (wd δ ρ y).ordered) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (hxy : ∀ s, ∀ i : Fin (ρ s).length, |y s i - x s i| ≤ d * r) :
    (bxs M r).comparison (wd δ ρ x) (wd δ ρ y) d := by
  have hdr : d * r ≤ r / 4 := by nlinarith
  have hx0 : ∀ s, ∀ i : Fin (ρ s).length, r < |x s i| := fun s i => (hM _ (hxM s i)).1
  have hy0 : ∀ s, ∀ i : Fin (ρ s).length, y s i ≠ 0 := fun s i h => by
    have h1 := hxy s i
    rw [h, zero_sub, abs_neg] at h1
    linarith [hx0 s i]
  have hx0' : ∀ s, ∀ i : Fin (ρ s).length, x s i ≠ 0 := fun s i h => by
    have h1 := hx0 s i
    rw [h, abs_zero] at h1
    linarith
  have hsep : ∀ m ∈ M, ∀ m' ∈ M, |m - m'| ≤ r + r / 4 → m = m' := fun m hm m' hm' h => by
    by_contra hne
    linarith [(hM m hm).2 m' hm' hne]
  refine ⟨⟨fun i => ⟨hr, (hM _ (M.equivFin.symm i).2).1⟩, fun i j hij =>
    (hM _ (M.equivFin.symm i).2).2 _ (M.equivFin.symm j).2 fun h => hij ?_⟩, hd0, hd,
    ready_wd hδ ho hx0', ready_wd hδ hoy hy0, ?_, ?_, ?_, ?_⟩
  · exact M.equivFin.symm.injective (Subtype.ext h)
  · intro z hz i hzi
    have hm := (M.equivFin.symm i).2
    set m : ℝ := (M.equivFin.symm i : ℝ) with hmdef
    have hzi' : |z - m| ≤ r := hzi
    show |z - m| ≤ d * r
    rcases (mem_marks_wd z).1 hz with h | ⟨s, j, h⟩
    · rw [h, zero_sub, abs_neg] at hzi'
      linarith [(hM m hm).1]
    · have := hsep z (h ▸ hxM s j) m hm (by linarith)
      rw [this, sub_self, abs_zero]
      positivity
  · intro z hz i hzi
    have hm := (M.equivFin.symm i).2
    set m : ℝ := (M.equivFin.symm i : ℝ) with hmdef
    have hzi' : |z - m| ≤ r := hzi
    show |z - m| ≤ d * r
    rcases (mem_marks_wd z).1 hz with h | ⟨s, j, h⟩
    · rw [h, zero_sub, abs_neg] at hzi'
      linarith [(hM m hm).1]
    · have h1 := hxy s j
      rw [h] at h1
      have h2 : |x s j - m| ≤ r + r / 4 := by
        have e : x s j - m = (z - m) - (z - x s j) := by ring
        rw [e]
        exact (abs_sub _ _).trans (by linarith)
      rw [← hsep _ (hxM s j) m hm h2]
      exact h1
  · intro s
    rw [cum_wd s le_rfl, cum_wd s le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (by simpa using hx0' s i), ite_eq_right (by simpa using hy0 s i)]
  · intro s z hz hzU
    rw [cum_wd s (abs_nonneg _), cum_wd s (abs_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : r < |z - x s i| := not_mem_bxs hzU (hxM s i)
    have h2 := hxy s i
    have h3 := sign_wd ho s i
    have h4 := sign_wd hoy s i
    have h5 : 0 < s.sign * z := hz
    have ha : ∀ u : ℝ, 0 ≤ s.sign * u → |u| = s.sign * u := fun u hu => by
      cases s <;> simp only [Side.sign] at hu ⊢
      · rw [abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith)]; ring
    have h6 : |z - x s i| = |s.sign * z - s.sign * x s i| := by
      cases s <;> simp only [Side.sign]
      · rw [← abs_neg]; congr 1; ring
      · congr 1; ring
    have h7 : |y s i - x s i| = |s.sign * y s i - s.sign * x s i| := by
      cases s <;> simp only [Side.sign]
      · rw [← abs_neg]; congr 1; ring
      · congr 1; ring
    rw [h6] at h1
    rw [h7] at h2
    rw [ha z h5.le, ha _ h3, ha _ h4]
    obtain ⟨h8, h9⟩ := abs_le.1 h2
    rcases lt_abs.1 h1 with h10 | h10
    · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

end IGBlueprint.Lib.N40_1Fin
