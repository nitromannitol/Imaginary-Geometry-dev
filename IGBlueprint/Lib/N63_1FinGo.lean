import IGBlueprint.Lib.N63_1FinWrd
import IGBlueprint.Lib.N63_1FinRun

/-!
# Node 63.1: the walks of the two sides

`go_side`: when the side has a switch, the walk of this side dies at `0`, goes along the old shore to the switch and starts there.
`end_side`: without a switch the walk goes along the whole ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid half_angle lam_dual_eq)
open IGBlueprint.Lib.N17_1Fin (lam_pos chi_crit crit_gt crit_lt dual_pos')
open IGBlueprint.Lib.N16_1Fin (leftLim_of_eq rightLim_of_eq jumpSet_ne)
open InteractingSLE (sleLambda ExplState boundaryWalkSpec)
open InteractingSLE.PiecewiseConstantBoundaryData (leftLim rightLim jumpSet)
open QuantumZipper (chiC)

variable {K : ℝ} {e : Side → ℝ}

/-- The data. -/
abbrev vl (K : ℝ) (e : Side → ℝ) : ℝ → ℝ := (outS K (wd K e)).value

/-- A room next to `0` before the switch. -/
theorem room (he : Dep e) (s : Side) : ∃ δ > 0, ∀ y, 0 < s.sign * y → s.sign * y < δ → (ft e s ≠ pole → s.sign * y < s.sign * pos e s) := by
  by_cases h : ft e s = pole
  · exact ⟨1, one_pos, fun y _ _ h1 => absurd h h1⟩
  · exact ⟨_, pos_ray he h, fun y _ h1 _ => h1⟩

theorem lim_zero (hK : narrow K) (he : Dep e) : leftLim (vl K e) 0 = sleLambda K ∧ rightLim (vl K e) 0 = -sleLambda K := by
  obtain ⟨δ, h0, h1⟩ := room he .left
  obtain ⟨δ', h0', h1'⟩ := room he .right
  constructor
  · refine leftLim_of_eq (u := -δ) (by linarith) fun x hx => ?_
    have h2 : 0 < Side.left.sign * x := by show 0 < (-1 : ℝ) * x; linarith [hx.2]
    rw [vl, val_old hK he h2 (h1 x h2 (by show (-1 : ℝ) * x < δ; linarith [hx.1]))]
    show -((-1 : ℝ) * _) = _; ring
  · refine rightLim_of_eq (v := δ') h0' fun x hx => ?_
    have h2 : 0 < Side.right.sign * x := by show 0 < (1 : ℝ) * x; linarith [hx.1]
    rw [vl, val_old hK he h2 (h1' x h2 (by show (1 : ℝ) * x < δ'; linarith [hx.2]))]
    show -((1 : ℝ) * _) = _; ring

theorem lim_left (hK : narrow K) (he : Dep e) (h : ft e .left ≠ pole) :
    leftLim (vl K e) (pos e .left) = sleLambda K * (crit K + 1) ∧ rightLim (vl K e) (pos e .left) = sleLambda K := by
  have h0 : 0 < (-1 : ℝ) * pos e .left := pos_ray he h
  constructor
  · refine leftLim_of_eq (u := pos e .left - 1) (by linarith) fun x hx => ?_
    rw [vl, val_new hK he h (show (-1 : ℝ) * _ < (-1 : ℝ) * x by linarith [hx.2])]
    show -((-1 : ℝ) * _) = _; ring
  · refine rightLim_of_eq (v := 0) (by linarith) fun x hx => ?_
    rw [vl, val_old (s := .left) hK he (show 0 < (-1 : ℝ) * x by linarith [hx.2]) fun _ => (show (-1 : ℝ) * x < (-1 : ℝ) * pos e .left by linarith [hx.1])]
    show -((-1 : ℝ) * _) = _; ring

theorem lim_right (hK : narrow K) (he : Dep e) (h : ft e .right ≠ pole) :
    leftLim (vl K e) (pos e .right) = -sleLambda K ∧ rightLim (vl K e) (pos e .right) = -(sleLambda K * (crit K + 1)) := by
  have h0 : 0 < (1 : ℝ) * pos e .right := pos_ray he h
  constructor
  · refine leftLim_of_eq (u := 0) (by linarith) fun x hx => ?_
    rw [vl, val_old (s := .right) hK he (show 0 < (1 : ℝ) * x by linarith [hx.1]) fun _ => (show (1 : ℝ) * x < (1 : ℝ) * pos e .right by linarith [hx.2])]
    show -((1 : ℝ) * _) = _; ring
  · refine rightLim_of_eq (v := pos e .right + 1) (by linarith) fun x hx => ?_
    rw [vl, val_new hK he h (show (1 : ℝ) * _ < (1 : ℝ) * x by linarith [hx.1])]
    show -((1 : ℝ) * _) = _; ring

theorem sign_ne' (s : Side) {a b : ℝ} : s.sign * a = s.sign * b ↔ a = b := by cases s <;> simp [Side.sign]

/-- **The jumps** are `0` and the two switches. -/
theorem jump_cases (hK : narrow K) (he : Dep e) {x : ℝ} (hx : x ∈ jumpSet (vl K e) (outS K (wd K e)).changes) (h0 : x ≠ 0) :
    ∃ s, ft e s ≠ pole ∧ x = pos e s := by
  by_contra hn
  push Not at hn
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * x := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨.left, show 0 < (-1 : ℝ) * x by linarith⟩
    · exact ⟨.right, show 0 < (1 : ℝ) * x by linarith⟩
  have key : ∃ A δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo (x - δ) (x + δ), vl K e y = A := by
    by_cases hf : ft e s = pole
    · refine ⟨_, s.sign * x, hs, fun y hy => val_old (s := s) hK he ?_ fun h => absurd hf h⟩
      cases s <;> simp only [Side.sign] at hs hy ⊢ <;> linarith [hy.1, hy.2]
    · have h1 : s.sign * x ≠ s.sign * pos e s := fun h => hn s hf ((sign_ne' s).1 h)
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · refine ⟨_, min (s.sign * x) (s.sign * pos e s - s.sign * x), lt_min hs (by linarith), fun y hy => val_old (s := s) hK he ?_ fun _ => ?_⟩
        · have := min_le_left (s.sign * x) (s.sign * pos e s - s.sign * x)
          cases s <;> simp only [Side.sign] at hs hy this ⊢ <;> linarith [hy.1, hy.2]
        · have := min_le_right (s.sign * x) (s.sign * pos e s - s.sign * x)
          cases s <;> simp only [Side.sign] at hs hy this ⊢ <;> linarith [hy.1, hy.2]
      · refine ⟨_, s.sign * x - s.sign * pos e s, by linarith, fun y hy => val_new hK he hf ?_⟩
        cases s <;> simp only [Side.sign] at hs hy ⊢ <;> linarith [hy.1, hy.2]
  obtain ⟨A, δ, hδ, h1⟩ := key
  exact jumpSet_ne (by linarith : x - δ < x) (by linarith : x < x + δ) (fun y hy _ => h1 y hy) hx

theorem zero_dead (hK : narrow K) (he : Dep e) (s : Side) :
    ¬ ExplState.IsAdmissibleSeed (dual K) (leftLim (vl K e) 0) (rightLim (vl K e) 0) s.θ := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨a1, a2⟩ := lim_zero hK he
  have hl := lam_dual_eq hK0
  have hh := half_angle hK0
  rw [a1, a2]
  rintro ⟨h1, h2⟩
  cases s
  · have e1 : Side.left.θ * chiC (dual K) = π / 2 * chiC (dual K) := by simp [Side.θ, Side.sign]
    rw [e1, hh, hl] at h1; linarith
  · have e1 : Side.right.θ * chiC (dual K) = -(π / 2 * chiC (dual K)) := by simp [Side.θ, Side.sign]; ring
    rw [e1, hh, hl] at h2; linarith

theorem lims {b : Steps} (hb : b.valid) {y : ℝ} (hy : y ∉ b.changes) : leftLim b.value y = rightLim b.value y := by
  obtain ⟨z, h1, h2⟩ := ((N5_2Fin.eventually_limL hb y).and (nhdsWithin_le_nhds (hb y hy))).exists
  obtain ⟨z', h1', h2'⟩ := ((N5_2Fin.eventually_limR hb y).and (nhdsWithin_le_nhds (hb y hy))).exists
  exact (h1.2.symm.trans h2).trans (h1'.2.symm.trans h2').symm

theorem mem_switch (hK : narrow K) (he : Dep e) {s : Side} (h : ft e s ≠ pole) :
    pos e s ∈ jumpSet (vl K e) (outS K (wd K e)).changes := by
  have hl := lam_pos (by linarith [hK.1] : 0 < K)
  have hc := crit_lt hK
  have hne : leftLim (vl K e) (pos e s) ≠ rightLim (vl K e) (pos e s) := by
    cases s
    · obtain ⟨b1, b2⟩ := lim_left hK he h
      rw [b1, b2]; intro h3; nlinarith
    · obtain ⟨b1, b2⟩ := lim_right hK he h
      rw [b1, b2]; intro h3; nlinarith
  refine Finset.mem_filter.2 ⟨?_, hne⟩
  by_contra hn
  exact hne (lims outS_valid hn)

/-- **The walk of a side with a switch.** -/
theorem go_side (hK : narrow K) (he : Dep e) {s : Side} (h : ft e s ≠ pole) :
    Go (dual K) (vl K e) (outS K (wd K e)).changes s.θ (decide (s = .right)) (pos e s) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl := lam_pos hK0
  have hc := crit_lt hK
  have hc' := crit_gt hK
  obtain ⟨a1, a2⟩ := lim_zero hK he
  have hd := lam_dual_eq hK0
  have hh := half_angle hK0
  have hm := mem_switch hK he h
  have h0 := pos_ray he h
  cases s
  · obtain ⟨b1, b2⟩ := lim_left hK he h
    have e1 : Side.left.θ * chiC (dual K) = π / 2 * chiC (dual K) := by simp [Side.θ, Side.sign]
    refine go_left hm (by rw [a2, e1, hh, hd]; nlinarith) (by rw [a1, e1, hh, hd]; linarith) ?_ (by rw [b2, e1, hh, hd]; nlinarith)
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h1, -⟩
      obtain ⟨s, hs, rfl⟩ := jump_cases hK he hx h1.ne
      cases s
      · rfl
      · have h2 : 0 < (1 : ℝ) * pos e .right := pos_ray he hs
        linarith
    · rintro rfl
      exact ⟨hm, by have h2 : 0 < (-1 : ℝ) * pos e .left := h0; linarith, by rw [b1, e1, hh, hd]; nlinarith⟩
  · obtain ⟨b1, b2⟩ := lim_right hK he h
    have e1 : Side.right.θ * chiC (dual K) = -(π / 2 * chiC (dual K)) := by simp [Side.θ, Side.sign]; ring
    refine go_right hm (by rw [a1, e1, hh, hd]; nlinarith) (by rw [a2, e1, hh, hd]; linarith) ?_ (by rw [b1, e1, hh, hd]; nlinarith)
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h1, -⟩
      obtain ⟨s, hs, rfl⟩ := jump_cases hK he hx h1.ne'
      cases s
      · have h2 : 0 < (-1 : ℝ) * pos e .left := pos_ray he hs
        linarith
      · rfl
    · rintro rfl
      exact ⟨hm, by have h2 : 0 < (1 : ℝ) * pos e .right := h0; linarith, by rw [b2, e1, hh, hd]; nlinarith⟩

/-- **The walk of a side without a switch** is the ray. -/
theorem end_side (hK : narrow K) (he : Dep e) {s : Side} (h : ft e s = pole) {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} (h0 : (D 0).2 = 0) :
    ((↑) : ℝ → ℂ) '' {x | 0 ≤ s.sign * x} ⊆
      ExplState.physSet (dual K) (vl K e) (outS K (wd K e)).changes (boundaryWalkSpec (vl K e) (outS K (wd K e)).changes s.θ
        (decide (s = .right))) D := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl := lam_pos hK0
  have hc := crit_lt hK
  have hc' := crit_gt hK
  obtain ⟨a1, a2⟩ := lim_zero hK he
  have hd := lam_dual_eq hK0
  have hh := half_angle hK0
  cases s
  · have e1 : Side.left.θ * chiC (dual K) = π / 2 * chiC (dual K) := by simp [Side.θ, Side.sign]
    refine Subset.trans (image_mono fun x hx => ?_) (end_left h0 (by rw [a2, e1, hh, hd]; nlinarith) (by rw [a1, e1, hh, hd]; linarith)
      fun x hx => ?_)
    · have : 0 ≤ (-1 : ℝ) * x := hx
      show x ≤ 0; linarith
    · by_contra hn
      obtain ⟨s, hs, rfl⟩ := jump_cases hK he hx (by linarith)
      cases s
      · exact hs h
      · have h2 : 0 < (1 : ℝ) * pos e .right := pos_ray he hs
        linarith
  · have e1 : Side.right.θ * chiC (dual K) = -(π / 2 * chiC (dual K)) := by simp [Side.θ, Side.sign]; ring
    refine Subset.trans (image_mono fun x hx => ?_) (end_right h0 (by rw [a2, e1, hh, hd]; linarith) (by rw [a1, e1, hh, hd]; nlinarith)
      fun x hx => ?_)
    · have : 0 ≤ (1 : ℝ) * x := hx
      show 0 ≤ x; linarith
    · by_contra hn
      obtain ⟨s, hs, rfl⟩ := jump_cases hK he hx (by linarith)
      cases s
      · have h2 : 0 < (-1 : ℝ) * pos e .left := pos_ray he hs
        linarith
      · exact hs h

end IGBlueprint.Lib.N63_1Fin
