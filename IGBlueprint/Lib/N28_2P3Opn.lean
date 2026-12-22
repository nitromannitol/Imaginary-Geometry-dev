import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N27_1FinOpn

/-!
# Node 28.2, piece P3: the opening at a return of the conical ray

At a return the force point is at the tip, so the lifted word has one mark at the driver: its gap is `2π` for `X = 0`
(the mark is on the left of the root) and `0` for `X = 2π` (the mark is on the right). `open_goal`: the opening `opn` is
valid and unforced, and its word has one force at the root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint IGBlueprint.Lib.N24_1Fin

variable {o : Opening} {w v ρ : ℝ}

/-- The word of a lifted ray has one mark. -/
theorem one_idx {P : (CircleWord.reciprocal w v ρ).Idx → Prop} (h : P ⟨0, Nat.one_pos⟩) : ∀ i, P i := by
  rintro ⟨n, hn⟩
  have h1 : n = 0 := Nat.lt_one_iff.1 hn
  subst h1
  exact h

theorem one_gap (i : (CircleWord.reciprocal w v ρ).Idx) : (CircleWord.reciprocal w v ρ).gap i = v + 2 * π - w := by
  revert i
  refine one_idx ?_
  show v + 2 * π * ((1 : ℤ) : ℝ) - w = _
  rw [Int.cast_one, mul_one]

theorem one_v (i : (CircleWord.reciprocal w v ρ).Idx) : (CircleWord.reciprocal w v ρ).v i = v := by
  revert i; exact one_idx rfl

theorem one_legal (hρ : -2 < ρ) (h : v + 2 * π - w ∈ Icc 0 (2 * π)) : (CircleWord.reciprocal w v ρ).legal := by
  have h1 : ∀ (q : (CircleWord.reciprocal w v ρ).Idx → Prop) [DecidablePred q],
      -2 < ∑ i, if q i then (CircleWord.reciprocal w v ρ).ρ i else 0 := by
    intro q _
    have h2 : ∑ i, (if q i then (CircleWord.reciprocal w v ρ).ρ i else 0) =
        if q ⟨0, Nat.one_pos⟩ then ρ else 0 := Fin.sum_univ_one _
    rw [h2]
    split_ifs <;> linarith
  refine ⟨⟨fun i j _ => by rw [one_gap, one_gap], fun i => by rw [one_gap]; exact h⟩, fun y _ => ⟨h1 _, h1 _⟩⟩

/-- A mark at the driver is seen at the root. -/
theorem location_root (hz : 0 < o.z.im) (i : o.a.Idx) (h : cis (o.a.v i) = cis o.a.w) : o.location i = 0 := by
  have hm := cis_ne_pole hz
  have h1 : o.f (o.inv (cis o.a.w)) = o.f 0 := by rw [f_inv hz hm, f_zero hz]
  have h2 : o.inv (cis o.a.w) = 0 := by
    unfold Opening.inv
    rw [div_eq_zero_iff]
    left
    have h3 : o.z ≠ 0 := z_ne hz
    unfold Opening.poleImage
    field_simp
    ring
  show (o.inv (cis (o.a.v i))).re = 0
  rw [h, h2]; rfl

/-- The word of an opening whose only mark is at the driver. -/
theorem word_root (s : Side) (ha : o.a = CircleWord.reciprocal w v ρ) (hz : 0 < o.z.im) (hv : cis v = cis w)
    (hs : v + 2 * π - w = s.select (2 * π) 0) : o.word = .one s 0 ρ := by
  obtain ⟨a, z, R, x⟩ := o
  change a = _ at ha
  subst ha
  set o : Opening := ⟨CircleWord.reciprocal w v ρ, z, R, x⟩ with ho
  have hp := (pivot_spec o hz).1
  have hl : ∀ i : o.a.Idx, o.location i = 0 := fun i => location_root hz i (by
    show cis ((CircleWord.reciprocal w v ρ).v i) = _
    rw [one_v]; exact hv)
  have hg : ∀ i : o.a.Idx, o.a.gap i = s.select (2 * π) 0 := fun i => (one_gap i).trans hs
  have hL : List.ofFn (fun i : o.a.Idx => i) = [⟨0, Nat.one_pos⟩] := rfl
  have hr : o.a.ρ ⟨0, Nat.one_pos⟩ = ρ := rfl
  unfold Opening.word
  simp only [hL, List.reverse_singleton]
  cases s with
  | left =>
    have h1 : ∀ i : o.a.Idx, o.a.gap i = 2 * π := hg
    have h2 : o.pivot < 2 * π := hp.2
    simp [Word.one, Side.select, h1, h2, h2.le, hl, hr]
  | right =>
    have h1 : ∀ i : o.a.Idx, o.a.gap i = 0 := hg
    have h2 : 0 < o.pivot := hp.1
    simp [Word.one, Side.select, h1, h2, h2.le, hl, hr]

/-- **Step 2c. The opening at a return.** -/
theorem open_goal : OpenGoal := by
  intro ρ r s e τ hρ hr hX
  set o := opn ρ r s e τ with ho
  have ha : o.a = CircleWord.reciprocal (-e.U τ) (-e.V τ) ρ := rfl
  have hz1 : o.z.im = 1 := rfl
  have hz : 0 < o.z.im := by rw [hz1]; exact one_pos
  have hV : e.V τ = e.U τ + e.X τ := rfl
  have hgap : -e.V τ + 2 * π - -e.U τ = s.select (2 * π) 0 := by
    rw [hV, hX]
    cases s <;> simp [Side.select, fullTurn]
  have hcis : cis (-e.V τ) = cis (-e.U τ) := by
    rw [hV, hX]
    cases s with
    | left => simp [Side.select]
    | right =>
      have h1 := N74_1Full.cis_add_two_pi (-(e.U τ + 2 * π))
      rw [show -(e.U τ + 2 * π) + 2 * π = -e.U τ by ring] at h1
      exact h1.symm
  have hw : o.word = .one s 0 ρ := word_root s ha hz hcis hgap
  have hp := (pivot_spec o hz).1
  have hg : ∀ i : o.a.Idx, o.a.gap i = s.select (2 * π) 0 := fun i => (one_gap i).trans hgap
  have habs : |o.x| = 7 / 64 := by
    show |-s.sign * (7 / 64)| = _
    cases s <;> norm_num [Side.sign]
  have hx0 : o.x ≠ 0 := fun h => by rw [h, abs_zero] at habs; norm_num at habs
  refine ⟨⟨one_legal hρ ?_, by norm_num [ho, opn], ?_, fun i => ?_, ?_, ?_⟩, fun i => ?_, hw⟩
  · rw [hgap]
    cases s <;> simp [Side.select, Real.pi_pos.le]
  · rw [hz1]; norm_num [ho, opn]
  · have h1 : o.a.v i = -e.V τ := one_v i
    rw [h1, hcis]; exact cis_ne_pole hz
  · rw [habs]; norm_num [ho, opn]
  · rw [hw]
    rintro (h | ⟨j, h⟩ | ⟨j, h⟩)
    · exact hx0 h
    all_goals
      apply hx0
      rw [← h]
      cases s
      all_goals
        first
          | exact j.elim0
          | (have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
             subst hj; rfl)
  · rw [hg]
    cases s with
    | left =>
      refine ⟨fun h => absurd h (not_lt.2 hp.2.le), fun _ => ?_⟩
      show (0 : ℝ) < -Side.left.sign * (7 / 64)
      norm_num [Side.sign]
    | right =>
      refine ⟨fun _ => ?_, fun h => absurd h (not_lt.2 hp.1.le)⟩
      show -Side.right.sign * (7 / 64) < (0 : ℝ)
      norm_num [Side.sign]

end IGBlueprint.Lib.N28_2P3
