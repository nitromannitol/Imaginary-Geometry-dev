import IGBlueprint.Lib.N27_5FinConB
import IGBlueprint.Lib.N24_1FinPlane

/-!
# Node 40.3: two openings at one tip

A word whose marks are all away from the tip and the one-force word with the same tip have valid openings with the same
target and radius (`exists_opening2`). Their charts, exit arcs and window terms are the same (`f_eq`, `toEdge_eq`,
`windowTerm_eq'`), and the general word has the calibration `0` as soon as its weights have the sum `ρ` and the sum of the
weights with turns is `ρ` (`calib_zero`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N27_1Fin (Clear right_mark left_mark f_location)

/-- No mark is at the tip. -/
def Off (a : CircleWord) : Prop := ∀ i, a.gap i ∈ Ioo 0 (2 * π)

/-- The images of the target `t + I` are different. -/
theorem pole_inj {c : ℂ} (hc : c ≠ 0) {t t' : ℝ}
    (h : c * star ((t : ℂ) + Complex.I) / (t + Complex.I) = c * star ((t' : ℂ) + Complex.I) / (t' + Complex.I)) : t = t' := by
  have h0 : ∀ s : ℝ, (s : ℂ) + Complex.I ≠ 0 := fun s h => by
    have := congrArg Complex.im h; simp at this
  rw [mul_div_assoc, mul_div_assoc] at h
  have h4 := mul_left_cancel₀ hc h
  rw [div_eq_div_iff (h0 t) (h0 t')] at h4
  have h5 := congrArg Complex.im h4
  simp at h5
  linarith

theorem exists_target (w : ℝ) (B : Set ℂ) (hB : B.Finite) : ∃ z : ℂ, z.im = 1 ∧ cis w * star z / z ∉ B := by
  have hc : cis w ≠ 0 := Complex.exp_ne_zero _
  have hi : InjOn (fun t : ℝ => cis w * star ((t : ℂ) + Complex.I) / (t + Complex.I)) univ := fun t _ t' _ h => pole_inj hc h
  have h1 : ((fun t : ℝ => cis w * star ((t : ℂ) + Complex.I) / (t + Complex.I)) ⁻¹' B).Finite := hB.preimage (hi.mono (subset_univ _))
  obtain ⟨t, ht⟩ := h1.infinite_compl.nonempty
  exact ⟨t + Complex.I, by simp, ht⟩

variable {a : CircleWord} {z : ℂ}

theorem loc_ne (ha : Off a) (hz : z.im = 1) (hm : ∀ i, cis (a.v i) ≠ cis a.w * star z / z) (x : ℝ) (i : a.Idx) :
    (⟨a, z, 1 / 16, x⟩ : Opening).location i ≠ 0 := fun h => by
  set o : Opening := ⟨a, z, 1 / 16, x⟩
  have hoz : 0 < o.z.im := by show 0 < z.im; rw [hz]; exact one_pos
  have h1 : o.f ((o.location i : ℝ) : ℂ) = cis (o.a.v i) := f_location hoz hm i
  rw [h, Complex.ofReal_zero, f_zero hoz] at h1
  have h2 : cis (a.v i) = cis a.w := h1.symm
  unfold cis at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : a.v i = a.w + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h4 : a.gap i = (n + a.turns i : ℤ) * (2 * π) := by
    unfold CircleWord.gap CircleWord.offset; rw [h3]; push_cast; ring
  have h5 := ha i
  rw [h4] at h5
  have hπ := Real.pi_pos
  have h6 : (0 : ℝ) < ((n + a.turns i : ℤ) : ℝ) := by
    by_contra h7; nlinarith [h5.1, not_lt.1 h7]
  have h7 : ((n + a.turns i : ℤ) : ℝ) < 1 := by
    by_contra h7; nlinarith [h5.2, not_lt.1 h7]
  have h8 : 0 < n + a.turns i := by exact_mod_cast h6
  have h9 : n + a.turns i < 1 := by exact_mod_cast h7
  omega

/-- The chordal word of the opening has no mark near the tip. -/
theorem exists_clear (hl : a.legal) (ha : Off a) (hz : z.im = 1) (hm : ∀ i, cis (a.v i) ≠ cis a.w * star z / z) :
    ∃ c > 0, ∀ x, Clear (⟨a, z, 1 / 16, x⟩ : Opening).word c := by
  set o : Opening := ⟨a, z, 1 / 16, 0⟩ with ho
  have hoz : 0 < o.z.im := by show 0 < z.im; rw [hz]; exact one_pos
  have hsign := location_sign (o := o) hoz hm hl.1
  have hw : ∀ x, (⟨a, z, 1 / 16, x⟩ : Opening).word = o.word := fun x => rfl
  obtain ⟨c, hc, h⟩ : ∃ c > 0, ∀ i, c ≤ |o.location i| := by
    rcases isEmpty_or_nonempty a.Idx with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i : a.Idx => |o.location i|
      exact ⟨_, abs_pos.2 (loc_ne ha hz hm 0 i₀), hi₀⟩
  refine ⟨c, hc, fun x => ?_⟩
  rw [hw]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨i, hi, he⟩ := left_mark (o := o) j
    have := h i
    rw [abs_of_nonpos ((hsign i).2 hi)] at this
    rw [he]; linarith
  · obtain ⟨i, hi, he⟩ := right_mark (o := o) j
    have := h i
    rw [abs_of_nonneg ((hsign i).1 hi)] at this
    rw [he]; exact this

theorem finite_marks (w : Word) : w.marks.Finite := by
  unfold Word.marks
  exact ((finite_range _).union (finite_range _)).insert _

theorem valid_of (hl : a.legal) (hz : z.im = 1) (hm : ∀ i, cis (a.v i) ≠ cis a.w * star z / z) {x : ℝ}
    (hx : |x| ∈ Ioo (3 / 32 : ℝ) (1 / 8)) (hn : x ∉ (⟨a, z, 1 / 16, 0⟩ : Opening).word.marks) :
    (⟨a, z, 1 / 16, x⟩ : Opening).valid := by
  refine ⟨hl, by norm_num, ?_, hm, ?_, hn⟩
  · show 8 * (1 / 16 : ℝ) < z.im; rw [hz]; norm_num
  · show |x| ∈ Ioo (3 * (1 / 16 : ℝ) / 2) (2 * (1 / 16))
    norm_num at hx ⊢; exact hx

theorem exists_anchor (B : Set ℝ) (hB : B.Finite) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ x, 0 < s * x ∧ |x| ∈ Ioo (3 / 32 : ℝ) (1 / 8) ∧ x ∉ B := by
  have h1 : (Ioo (3 / 32 : ℝ) (1 / 8)).Infinite := Ioo_infinite (by norm_num)
  have h2 : ((fun y : ℝ => s * y) ⁻¹' B).Finite := hB.preimage fun x _ y _ h => by
    
    have h : s * x = s * y := h
    rcases hs with rfl | rfl <;> linarith
  obtain ⟨y, hy, hy'⟩ := (h1.sdiff h2).nonempty
  have hy0 : 0 < y := lt_trans (by norm_num) hy.1
  refine ⟨s * y, ?_, ?_, hy'⟩
  · rcases hs with rfl | rfl <;> linarith
  · rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos hy0]; exact hy
    · rw [neg_one_mul, abs_neg, abs_of_pos hy0]; exact hy

theorem legal_one {w x ρ : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hρ : -2 < ρ) :
    (CircleWord.reciprocal w (w - x) ρ).legal ∧ Off (CircleWord.reciprocal w (w - x) ρ) := by
  obtain ⟨o, h1, h2, -⟩ := N27_1Fin.exists_opening (w := w) hx hρ
  refine ⟨h1 ▸ h2.1, fun i => ?_⟩
  have hi : i = ⟨0, by simp [CircleWord.reciprocal]⟩ := Fin.ext (by
    have := i.2; simp [CircleWord.reciprocal] at this; omega)
  have h3 : (CircleWord.reciprocal w (w - x) ρ).gap i = 2 * π - x := by
    rw [hi]
    simp [CircleWord.reciprocal, CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns]
    ring
  rw [h3]
  constructor <;> linarith [hx.1, hx.2]

/-- **Two openings at one tip.** -/
theorem exists_opening2 {w x ρ : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hρ : -2 < ρ) {a' : CircleWord} (hl : a'.legal)
    (hw : a'.w = w) (ho : Off a') :
    ∃ o o' : Opening, o.a = CircleWord.reciprocal w (w - x) ρ ∧ o.valid ∧ o.unforced ∧ o'.a = a' ∧ o'.valid ∧
      o'.z = o.z ∧ ∃ c > 0, Clear o.word c ∧ Clear o'.word c := by
  obtain ⟨l1, l2⟩ := legal_one (w := w) hx hρ
  set a := CircleWord.reciprocal w (w - x) ρ with ha
  obtain ⟨z, hz, hB⟩ := exists_target w (range (fun i => cis (a.v i)) ∪ range fun i => cis (a'.v i))
    ((finite_range _).union (finite_range _))
  rw [mem_union, not_or] at hB
  have m1 : ∀ i, cis (a.v i) ≠ cis a.w * star z / z := fun i h => hB.1 ⟨i, h⟩
  have m2 : ∀ i, cis (a'.v i) ≠ cis a'.w * star z / z := fun i h => hB.2 ⟨i, by rw [← hw]; exact h⟩
  obtain ⟨c, hc, h1⟩ := exists_clear l1 l2 hz m1
  obtain ⟨c', hc', h2⟩ := exists_clear hl ho hz m2
  have i₀ : a.Idx := ⟨0, by simp [ha, CircleWord.reciprocal]⟩
  have hi : ∀ i, i = i₀ := fun i => Fin.ext (by
    have := i.2; have := i₀.2; simp [ha, CircleWord.reciprocal] at *; omega)
  obtain ⟨x₀, s1, s2, s3⟩ := exists_anchor _ (finite_marks (⟨a, z, 1 / 16, 0⟩ : Opening).word)
    (if a.gap i₀ < (⟨a, z, 1 / 16, 0⟩ : Opening).pivot then -1 else 1) (by split_ifs <;> simp)
  obtain ⟨x₁, -, t2, t3⟩ := exists_anchor _ (finite_marks (⟨a', z, 1 / 16, 0⟩ : Opening).word) 1 (Or.inl rfl)
  refine ⟨⟨a, z, 1 / 16, x₀⟩, ⟨a', z, 1 / 16, x₁⟩, rfl, valid_of l1 hz m1 s2 s3, fun i => ?_, rfl,
    valid_of hl hz m2 t2 t3, rfl, min c c', lt_min hc hc', (h1 _).mono (min_le_left _ _), (h2 _).mono (min_le_right _ _)⟩
  rw [hi i]
  show (a.gap i₀ < (⟨a, z, 1 / 16, 0⟩ : Opening).pivot → x₀ < 0) ∧ ((⟨a, z, 1 / 16, 0⟩ : Opening).pivot < a.gap i₀ → 0 < x₀)
  split_ifs at s1 with h
  · exact ⟨fun _ => by linarith, fun h' => absurd h (not_lt.2 h'.le)⟩
  · exact ⟨fun h' => absurd h' h, fun _ => by linarith⟩

/-! ### The same chart -/

variable {o o' : Opening} (hw : o'.a.w = o.a.w) (hz : o'.z = o.z)
include hw hz

theorem f_eq : o'.f = o.f := by
  funext u; unfold Opening.f Opening.poleImage; rw [hw, hz]

theorem inv_eq' : o'.inv = o.inv := by
  funext u; unfold Opening.inv Opening.poleImage; rw [hw, hz]

theorem toEdge_eq (N : Nest) (r : Radial) : o'.toEdge N r = o.toEdge N r := by
  unfold Opening.toEdge Opening.exitClock; rw [inv_eq' hw hz]

theorem windowTerm_eq' (N : Nest) {q : ℝ} (hs : o'.a.strength q = o.a.strength q) (b : ℝ) :
    o'.windowTerm N q b = o.windowTerm N q b := by
  funext u; unfold Opening.windowTerm; rw [f_eq hw hz, hw, hs]

omit hw in
theorem usable_eq {N : Nest} (hv : o'.valid) (h : o.usable N) : o'.usable N := ⟨hv, h.2.1, hz ▸ h.2.2⟩

/-- **The general word is calibrated.** -/
theorem calib_zero {p : Seed} (hv : o'.valid) (hv' : o.valid) (h0 : o.calibration p.q p.b p.C = 0)
    (h1 : ∑ i, o'.a.ρ i = ∑ i, o.a.ρ i) (h2 : ∑ i, o'.a.ρ i * o'.a.offset i = ∑ i, o.a.ρ i * o.a.offset i) :
    o'.calibration p.q p.b p.C = 0 := by
  have hpiv : o'.pivot = o.pivot := by unfold Opening.pivot Opening.poleImage; rw [hw, hz]
  have hst : o'.a.strength p.q = o.a.strength p.q := by unfold CircleWord.strength CircleWord.total; rw [h1]
  rw [← h0, calibration_eq hv, calibration_eq hv']
  unfold calC th0
  rw [h1, h2, hw, hz, hst, hpiv]

end IGBlueprint.Lib.N40_3Fin
