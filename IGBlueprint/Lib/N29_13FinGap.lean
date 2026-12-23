import IGBlueprint.Lib.N27_5FinGap
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N28_2FinPerDef

/-!
# Node 29.13: the turning of a simple loop

`exists_secant`: a continuous logarithm of the secants of a simple loop, off the pair of its two ends.
`loop_gap`: if the points just before the loop are outside of it, then the branches at the two ends, read in a chart which
straightens the first strand, differ by exactly one turn, with the sign of the side on which the loop comes back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N27_1Fin (argOf_im argOf_diff)

/-- The pairs of times of a loop, off the pair of its ends. -/
def Dom (a b : ℝ) : Set (ℝ × ℝ) := {q | a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b ∧ q.2 - q.1 < b - a}

variable {y : ℝ → ℂ} {a b : ℝ}

theorem dom_ne (hxy : y a = y b) (hinj : InjOn y (Ico a b)) {q : ℝ × ℝ} (hq : q ∈ Dom a b) :
    y q.1 ≠ y q.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  intro he
  rcases h3.lt_or_eq with h | h
  · exact h2.ne (hinj ⟨h1, h2.trans h⟩ ⟨h1.trans h2.le, h⟩ he)
  · rw [h, ← hxy] at he
    have : q.1 = a := hinj ⟨h1, h2.trans_eq h⟩ ⟨le_rfl, (h1.trans_lt h2).trans_eq h⟩ he
    rw [h, this] at h4; exact lt_irrefl _ h4

theorem exists_secant (hab : a < b) (hy : ContinuousOn y (Icc a b)) (hxy : y a = y b)
    (hinj : InjOn y (Ico a b)) : ∃ ℓ : ℝ × ℝ → ℂ, ContinuousOn ℓ (Dom a b) ∧
      ∀ q ∈ Dom a b, Complex.exp (ℓ q) = y q.2 - y q.1 := by
  let E : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.1 < b ∧ a < q.2 ∧ q.2 - q.1 < b - a}
  let ρ : ℝ × ℝ → ℝ × ℝ := fun q => (max q.1 a, min q.2 b)
  have hρc : Continuous ρ := (continuous_fst.max continuous_const).prodMk (continuous_snd.min continuous_const)
  have hρ : ∀ q ∈ E, ρ q ∈ Dom a b := fun q ⟨h1, h2, h3, h4⟩ => by
    refine ⟨le_max_right _ _, max_lt (lt_min h1 h2) (lt_min h3 hab), min_le_right _ _, ?_⟩
    show min q.2 b - max q.1 a < b - a
    rcases le_total q.1 a with h | h
    · rcases le_total q.2 b with h' | h'
      · rw [max_eq_right h, min_eq_left h']
        rcases h'.lt_or_eq with h5 | h5
        · linarith
        · linarith [show q.1 ≤ a from h, show q.2 = b from h5]
      · linarith
    · rcases le_total q.2 b with h' | h'
      · rw [max_eq_left h, min_eq_left h']; exact h4
      · rw [max_eq_left h, min_eq_right h']; linarith
  have hEo : IsOpen E := by
    refine (isOpen_lt continuous_fst continuous_snd).inter ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)))
  have hEc : Convex ℝ E := by
    have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 :=
      ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    have e : E = {q : ℝ × ℝ | 0 < q.2 - q.1} ∩ ({q : ℝ × ℝ | q.1 < b} ∩ ({q : ℝ × ℝ | a < q.2} ∩
        {q : ℝ × ℝ | q.2 - q.1 < b - a})) := by
      ext q; simp only [E, mem_ofPred_eq, mem_inter_iff, sub_pos]
    rw [e]
    exact (convex_halfSpace_gt l1 0).inter ((convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear b).inter
      ((convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear a).inter (convex_halfSpace_lt l1 _)))
  obtain ⟨L, hL, he⟩ := N27_1Fin.exists_lift hEo hEc ⟨((2 * a + b) / 3, (a + 2 * b) / 3), by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith⟩ (B := fun q => y (ρ q).2 - y (ρ q).1)
    ((hy.comp (continuous_snd.comp hρc).continuousOn fun q hq => by
        have := hρ q hq; exact ⟨this.1.trans this.2.1.le, this.2.2.1⟩).sub
      (hy.comp (continuous_fst.comp hρc).continuousOn fun q hq => by
        have := hρ q hq; exact ⟨this.1, this.2.1.le.trans this.2.2.1⟩))
    (fun q hq => sub_ne_zero.2 (dom_ne hxy hinj (hρ q hq)).symm)
  have hsub : Dom a b ⊆ E := fun q ⟨h1, h2, h3, h4⟩ => ⟨h2, h2.trans_le h3, h1.trans_lt h2, h4⟩
  refine ⟨L, hL.mono hsub, fun q hq => ?_⟩
  rw [he q (hsub hq)]
  have : ρ q = q := Prod.ext (max_eq_left hq.1) (min_eq_left hq.2.2.1)
  rw [this]

/-- Two lifts of one function differ by a number of turns on a connected set. -/
theorem lift_const {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) (hne : S.Nonempty)
    {f g : X → ℝ} {B : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) (h1 : ∀ x ∈ S, ArgOf (f x) (B x))
    (h2 : ∀ x ∈ S, ArgOf (g x) (B x)) : ∃ k : ℤ, ∀ x ∈ S, f x = g x + fullTurn * k := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨k, hk⟩ := argOf_diff (h1 x₀ hx₀) (h2 x₀ hx₀)
  refine ⟨k, fun x hx => ?_⟩
  have := N29_1.connected_turn_constant hS (hf.sub hg) (fun z hz => argOf_diff (h1 z hz) (h2 z hz)) hx hx₀
  change f x - g x = f x₀ - g x₀ at this
  linarith

/-- The closed side of the real line. -/
def Cl (e : Side) : Set ℂ := {w | 0 ≤ -e.sign * w.im ∧ w ≠ 0}

/-- The argument on the closed side. -/
def hf (e : Side) : ℂ → ℝ := Flattening.halfArg e.opp

theorem hf_cont (e : Side) : ContinuousOn (hf e) (Cl e) := by
  refine (N27_5Fin.halfArg_contOn e.opp).mono fun w hw => ⟨?_, hw.2⟩
  have := hw.1
  cases e <;> simpa [Side.opp, Side.sign] using this

theorem hf_arg (e : Side) {w : ℂ} (hw : w ≠ 0) : ArgOf (hf e w) w := N27_5Fin.argOf_halfArg _ hw

theorem hf_pos (e : Side) {w : ℂ} (h : w.im = 0) (h' : 0 < w.re) : hf e w = 0 := by
  have h1 : w.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨h'.le, h⟩
  have h2 : (star w).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simpa using h'.le, by simp [h]⟩
  cases e
  · exact h1
  · show -(star w).arg = 0; rw [h2, neg_zero]

theorem hf_neg (e : Side) {w : ℂ} (h : w.im = 0) (h' : w.re < 0) : hf e w = -e.sign * π := by
  have h1 : w.arg = π := Complex.arg_eq_pi_iff.2 ⟨h', h⟩
  have h2 : (star w).arg = π := Complex.arg_eq_pi_iff.2 ⟨by simpa using h', by simp [h]⟩
  cases e
  · show w.arg = _; rw [h1]; simp [Side.sign]
  · show -(star w).arg = _; rw [h2]; simp [Side.sign]

theorem arg_neg_up {w : ℂ} (h : 0 ≤ w.im) (hw : w ≠ 0) : -(star (-w)).arg = w.arg - π := by
  rcases h.lt_or_eq with h1 | h1
  · have h2 : (star (-w)).arg = π - w.arg := by
      rw [show star (-w) = -(star w) by simp, show star w = (starRingEnd ℂ) w from rfl,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using h1), Complex.arg_conj]
      rw [ite_eq_right (fun h => ?_)]
      · ring
      · exact absurd (Complex.arg_eq_pi_iff.1 h).2 h1.ne'
    rw [h2]; ring
  · rcases lt_trichotomy w.re 0 with h2 | h2 | h2
    · rw [Complex.arg_eq_pi_iff.2 ⟨h2, h1.symm⟩, Complex.arg_eq_zero_iff.2 ⟨by simpa using h2.le, by simp [← h1]⟩]
      ring
    · exact absurd (Complex.ext h2 h1.symm) hw
    · rw [Complex.arg_eq_zero_iff.2 ⟨h2.le, h1.symm⟩, Complex.arg_eq_pi_iff.2 ⟨by simpa using h2, by simp [← h1]⟩]
      ring

theorem halfArg_neg (e : Side) {w : ℂ} (hw : w ∈ Cl e) :
    Flattening.halfArg e (-w) = hf e w + e.sign * π := by
  cases e with
  | left =>
    have h := hw.1
    show -(star (-w)).arg = w.arg + -1 * π
    rw [arg_neg_up (by simpa [Side.sign] using h) hw.2]; ring
  | right =>
    have h := hw.1
    show (-w).arg = -(star w).arg + 1 * π
    have h1 := arg_neg_up (w := star w) (by simpa [Side.sign] using h) (star_ne_zero.2 hw.2)
    rw [show star (-star w) = -w by simp] at h1
    linarith

end IGBlueprint.Lib.N29_13Fin
