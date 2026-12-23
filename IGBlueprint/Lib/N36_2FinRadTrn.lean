import IGBlueprint.Lib.N36_2FinRadKer
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N47_2FinFuse
import IGBlueprint.Lib.N34_5FinAsmC

/-!
# Node 36.2, `RadStep`: from the word of the target to the word of the chain

`cw α K`: the word of the target with the tip at the angle `2α`; the first and the last mark have weight zero. `rw' θ α K`: the word of
the chain with the closing mark `θ`. `mk θ`: the map of radial paths which turns by `θ` and keeps the middle mark. `turns_mk`: it takes
the law of the first word to the law of the second one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib

/-- The word of the target. -/
def cw (α K : ℝ) : CircleWord := ⟨2 * α, [(2 * α, 0, 0), (2 * π, K - 6, 0), (2 * α + 2 * π, 0, 0)]⟩

/-- The word of the chain. -/
def rcw (θ α K : ℝ) : CircleWord := CircleWord.reciprocal (θ + 2 * α) θ (K - 6)

theorem circ_eq (K : ℝ) (y : ℂ) : Word.bare.circular K y = cw y.arg K := by
  have hb : Word.bare.balance K = K - 6 := by
    show K - 6 - (∑ i : Fin 0, _) - (∑ i : Fin 0, _) = _
    simp
  unfold Word.circular cw
  rw [hb]
  simp [Word.bare, fullTurn]

section Sums
variable {α K θ : ℝ}

theorem sum_cw (f : (cw α K).Idx → ℝ) : ∑ i, f i = f ⟨0, by simp [cw]⟩ + f ⟨1, by simp [cw]⟩ + f ⟨2, by simp [cw]⟩ :=
  Fin.sum_univ_three (M := ℝ) f

theorem sum_rcw (f : (rcw θ α K).Idx → ℝ) : ∑ i, f i = f ⟨0, by simp [rcw, CircleWord.reciprocal]⟩ := Fin.sum_univ_one (M := ℝ) f

theorem gap_rcw (i : (rcw θ α K).Idx) : (rcw θ α K).gap i = 2 * π - 2 * α := by
  have : i = ⟨0, by simp [rcw, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst this
  show θ + 2 * π * ((1 : ℤ) : ℝ) - (θ + 2 * α) = _
  push_cast; ring

theorem ordered_rcw (h : α ∈ Ioo 0 π) : (rcw θ α K).ordered :=
  ⟨fun i j _ => by rw [gap_rcw, gap_rcw], fun i => by rw [gap_rcw]; constructor <;> linarith [h.1, h.2]⟩

theorem cis_half (h : α ∈ Ioo 0 π) : cis α ∈ H ∧ (cis α).arg = α := by
  constructor
  · show 0 < (cis α).im
    unfold cis; rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  · unfold cis; rw [Complex.arg_exp_mul_I, toIocMod_eq_self]; constructor <;> linarith [h.1, h.2]

theorem legal_cw (hK : 4 < K) (h : α ∈ Ioo 0 π) : (cw α K).legal := by
  obtain ⟨hy, ha⟩ := cis_half h
  have hc : ∀ s r, Word.bare.cum s r = 0 := fun s r => by cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have h1 := N47_2Fin.circ_legal' (w := Word.bare) hK
    ⟨⟨N1_3.ordered_bare, fun s r _ => by rw [hc]; norm_num⟩, fun s r _ => by rw [hc]; linarith⟩ hy
  rwa [circ_eq, ha] at h1

theorem atCut_cw (r : Radial) (t : ℝ≥0) : r.atCut (cw α K) t = ⟨r.W t, [(r.V 0 t, 0, 0), (r.V 1 t, K - 6, 0), (r.V 2 t, 0, 0)]⟩ := rfl

theorem atCut_rcw (r : Radial) (t : ℝ≥0) : r.atCut (rcw θ α K) t = CircleWord.reciprocal (r.W t) (r.V 0 t) (K - 6) := rfl

theorem live_three (hK : 4 < K) (w v₀ v₁ v₂ : ℝ) : ¬(⟨w, [(v₀, 0, 0), (v₁, K - 6, 0), (v₂, 0, 0)]⟩ : CircleWord).killed := by
  set a : CircleWord := ⟨w, [(v₀, 0, 0), (v₁, K - 6, 0), (v₂, 0, 0)]⟩ with ha
  have key : ∀ x, -2 < a.atGap x := fun x => by
    have h1 : a.atGap x = (if a.gap ⟨0, by simp [ha]⟩ = x then 0 else 0) + (if a.gap ⟨1, by simp [ha]⟩ = x then K - 6 else 0) +
        (if a.gap ⟨2, by simp [ha]⟩ = x then 0 else 0) := Fin.sum_univ_three (M := ℝ) _
    rw [h1]
    simp only [ite_self, zero_add, add_zero]
    split_ifs <;> linarith
  rintro (h | h)
  · exact absurd h (not_le.2 (key _))
  · exact absurd h (not_le.2 (key _))

theorem live_one (hK : 4 < K) (w v : ℝ) : ¬(CircleWord.reciprocal w v (K - 6)).killed := by
  set a : CircleWord := CircleWord.reciprocal w v (K - 6) with ha
  have key : ∀ x, -2 < a.atGap x := fun x => by
    have h1 : a.atGap x = (if a.gap ⟨0, by simp [ha, CircleWord.reciprocal]⟩ = x then K - 6 else 0) := Fin.sum_univ_one (M := ℝ) _
    rw [h1]
    split_ifs <;> linarith
  rintro (h | h)
  · exact absurd h (not_le.2 (key _))
  · exact absurd h (not_le.2 (key _))

theorem live_cw (hK : 4 < K) : ¬(cw α K).killed := live_three hK _ _ _ _
theorem live_rcw (hK : 4 < K) : ¬(rcw θ α K).killed := live_one hK _ _

end Sums

/-! ### The map of paths -/

/-- Turn by `θ` and keep the middle mark. -/
def mk (θ : ℝ) (r : Radial) : Radial :=
  ⟨fun t => r.W t + θ, fun i t => if i = 0 then r.V 1 t + (θ - 2 * π) else 0, r.life⟩

section Map
variable {α K θ : ℝ} {r : Radial}

theorem mk_V0 (t : ℝ≥0) : (mk θ r).V 0 t = r.V 1 t + (θ - 2 * π) := rfl
theorem mk_V {i : ℕ} (h : i ≠ 0) : (mk θ r).V i = fun _ => 0 := funext fun _ => ite_eq_right h

theorem cont_mk (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) : Continuous (mk θ r).W ∧ ∀ i, Continuous ((mk θ r).V i) := by
  refine ⟨h.1.add continuous_const, fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi; exact (h.2 1).add continuous_const
  · rw [mk_V hi]; exact continuous_const

theorem gap_mk (i : (rcw θ α K).Idx) : (mk θ r).gap (rcw θ α K) i = r.gap (cw α K) ⟨1, by simp [cw]⟩ := by
  have : i = ⟨0, by simp [rcw, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst this
  funext t
  show r.V 1 t + (θ - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (r.W t + θ) = r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t
  push_cast; ring

theorem force_mk (t : ℝ≥0) : ∑ i, (rcw θ α K).ρ i * cotInt ((mk θ r).gap (rcw θ α K) i) t =
    ∑ i, (cw α K).ρ i * cotInt (r.gap (cw α K) i) t := by
  rw [sum_rcw, sum_cw, gap_mk]
  show (K - 6) * _ = 0 * _ + (K - 6) * _ + 0 * _
  ring

theorem solves_mk {q μ : ℝ} (hK : 4 < K) {B : Angle} (h : r.solves q μ (cw α K) B) : (mk θ r).solves q μ (rcw θ α K) B := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hc := cont_mk (θ := θ) ⟨h1, h2⟩
  refine ⟨⟨hc.1, hc.2, fun i hi => mk_V (by have : 1 ≤ i := hi; omega), fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨congrArg (· + θ) h6, fun i => ?_⟩
    show (if i = 0 then _ else _) = if i = 0 then _ else _
    rw [h7 1]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    have h9 := h6.2 ⟨1, by rw [atCut_cw]; simp⟩
    have h9 : r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t ∈ Icc 0 (2 * π) := h9
    push_cast at h9
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [atCut_rcw]
      have e : ∀ i, (CircleWord.reciprocal ((mk θ r).W t) ((mk θ r).V 0 t) (K - 6)).gap i = r.V 1 t - r.W t := fun i => by
        have : i = ⟨0, by simp [CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
        subst this
        show r.V 1 t + (θ - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (r.W t + θ) = _
        push_cast; ring
      exact ⟨fun i j _ => by rw [e, e], fun i => by rw [e]; constructor <;> linarith [h9.1, h9.2]⟩
    · rw [atCut_cw] at h7
      rw [atCut_rcw]
      exact iff_of_false (live_one hK _ _) fun he => live_three hK _ _ _ _ (h7.2 he)
    · rw [gap_mk]; exact (h8 _).1
    · rw [gap_mk]
      have hi : i = ⟨0, by simp [rcw, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst hi
      have := (h8 ⟨1, by simp [cw]⟩).2
      show r.V 1 t + (θ - 2 * π) = θ + _
      rw [show r.V 1 t = 2 * π + _ from this]; ring
    · rw [force_mk]
      show r.W t + θ = θ + 2 * α + _ + _ - _
      rw [h10]
      show 2 * α + _ + _ - _ + θ = _
      ring

end Map

end IGBlueprint.Lib.N36_2Fin.Rad
