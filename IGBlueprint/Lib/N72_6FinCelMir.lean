import IGBlueprint.Lib.N72_6FinCelWlk
import IGBlueprint.Lib.N19_1CorFill

/-!
# Node 72.6, the cells: the rule of a bank and the reflection

`cover_mir`: the heights of the cover of the reflected profile are the reflected heights. `LRule.mir`: a bank whose reflection has the rule for the reflected profile has the
rule for the other side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (reflected)
open IGBlueprint.Lib.N72_5Fin (cover_val)

variable {p : ConeProfile} {t : ℝ}

theorem mir_real (t : ℝ) : mirror (realPt t) = realPt (-t) := by
  show mirror (pt (t : ℂ)) = pt ((-t : ℝ) : ℂ)
  rw [N1_1.mirror_pt]
  congr 1
  rw [show star (t : ℂ) = t from Complex.conj_ofReal t]; push_cast; rfl

theorem mir_range {z : Sph} : mirror z ∈ range realPt ↔ z ∈ range realPt := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨-t, by rw [← mir_real, ht, N1_1.mirror_mirror]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, (mir_real t).symm⟩

theorem swap_site {w : Word} {s : Side} {a : ℝ} (h : a ∈ w.swap.sites s) : -a ∈ w.sites s.opp := by
  obtain ⟨b, hb⟩ := h
  cases s
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 (show (a, b) ∈ w.right.map (fun p => (-p.1, p.2)) from hb)
    have e1 : -m.1 = a := congrArg Prod.fst e
    exact ⟨m.2, by rw [← e1, neg_neg]; exact hm⟩
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 (show (a, b) ∈ w.left.map (fun p => (-p.1, p.2)) from hb)
    have e1 : -m.1 = a := congrArg Prod.fst e
    exact ⟨m.2, by rw [← e1, neg_neg]; exact hm⟩

theorem lap_neg (t : ℝ) : coverLap (-t) = -coverLap t := by
  unfold coverLap; rw [mul_neg, div_neg]

/-- The marks of the reflected profile are the reflected marks. -/
theorem mark_mir (h : (reflected p).realMark (-t)) : p.realMark t := by
  have hF := turn_pos
  rcases h with h | ⟨j, a, ha, h⟩
  · exact Or.inl (neg_eq_zero.1 h)
  rw [lap_neg] at h
  rcases ha with ha | ha | ha | ha
  · refine Or.inr ⟨-j, 0, Or.inl rfl, ?_⟩
    rw [ha] at h; push_cast; linear_combination -h
  · have ha : a = fullTurn - p.closing := ha
    refine Or.inr ⟨-j - 1, p.closing, Or.inr (Or.inl rfl), ?_⟩
    rw [ha, sub_div, div_self hF.ne'] at h; push_cast; linear_combination -h
  · refine Or.inr ⟨-j - 1, fullTurn - a, Or.inr (Or.inr (Or.inr ?_)), ?_⟩
    · have := swap_site ha
      rwa [show fullTurn - a - fullTurn = -a by ring]
    · rw [sub_div, div_self hF.ne']; push_cast; linear_combination -h
  · refine Or.inr ⟨-j - 1, fullTurn - a, Or.inr (Or.inr (Or.inl ?_)), ?_⟩
    · have := swap_site ha
      rwa [neg_sub] at this
    · rw [sub_div, div_self hF.ne']; push_cast; linear_combination -h

/-- **The heights of the reflected profile.** -/
theorem cover_mir (hp : p.good) (hm : ¬p.realMark t) : (reflected p).coverHeight (-t) = -p.coverHeight t := by
  obtain ⟨a, j, h0, ha, e, hc⟩ := place hp hm
  have hF := turn_pos
  have hK0 : 0 < p.K := by linarith [hp.1]
  obtain ⟨-, k1, k2, -⟩ := N69_4Use.consts hp.1
  have k3 : p.r = lam p.K * (p.c + 2) := by
    have := N17_1Fin.lam_pos hK0
    unfold ConeProfile.c; field_simp; ring
  have hS : (reflected p).clockwiseSum (fullTurn - a) = p.c - p.clockwiseSum a := by
    have hne : a ≠ p.closing := fun e => hc (Or.inl e)
    show (if fullTurn - a < fullTurn - p.closing then p.word.swap.cum .right (fullTurn - a) else p.c - p.word.swap.cum .left (fullTurn - (fullTurn - a))) = _
    unfold ConeProfile.clockwiseSum
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_right (by linarith), ite_eq_left h, N19_1Cor.cum_swap, sub_sub_cancel]; rfl
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), N19_1Cor.cum_swap, sub_sub_cancel]; rfl
  have v1 := cover_val (p := p) (t := t) (φ := -1 / t) (by field_simp) ha e (div_ne_zero (by norm_num) h0)
  have v2 := cover_val (p := reflected p) (t := -t) (φ := 1 / t) (a := fullTurn - a) (j := -j - 1) (by field_simp) ⟨by linarith [ha.2], by linarith [ha.1]⟩
    (by push_cast; linear_combination -e) (div_ne_zero one_ne_zero h0)
  have harg : ((-t : ℝ) : ℂ).arg + (t : ℂ).arg = π := by
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [Complex.arg_ofReal_of_neg h, Complex.arg_ofReal_of_nonneg (by linarith), zero_add]
    · rw [Complex.arg_ofReal_of_neg (by linarith), Complex.arg_ofReal_of_nonneg h.le, add_zero]
  rw [v1, v2, hS]
  show -lam (dual p.K) - (p.c - p.clockwiseSum a) * lam p.K - ((-j - 1 : ℤ) : ℝ) * p.r - chi (dual p.K) * (π / 2 - 2 * ((-t : ℝ) : ℂ).arg) = _
  push_cast at harg ⊢
  linear_combination 2 * k1 + k2 + k3 + 2 * chi (dual p.K) * harg

/-- **The rule goes over along the reflection.** -/
theorem LRule.mir (hp : p.good) {s : Side} {B : ℝ → Sph} {o : ℝ} (h : LRule (reflected p) s (mirror ∘ B) o) : LRule p s.opp B o := by
  have hr : ∀ {F : Filter ℝ}, (∀ᶠ u in F, (mirror ∘ B) u ∈ range realPt) ↔ ∀ᶠ u in F, B u ∈ range realPt := eventually_congr (Eventually.of_forall fun u => mir_range)
  have hm : ∀ {t : ℝ} {u : ℝ}, B u = realPt t → (mirror ∘ B) u = realPt (-t) := fun {t u} e => by show mirror (B u) = _; rw [e, mir_real]
  constructor
  · intro h1 t ht
    obtain ⟨σ, h2, h3⟩ := h.inside (hr.2 h1) (-t) (hm ht)
    refine ⟨σ.opp, ?_, fun hn => ?_⟩
    · filter_upwards [h2] with u hu y hy
      have := hu (-y) (hm hy)
      cases σ <;> simp only [Side.sign, Side.opp] at this ⊢ <;> linarith
    · have h4 := h3 fun h5 => hn (mark_mir h5)
      rw [cover_mir hp hn] at h4
      have h4 : σ.sign * (-p.coverHeight t + s.θ * chi (dual p.K)) ≤ -lam (dual p.K) := h4
      have h5 : s.opp.θ = -s.θ := by cases s <;> simp [Side.θ, Side.opp, Side.sign] <;> ring
      rw [h5]
      cases σ <;> simp only [Side.sign, Side.opp] at h4 ⊢ <;> linarith
  · intro h1 t ht
    exact mark_mir (h.ends ⟨hr.2 h1.1, fun h2 => h1.2 (hr.1 h2)⟩ (-t) (hm ht))

end IGBlueprint.Lib.N72_6Fin.Cel
