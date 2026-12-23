import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N27_5ChartFacts
import IGBlueprint.Lib.N29_13FinLoop

/-!
# `MergeStep` of node 79.1: the turning of a simple curve between two real points

`junction`: two simple arcs in the closed half-plane, the first from a real point `y`, the second to a real point `x₀`, meet at one point only. The turns of the
first are read from its start, the last secants of the second have their arguments in `(-π,0)` if `y < x₀` and in `(π,2π)` if `x₀ < y`. Then both turns are parts
of one lift of the secants of the whole curve. `gap_zero`: so the branches of the two arcs at the meeting point are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedMrg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_13Fin (lift_const)
open IGBlueprint.Lib.N27_1Fin (argOf_arg argOf_im argOf_diff)

/-- A lift of the secants of a simple arc on a closed interval. -/
theorem exists_turn {g : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) (hi : InjOn g (Icc 0 T)) :
    ∃ S : ℝ → ℝ → ℝ, liftedSecants (Icc 0 T) g S := by
  let E : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.1 < T ∧ 0 < q.2}
  let ρ : ℝ × ℝ → ℝ × ℝ := fun q => (max q.1 0, min q.2 T)
  have hρc : Continuous ρ := (continuous_fst.max continuous_const).prodMk (continuous_snd.min continuous_const)
  have hρ : ∀ q ∈ E, (ρ q).1 ∈ Icc 0 T ∧ (ρ q).2 ∈ Icc 0 T ∧ (ρ q).1 < (ρ q).2 := fun q ⟨h1, h2, h3⟩ =>
    ⟨⟨le_max_right _ _, max_le h2.le hT.le⟩, ⟨le_min h3.le hT.le, min_le_right _ _⟩, max_lt (lt_min h1 h2) (lt_min h3 hT)⟩
  have hEo : IsOpen E := (isOpen_lt continuous_fst continuous_snd).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const continuous_snd))
  have hEc : Convex ℝ E := by
    have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 := ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    have e : E = {q : ℝ × ℝ | 0 < q.2 - q.1} ∩ ({q : ℝ × ℝ | q.1 < T} ∩ {q : ℝ × ℝ | 0 < q.2}) := by
      ext q; simp only [E, mem_ofPred_eq, mem_inter_iff, sub_pos]
    rw [e]
    exact (convex_halfSpace_gt l1 0).inter ((convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear T).inter
      (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
  obtain ⟨L, hL, he⟩ := N27_1Fin.exists_lift hEo hEc ⟨(0, T), hT, hT, hT⟩ (B := fun q => g (ρ q).2 - g (ρ q).1)
    ((hg.comp (continuous_snd.comp hρc).continuousOn fun q hq => (hρ q hq).2.1).sub
      (hg.comp (continuous_fst.comp hρc).continuousOn fun q hq => (hρ q hq).1))
    (fun q hq h => (hρ q hq).2.2.ne' (hi (hρ q hq).2.1 (hρ q hq).1 (sub_eq_zero.1 h)))
  have hsub : secantDomain (Icc 0 T) ⊆ E := fun q ⟨h1, h2, h3⟩ => ⟨h3, h3.trans_le h2.2, h1.1.trans_lt h3⟩
  refine ⟨fun p q => (L (p, q)).im, Complex.continuous_im.comp_continuousOn (hL.mono hsub), fun q hq => ?_⟩
  have h1 := he q (hsub hq)
  have : ρ q = q := Prod.ext (max_eq_left hq.1.1) (min_eq_left hq.2.1.2)
  rw [this] at h1
  exact argOf_im h1

theorem argOf_neg {w : ℂ} (hw : w ≠ 0) : ArgOf ((-w).arg + π) w := by
  have h1 := argOf_arg (neg_ne_zero.2 hw)
  have h2 : ArgOf π (-1) := by
    have := argOf_arg (w := (-1:ℂ)) (by norm_num)
    rwa [Complex.arg_neg_one] at this
  have h3 := N27_2.arg_mul h1 h2
  rwa [mul_neg_one, neg_neg] at h3

/-- The first arc `p` on `[0,τ]`, then the second arc `v` from the time `r` on. -/
def glue (p v : ℝ → ℂ) (τ r s : ℝ) : ℂ := if s ≤ τ then p s else v (s - τ + r)

variable {p v : ℝ → ℂ} {S A : ℝ → ℝ → ℝ} {τ r t y x₀ : ℝ} {e : Side}

/-- Two arcs which meet only at the end of the first, which is the start of the second. -/
structure Two (p v : ℝ → ℂ) (S A : ℝ → ℝ → ℝ) (τ r t y x₀ : ℝ) (e : Side) : Prop where
  pos : 0 < τ
  lt : r < t
  contp : ContinuousOn p (Icc 0 τ)
  contv : ContinuousOn v (Icc r t)
  secp : liftedSecants (Icc 0 τ) p S
  secv : liftedSecants (Icc r t) v A
  meet : p τ = v r
  off : ∀ s ∈ Ico 0 τ, ∀ s' ∈ Icc r t, p s ≠ v s'
  start : p 0 = y
  last : v t = x₀
  upp : ∀ s ∈ Icc 0 τ, 0 ≤ (p s).im
  upv : ∀ s ∈ Ico r t, 0 < (v s).im
  norm : ∀ s ∈ Ioc 0 τ, S 0 s = (p s - y).arg
  side : y - x₀ ∈ e.ray
  turn : A r t ∈ e.select (Ioo (-π) 0) (Ioo π (2 * π))

theorem inj_of {I : Set ℝ} {f : ℝ → ℂ} {B : ℝ → ℝ → ℝ} (h : liftedSecants I f B) : InjOn f I := fun a ha b hb e => by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd (sub_eq_zero.2 e.symm) (h.2 (a, b) ⟨ha, hb, h1⟩).1
  · exact h1
  · exact absurd (sub_eq_zero.2 e) (h.2 (b, a) ⟨hb, ha, h1⟩).1

namespace Two

theorem glue_left (_h : Two p v S A τ r t y x₀ e) {s : ℝ} (hs : s ≤ τ) : glue p v τ r s = p s := ite_eq_left hs

theorem glue_right (h : Two p v S A τ r t y x₀ e) {s : ℝ} (hs : τ ≤ s) : glue p v τ r s = v (s - τ + r) := by
  rcases hs.eq_or_lt with h1 | h1
  · rw [← h1, h.glue_left le_rfl, h.meet, sub_self, zero_add]
  · exact ite_eq_right (not_le.2 h1)

theorem glue_cont (h : Two p v S A τ r t y x₀ e) : ContinuousOn (glue p v τ r) (Icc 0 (τ + (t - r))) := by
  have h1 := h.lt
  have h2 := h.pos
  rw [← Icc_union_Icc_eq_Icc h2.le (show τ ≤ τ + (t - r) by linarith)]
  refine ContinuousOn.union_of_isClosed (h.contp.congr fun s hs => h.glue_left hs.2) ?_ isClosed_Icc isClosed_Icc
  exact (h.contv.comp (f := fun s => s - τ + r) (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => h.glue_right hs.1

theorem glue_inj (h : Two p v S A τ r t y x₀ e) : InjOn (glue p v τ r) (Icc 0 (τ + (t - r))) := by
  have key : ∀ a ∈ Icc 0 (τ + (t - r)), ∀ b ∈ Icc 0 (τ + (t - r)), a < b → glue p v τ r a ≠ glue p v τ r b := by
    intro a ha b hb hab he
    rcases le_or_gt b τ with h1 | h1
    · rw [h.glue_left (hab.le.trans h1), h.glue_left h1] at he
      exact hab.ne (inj_of h.secp ⟨ha.1, hab.le.trans h1⟩ ⟨hb.1, h1⟩ he)
    · have hb' : b - τ + r ∈ Icc r t := ⟨by linarith, by linarith [hb.2]⟩
      rw [h.glue_right h1.le] at he
      rcases lt_or_ge a τ with h2 | h2
      · rw [h.glue_left h2.le] at he
        exact h.off a ⟨ha.1, h2⟩ _ hb' he
      · rw [h.glue_right h2] at he
        have := inj_of h.secv ⟨by linarith, by linarith [ha.2]⟩ hb' he
        linarith
  intro a ha b hb he
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd he (key a ha b hb h1)
  · exact h1
  · exact absurd he.symm (key b hb a ha h1)

/-- **One lift for both arcs.** -/
theorem junction (h : Two p v S A τ r t y x₀ e) : ∃ B : ℝ → ℝ → ℝ, liftedSecants (Icc 0 (τ + (t - r))) (glue p v τ r) B ∧
    (∀ a b, 0 ≤ a → a < b → b ≤ τ → B a b = S a b) ∧
    ∀ a b, r ≤ a → a < b → b ≤ t → B (a - r + τ) (b - r + τ) = A a b := by
  have hlt := h.lt
  have hτ := h.pos
  have hpi := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  set T := τ + (t - r) with hT
  set g := glue p v τ r with hg
  have hτT : τ < T := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨B, hB⟩ := exists_turn hT0 h.glue_cont h.glue_inj
  have g0 : g 0 = y := (h.glue_left hτ.le).trans h.start
  have gT : g T = x₀ := by rw [hg, h.glue_right hτT.le, show T - τ + r = t by linarith, h.last]
  have him : ∀ s ∈ Icc 0 T, 0 ≤ (g s).im := fun s hs => by
    rcases le_total s τ with h1 | h1
    · rw [hg, h.glue_left h1]; exact h.upp s ⟨hs.1, h1⟩
    · rcases hs.2.eq_or_lt with h2 | h2
      · rw [h2, gT, Complex.ofReal_im]
      · rw [hg, h.glue_right h1]; exact (h.upv _ ⟨by linarith, by linarith⟩).le
  -- the two arcs
  have cI : ∀ q : ℝ, IsPreconnected (secantDomain (Icc 0 q)) := fun q => by
    have e : secantDomain (Icc 0 q) = (Icc 0 q ×ˢ Icc 0 q) ∩ {z : ℝ × ℝ | 0 < z.2 - z.1} := by
      ext z; simp only [secantDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, sub_pos, and_assoc]
    have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 := ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    rw [e]
    exact (((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_halfSpace_gt l1 0)).isPreconnected
  obtain ⟨a, ha⟩ := lift_const (cI τ) ⟨(0, τ), ⟨le_rfl, hτ.le⟩, ⟨hτ.le, le_rfl⟩, hτ⟩ (f := Function.uncurry B) (g := Function.uncurry S)
    (B := fun q => p q.2 - p q.1) (hB.1.mono fun q hq => ⟨⟨hq.1.1, hq.1.2.trans hτT.le⟩, ⟨hq.2.1.1, hq.2.1.2.trans hτT.le⟩, hq.2.2⟩) h.secp.1
    (fun q hq => by
      have := hB.2 q ⟨⟨hq.1.1, hq.1.2.trans hτT.le⟩, ⟨hq.2.1.1, hq.2.1.2.trans hτT.le⟩, hq.2.2⟩
      rwa [h.glue_left hq.1.2, h.glue_left hq.2.1.2] at this) h.secp.2
  have mv : ∀ q ∈ secantDomain (Icc 0 (t - r)), (q.1 + τ, q.2 + τ) ∈ secantDomain (Icc 0 T) := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, by show q.1 + τ < q.2 + τ; linarith [hq.2.2]⟩
  have mr : ∀ q ∈ secantDomain (Icc 0 (t - r)), (q.1 + r, q.2 + r) ∈ secantDomain (Icc r t) := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, by show q.1 + r < q.2 + r; linarith [hq.2.2]⟩
  have h0r : (0, t - r) ∈ secantDomain (Icc 0 (t - r)) := ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, by show 0 < t - r; linarith⟩
  obtain ⟨b, hb⟩ := lift_const (cI (t - r)) ⟨_, h0r⟩ (f := fun q => B (q.1 + τ) (q.2 + τ)) (g := fun q => A (q.1 + r) (q.2 + r))
    (B := fun q => v (q.2 + r) - v (q.1 + r)) (hB.1.comp (f := fun q : ℝ × ℝ => (q.1 + τ, q.2 + τ)) (by fun_prop) mv)
    (h.secv.1.comp (f := fun q : ℝ × ℝ => (q.1 + r, q.2 + r)) (by fun_prop) mr)
    (fun q hq => by
      have := hB.2 _ (mv q hq)
      rwa [h.glue_right (show τ ≤ q.1 + τ by linarith [hq.1.1]), h.glue_right (show τ ≤ q.2 + τ by linarith [hq.2.1.1]), add_sub_cancel_right,
        add_sub_cancel_right] at this)
    fun q hq => h.secv.2 _ (mr q hq)
  -- the secants from the start
  have hne : ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T, s < s' → g s' - g s ≠ 0 := fun s hs s' hs' h1 h2 => h1.ne' (h.glue_inj hs' hs (sub_eq_zero.1 h2))
  have hcu : ContinuousOn Complex.arg {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} := N27_5Fin.arg_contOn
  obtain ⟨c, hc⟩ := lift_const (S := Ioc 0 T) isPreconnected_Ioc ⟨T, hT0, le_rfl⟩ (f := fun s => B 0 s) (g := fun s => (g s - y).arg) (B := fun s => g s - y)
    (hB.1.comp (f := fun s : ℝ => (0, s)) (by fun_prop) fun s hs => ⟨⟨le_rfl, hT0.le⟩, ⟨hs.1.le, hs.2⟩, hs.1⟩)
    (hcu.comp ((h.glue_cont.mono Ioc_subset_Icc_self).sub continuousOn_const) fun s hs => ⟨by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact him s ⟨hs.1.le, hs.2⟩, by rw [← g0]; exact hne 0 ⟨le_rfl, hT0.le⟩ s ⟨hs.1.le, hs.2⟩ hs.1⟩)
    (fun s hs => by have := hB.2 (0, s) ⟨⟨le_rfl, hT0.le⟩, ⟨hs.1.le, hs.2⟩, hs.1⟩; rwa [show glue p v τ r (0, s).1 = y from g0] at this)
    (fun s hs => argOf_arg (by rw [← g0]; exact hne 0 ⟨le_rfl, hT0.le⟩ s ⟨hs.1.le, hs.2⟩ hs.1))
  -- the secants to the end
  have hne' : ∀ s ∈ Ico 0 T, (x₀:ℂ) - g s ≠ 0 := fun s hs => by rw [← gT]; exact hne s ⟨hs.1, hs.2.le⟩ T ⟨hT0.le, le_rfl⟩ hs.2
  obtain ⟨d, hd⟩ := lift_const (S := Ico 0 T) isPreconnected_Ico ⟨0, le_rfl, hT0⟩ (f := fun s => B s T) (g := fun s => (-((x₀:ℂ) - g s)).arg + π)
    (B := fun s => (x₀:ℂ) - g s)
    (hB.1.comp (f := fun s : ℝ => (s, T)) (by fun_prop) fun s hs => ⟨⟨hs.1, hs.2.le⟩, ⟨hT0.le, le_rfl⟩, hs.2⟩)
    ((hcu.comp (continuousOn_const.sub (h.glue_cont.mono Ico_subset_Icc_self)).neg fun s hs => ⟨by
      show 0 ≤ (-((x₀:ℂ) - g s)).im
      rw [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]; exact him s ⟨hs.1, hs.2.le⟩, neg_ne_zero.2 (hne' s hs)⟩).add continuousOn_const)
    (fun s hs => by have := hB.2 (s, T) ⟨⟨hs.1, hs.2.le⟩, ⟨hT0.le, le_rfl⟩, hs.2⟩; rwa [show glue p v τ r (s, T).2 = x₀ from gT] at this)
    (fun s hs => argOf_neg (hne' s hs))
  -- the constants
  have hac : a = c := by
    have h1 := ha (0, τ) ⟨⟨le_rfl, hτ.le⟩, ⟨hτ.le, le_rfl⟩, hτ⟩
    have h2 := hc τ ⟨hτ, hτT.le⟩
    have h3 := h.norm τ ⟨hτ, le_rfl⟩
    have h4 : g τ = p τ := h.glue_left le_rfl
    simp only [Function.uncurry] at h1
    rw [h4] at h2
    rw [h1, h3] at h2
    have h5 : fullTurn * (a:ℝ) = fullTurn * c := by linarith
    exact_mod_cast mul_left_cancel₀ (show fullTurn ≠ 0 from Real.two_pi_pos.ne') h5
  have h1 := hc T ⟨hT0, le_rfl⟩
  have h2 := hd 0 ⟨le_rfl, hT0⟩
  simp only [gT, g0] at h1 h2
  have h3 := hb _ h0r
  have h4 := hd τ ⟨hτ.le, hτT⟩
  simp only [zero_add] at h3
  rw [show t - r + τ = T by linarith, show t - r + r = t by ring] at h3
  have hz : 0 < (-((x₀:ℂ) - g τ)).im := by
    rw [show g τ = v r from (h.glue_left le_rfl).trans h.meet, Complex.neg_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    exact h.upv r ⟨le_rfl, hlt⟩
  have z1 : 0 < (-((x₀:ℂ) - g τ)).arg := by
    have z2 := Complex.arg_nonneg_iff.2 hz.le
    refine z2.lt_of_ne fun h5 => ?_
    have := (Complex.arg_eq_zero_iff.1 h5.symm).2
    linarith
  have z2 : (-((x₀:ℂ) - g τ)).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun h5 => by
    have := (Complex.arg_eq_pi_iff.1 h5).2
    linarith
  have hside := h.side
  have hturn := h.turn
  have hbc : b = c := by
    have e0 : -((x₀:ℂ) - y) = ((y - x₀ : ℝ) : ℂ) := by push_cast; ring
    have e1 : (x₀:ℂ) - y = ((x₀ - y : ℝ) : ℂ) := by push_cast; ring
    rw [e0] at h2
    rw [e1] at h1
    cases e with
    | left =>
      have hs : y - x₀ < 0 := by have : 0 < (-1:ℝ) * (y - x₀) := hside; linarith
      have ht : A r t ∈ Ioo (-π) 0 := hturn
      rw [Complex.arg_ofReal_of_neg hs] at h2
      rw [Complex.arg_ofReal_of_nonneg (by linarith)] at h1
      rw [hft] at h1 h2 h3 h4
      have h5 : (d:ℝ) = c - 1 := by nlinarith
      rw [h5] at h4
      have k1 : (b:ℝ) - c < 1 := by nlinarith [ht.1, ht.2]
      have k2 : (-1:ℝ) < b - c := by nlinarith [ht.1, ht.2]
      have k1' : b - c < 1 := by exact_mod_cast k1
      have k2' : -1 < b - c := by exact_mod_cast k2
      omega
    | right =>
      have hs : 0 < y - x₀ := by have : 0 < (1:ℝ) * (y - x₀) := hside; linarith
      have ht : A r t ∈ Ioo π (2 * π) := hturn
      rw [Complex.arg_ofReal_of_nonneg hs.le] at h2
      rw [Complex.arg_ofReal_of_neg (by linarith)] at h1
      rw [hft] at h1 h2 h3 h4
      have h5 : (d:ℝ) = c := by nlinarith
      rw [h5] at h4
      have k1 : (b:ℝ) - c < 1 := by nlinarith [ht.1, ht.2]
      have k2 : (-1:ℝ) < b - c := by nlinarith [ht.1, ht.2]
      have k1' : b - c < 1 := by exact_mod_cast k1
      have k2' : -1 < b - c := by exact_mod_cast k2
      omega
  refine ⟨fun q q' => B q q' - fullTurn * c, ⟨hB.1.sub continuousOn_const, fun q hq => ?_⟩, fun q q' h5 h6 h7 => ?_, fun q q' h5 h6 h7 => ?_⟩
  · have := N27_3Fin.argOf_add_turn (hB.2 q hq) (-c)
    convert this using 1
    push_cast; ring
  · have := ha (q, q') ⟨⟨h5, h6.le.trans h7⟩, ⟨h5.trans h6.le, h7⟩, h6⟩
    simp only [Function.uncurry] at this
    show B q q' - _ = _
    rw [this, hac]; ring
  · have := hb (q - r, q' - r) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by show q - r < q' - r; linarith⟩
    simp only [sub_add_cancel] at this
    show B _ _ - _ = _
    rw [this, hbc]; ring

/-- **The branches at the meeting point are the same.** -/
theorem gap_zero (h : Two p v S A τ r t y x₀ e) {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hL : PairLift univ F L) (h0 : F (v r) = 0) {e' : Side} {m n : ℤ}
    (h1 : ∀ᶠ s in 𝓝[>] r, (F (v s)).im = 0 ∧ 0 < (F (v s)).re) (h2 : ∀ᶠ s in 𝓝[<] τ, 0 ≤ -e'.sign * (F (p s)).im)
    (hm : ∀ᶠ s in 𝓝[>] r, A r s + L (v r) (v s) = fullTurn * m)
    (hn : ∀ᶠ s in 𝓝[<] τ, S s τ + L (p s) (p τ) = Flattening.halfArg e' (-F (p s)) + fullTurn * n) : n = m := by
  obtain ⟨B, hB, hBS, hBA⟩ := h.junction
  have hlt := h.lt
  have hτ := h.pos
  obtain ⟨s₁, a1, a2, a3⟩ := N29_13Fin.right_run hlt (h1.and hm)
  obtain ⟨s₀, b1, b2, b3⟩ := N29_13Fin.left_run hτ (h2.and hn)
  have hD := N27_5.pushP_liftedSecants hL h.glue_cont h.glue_inj hB
  set g := glue p v τ r with hg
  have gl : ∀ s ∈ Icc s₀ τ, 0 ≤ -e'.sign * (F (g s)).im := fun s hs => by
    rw [hg, h.glue_left hs.2]
    rcases hs.2.eq_or_lt with h3 | h3
    · rw [h3, h.meet, h0]; simp
    · exact (b3 s ⟨hs.1, h3⟩).1
  have gr : ∀ s ∈ Icc τ (τ + (s₁ - r)), (F (g s)).im = 0 := fun s hs => by
    rw [hg, h.glue_right hs.1]
    rcases hs.1.eq_or_lt with h3 | h3
    · rw [← h3, sub_self, zero_add, h0]; rfl
    · exact (a3 _ ⟨by linarith, by linarith [hs.2]⟩).1.1
  set R : Set (ℝ × ℝ) := {q | (q.1 ∈ Icc s₀ τ ∧ q.2 ∈ Icc τ (τ + (s₁ - r))) ∧ 0 < q.2 - q.1} with hR
  have hRD : R ⊆ secantDomain (Icc 0 (τ + (t - r))) := fun q hq => ⟨⟨b1.le.trans hq.1.1.1, by linarith [hq.1.1.2]⟩,
    ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩, sub_pos.1 hq.2⟩
  have hRc : Convex ℝ R := by
    have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 := ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_halfSpace_gt l1 0)
  have m1 : (s₀, τ) ∈ R := ⟨⟨⟨le_rfl, b2.le⟩, ⟨le_rfl, by linarith⟩⟩, by show 0 < τ - s₀; linarith⟩
  have m2 : (τ, τ + (s₁ - r)) ∈ R := ⟨⟨⟨b2.le, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩, by show 0 < τ + (s₁ - r) - τ; linarith⟩
  have hFc : ContinuousOn (fun s => F (g s)) (Icc 0 (τ + (t - r))) := F.continuous.comp_continuousOn h.glue_cont
  obtain ⟨j, hj⟩ := lift_const hRc.isPreconnected ⟨_, m1⟩ (g := fun q : ℝ × ℝ => Flattening.halfArg e' (F (g q.2) - F (g q.1)))
    (B := fun q => F (g q.2) - F (g q.1)) (hD.1.mono hRD)
    ((N27_5Fin.halfArg_contOn e').comp (((hFc.comp continuousOn_snd fun q hq => (hRD hq).2.1)).sub (hFc.comp continuousOn_fst fun q hq => (hRD hq).1))
      fun q hq => ⟨by
        have h3 := gl _ hq.1.1
        rw [Complex.sub_im, gr _ hq.1.2]; linarith, (hD.2 q (hRD hq)).1⟩)
    (fun q hq => hD.2 q (hRD hq)) fun q hq => N27_5Fin.argOf_halfArg _ (hD.2 q (hRD hq)).1
  have gτ : g τ = p τ := h.glue_left le_rfl
  have e1 := hj _ m1
  have e2 := hj _ m2
  simp only [Function.uncurry, gτ] at e1 e2
  rw [hg, h.glue_left b2.le, h.meet, h0, zero_sub, hBS s₀ τ b1.le b2 le_rfl, ← h.meet, (b3 s₀ ⟨le_rfl, b2⟩).2] at e1
  have e3 := hBA r s₁ le_rfl a1 a2.le
  rw [sub_self, zero_add, show s₁ - r + τ = τ + (s₁ - r) by ring] at e3
  have e4 : g (τ + (s₁ - r)) = v s₁ := by rw [hg, h.glue_right (by linarith)]; congr 1; ring
  rw [e3, e4, h.meet, (a3 s₁ ⟨a1, le_rfl⟩).2, h0, sub_zero] at e2
  obtain ⟨⟨p1, p2⟩, -⟩ := a3 s₁ ⟨a1, le_rfl⟩
  have e5 : Flattening.halfArg e' (F (v s₁)) = 0 := by
    have := N29_13Fin.hf_pos e'.opp p1 p2
    unfold N29_13Fin.hf at this
    cases e' <;> exact this
  rw [e5, zero_add] at e2
  have hT : fullTurn ≠ 0 := Real.two_pi_pos.ne'
  have k1 : (m:ℝ) = j := mul_left_cancel₀ hT e2
  have k2 : (n:ℝ) = j := mul_left_cancel₀ hT (by linarith)
  exact_mod_cast k2.trans k1.symm

end Two

end IGBlueprint.Lib.N79_1FedMrg
