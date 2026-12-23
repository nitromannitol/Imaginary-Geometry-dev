import IGBlueprint.Lib.N47_4FinKoe
import IGBlueprint.Lib.N47_2FinLawUni

/-!
# Node 47.4, the last cell: divided differences off a half-disc

`ann_const`: a continuous symmetric function of two points of the closed half-plane off a half-disc with values in the full turns is constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint

/-- A half-strip. -/
def Str (l : ℝ) : Set ℂ := {z | l < z.re ∧ 0 < z.im ∧ z.im < π}

theorem convex_Str (l : ℝ) : Convex ℝ (Str l) :=
  (convex_halfSpace_re_gt l).inter ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt π))

theorem str_punctured {l : ℝ} {z : ℂ} (hz : z ∈ Str l) : IsPreconnected (Str l \ {z}) := by
  obtain ⟨z1, z2, z3⟩ := hz
  have cA : IsPreconnected (Str l ∩ {w : ℂ | z.im < w.im}) := ((convex_Str l).inter (convex_halfSpace_im_gt _)).isPreconnected
  have cB : IsPreconnected (Str l ∩ {w : ℂ | z.re < w.re}) := ((convex_Str l).inter (convex_halfSpace_re_gt _)).isPreconnected
  have cC : IsPreconnected (Str l ∩ {w : ℂ | w.im < z.im}) := ((convex_Str l).inter (convex_halfSpace_im_lt _)).isPreconnected
  have cD : IsPreconnected (Str l ∩ {w : ℂ | w.re < z.re}) := ((convex_Str l).inter (convex_halfSpace_re_lt _)).isPreconnected
  have p1 : (⟨z.re + 1, (z.im + π) / 2⟩ : ℂ) ∈ Str l := ⟨by show l < z.re + 1; linarith, by show 0 < (z.im + π) / 2; linarith [Real.pi_pos],
    by show (z.im + π) / 2 < π; linarith⟩
  have p2 : (⟨z.re + 1, z.im / 2⟩ : ℂ) ∈ Str l := ⟨by show l < z.re + 1; linarith, by show 0 < z.im / 2; linarith, by show z.im / 2 < π; linarith⟩
  have p3 : (⟨(z.re + l) / 2, z.im / 2⟩ : ℂ) ∈ Str l := ⟨by show l < (z.re + l) / 2; linarith, by show 0 < z.im / 2; linarith,
    by show z.im / 2 < π; linarith⟩
  have h1 := cA.union' (by exact ⟨⟨z.re + 1, (z.im + π) / 2⟩, ⟨p1, show z.im < (z.im + π) / 2 by linarith⟩, p1, show z.re < z.re + 1 by linarith⟩) cB
  have h2 := h1.union' (by exact ⟨⟨z.re + 1, z.im / 2⟩, Or.inr ⟨p2, show z.re < z.re + 1 by linarith⟩, p2, show z.im / 2 < z.im by linarith⟩) cC
  have h3 := h2.union' (by exact ⟨⟨(z.re + l) / 2, z.im / 2⟩, Or.inr ⟨p3, show z.im / 2 < z.im by linarith⟩, p3, show (z.re + l) / 2 < z.re by linarith⟩) cD
  convert h3 using 1
  ext w
  simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hne⟩
    rcases lt_trichotomy z.im w.im with h4 | h4 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨h, h4⟩))
    · rcases lt_trichotomy z.re w.re with h5 | h5 | h5
      · exact Or.inl (Or.inl (Or.inr ⟨h, h5⟩))
      · exact absurd (Complex.ext h5.symm h4.symm) hne
      · exact Or.inr ⟨h, h5⟩
    · exact Or.inl (Or.inr ⟨h, h4⟩)
  · rintro (((h | h) | h) | h)
    all_goals exact ⟨h.1, fun e => h.2.ne (by rw [e])⟩

/-- The closed half-plane off a closed half-disc. -/
def Ann (ρ : ℝ) : Set ℂ := {z | z ∈ closure H ∧ ρ < ‖z‖}

/-- Pairs of distinct points. -/
def Off (A : Set ℂ) : Set (ℂ × ℂ) := {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2}

theorem log_str {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) (h : ρ < ‖z‖) : Complex.log z ∈ Str (Real.log ρ) ∧ Complex.exp (Complex.log z) = z := by
  have hz' : 0 < z.im := hz
  have h0 : z ≠ 0 := fun e => by rw [e] at hz'; exact lt_irrefl _ hz'
  refine ⟨⟨?_, ?_, ?_⟩, Complex.exp_log h0⟩
  · rw [Complex.log_re]; exact Real.log_lt_log hρ h
  · rw [Complex.log_im]
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun e => ?_
    have := (Complex.arg_eq_zero_iff.1 e.symm).2
    exact hz'.ne' this
  · rw [Complex.log_im]
    refine lt_of_le_of_ne (Complex.arg_le_pi z) fun e => ?_
    have := (Complex.arg_eq_pi_iff.1 e).2
    exact hz'.ne' this

theorem exp_str {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ Str (Real.log ρ)) : Complex.exp z ∈ H ∧ ρ < ‖Complex.exp z‖ := by
  refine ⟨?_, ?_⟩
  · show 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2)
  · rw [Complex.norm_exp]
    calc ρ = Real.exp (Real.log ρ) := (Real.exp_log hρ).symm
      _ < _ := Real.exp_lt_exp.2 hz.1

theorem exp_inj_str {l : ℝ} : InjOn Complex.exp (Str l) := fun a ha b hb h => by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h1
  have h2 : a.im - b.im = n * (2 * π) := by rw [h1]; ring
  have h3 : n = 0 := by
    have a1 := ha.2.1; have a2 := ha.2.2; have b1 := hb.2.1; have b2 := hb.2.2
    have hp := Real.pi_pos
    have c1 : (n : ℝ) < 1 := by
      by_contra hc; push Not at hc
      nlinarith
    have c2 : (-1 : ℝ) < n := by
      by_contra hc; push Not at hc
      nlinarith
    have c1' : n < 1 := by exact_mod_cast c1
    have c2' : -1 < n := by exact_mod_cast c2
    omega
  rw [hn, h3]; simp

/-- **A function of pairs with values in the full turns is constant off a half-disc.** -/
theorem ann_const {ρ : ℝ} (hρ : 0 < ρ) {D : ℂ → ℂ → ℝ} (hc : ContinuousOn (Function.uncurry D) (Off (Ann ρ)))
    (hs : ∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w → D z w = D w z) (hi : ∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w → ∃ k : ℤ, D z w = k * fullTurn)
    {z w z' w' : ℂ} (hz : z ∈ Ann ρ) (hw : w ∈ Ann ρ) (hzw : z ≠ w) (hz' : z' ∈ Ann ρ) (hw' : w' ∈ Ann ρ) (hzw' : z' ≠ w') : D z w = D z' w' := by
  set Q := Str (Real.log ρ)
  have hQ : ∀ {a : ℂ}, a ∈ Q → Complex.exp a ∈ Ann ρ := fun ha => ⟨subset_closure (exp_str hρ ha).1, (exp_str hρ ha).2⟩
  have hsl : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ b' ∈ Q, a ≠ b' → D (Complex.exp a) (Complex.exp b) = D (Complex.exp a) (Complex.exp b') := by
    intro a ha b hb hab b' hb' hab'
    refine N29_1.connected_turn_constant (str_punctured ha) (d := fun b => D (Complex.exp a) (Complex.exp b)) ?_ (fun b hb => ?_)
      ⟨hb, fun e => hab e.symm⟩ ⟨hb', fun e => hab' e.symm⟩
    · exact hc.comp (f := fun b : ℂ => (Complex.exp a, Complex.exp b)) (continuous_const.prodMk Complex.continuous_exp).continuousOn
        fun b hb => ⟨hQ ha, hQ hb.1, fun e => hb.2 (exp_inj_str ha hb.1 e).symm⟩
    · exact hi _ (hQ ha) _ (hQ hb.1) fun e => hb.2 (exp_inj_str ha hb.1 e).symm
  have hsy : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → D (Complex.exp a) (Complex.exp b) = D (Complex.exp b) (Complex.exp a) := fun a ha b hb hab =>
    hs _ (hQ ha) _ (hQ hb) fun e => hab (exp_inj_str ha hb e)
  have hin : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ a' ∈ Q, ∀ b' ∈ Q, a' ≠ b' →
      D (Complex.exp a) (Complex.exp b) = D (Complex.exp a') (Complex.exp b') := by
    intro a ha b hb hab a' ha' b' hb' hab'
    obtain ⟨v, hv, h1, h2⟩ : ∃ v ∈ Q, v ≠ a ∧ v ≠ a' := by
      refine ⟨⟨max a.re a'.re + 1, a.im⟩, ⟨?_, ha.2.1, ha.2.2⟩, fun h => ?_, fun h => ?_⟩
      · show Real.log ρ < max a.re a'.re + 1
        linarith [ha.1, le_max_left a.re a'.re]
      · have := congrArg Complex.re h
        change max a.re a'.re + 1 = a.re at this
        linarith [le_max_left a.re a'.re]
      · have := congrArg Complex.re h
        change max a.re a'.re + 1 = a'.re at this
        linarith [le_max_right a.re a'.re]
    rw [hsl a ha b hb hab v hv h1.symm, hsy a ha v hv h1.symm, hsl v hv a ha h1 a' ha' h2, hsy v hv a' ha' h2, hsl a' ha' v hv h2.symm b' hb' hab']
  set S : Set (ℂ × ℂ) := {p | (p.1 ∈ H ∧ ρ < ‖p.1‖) ∧ (p.2 ∈ H ∧ ρ < ‖p.2‖) ∧ p.1 ≠ p.2} with hS
  have hST : S ⊆ Off (Ann ρ) := fun p hp => ⟨⟨subset_closure hp.1.1, hp.1.2⟩, ⟨subset_closure hp.2.1.1, hp.2.1.2⟩, hp.2.2⟩
  have hTS : Off (Ann ρ) ⊆ closure S := by
    intro p hp
    have h1 : p ∈ closure (H ×ˢ H) := by rw [closure_prod_eq]; exact ⟨hp.1.1, hp.2.1.1⟩
    rw [_root_.mem_closure_iff] at h1 ⊢
    intro o hoo hpo
    have ho1 : IsOpen {q : ℂ × ℂ | ρ < ‖q.1‖ ∧ ρ < ‖q.2‖ ∧ q.1 ≠ q.2} :=
      (isOpen_lt continuous_const continuous_fst.norm).inter ((isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := h1 _ (hoo.inter ho1) ⟨hpo, hp.1.2, hp.2.1.2, hp.2.2⟩
    exact ⟨q, hq1, ⟨hq3.1, hq2.1⟩, ⟨hq3.2, hq2.2.1⟩, hq2.2.2⟩
  have hS2 : ∀ p ∈ S, ∀ q ∈ S, D p.1 p.2 = D q.1 q.2 := fun p hp q hq => by
    obtain ⟨a1, a2⟩ := log_str hρ hp.1.1 hp.1.2
    obtain ⟨b1, b2⟩ := log_str hρ hp.2.1.1 hp.2.1.2
    obtain ⟨c1, c2⟩ := log_str hρ hq.1.1 hq.1.2
    obtain ⟨d1, d2⟩ := log_str hρ hq.2.1.1 hq.2.1.2
    have := hin _ a1 _ b1 (fun e => hp.2.2 (by rw [← a2, ← b2, e])) _ c1 _ d1 (fun e => hq.2.2 (by rw [← c2, ← d2, e]))
    rwa [a2, b2, c2, d2] at this
  obtain ⟨p₀, hp₀⟩ : S.Nonempty := by
    have h1 : (z, w) ∈ closure S := hTS ⟨hz, hw, hzw⟩
    exact closure_nonempty_iff.1 ⟨_, h1⟩
  have h1 : EqOn (Function.uncurry D) (fun _ => D p₀.1 p₀.2) (Off (Ann ρ)) :=
    EqOn.of_subset_closure (fun p hp => hS2 p hp p₀ hp₀) hc continuousOn_const hST hTS
  exact (h1 (show (z, w) ∈ Off (Ann ρ) from ⟨hz, hw, hzw⟩)).trans (h1 (show (z', w') ∈ Off (Ann ρ) from ⟨hz', hw', hzw'⟩)).symm

end IGBlueprint.Lib.N47_4Fin
