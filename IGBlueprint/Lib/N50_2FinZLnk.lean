import IGBlueprint.Lib.N50_2FinZUpd
import IGBlueprint.Lib.N50_2FinZLam
import IGBlueprint.Lib.N50_2FinZUni

/-!
# Node 50.2, step `LastStep`: a line and the line of a path from a point close by

`Lk f h a r₀ R`: the lines `f`, `h` are the logarithms about two centres (`a` is their difference) of two paths which agree after the time `r₀`;
before this time both are to the left of `R`. `Lk.side`: a point to the right of `R` is on the same side of both lines. `exists_lk`: the logarithm of
a path from `p` has such a link with the logarithm of each path which is joined to it close to `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N28_4Fin (Mat)
open IGBlueprint.Lib.N31_1Fin (Joined)

variable {f h g : ℝ → ℂ} {a ζ p w : ℂ} {r₀ R : ℝ}

/-- The two lines are linked. -/
def Lk (f h : ℝ → ℂ) (a : ℂ) (r₀ R : ℝ) : Prop := (∀ t ≤ r₀, (f t).re < R) ∧ ∃ (s₀ : ℝ) (φ : Ici r₀ ≃o Ici s₀),
  (∀ s ≤ s₀, (h s).re < R) ∧ ∀ t : Ici r₀, f t ∈ Far a ∧ h (φ t) = lam a (f t)

theorem deck_re (n : ℤ) (z : ℂ) : (deck n z).re = z.re := by unfold deck fullTurn; simp

theorem Lk.deck (H : Lk f h a r₀ R) (n : ℤ) : Lk (deck n ∘ f) (deck n ∘ h) a r₀ R := by
  obtain ⟨h1, s₀, φ, h2, h3⟩ := H
  refine ⟨fun t ht => by rw [Function.comp, deck_re]; exact h1 t ht, s₀, φ, fun s hs => by rw [Function.comp, deck_re]; exact h2 s hs, fun t => ?_⟩
  exact ⟨(far_deck n).2 (h3 t).1, by show IGBlueprint.deck n (h (φ t)) = _; rw [(h3 t).2]; exact (lam_deck a n _).symm⟩

/-- **A point to the right is on the same side of both lines.** -/
theorem Lk.side (H : Lk f h a r₀ R) (hf : ProperLine f) (hh : ProperLine h) (h1 : ζ ∈ Far a) (hR : R + 1 / 2 ≤ ζ.re) (hζ : ζ ∉ range f) :
    lam a ζ ∉ range h ∧ (ζ ∈ upSet f ↔ lam a ζ ∈ upSet h) ∧ (ζ ∈ downSet f ↔ lam a ζ ∈ downSet h) := by
  obtain ⟨k1, s₀, φ, k2, k3⟩ := H
  have hre : R ≤ (lam a ζ).re := by
    have := (Complex.abs_re_le_norm _).trans (norm_cor h1)
    unfold lam; rw [Complex.add_re]; linarith [neg_abs_le (cor a ζ).re]
  have hr : lam a ζ ∉ range h := by
    rintro ⟨s, hs⟩
    rcases le_total s s₀ with h | h
    · have := k2 s h; rw [hs] at this; linarith
    · obtain ⟨m1, m2⟩ := k3 (φ.symm ⟨s, h⟩)
      rw [φ.apply_symm_apply] at m2
      exact hζ ⟨_, lam_inj a m1 h1 (m2.symm.trans hs)⟩
  have mv : ∀ n, Trn f ζ n → Trn h (lam a ζ) n := fun n T => by
    refine T.move hf hh φ (fun t ht => by linarith [k1 t ht]) (fun s hs => (k2 s hs).trans_le hre) fun t => ?_
    rw [(k3 t).2]
    exact lam_quot h1 (k3 t).1 fun e => hζ ⟨t, e⟩
  have hu : ζ ∈ upSet f → lam a ζ ∈ upSet h := fun h => (up_iff hh hr).2 (mv 1 (trn_up hf h))
  have hd : ζ ∈ downSet f → lam a ζ ∈ downSet h := fun h => (down_iff hh hr).2 (mv 0 (trn_down hf h))
  have hc : ζ ∈ upSet f ∪ downSet f := hf.sides.2.2.2.1 ▸ hζ
  have hdis := hh.sides.2.2.1
  exact ⟨hr, ⟨hu, fun h => hc.resolve_right fun h' => disjoint_left.1 hdis h (hd h')⟩,
    ⟨hd, fun h => hc.resolve_left fun h' => disjoint_left.1 hdis (hu h') h⟩⟩

/-- Two functions with the same exponential on a connected set differ by an integer number of turns. -/
theorem turns_const {T : Type} [TopologicalSpace T] [PreconnectedSpace T] [Nonempty T] {u v : T → ℂ} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ t, Complex.exp (u t) = Complex.exp (v t)) : ∃ n : ℤ, ∀ t, u t = deck n (v t) := by
  choose m hm using fun t => Complex.exp_eq_exp_iff_exists_int.1 (he t)
  have hc : Continuous fun t => (m t : ℝ) := by
    have : (fun t => (m t : ℝ)) = fun t => ((u t - v t) / (2 * π * Complex.I)).re := funext fun t => by
      rw [hm t, add_sub_cancel_left, mul_div_assoc, div_self Complex.two_pi_I_ne_zero, mul_one]; simp
    rw [this]; exact Complex.continuous_re.comp ((hu.sub hv).div_const _)
  have hc' : Continuous m := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hc
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine ⟨m t₀, fun t => ?_⟩
  rw [hm t, PreconnectedSpace.constant inferInstance hc' (x := t) (y := t₀)]
  unfold deck fullTurn; push_cast; ring

/-- **The link.** -/
theorem exists_lk {A : ℝ → ℂ} (hA : Continuous A) (hAp : ∀ t, A t ≠ p) (hAt : Tendsto A atTop (Bornology.cobounded ℂ))
    (hf : Continuous f) (hfe : ∀ t, Complex.exp (f t) = A t - p) (hflo : Tendsto (Complex.re ∘ f) atBot atBot) (h1 : ∀ t ≤ r₀, (f t).re < R) :
    ∃ ε > 0, ∀ w, ‖p - w‖ < ε → ∀ x : ℝ → ℂ, Joined A x (ball p ε) → ∀ h : ℝ → ℂ, Continuous h → (∀ s, Complex.exp (h s) = x s - w) →
      ∃ n : ℤ, Lk f (deck n ∘ h) (p - w) r₀ R := by
  have hn : ∀ t, ‖A t - p‖ = Real.exp (f t).re := fun t => by rw [← hfe, Complex.norm_exp]
  -- the path is close to `p` only before `r₀`
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t, r₀ ≤ t → δ ≤ ‖A t - p‖ := by
    have h2 : ∀ᶠ t in atTop, 1 ≤ ‖A t - p‖ := by
      have := (tendsto_norm_cobounded_atTop.comp hAt).eventually_ge_atTop (1 + ‖p‖)
      filter_upwards [this] with t ht
      have h3 : 1 + ‖p‖ ≤ ‖A t‖ := ht
      linarith [norm_sub_norm_le (A t) p]
    obtain ⟨b, hb⟩ := eventually_atTop.1 h2
    obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left r₀ b)) (f := fun t => ‖A t - p‖) (hA.sub continuous_const).norm.continuousOn
    refine ⟨min 1 ‖A t₀ - p‖, lt_min one_pos (norm_pos_iff.2 (sub_ne_zero.2 (hAp _))), fun t ht => ?_⟩
    rcases le_total t (max r₀ b) with h | h
    · exact (min_le_right _ _).trans (isMinOn_iff.1 ht₀ t ⟨ht, h⟩)
    · exact (min_le_left _ _).trans (hb t ((le_max_right _ _).trans h))
  -- the first part is in a smaller ball
  obtain ⟨M, hM, hMR⟩ : ∃ M, (∀ t ≤ r₀, ‖A t - p‖ ≤ M) ∧ M < Real.exp R := by
    obtain ⟨b, hb⟩ := eventually_atBot.1 (hflo.eventually_le_atBot (f r₀).re)
    obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (min_le_left r₀ b)) (f := fun t => (f t).re)
      (Complex.continuous_re.comp hf).continuousOn
    refine ⟨Real.exp (f t₀).re, fun t ht => ?_, Real.exp_lt_exp.2 (h1 t₀ ht₀.2)⟩
    rw [hn, Real.exp_le_exp]
    rcases le_total (min r₀ b) t with h | h
    · exact isMaxOn_iff.1 hm t ⟨h, ht⟩
    · exact (hb t (h.trans (min_le_right _ _))).trans (isMaxOn_iff.1 hm r₀ ⟨min_le_left _ _, le_rfl⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM r₀ le_rfl)
  refine ⟨min (δ / 4) ((Real.exp R - M) / 4), lt_min (by positivity) (by linarith), fun w hw x hj h hh he => ?_⟩
  set ε := min (δ / 4) ((Real.exp R - M) / 4) with hε
  have e1 : ε ≤ δ / 4 := min_le_left _ _
  have e2 : ε ≤ (Real.exp R - M) / 4 := min_le_right _ _
  obtain ⟨s, t, m, a1, a2⟩ := hj
  have hs : s ≤ r₀ := by
    by_contra hc
    have h2 := a1 r₀ (not_le.1 hc).le
    rw [mem_ball, dist_eq_norm] at h2
    linarith [hδ' r₀ le_rfl]
  obtain ⟨s₀, hs₀, ⟨φ, hφ⟩, h3⟩ := later_pt m hs
  have far : ∀ t : Ici r₀, f t ∈ Far (p - w) := fun t => by
    show 4 * ‖p - w‖ < _
    rw [← hn]; linarith [hδ' t t.2]
  haveI : Nonempty (Ici r₀) := ⟨⟨r₀, mem_Ici.2 le_rfl⟩⟩
  haveI : PreconnectedSpace (Ici r₀) := Subtype.preconnectedSpace isPreconnected_Ici
  obtain ⟨n, hn'⟩ := turns_const (T := Ici r₀) (u := fun t => lam (p - w) (f t)) (v := fun t => h (φ t))
    ((lam_cont _).comp_continuous (hf.comp continuous_subtype_val) far) (hh.comp (continuous_subtype_val.comp φ.continuous)) (fun t => by
      show Complex.exp (lam (p - w) (f t)) = Complex.exp (h (φ t))
      rw [exp_lam (far t), hfe, he, hφ]; ring)
  refine ⟨n, h1, s₀, φ, fun v hv => ?_, fun t => ⟨far t, (hn' t).symm⟩⟩
  rw [Function.comp, deck_re, ← Real.exp_lt_exp, ← Complex.norm_exp, he]
  have h4 : ‖x v - p‖ ≤ max ε M := by
    rcases le_total v t with h' | h'
    · have := a2 v h'
      rw [mem_ball, dist_eq_norm] at this
      exact this.le.trans (le_max_left _ _)
    · obtain ⟨q, hq, e, -⟩ := h3 v ⟨h', hv⟩
      rw [e]; exact (hM q hq.2).trans (le_max_right _ _)
  have h5 : ‖x v - w‖ ≤ ‖x v - p‖ + ‖p - w‖ := by rw [← sub_add_sub_cancel (x v) p w]; exact norm_add_le _ _
  rcases max_cases ε M with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h4 <;> linarith

/-- A line is below another one if no point of the second one is below it. -/
theorem below_of_pt (hf : ProperLine f) (hg : ProperLine g) (h : ∀ t, g t ∉ downSet f) : Below f g :=
  N29_5Fin.below_of_up hf hg (by rintro _ ⟨t, rfl⟩; exact (N29_5Fin.mem_closure_upSet hf).2 (h t))

end IGBlueprint.Lib.N50_2Fin.LastZ
