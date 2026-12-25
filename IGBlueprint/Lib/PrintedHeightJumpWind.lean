import IGBlueprint.Meetings
import IGBlueprint.Lib.N79_1RingUnique

/-! The change of a continuous argument along a path, and its values for the boundary of a half disk
mapped by a holomorphic injective map followed by an orientation preserving homeomorphism. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

/-- `d` is the total change of a continuous argument of `p - z` on `[0, 1]`. -/
def Turn (p : ℝ → ℂ) (z : ℂ) (d : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, ArgOf (θ t) (p t - z)) ∧
    θ 1 - θ 0 = d

open Classical in
def turn (p : ℝ → ℂ) (z : ℂ) : ℝ := if h : ∃ d, Turn p z d then h.choose else 0

lemma argOf_exp {x : ℝ} {w : ℂ} (h : ArgOf x w) : Complex.exp (Real.log ‖w‖ + x * I) = w := by
  have hw : 0 < ‖w‖ := norm_pos_iff.2 h.1
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw]
  exact h.2.symm

lemma argOf_of_exp {l w : ℂ} (h : Complex.exp l = w) : ArgOf l.im w := by
  subst h
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

lemma argOf_mul {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  conv_lhs => rw [hz.2, hw.2]
  rw [norm_mul, cis, cis, cis]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

lemma argOf_arg {w : ℂ} (hw : w ≠ 0) : ArgOf w.arg w :=
  ⟨hw, (Complex.norm_mul_exp_arg_mul_I w).symm⟩

/-- Two continuous arguments of the same function differ by a constant. -/
lemma sub_eq {S : Set ℝ} (hS : IsPreconnected S) {θ θ' : ℝ → ℝ} {f : ℝ → ℂ}
    (h : ContinuousOn θ S) (h' : ContinuousOn θ' S) (ha : ∀ t ∈ S, ArgOf (θ t) (f t))
    (ha' : ∀ t ∈ S, ArgOf (θ' t) (f t)) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    θ t - θ' t = θ s - θ' s := by
  have hint : ∀ u ∈ S, ∃ n : ℤ, θ u - θ' u = n * (2 * π) := by
    intro u hu
    have e : Complex.exp (Real.log ‖f u‖ + θ u * I) = Complex.exp (Real.log ‖f u‖ + θ' u * I) := by
      rw [argOf_exp (ha u hu), argOf_exp (ha' u hu)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  by_contra hne
  have hc : ContinuousOn (fun u => θ u - θ' u) S := h.sub h'
  obtain ⟨n, hn⟩ := hint s hs
  obtain ⟨m, hm⟩ := hint t ht
  have hnm : n ≠ m := fun e => hne (by rw [hm, hn, e])
  -- a value strictly between two consecutive multiples would be attained
  have key : ∀ (u v : ℝ) (k l : ℤ), u ∈ S → v ∈ S → θ u - θ' u = k * (2 * π) →
      θ v - θ' v = l * (2 * π) → k < l → False := by
    intro u v k l hu hv hk hl hkl
    have hmem : (k:ℝ) * (2 * π) + π ∈ Icc (θ u - θ' u) (θ v - θ' v) := by
      have : (k:ℝ) + 1 ≤ l := by exact_mod_cast hkl
      rw [hk, hl]; constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨x, hx, hxv⟩ := hS.intermediate_value hu hv hc hmem
    obtain ⟨j, hj⟩ := hint x hx
    have : (2:ℝ) * j = 2 * k + 1 := by
      have e : (j:ℝ) * (2 * π) = k * (2 * π) + π := by rw [← hj]; exact hxv
      have := Real.pi_pos
      have : ((2:ℝ) * j - (2 * k + 1)) * π = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · linarith
    have : (2:ℤ) * j = 2 * k + 1 := by exact_mod_cast this
    omega
  rcases lt_or_gt_of_ne hnm with h1 | h1
  · exact key s t n m hs ht hn hm h1
  · exact key t s m n ht hs hm hn h1

lemma turn_eq {p : ℝ → ℂ} {z : ℂ} {d : ℝ} (h : Turn p z d) : turn p z = d := by
  have hex : ∃ d, Turn p z d := ⟨d, h⟩
  rw [turn, dif_pos hex]
  obtain ⟨θ, hθ, ha, he⟩ := h
  obtain ⟨θ', hθ', ha', he'⟩ := hex.choose_spec
  have := sub_eq isPreconnected_Icc hθ' hθ ha' ha (s := 0) (t := 1) (by simp) (by simp)
  linarith

/-- A continuous function without zero on a convex set has a continuous argument there. -/
lemma exists_arg {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {K : Set E}
    (hK : Convex ℝ K) (hne : K.Nonempty) {f : E → ℂ} (hf : ContinuousOn f K)
    (h0 : ∀ x ∈ K, f x ≠ 0) : ∃ θ : E → ℝ, ContinuousOn θ K ∧ ∀ x ∈ K, ArgOf (θ x) (f x) := by
  classical
  have := hK.contractibleSpace hne
  have := hK.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hne
  let g : C(K, {w : ℂ // w ≠ 0}) :=
    ⟨fun x => ⟨f x, h0 x x.2⟩, hf.restrict.subtype_mk _⟩
  have he : (⟨_, Complex.exp_ne_zero (Complex.log (f a))⟩ : {w : ℂ // w ≠ 0}) = g ⟨a, ha⟩ :=
    Subtype.ext (Complex.exp_log (h0 a ha))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g ⟨a, ha⟩ (Complex.log (f a)) he
  let θ : E → ℝ := fun x => if h : x ∈ K then (F ⟨x, h⟩).im else 0
  have hθ : Continuous fun x : K => θ x := by
    have : (fun x : K => θ x) = fun x => (F x).im := by
      funext x; simp [θ, x.2]
    rw [this]; fun_prop
  refine ⟨θ, continuousOn_iff_continuous_restrict.2 hθ, fun x hx => ?_⟩
  have e : Complex.exp (F ⟨x, hx⟩) = f x := congrArg Subtype.val (congrFun hF ⟨x, hx⟩)
  simp only [θ, dif_pos hx]
  exact argOf_of_exp e

lemma exists_turn {p : ℝ → ℂ} {z : ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, p t ≠ z) : Turn p z (turn p z) := by
  obtain ⟨θ, hθ, ha⟩ := exists_arg (convex_Icc (0:ℝ) 1) ⟨0, by simp⟩
    (f := fun t => p t - z) (hp.sub continuousOn_const) (fun t ht => sub_ne_zero.2 (hz t ht))
  have h : Turn p z (θ 1 - θ 0) := ⟨θ, hθ, ha, rfl⟩
  rw [turn_eq h]; exact h

/-- The change for a nearby point. -/
lemma turn_near {p : ℝ → ℂ} {z w : ℂ} (hp : ContinuousOn p (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖w - z‖ < ‖p t - z‖) :
    turn p w = turn p z + (((p 1 - w)/(p 1 - z)).arg - ((p 0 - w)/(p 0 - z)).arg) := by
  have hz : ∀ t ∈ Icc (0:ℝ) 1, p t ≠ z := fun t ht e => by
    have := h t ht; rw [e, sub_self, norm_zero] at this; exact absurd this (not_lt.2 (norm_nonneg _))
  have hsl : ∀ t ∈ Icc (0:ℝ) 1, (p t - w)/(p t - z) ∈ slitPlane := by
    intro t ht
    have h0 : p t - z ≠ 0 := sub_ne_zero.2 (hz t ht)
    have e : (p t - w)/(p t - z) = 1 - (w - z)/(p t - z) := by field_simp; ring
    have hb : ‖(w - z)/(p t - z)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]; exact h t ht
    rw [e]; refine Or.inl ?_
    have := (abs_re_le_norm ((w - z)/(p t - z))).trans_lt hb
    rw [sub_re, one_re]; linarith [le_abs_self ((w - z)/(p t - z)).re]
  obtain ⟨θ, hθ, ha, he⟩ := exists_turn hp hz
  have hq : ContinuousOn (fun t => ((p t - w)/(p t - z)).arg) (Icc 0 1) := by
    intro t ht
    have hc : ContinuousWithinAt (fun t => (p t - w)/(p t - z)) (Icc 0 1) t :=
      ((hp t ht).sub continuousWithinAt_const).div ((hp t ht).sub continuousWithinAt_const)
        (sub_ne_zero.2 (hz t ht))
    exact (continuousAt_arg (hsl t ht)).comp_continuousWithinAt
      (f := fun t => (p t - w)/(p t - z)) hc
  refine turn_eq ⟨fun t => θ t + ((p t - w)/(p t - z)).arg, hθ.add hq, fun t ht => ?_, by
    simp only; linarith⟩
  have h0 : p t - z ≠ 0 := sub_ne_zero.2 (hz t ht)
  have := argOf_mul (ha t ht) (argOf_arg (slitPlane_ne_zero (hsl t ht)))
  rwa [mul_div_cancel₀ _ h0] at this

/-- Two paths which form a closed loop. -/
structure Loop (p q : ℝ → ℂ) : Prop where
  left : ContinuousOn p (Icc 0 1)
  right : ContinuousOn q (Icc 0 1)
  join : p 1 = q 0
  close : q 1 = p 0

def wind (p q : ℝ → ℂ) (z : ℂ) : ℝ := turn p z + turn q z

def trace (p q : ℝ → ℂ) : Set ℂ := p '' Icc 0 1 ∪ q '' Icc 0 1

lemma wind_const {p q : ℝ → ℂ} (h : Loop p q) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : Disjoint S (trace p q)) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    wind p q z = wind p q w := by
  have hT : IsClosed (trace p q) :=
    ((isCompact_Icc.image_of_continuousOn h.left).union
      (isCompact_Icc.image_of_continuousOn h.right)).isClosed
  have hloc : ∀ x ∈ (trace p q)ᶜ, ∀ᶠ y in 𝓝 x, wind p q y = wind p q x := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hT.isOpen_compl x hx
    filter_upwards [ball_mem_nhds x hε] with y hy
    have far : ∀ u ∈ trace p q, ‖y - x‖ < ‖u - x‖ := by
      intro u hu
      rw [mem_ball, dist_eq_norm] at hy
      by_contra hc
      exact hb (mem_ball.2 (by rw [dist_eq_norm]; exact (not_lt.1 hc).trans_lt hy)) hu
    have h1 := turn_near (w := y) (z := x) h.left fun t ht => far _ (Or.inl ⟨t, ht, rfl⟩)
    have h2 := turn_near (w := y) (z := x) h.right fun t ht => far _ (Or.inr ⟨t, ht, rfl⟩)
    rw [wind, wind, h1, h2, h.join, h.close]; ring
  have hL : IsLocallyConstant (fun x : S => wind p q x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact continuous_subtype_val.continuousAt.eventually (hloc x (disjoint_left.1 hd x.2))
  have := isPreconnected_iff_preconnectedSpace.1 hS
  exact hL.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨w, hw⟩

end IGBlueprint.PrintedHeightJump.Wind
