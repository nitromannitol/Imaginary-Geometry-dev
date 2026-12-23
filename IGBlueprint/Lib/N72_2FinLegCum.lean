import IGBlueprint.Lib.N72_2FinLegJun
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.BoundaryTips

/-!
# Node 72.2, the input 42.2: the sums of the word seen from the root

Copied from the other group (`Lib/N42_2_PrefixCum.lean` of the shared main), with our namespace. Their proof. `cum_of_connector`: if the
root `x` is joined to `0` in the sense of `connectorTo`, then the sums of the word from `1/|x|` on are at most `K/2 - 4` on the side
opposite to `x`. `cum_retarget`: the word seen from `-1/x` has sums of at least `avoid K` from `1/|x|` on, on the side of `x`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Leg
open IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N35_3

theorem cum_positive (w : Word) (K : ℝ) (hw : w.ordered) (e : ℝ) (he : 0 < e)
    (hc : ∀ T ≥ e, w.cum .right T ≤ K/2 - 4) :
    ∀ d ≥ e, avoid K ≤ (w.positiveTarget K e).cum .left d := by
  intro d hd
  have hval : (w.positiveTarget K e).cum .left d =
      K - 6 - wt w.right (fun x => ¬(e < x ∧ |mob e x| ≤ d)) := by
    rw [cum_wt]
    change wt (w.positiveTarget K e).left _ = _
    rw [wt_new_left]
    have h1 : |(-e)| ≤ d := by rw [abs_neg, abs_of_pos he]; exact hd
    have h2 : wt w.left (fun x => |mob e x| ≤ d) = w.total .left := by
      rw [N7_1H.total_eq]
      refine wt_true fun m hm => ?_
      have h3 := mob_left he (N14_1.left_nonpos hw hm)
      rw [abs_of_nonpos h3.2]
      linarith [h3.1]
    have h3 := wt_not w.right (fun x => e < x ∧ |mob e x| ≤ d)
    have h4 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
    have h6 : w.balance K = K-6-w.total .left-w.total .right := rfl
    rw [ite_yes h1, h2, h6]
    linarith
  have up : ∀ a b : ℝ, e < a → a ≤ b → |mob e a| ≤ d → e < b ∧ |mob e b| ≤ d := by
    intro a b ha hab had
    have h6 : e < b := ha.trans_le hab
    refine ⟨h6, ?_⟩
    have h7 := mob_mono hab
      (mul_pos_of_neg_of_neg (by linarith : e-a < 0) (by linarith : e-b < 0))
    have h8 := mob_tail he h6
    have h9 := neg_le_abs (mob e a)
    rw [abs_of_nonpos (by linarith : mob e b ≤ 0)]
    linarith
  set F := (w.right.map Prod.fst).toFinset.filter (fun a => ¬(e < a ∧ |mob e a| ≤ d)) with hF
  set T := (insert e F).max' (Finset.insert_nonempty _ _) with hT
  have hTe : e ≤ T := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hTm : ∀ m ∈ w.right, (¬(e < m.1 ∧ |mob e m.1| ≤ d) ↔ |m.1| ≤ T) := by
    intro m hm
    rw [abs_of_nonneg (right_nonneg hw hm)]
    constructor
    · intro h
      refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem hm), h⟩
    · rintro h ⟨h1, h2⟩
      rcases Finset.mem_insert.1 (Finset.max'_mem _ (Finset.insert_nonempty e F)) with h3 | h3
      · rw [← hT] at h3
        linarith
      · rw [← hT] at h3
        exact (Finset.mem_filter.1 h3).2 (up _ _ h1 h h2)
  have hwt : wt w.right (fun x => ¬(e < x ∧ |mob e x| ≤ d)) = w.cum .right T := by
    rw [cum_wt]
    unfold wt
    exact congrArg List.sum (List.map_congr_left fun m hm => by simp only [hTm m hm])
  rw [hval, hwt]
  unfold avoid
  linarith [hc T hTe]

/-- The extreme reading of the outer wall in terms of the cumulative weights of the word. -/
theorem extreme_reading (K : ℝ) (hK : 4 < K) (v : Word) (hv : v.ordered) (y : ℝ)
    (hm : -y⁻¹ ∉ v.marks) :
    (0 < y → (v.outerSteps K).reading (dual K) (-(π/2)) .right y
      = 16/K - 4 + 4*v.cum .left y⁻¹/K) ∧
    (y < 0 → (v.outerSteps K).reading (dual K) (π/2) .left y
      = 16/K - 4 + 4*v.cum .right (-y)⁻¹/K) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 2 < t ∧ K = t^2 := by
    refine ⟨√K, ?_, (Real.sq_sqrt (by linarith)).symm⟩
    have : √4 < √K := Real.sqrt_lt_sqrt (by norm_num) hK
    rwa [show √(4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have ht0 : 0 < t := by linarith
  have hsq : √(dual (t^2)) = 4/t := by
    rw [dual, Real.sqrt_div (by norm_num), Real.sqrt_sq ht0.le,
      show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlamk : lam (dual (t^2)) = π*t/4 := by
    show π / √(dual (t^2)) = _
    rw [hsq]
    field_simp
  have hlamK : lam (t^2) = π/t := by
    show π / √(t^2) = _
    rw [Real.sqrt_sq ht0.le]
  have hchi : chi (dual (t^2)) = t/2 - 2/t := by
    show 2/√(dual (t^2)) - √(dual (t^2))/2 = _
    rw [hsq]
    field_simp
    ring
  have hπ := Real.pi_pos
  have hh := N14_1.heights_of_unmarked_cum hv (t^2) hm
  have hval : (v.outerSteps (t^2)).value y = -(v.heights (t^2) (-y⁻¹)) +
      (if y < 0 then -(-π*chi (dual (t^2))) else -π*chi (dual (t^2))) := rfl
  constructor
  · intro hy0
    have hneg : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hy0)
    have habs : |(-y⁻¹)| = y⁻¹ := by rw [abs_neg, abs_of_pos (inv_pos.2 hy0)]
    show -1 + Side.right.sign*((v.outerSteps (t^2)).value y + -(π/2)*chi (dual (t^2)))
      /lam (dual (t^2)) = _
    rw [hval, hh, ite_eq_left hneg, ite_eq_right (not_lt.2 hy0.le), habs, hlamk, hchi, hlamK]
    show -1 + (1:ℝ)*_/(π*t/4) = _
    field_simp
    ring
  · intro hy0
    have hpos : ¬ -y⁻¹ < 0 := by
      have : y⁻¹ < 0 := inv_lt_zero.2 hy0
      linarith
    have habs : |(-y⁻¹)| = (-y)⁻¹ := by
      rw [abs_neg, abs_of_neg (inv_lt_zero.2 hy0), inv_neg]
    show -1 + Side.left.sign*((v.outerSteps (t^2)).value y + π/2*chi (dual (t^2)))
      /lam (dual (t^2)) = _
    rw [hval, hh, ite_eq_right hpos, ite_eq_left hy0, habs, hlamk, hchi, hlamK]
    show -1 + (-1:ℝ)*_/(π*t/4) = _
    field_simp
    ring

/-- A connector from `0` to `x` bounds the cumulative weights of the word on the opposite side
from `1 / |x|` on. -/
theorem cum_of_connector (K : ℝ) (hK : 4 < K) (v : Word) (hv : v.ordered) {x : ℝ}
    (hx : x ≠ 0) (hc : (v.outerSteps K).connectorTo (dual K) x) :
    (0 < x → ∀ T ≥ x⁻¹, v.cum .left T ≤ K/2 - 4) ∧
    (x < 0 → ∀ T ≥ (-x)⁻¹, v.cum .right T ≤ K/2 - 4) := by
  have hK0 : 0 < K := by linarith
  rcases hc with h0 | ⟨s, hs, h⟩
  · exact absurd h0 hx
  have finish : ∀ c : ℝ, 16/K - 4 + 4*c/K ≤ -2 → c ≤ K/2 - 4 := by
    intro c hc
    have h1 := mul_le_mul_of_nonneg_right hc hK0.le
    have h2 : (16/K - 4 + 4*c/K)*K = 16 - 4*K + 4*c := by
      field_simp
    rw [h2] at h1
    linarith
  have pick : ∀ (s' : Side) (T : ℝ), ∃ z : ℝ, T < z ∧ v.cum s' z = v.cum s' T ∧
      z⁻¹ ∉ (v.outerSteps K).changes ∧ z⁻¹ ∉ (v.outerSteps K).changes.image Neg.neg ∧
      z ∉ v.marks ∧ -z ∉ v.marks := by
    intro s' T
    have hm := N19_2.marks_finite v
    have hFf : ((fun a : ℝ => a⁻¹) '' ((v.outerSteps K).changes : Set ℝ) ∪
        (fun a : ℝ => a⁻¹) '' (((v.outerSteps K).changes.image Neg.neg : Finset ℝ) : Set ℝ) ∪
        v.marks ∪ Neg.neg '' v.marks).Finite :=
      ((((v.outerSteps K).changes.finite_toSet.image _).union
        ((Finset.finite_toSet _).image _)).union hm).union (hm.image _)
    have hne : ∀ᶠ z in 𝓝[>] T, z ∉ ((fun a : ℝ => a⁻¹) '' ((v.outerSteps K).changes : Set ℝ) ∪
        (fun a : ℝ => a⁻¹) '' (((v.outerSteps K).changes.image Neg.neg : Finset ℝ) : Set ℝ) ∪
        v.marks ∪ Neg.neg '' v.marks) := by
      have h1 := (hFf.sdiff (t := {T})).isClosed.isOpen_compl.mem_nhds
        (x := T) (fun h => h.2 rfl)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzr hzF
      exact hz ⟨hzF, ne_of_gt hzr⟩
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (((N7_3Fin.cum_right_cont hv s' T).and hne).and
      self_mem_nhdsWithin).exists
    refine ⟨z, h3, h1, fun h => h2 (Or.inl (Or.inl (Or.inl ⟨_, h, inv_inv z⟩))),
      fun h => h2 (Or.inl (Or.inl (Or.inr ⟨_, h, inv_inv z⟩))),
      fun h => h2 (Or.inl (Or.inr h)), fun h => h2 (Or.inr ⟨_, h, neg_neg z⟩)⟩
  constructor
  · intro hx0 T hT
    have hsr : s = .right := by
      cases s
      · have h1 : 0 < (-1:ℝ)*x := hs
        linarith
      · rfl
    subst hsr
    obtain ⟨z, hz, hcum, hz1, -, -, hz4⟩ := pick .left T
    have hz0 : 0 < z := (inv_pos.2 hx0).trans_le (hT.trans hz.le)
    have hzx : z⁻¹ < |x| := by
      rw [abs_of_pos hx0]
      exact inv_lt_of_inv_lt₀ hx0 (hT.trans_lt hz)
    have h1 := h z⁻¹ ⟨inv_pos.2 hz0, hzx⟩ (by
      rw [show Side.right.sign*z⁻¹ = z⁻¹ from one_mul _]
      exact hz1)
    rw [show Side.right.sign*z⁻¹ = z⁻¹ from one_mul _,
      show -Side.right.sign*π/2 = -(π/2) by change -(1:ℝ)*π/2 = _; ring] at h1
    rw [(extreme_reading K hK v hv z⁻¹ (by rwa [inv_inv])).1 (inv_pos.2 hz0), inv_inv,
      hcum] at h1
    exact finish _ h1
  · intro hx0 T hT
    have hsl : s = .left := by
      cases s
      · rfl
      · have h1 : 0 < (1:ℝ)*x := hs
        linarith
    subst hsl
    obtain ⟨z, hz, hcum, -, hz2, hz3, -⟩ := pick .right T
    have hx0' : 0 < -x := neg_pos.2 hx0
    have hz0 : 0 < z := (inv_pos.2 hx0').trans_le (hT.trans hz.le)
    have hzx : z⁻¹ < |x| := by
      rw [abs_of_neg hx0]
      exact inv_lt_of_inv_lt₀ hx0' (hT.trans_lt hz)
    have e1 : Side.left.sign*z⁻¹ = -z⁻¹ := by
      change (-1:ℝ)*z⁻¹ = _
      ring
    have h1 := h z⁻¹ ⟨inv_pos.2 hz0, hzx⟩ (by
      rw [e1]
      intro hmem
      exact hz2 (Finset.mem_image.2 ⟨_, hmem, neg_neg _⟩))
    rw [e1, show -Side.left.sign*π/2 = π/2 by change -(-1:ℝ)*π/2 = _; ring] at h1
    have e2 : (-z⁻¹)⁻¹ = -z := by rw [inv_neg, inv_inv]
    rw [(extreme_reading K hK v hv (-z⁻¹) (by rwa [e2, neg_neg])).2
      (neg_neg_of_pos (inv_pos.2 hz0)), neg_neg, inv_inv, hcum] at h1
    exact finish _ h1

/-- The connector gives the cumulative condition of the chord after the change of target. -/
theorem cum_retarget (K : ℝ) (hK : 4 < K) (v : Word) (hv : v.ordered) {x : ℝ}
    (hx : x ≠ 0) (hc : (v.outerSteps K).connectorTo (dual K) x) :
    ∃ s : Side, x ∈ s.ray ∧ ∀ d ≥ |x|⁻¹, avoid K ≤ (v.retarget K (-x⁻¹)).cum s d := by
  obtain ⟨h1, h2⟩ := cum_of_connector K hK v hv hx hc
  rcases lt_or_gt_of_ne hx with hx0 | hx0
  · refine ⟨.left, show 0 < (-1:ℝ)*x by linarith, fun d hd => ?_⟩
    have hr : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 hx0)
    rw [show v.retarget K (-x⁻¹) = v.positiveTarget K (-x⁻¹) from ite_eq_left hr]
    have e1 : -x⁻¹ = (-x)⁻¹ := (inv_neg).symm
    rw [abs_of_neg hx0] at hd
    refine cum_positive v K hv _ hr (fun T hT => h2 hx0 T ?_) d ?_
    · rwa [← e1]
    · rwa [e1]
  · refine ⟨.right, show 0 < (1:ℝ)*x by linarith, fun d hd => ?_⟩
    have hr : ¬0 < -x⁻¹ := not_lt.2 (neg_nonpos.2 (inv_pos.2 hx0).le)
    rw [show v.retarget K (-x⁻¹) = (v.swap.positiveTarget K (-(-x⁻¹))).swap from ite_eq_right hr,
      neg_neg, N5_4.cum_swap]
    rw [abs_of_pos hx0] at hd
    refine cum_positive v.swap K (N15_3.ordered_swap hv) _ (inv_pos.2 hx0)
      (fun T hT => ?_) d hd
    rw [N5_4.cum_swap]
    exact h1 hx0 T hT

end IGBlueprint.Lib.N72_2Fin.Leg
