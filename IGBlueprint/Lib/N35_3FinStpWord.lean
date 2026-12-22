import IGBlueprint.Lib.N35_3FinStpMob
import IGBlueprint.Lib.N35_3DiskMean
import IGBlueprint.Lib.N35_3DiskPush
import IGBlueprint.Lib.N35_3DiskField

/-!
# Node 35.3: the word moved by an automorphism of the disk

* `pull_legal`, `pull_total`, `pull_strength`, `pull_atGap_zero`: the moved word keeps all partial sums.
* `harmonic_pull`: its mean is the pulled mean minus `χ` times the argument of the derivative.
* `pull_law`: the pulled field has the field law of the moved word.
* `diskConst35`: the constant of the disk word does not depend on the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-! ### Lifted angles -/

theorem lift_turn35 (θ : ℝ) (c : ℂ) (x : ℝ) (k : ℤ) : lift35 θ c (x + 2*π*k) = lift35 θ c x + 2*π*k := by
  unfold lift35
  rw [show x + 2*π*k - θ = (x - θ) + 2*π*k by ring, cis_turn35]
  ring

theorem continuous_cis35 : Continuous cis := by unfold cis; fun_prop

theorem continuous_lift35 (θ : ℝ) {c : ℂ} (hc : c ∈ D) : Continuous (lift35 θ c) := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have h1 : Continuous fun x : ℝ => 1 - star c * cis (x-θ) :=
    continuous_const.sub (continuous_const.mul (continuous_cis35.comp (continuous_id.sub continuous_const)))
  have h2 : Continuous fun x : ℝ => (1 - star c * cis (x-θ)).arg := by
    rw [continuous_iff_continuousAt]
    intro x
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) h1.continuousAt
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h := (abs_le.1 (Complex.abs_re_le_norm (star c * cis (x-θ)))).2
    have h3 := norm_star_mul35 hc' (Lib.norm_cis (x-θ)).le
    rw [Complex.sub_re, Complex.one_re]
    linarith
  unfold lift35
  exact (continuous_id.sub continuous_const).sub (continuous_const.mul h2)

theorem cis_eq_iff35 {x y : ℝ} : cis x = cis y ↔ ∃ k : ℤ, x = y + 2*π*k := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ((x:ℂ) - y - 2*π*k) * Complex.I = 0 := by linear_combination h
    have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
    have h3 : ((x - y - 2*π*k : ℝ) : ℂ) = 0 := by push_cast; exact h2
    have := Complex.ofReal_eq_zero.1 h3
    linarith
  · rw [h]; push_cast; ring

theorem lift_strictMono35 (θ : ℝ) {c : ℂ} (hc : c ∈ D) : StrictMono (lift35 θ c) := by
  have hpi := Real.pi_pos
  have hinj : Function.Injective (lift35 θ c) := by
    intro x y h
    obtain ⟨k, hk⟩ := cis_eq_iff35.1 (show cis x = cis y by
      rw [← cis_lift35 θ hc x, ← cis_lift35 θ hc y, h])
    rw [hk, lift_turn35] at h
    have : 2*π*k = 0 := by linarith
    rw [hk, this, add_zero]
  rcases (continuous_lift35 θ hc).strictMono_of_inj hinj with h | h
  · exact h
  · exfalso
    have h1 := h (show (0:ℝ) < 0 + 2*π*(1:ℤ) by push_cast; linarith)
    rw [lift_turn35] at h1
    push_cast at h1
    linarith

/-! ### Labels -/

variable {θ : ℝ} {c : ℂ} {a : CircleWord}

/-- The labels of the moved word. -/
def pullIdx35 (θ : ℝ) (c : ℂ) (a : CircleWord) : (pull35 θ c a).Idx ≃ a.Idx :=
  finCongr (List.length_map _)

theorem pull_get35 (i : (pull35 θ c a).Idx) : (pull35 θ c a).data.get i =
    (lift35 θ c (a.data.get (pullIdx35 θ c a i)).1, (a.data.get (pullIdx35 θ c a i)).2) :=
  List.getElem_map _

theorem pull_ρ35 (i : (pull35 θ c a).Idx) : (pull35 θ c a).ρ i = a.ρ (pullIdx35 θ c a i) := by
  unfold CircleWord.ρ; rw [pull_get35]

theorem pull_v35 (i : (pull35 θ c a).Idx) : (pull35 θ c a).v i = lift35 θ c (a.v (pullIdx35 θ c a i)) := by
  unfold CircleWord.v; rw [pull_get35]

theorem pull_turns35 (i : (pull35 θ c a).Idx) :
    (pull35 θ c a).turns i = a.turns (pullIdx35 θ c a i) := by
  unfold CircleWord.turns; rw [pull_get35]

theorem pull_total35 : (pull35 θ c a).total = a.total := by
  unfold CircleWord.total
  rw [← Equiv.sum_comp (pullIdx35 θ c a)]
  exact Finset.sum_congr rfl fun i _ => pull_ρ35 i

theorem pull_strength35 (K : ℝ) : (pull35 θ c a).strength K = a.strength K := by
  unfold CircleWord.strength; rw [pull_total35]

/-- The action on gaps. -/
def gapMap35 (θ : ℝ) (c : ℂ) (w x : ℝ) : ℝ := lift35 θ c (w + x) - lift35 θ c w

theorem pull_gap35 (i : (pull35 θ c a).Idx) :
    (pull35 θ c a).gap i = gapMap35 θ c a.w (a.gap (pullIdx35 θ c a i)) := by
  unfold CircleWord.gap CircleWord.offset gapMap35
  rw [pull_v35, pull_turns35, show a.w + (a.v (pullIdx35 θ c a i) + 2*π*a.turns (pullIdx35 θ c a i) - a.w) =
    a.v (pullIdx35 θ c a i) + 2*π*a.turns (pullIdx35 θ c a i) by ring, lift_turn35]
  rfl

theorem gapMap_strictMono35 (hc : c ∈ D) (w : ℝ) : StrictMono (gapMap35 θ c w) := fun x y h => by
  have := lift_strictMono35 θ hc (show w + x < w + y by linarith)
  unfold gapMap35; linarith

theorem gapMap_zero35 (w : ℝ) : gapMap35 θ c w 0 = 0 := by unfold gapMap35; simp

theorem gapMap_turn35 (w : ℝ) : gapMap35 θ c w (2*π) = 2*π := by
  unfold gapMap35
  have := lift_turn35 θ c w 1
  rw [Int.cast_one, mul_one] at this
  rw [this]; ring

theorem gapMap_surj35 (hc : c ∈ D) (w : ℝ) {x : ℝ} (hx : x ∈ Icc 0 (2*π)) :
    ∃ y ∈ Icc 0 (2*π), gapMap35 θ c w y = x := by
  have hpi := Real.pi_pos
  have h1 : ContinuousOn (gapMap35 θ c w) (Icc 0 (2*π)) :=
    (((continuous_lift35 θ hc).comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
  have h2 := intermediate_value_Icc (by linarith : (0:ℝ) ≤ 2*π) h1
  rw [gapMap_zero35, gapMap_turn35] at h2
  exact h2 hx

theorem pullIdx_mono35 {i j : (pull35 θ c a).Idx} (h : i ≤ j) : pullIdx35 θ c a i ≤ pullIdx35 θ c a j := h

theorem pull_ordered35 (hc : c ∈ D) (ha : a.ordered) : (pull35 θ c a).ordered := by
  have hm := gapMap_strictMono35 (θ := θ) hc a.w
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [pull_gap35, pull_gap35]
    exact hm.monotone (ha.1 (pullIdx_mono35 hij))
  · rw [pull_gap35]
    have h := ha.2 (pullIdx35 θ c a i)
    constructor
    · have := hm.monotone h.1; rwa [gapMap_zero35] at this
    · have := hm.monotone h.2; rwa [gapMap_turn35] at this

theorem pull_legal35 (hc : c ∈ D) (ha : a.legal) : (pull35 θ c a).legal := by
  have hm := gapMap_strictMono35 (θ := θ) hc a.w
  refine ⟨pull_ordered35 hc ha.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := gapMap_surj35 (θ := θ) hc a.w hx
  have h := ha.2 y hy
  have e1 : (∑ i : (pull35 θ c a).Idx, if (pull35 θ c a).gap i ≤ gapMap35 θ c a.w y then
      (pull35 θ c a).ρ i else 0) = ∑ i : a.Idx, if a.gap i ≤ y then a.ρ i else 0 := by
    rw [← Equiv.sum_comp (pullIdx35 θ c a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull_gap35, pull_ρ35]
    exact if_congr hm.le_iff_le rfl rfl
  have e2 : (∑ i : (pull35 θ c a).Idx, if gapMap35 θ c a.w y ≤ (pull35 θ c a).gap i then
      (pull35 θ c a).ρ i else 0) = ∑ i : a.Idx, if y ≤ a.gap i then a.ρ i else 0 := by
    rw [← Equiv.sum_comp (pullIdx35 θ c a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull_gap35, pull_ρ35]
    exact if_congr hm.le_iff_le rfl rfl
  rw [e1, e2]
  exact h

theorem pull_atGap_zero35 (hc : c ∈ D) : (pull35 θ c a).atGap 0 = a.atGap 0 := by
  have hm := gapMap_strictMono35 (θ := θ) hc a.w
  unfold CircleWord.atGap
  rw [← Equiv.sum_comp (pullIdx35 θ c a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_gap35, pull_ρ35]
  refine if_congr ?_ rfl rfl
  conv_lhs => rw [← gapMap_zero35 (θ := θ) (c := c) a.w]
  exact hm.injective.eq_iff

/-! ### The mean -/

/-- The mean of the moved word. -/
theorem harmonic_pull35 {K : ℝ} (hK : 0 < K) (hc : c ∈ D) (hat : a.total = K-6) (C : ℝ) {d : ℂ} (hd : d ∈ D) :
    (pull35 θ c a).harmonic K C d = a.harmonic K C (mob35 θ c d) - chi K * marg35 θ c d := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hsq : Real.sqrt K^2 = K := Real.sq_sqrt hK.le
  have hchi : chi K = 2/Real.sqrt K - Real.sqrt K/2 := rfl
  unfold CircleWord.harmonic
  have e1 : ∑ i, (pull35 θ c a).ρ i * (pull35 θ c a).v i = ∑ i, a.ρ i * lift35 θ c (a.v i) := by
    rw [← Equiv.sum_comp (pullIdx35 θ c a)]
    exact Finset.sum_congr rfl fun i _ => by rw [pull_ρ35, pull_v35]
  have e2 : ∑ i, (pull35 θ c a).ρ i/Real.sqrt K * (1 - d*cis (-(pull35 θ c a).v i)).arg =
      ∑ i, a.ρ i/Real.sqrt K * (1 - d*cis (-lift35 θ c (a.v i))).arg := by
    rw [← Equiv.sum_comp (pullIdx35 θ c a)]
    exact Finset.sum_congr rfl fun i _ => by rw [pull_ρ35, pull_v35]
  have e3 : ∑ i, a.ρ i/Real.sqrt K * (1 - mob35 θ c d*cis (-a.v i)).arg =
      (∑ i, a.ρ i/Real.sqrt K * (1 - d*cis (-lift35 θ c (a.v i))).arg) +
      ((∑ i, a.ρ i * lift35 θ c (a.v i)) - (∑ i, a.ρ i * a.v i) + a.total * marg35 θ c d)/(2*Real.sqrt K) := by
    unfold CircleWord.total
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := arg_key35 θ hc hd (a.v i)
    have h1 : (1 - mob35 θ c d*cis (-a.v i)).arg = (1 - d*cis (-lift35 θ c (a.v i))).arg +
      ((lift35 θ c (a.v i) - a.v i) + marg35 θ c d)/2 := by linarith
    rw [h1]
    field_simp
  have e4 : (1 - mob35 θ c d*cis (-a.w)).arg = (1 - d*cis (-lift35 θ c a.w)).arg +
      ((lift35 θ c a.w - a.w) + marg35 θ c d)/2 := by
    have := arg_key35 θ hc hd a.w
    linarith
  rw [e1, e2, e3, e4, hat, hchi]
  change C - (lift35 θ c a.w + _)/_ - 2/_*(1 - d*cis (-lift35 θ c a.w)).arg - _ = _
  field_simp
  rw [hsq]
  ring

/-- The constant of the disk word does not depend on the target. -/
theorem diskConst35 : DiskConst35 := by
  intro K w hK hw v hv u hu
  have hK0 : 0 < K := by linarith
  suffices H : ∀ u ∈ H, w.diskConstant K u =
      (π*(1 + w.total .right) + π*w.balance K + π*w.total .left)/Real.sqrt K - chi K*(π/2) by
    rw [H u hu, H v hv]
  intro u hu
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
  have hz0 : ∀ l : Marks, argSum l (fun _ => 0) = 0 := fun l => by unfold argSum; simp
  have h1 : ∑ i, (w.circular K u).ρ i * (w.circular K u).v i =
      2*argSum w.right (fun x => (u-x).arg) + 2*π*w.balance K +
        (2*argSum w.left (fun x => (u-x).arg) + 2*π*w.total .left) := by
    have h2 : ∑ i, (w.circular K u).ρ i * (w.circular K u).v i =
        ((w.circular K u).data.map fun p : ℝ × ℝ × ℤ => p.2.1 * p.1).sum :=
      Fin.sum_univ_fun_getElem (w.circular K u).data (fun p => p.2.1 * p.1)
    rw [h2]
    change ((((0,0) :: w.right).map (fun p : ℝ × ℝ => (2*(u-(p.1 : ℝ)).arg, p.2, (0 : ℤ))) ++
      [(fullTurn, w.balance K, 0)] ++ ((0,0) :: w.left).reverse.map
        (fun p : ℝ × ℝ => (2*(u-(p.1 : ℝ)).arg+fullTurn, p.2, (0 : ℤ)))).map
        fun p : ℝ × ℝ × ℤ => p.2.1 * p.1).sum = _
    have hR : ∀ l : Marks, ((l.map fun p : ℝ × ℝ => (2*(u-(p.1 : ℝ)).arg, p.2, (0 : ℤ))).map
        fun p : ℝ × ℝ × ℤ => p.2.1 * p.1).sum = 2*argSum l (fun x => (u-x).arg) := fun l => by
      unfold argSum
      induction l with
      | nil => simp
      | cons m l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
    have hL : ∀ l : Marks, ((l.map fun p : ℝ × ℝ => (2*(u-(p.1 : ℝ)).arg+fullTurn, p.2, (0 : ℤ))).map
        fun p : ℝ × ℝ × ℤ => p.2.1 * p.1).sum =
          2*argSum l (fun x => (u-x).arg) + fullTurn*argSum l (fun _ => 1) := fun l => by
      unfold argSum
      induction l with
      | nil => simp
      | cons m l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
    have hT : argSum w.left (fun _ => 1) = w.total .left := by
      rw [N7_1H.total_eq w .left]
      unfold argSum
      simp only [mul_one]
      rfl
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, hR, hL,
      argSum_reverse, argSum_reverse, argSum_cons_zero, argSum_cons_zero, argSum_cons_zero, hT]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold fullTurn
    ring
  have h3 : (w.circular K u).harmonic K 0 0 =
      -((2*u.arg + (2*argSum w.right (fun x => (u-x).arg) + 2*π*w.balance K +
        (2*argSum w.left (fun x => (u-x).arg) + 2*π*w.total .left))/2)/Real.sqrt K) := by
    have hw0 : (w.circular K u).w = 2*u.arg := by
      change 2*(u-((0:ℝ):ℂ)).arg = _
      rw [Complex.ofReal_zero, sub_zero]
    unfold CircleWord.harmonic
    rw [h1, hw0]
    simp
  change w.mean K u - chi K*(π/2) - (w.circular K u).harmonic K 0 0 = _
  rw [h3, mean_formula hw.1 K hu]
  field_simp
  ring

end IGBlueprint.Lib.N35_3
