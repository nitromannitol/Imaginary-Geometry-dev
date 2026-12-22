import Mathlib
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N27_1_ExpTurn

/-! Node 27.5, chart facts, the plane part. A univalent map equals, near a point
where its derivative does not vanish, a homeomorphism of the whole plane whose
secant arguments have a continuous lift. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint.Lib.N27_1.TermIndex (argOf_arg)
open IGBlueprint.Lib.N27_1.Q025 (argOf_mul)

theorem exists_plane_extension {g : ℂ → ℂ} {z0 c : ℂ} (hg : HasStrictDerivAt g c z0)
    (hc : c ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 z0) :
    ∃ (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ), PairLift univ G T ∧
      ∃ ρ > 0, ball z0 ρ ⊆ U ∧ EqOn g G (ball z0 ρ) := by
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  set κ : ℝ≥0 := lipschitzExtensionConstant ℂ with hκ
  set K : ℝ≥0 := ‖c‖₊ / (2 * (κ + 1)) with hK
  have hK0 : 0 < K := div_pos (nnnorm_pos.2 hc) (by positivity)
  have hR : HasStrictDerivAt (fun z => g z - c * z) 0 z0 := by
    have h := hg.sub ((hasStrictDerivAt_id z0).const_mul c)
    simp only [mul_one, sub_self, id] at h
    exact h
  obtain ⟨V, hV, hL⟩ :=
    hR.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K (by simpa using hK0)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hV hU)
  obtain ⟨Q, hQ, hQR⟩ :=
    (hL.mono (hsub.trans inter_subset_left)).extend_finite_dimension
  have hκK : (κ : ℝ) * K ≤ ‖c‖ / 2 := by
    have h1 : (K : ℝ) = ‖c‖ / (2 * ((κ : ℝ) + 1)) := by
      rw [hK]; push_cast; rfl
    have h2 : (0 : ℝ) ≤ κ := κ.2
    rw [h1, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [hcn.le]
  have hQc : ∀ z w, ‖Q w - Q z‖ ≤ ‖c‖ / 2 * ‖w - z‖ := by
    intro z w
    have := hQ.norm_sub_le w z
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hκ]; push_cast; exact hκK
  set G0 : ℂ → ℂ := fun w => c * w + Q w with hG0
  have low : ∀ z w, ‖c‖ / 2 * ‖w - z‖ ≤ ‖G0 w - G0 z‖ := by
    intro z w
    have e : G0 w - G0 z = c * (w - z) - -(Q w - Q z) := by
      simp only [hG0]; ring
    have := norm_sub_norm_le (c * (w - z)) (-(Q w - Q z))
    rw [norm_neg, norm_mul, ← e] at this
    linarith [hQc z w]
  have hsurj : Function.Surjective G0 := by
    intro v
    have hF : ContractingWith (1 / 2) (fun w => (v - Q w) / c) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num,
        LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      have e : (v - Q x) / c - (v - Q y) / c = (Q y - Q x) / c := by ring
      rw [dist_eq_norm, dist_eq_norm, e, norm_div, div_le_iff₀ hcn]
      have := hQc x y
      rw [norm_sub_rev y x] at this
      push_cast
      linarith
    refine ⟨hF.fixedPoint _, ?_⟩
    have h := hF.fixedPoint_isFixedPt
    have h' : (v - Q (hF.fixedPoint _)) / c = hF.fixedPoint _ := h
    rw [div_eq_iff hc] at h'
    simp only [hG0]
    linear_combination -h'
  have hanti : AntilipschitzWith (‖c‖₊ / 2)⁻¹ G0 := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h := low y x
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    rw [inv_div, div_mul_eq_mul_div, le_div_iff₀ hcn]
    linarith
  set E : ℂ ≃ ℂ := Equiv.ofBijective G0 ⟨hanti.injective, hsurj⟩ with hE
  have hsymm : Continuous E.symm :=
    (hanti.to_rightInverse (g := E.symm) (Equiv.ofBijective_apply_symm_apply G0 _)).continuous
  let G : ℂ ≃ₜ ℂ :=
    { E with
      continuous_toFun := (continuous_const.mul continuous_id).add hQ.continuous
      continuous_invFun := hsymm }
  have hGa : ∀ w, G w = c * w + Q w := fun _ => rfl
  set q : ℂ → ℂ → ℂ := fun z w => (Q w - Q z) / (c * (w - z)) with hq
  have hqn : ∀ z w, z ≠ w → ‖q z w‖ ≤ 1 / 2 := by
    intro z w h
    have h0 : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
    simp only [hq]
    rw [norm_div, norm_mul, div_le_iff₀ (mul_pos hcn h0)]
    linarith [hQc z w]
  have hslit : ∀ z w, z ≠ w → 1 + q z w ∈ Complex.slitPlane := by
    intro z w h
    refine Or.inl ?_
    have h1 := (Complex.abs_re_le_norm (q z w)).trans (hqn z w h)
    have h2 := (abs_le.1 h1).1
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hne : ∀ z w, z ≠ w → 1 + q z w ≠ 0 := fun z w h =>
    Complex.slitPlane_ne_zero (hslit z w h)
  refine ⟨G, fun z w => c.arg + (1 + q z w).arg, ⟨?_, fun z _ w _ h => ⟨?_, ?_⟩⟩,
    ρ, hρ, hsub.trans inter_subset_right, fun w hw => ?_⟩
  · intro p hp
    have h : p.1 ≠ p.2 := hp.2.2
    have hd : c * (p.2 - p.1) ≠ 0 := mul_ne_zero hc (sub_ne_zero.2 h.symm)
    have hqc : ContinuousAt (fun p : ℂ × ℂ => 1 + q p.1 p.2) p := by
      simp only [hq]
      exact continuousAt_const.add
        (((hQ.continuous.comp continuous_snd).sub
          (hQ.continuous.comp continuous_fst)).continuousAt.div
          (continuous_const.mul (continuous_snd.sub continuous_fst)).continuousAt hd)
    exact (continuousAt_const.add
      (ContinuousAt.comp (g := Complex.arg) (f := fun p : ℂ × ℂ => 1 + q p.1 p.2)
        (Complex.continuousAt_arg (hslit _ _ h)) hqc)).continuousWithinAt
  · have hwz : w - z ≠ 0 := sub_ne_zero.2 h.symm
    have e : (G w - G z) / (w - z) = c * (1 + q z w) := by
      rw [hGa, hGa]
      simp only [hq]
      field_simp
      ring
    rw [e]
    exact argOf_mul (argOf_arg hc) (argOf_arg (hne z w h))
  · have e : q z w = q w z := by
      simp only [hq]
      rw [← neg_div_neg_eq, neg_sub, ← mul_neg, neg_sub]
    show c.arg + (1 + q z w).arg = c.arg + (1 + q w z).arg
    rw [e]
  · have h := hQR hw
    rw [hGa, ← h]
    ring

theorem isPreconnected_offDiag (z0 : ℂ) (ρ : ℝ) :
    IsPreconnected {p : ℂ × ℂ | p.1 ∈ ball z0 ρ ∧ p.2 ∈ ball z0 ρ ∧ p.1 ≠ p.2} := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · have e : {p : ℂ × ℂ | p.1 ∈ ball z0 ρ ∧ p.2 ∈ ball z0 ρ ∧ p.1 ≠ p.2} = ∅ := by
      rw [ball_eq_empty.2 hρ]; simp
    rw [e]; exact isPreconnected_empty
  set Q : ℝ → Set (ℂ × ℝ) := fun θ =>
    {q | q.1 - q.2 • cis θ ∈ ball z0 ρ ∧ q.1 + q.2 • cis θ ∈ ball z0 ρ ∧ 0 < q.2} with hQ
  have hcis : ∀ θ, ‖cis θ‖ = 1 := fun θ => by
    unfold cis; exact Complex.norm_exp_ofReal_mul_I θ
  have hcen : ∀ θ, (z0, ρ / 2) ∈ Q θ := by
    intro θ
    have h : ‖(ρ / 2) • cis θ‖ < ρ := by
      rw [norm_smul, hcis, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨?_, ?_, by positivity⟩
    · rw [mem_ball, dist_eq_norm]
      simpa using h
    · rw [mem_ball, dist_eq_norm]
      simpa using h
  have hconv : ∀ θ, Convex ℝ (Q θ) := by
    intro θ
    have h1 := (convex_ball z0 ρ).linear_preimage
      (LinearMap.fst ℝ ℂ ℝ - (LinearMap.snd ℝ ℂ ℝ).smulRight (cis θ))
    have h2 := (convex_ball z0 ρ).linear_preimage
      (LinearMap.fst ℝ ℂ ℝ + (LinearMap.snd ℝ ℂ ℝ).smulRight (cis θ))
    have h3 : Convex ℝ {q : ℂ × ℝ | 0 < q.2} :=
      convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0
    exact h1.inter (h2.inter h3)
  set L : Set (ℝ × ℂ × ℝ) := range fun θ : ℝ => (θ, z0, ρ / 2) with hL
  set S : ℝ → Set (ℝ × ℂ × ℝ) := fun θ => L ∪ (fun q => (θ, q)) '' Q θ with hS
  have hSp : ∀ θ, IsPreconnected (S θ) := by
    intro θ
    refine IsPreconnected.union (θ, z0, ρ / 2) ⟨θ, rfl⟩ ⟨_, hcen θ, rfl⟩ ?_ ?_
    · exact isPreconnected_range (continuous_id.prodMk continuous_const)
    · exact (hconv θ).isPreconnected.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hU : IsPreconnected (⋃ θ, S θ) :=
    isPreconnected_iUnion ⟨(0, z0, ρ / 2), mem_iInter.2 fun _ => Or.inl ⟨0, rfl⟩⟩ hSp
  have hmem : ∀ p ∈ ⋃ θ, S θ, p.2 ∈ Q p.1 := by
    intro p hp
    obtain ⟨θ, hθ⟩ := mem_iUnion.1 hp
    rcases hθ with ⟨θ', rfl⟩ | ⟨q, hq, rfl⟩
    · exact hcen θ'
    · exact hq
  set f : ℝ × ℂ × ℝ → ℂ × ℂ := fun p =>
    (p.2.1 - p.2.2 • cis p.1, p.2.1 + p.2.2 • cis p.1) with hf
  have hfc : Continuous f := by
    have h : Continuous fun p : ℝ × ℂ × ℝ => p.2.2 • cis p.1 := by
      unfold cis; fun_prop
    exact ((continuous_fst.comp continuous_snd).sub h).prodMk
      ((continuous_fst.comp continuous_snd).add h)
  have e : {p : ℂ × ℂ | p.1 ∈ ball z0 ρ ∧ p.2 ∈ ball z0 ρ ∧ p.1 ≠ p.2} = f '' ⋃ θ, S θ := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨hz, hw, hne⟩
      set d : ℂ := (w - z) / 2 with hd
      have hd0 : d ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hne)) two_ne_zero
      have hrd : ‖d‖ • cis d.arg = d := by
        rw [Complex.real_smul]; exact Complex.norm_mul_exp_arg_mul_I d
      have h1 : (z + w) / 2 - ‖d‖ • cis d.arg = z := by rw [hrd, hd]; ring
      have h2 : (z + w) / 2 + ‖d‖ • cis d.arg = w := by rw [hrd, hd]; ring
      refine ⟨(d.arg, (z + w) / 2, ‖d‖), mem_iUnion.2 ⟨d.arg, Or.inr ⟨_, ?_, rfl⟩⟩, ?_⟩
      · refine ⟨?_, ?_, norm_pos_iff.2 hd0⟩
        · show (z + w) / 2 - ‖d‖ • cis d.arg ∈ ball z0 ρ
          rw [h1]; exact hz
        · show (z + w) / 2 + ‖d‖ • cis d.arg ∈ ball z0 ρ
          rw [h2]; exact hw
      · exact Prod.ext h1 h2
    · rintro ⟨p, hp, he⟩
      obtain ⟨h1, h2, h3⟩ := hmem p hp
      have e1 : p.2.1 - p.2.2 • cis p.1 = z := congrArg Prod.fst he
      have e2 : p.2.1 + p.2.2 • cis p.1 = w := congrArg Prod.snd he
      refine ⟨e1 ▸ h1, e2 ▸ h2, fun hzw => ?_⟩
      have hzw' : z = w := hzw
      have h0 : (2 : ℝ) • (p.2.2 • cis p.1) = 0 := by
        rw [two_smul]; linear_combination e2 - e1 - hzw'
      have hc0 : cis p.1 ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
      rcases smul_eq_zero.1 h0 with h | h
      · exact two_ne_zero h
      rcases smul_eq_zero.1 h with h | h
      · exact h3.ne' h
      · exact hc0 h
  rw [e]
  exact hU.image _ hfc.continuousOn

/-- The lift of the plane map and the turn of the chart differ by one constant
number of full turns near the point. -/
theorem exists_turn_shift {C : GateChart} {O : Window} (hC : C.good O) {G : ℂ ≃ₜ ℂ}
    {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T) {z0 : ℂ} {ρ : ℝ}
    (hsub : ball z0 ρ ⊆ points C.cap) (heq : EqOn C.map G (ball z0 ρ)) :
    ∃ m : ℤ, ∀ z ∈ ball z0 ρ, ∀ w ∈ ball z0 ρ, z ≠ w →
      T z w = C.turn z w + m * fullTurn := by
  obtain ⟨-, -, -, -, -, -, hP, -⟩ := hC
  set S := {p : ℂ × ℂ | p.1 ∈ ball z0 ρ ∧ p.2 ∈ ball z0 ρ ∧ p.1 ≠ p.2} with hS
  have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hint : ∀ p ∈ S, ∃ n : ℤ, T p.1 p.2 = C.turn p.1 p.2 + n * fullTurn := by
    rintro ⟨z, w⟩ ⟨hz, hw, hne⟩
    have h1 := (hT.2 z (mem_univ _) w (mem_univ _) hne).1
    have h2 := (hP.2 z (hsub hz) w (hsub hw) hne).1
    rw [heq hz, heq hw] at h2
    exact argOf_sub h1 h2
  set h : ℂ × ℂ → ℝ := fun p => (T p.1 p.2 - C.turn p.1 p.2) / fullTurn with hh
  have hcont : ContinuousOn h S := by
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
    · exact hT.1.mono fun p hp => ⟨mem_univ _, mem_univ _, hp.2.2⟩
    · exact hP.1.mono fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
  have hval : ∀ p, ∀ n : ℤ, T p.1 p.2 = C.turn p.1 p.2 + n * fullTurn → h p = n := by
    intro p n e
    simp only [hh, e]
    field_simp
    ring
  have key : ∀ a ∈ S, ∀ b ∈ S, ∀ i j : ℤ, h a = i → h b = j → i < j → False := by
    intro a ha b hb i j hi hj hij
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hm : (i : ℝ) + 1 / 2 ∈ Icc (h a) (h b) := by
      rw [hi, hj]; constructor <;> linarith
    obtain ⟨p, hp, e⟩ := (isPreconnected_offDiag z0 ρ).intermediate_value ha hb hcont hm
    obtain ⟨n, hn⟩ := hint p hp
    rw [hval p n hn] at e
    have : (2 * n : ℤ) = 2 * i + 1 := by
      exact_mod_cast (show (2 * n : ℝ) = 2 * i + 1 by linarith)
    omega
  by_cases hne : S.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    obtain ⟨m, hm⟩ := hint p0 hp0
    refine ⟨m, fun z hz w hw hzw => ?_⟩
    have hp : (z, w) ∈ S := ⟨hz, hw, hzw⟩
    obtain ⟨n, hn⟩ := hint _ hp
    have e : n = m := by
      by_contra hnm
      rcases lt_or_gt_of_ne hnm with hl | hl
      · exact key _ hp _ hp0 n m (hval _ _ hn) (hval _ _ hm) hl
      · exact key _ hp0 _ hp m n (hval _ _ hm) (hval _ _ hn) hl
    rw [← e]; exact hn
  · exact ⟨0, fun z hz w hw hzw => (hne ⟨(z, w), hz, hw, hzw⟩).elim⟩

end IGBlueprint.Lib.N27_5
