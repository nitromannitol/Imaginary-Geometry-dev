import IGBlueprint.Lib.N47_4FinLnf

/-!
# Node 47.4: the launch of the nearby cell is a launch, and it matches

`Near.launch`: `mate` is a launch on the half-discs of a small radius. `Near.matches`: it matches the identity launch of the word of the first cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (semiNest cdisk)
open IGBlueprint.Lib.N19_1Cor (retS)

variable {K : ℝ} {w : Word} {u : ℂ} {y : BankPair} {t : Sph} {R Q : RoundCell} {T' : Chamber} {r m : ℝ}

variable (N : Near K w u y t R T' Q r m)
include N

theorem Near.real_val {x : ℝ} (hx : |x| < m⁻¹) : Inv' (chg R.f Q.f) x = (((Inv' (chg R.f Q.f) x).re : ℝ) : ℂ) := by
  have h3 := N.bdry.2.2.1 (x : ℂ) (by rw [Complex.ofReal_zero, mem_ball_zero_iff, Complex.norm_real]; exact hx) (Complex.ofReal_im x)
  exact Complex.ext rfl h3

/-- The coordinate of the change of the chart on the reals. -/
theorem Near.real_eq {x : ℝ} (hx : |x| < m⁻¹) (h0 : x ≠ 0) : r < |-x⁻¹| ∧ (Inv' (chg R.f Q.f) x).re = -((chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ)).re)⁻¹ ∧
    (chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ)).re = -((Inv' (chg R.f Q.f) x).re)⁻¹ := by
  have hz0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  have h1 := N.big hz0 (by rw [Complex.norm_real]; exact hx)
  have e1 : Jn (x : ℂ) = ((-x⁻¹ : ℝ) : ℂ) := by unfold Jn; push_cast; ring
  have h2 : r < |-x⁻¹| := by rw [e1, Complex.norm_real] at h1; exact N.lt.trans h1
  have h4 : chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ) = (((chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (N.tail.tr.real _ h2)
  have h5 : (Inv' (chg R.f Q.f) x).re = -((chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ)).re)⁻¹ := by
    rw [inv_eq hz0, e1]
    conv_lhs => rw [h4]
    unfold Jn
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_re]
  refine ⟨h2, h5, ?_⟩
  rw [h5, inv_neg, inv_inv, neg_neg]

theorem Near.sign_pres {x : ℝ} (hx : |x| < m⁻¹) {s : Side} (hs : x ∈ s.ray) : (Inv' (chg R.f Q.f) x).re ∈ s.ray := by
  have hs' : 0 < s.sign * x := hs
  have h0 : x ≠ 0 := fun e => by rw [e, mul_zero] at hs'; exact lt_irrefl _ hs'
  obtain ⟨h1, h2, h3⟩ := N.real_eq hx h0
  have key : ∀ {σ a : ℝ}, 0 < σ * a → 0 < -σ * -a⁻¹ := fun {σ a} h => by
    have ha : a ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h
    have : -σ * -a⁻¹ = σ * a * (a⁻¹) ^ 2 := by field_simp
    rw [this]; positivity
  have hop : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  have h4 : -x⁻¹ ∈ s.opp.ray := by show 0 < s.opp.sign * _; rw [hop]; exact key hs'
  have h5 : 0 < s.opp.sign * (chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ)).re := N.tail.sgn s.opp _ h4 h1
  show 0 < s.sign * _
  rw [h2]
  have h6 := key h5
  rwa [hop, neg_neg] at h6

omit N in
theorem inv_zero : Inv' (chg R.f Q.f) 0 = 0 := ite_eq_left rfl

theorem Near.contR {ρ : ℝ} (h3 : 3 * ρ < m⁻¹) : ContinuousOn (Inv' (chg R.f Q.f)) (cdisk (3 * ρ)) := by
  have h1 := N.bdry.2.1
  rw [Complex.ofReal_zero] at h1
  exact h1.mono fun z hz => ⟨hz.1, mem_ball_zero_iff.2 (hz.2.trans_lt h3)⟩

theorem Near.injR {ρ : ℝ} (h3 : 3 * ρ < m⁻¹) : InjOn (Inv' (chg R.f Q.f)) (cdisk (3 * ρ)) := by
  have h1 : cdisk (3 * ρ) ⊆ QuantumZipper.Hbar ∩ Metric.ball (0 : ℂ) m⁻¹ := fun z hz => ⟨hz.1, mem_ball_zero_iff.2 (hz.2.trans_lt h3)⟩
  exact N.inj_inv.mono h1

theorem Near.mono {ρ : ℝ} (hρ : 0 < ρ) (h3 : 3 * ρ < m⁻¹) : StrictMonoOn (fun x : ℝ => (Inv' (chg R.f Q.f) x).re) (Icc (-(3 * ρ)) (3 * ρ)) := by
  have h30 : 0 < 3 * ρ := by linarith
  have hflat : ∀ x ∈ Icc (-(3 * ρ)) (3 * ρ), |x| < m⁻¹ := fun x hx => (abs_le.2 hx).trans_lt h3
  have hmem : ∀ x ∈ Icc (-(3 * ρ)) (3 * ρ), (x : ℂ) ∈ cdisk (3 * ρ) := fun x hx => N54_1Fin.real_mem_cdisk.2 (abs_le.2 hx)
  have h1 : ContinuousOn (fun x : ℝ => (Inv' (chg R.f Q.f) x).re) (Icc (-(3 * ρ)) (3 * ρ)) :=
    Complex.continuous_re.comp_continuousOn ((N.contR h3).comp Complex.continuous_ofReal.continuousOn hmem)
  have h2 : InjOn (fun x : ℝ => (Inv' (chg R.f Q.f) x).re) (Icc (-(3 * ρ)) (3 * ρ)) := fun x hx y hy he =>
    Complex.ofReal_injective (N.injR h3 (hmem x hx) (hmem y hy) (by rw [N.real_val (hflat x hx), N.real_val (hflat y hy)]; exact congrArg _ he))
  refine (h1.strictMonoOn_of_injOn_Icc' (by linarith) h2).resolve_right fun hanti => ?_
  have m0 : (0 : ℝ) ∈ Icc (-(3 * ρ)) (3 * ρ) := ⟨by linarith, h30.le⟩
  have m1 : 3 * ρ ∈ Icc (-(3 * ρ)) (3 * ρ) := ⟨by linarith, le_rfl⟩
  have h4 := hanti m0 m1 h30
  have h5 := N54_1Fin.right_ray.1 (N.sign_pres (hflat _ m1) (N54_1Fin.right_ray.2 h30))
  simp only [Complex.ofReal_zero, inv_zero, Complex.zero_re] at h4
  exact absurd h5 (not_lt.2 h4.le)

/-- **The launch of the nearby cell.** -/
theorem Near.launch (hR : Crt R u) (hQ : Crt Q u) (hw : (Q.b.innerWord K).ready) {ρ : ℝ} (hρ : 0 < ρ) (h3 : 3 * ρ < m⁻¹) :
    (mate K R Q).valid (semiNest ρ) := by
  have h30 : 0 < 3 * ρ := by linarith
  have hC : closure (onSphere (semiNest ρ).outer.inside) = IGBlueprint.pt '' cdisk (3 * ρ) := (congrArg closure (N6_3Nest.onSphere_hCap _)).trans (N6_3Nest.closure_semi h30)
  have hU : onSphere (semiNest ρ).outer.inside = IGBlueprint.pt '' halfDisk (3 * ρ) := N6_3Nest.onSphere_hCap _
  have hP : points (semiNest ρ).outer.inside = halfDisk (3 * ρ) := N54_1Fin.points_hCap _
  have hs : halfDisk (3 * ρ) ⊆ halfDisk m⁻¹ := N54_1Fin.halfDisk_mono h3.le
  obtain ⟨b1, -, -, b4, -⟩ := N.bdry
  rw [Complex.ofReal_zero] at b1 b4
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, N.mono hρ h3, fun x hx => ?_⟩
  · show IGBlueprint.pt (Inv' (chg R.f Q.f) 0) = IGBlueprint.pt 0
    rw [inv_zero]
  · rw [hC]
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousWithinAt (IGBlueprint.pt ∘ Inv' (chg R.f Q.f)) (cdisk (3 * ρ)) z :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (N.contR h3 z hz)
    have h2 : map IGBlueprint.pt (𝓝[cdisk (3 * ρ)] z) = 𝓝[IGBlueprint.pt '' cdisk (3 * ρ)] (IGBlueprint.pt z) :=
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).toIsEmbedding.map_nhdsWithin_eq _ _
    show Tendsto _ _ _
    rw [← h2, tendsto_map'_iff]
    exact h1
  · rw [hC]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨v, hv, rfl⟩ he
    exact congrArg IGBlueprint.pt (N.injR h3 hz hv (OnePoint.coe_injective he))
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, b4 (hs hz), rfl⟩
  · rw [hC]
    rintro ⟨_, ⟨z, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · rw [hP]; exact b1.mono hs
  · rw [hP]
    exact ⟨(N.lft_lift hR hQ).1.mono hs, fun z hz => (N.lft_lift hR hQ).2 z (hs hz)⟩
  · exact congrArg IGBlueprint.pt (N.real_val ((abs_le.2 hx).trans_lt h3))

/-- The data of the two inner words correspond. -/
theorem Near.ret_eq (hi : R.inherits K w u) (hi' : Q.inherits K w u) {x : ℝ} (hx : |x| < m⁻¹) (h0 : x ≠ 0) (h1 : -x⁻¹ ∉ R.b.changes)
    (h2 : (chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ)).re ∉ Q.b.changes) (hp : R.chart u (realPt (-x⁻¹)) ≠ pole) :
    (retS K R.b).value x = (retS K Q.b).value (Inv' (chg R.f Q.f) x).re := by
  obtain ⟨a1, a2, a3⟩ := N.real_eq hx h0
  have h3 := N.tail.same_val hi hi' (x := -x⁻¹) a1 h1 h2 hp
  show -R.b.value (-x⁻¹) + _ + _ * InteractingSLE.Sec7.StripSysField.liftBoundary x = -Q.b.value (-((Inv' (chg R.f Q.f) x).re)⁻¹) + _ + _ * InteractingSLE.Sec7.StripSysField.liftBoundary _
  rw [← a3, h3]
  congr 2
  unfold InteractingSLE.Sec7.StripSysField.liftBoundary
  rcases lt_or_gt_of_ne h0 with h4 | h4
  · have h5 := N54_1Fin.left_ray.1 (N.sign_pres hx (N54_1Fin.left_ray.2 h4))
    rw [ite_eq_left h4, ite_eq_left h5]
  · have h5 := N54_1Fin.right_ray.1 (N.sign_pres hx (N54_1Fin.right_ray.2 h4))
    rw [ite_eq_right h4.not_gt, ite_eq_right h5.not_gt]

/-- **The two launches match.** -/
theorem Near.matches (hK : 0 < K) (hR : Crt R u) (hQ : Crt Q u) (hi : R.inherits K w u) (hi' : Q.inherits K w u) {ρ : ℝ} (hρ : 0 < ρ) (h3 : 3 * ρ < m⁻¹) :
    (N37_3.idLaunch (R.b.innerWord K)).matchesOn (semiNest ρ) K (mate K R Q) := by
  intro x hx
  have hx' : x ∈ Ioo (-(3 * ρ)) (3 * ρ) := hx
  have hP : points (semiNest ρ).outer.inside = halfDisk (3 * ρ) := N54_1Fin.points_hCap _
  have hs : halfDisk (3 * ρ) ⊆ halfDisk m⁻¹ := N54_1Fin.halfDisk_mono h3.le
  have hsm : ∀ z ∈ Ioo (-(3 * ρ)) (3 * ρ), |z| < m⁻¹ := fun z hz => (abs_lt.2 hz).trans h3
  have hm := (N.mono hρ h3).mono Ioo_subset_Icc_self
  have hc : ContinuousOn (fun x : ℝ => (Inv' (chg R.f Q.f) x).re) (Ioo (-(3 * ρ)) (3 * ρ)) :=
    Complex.continuous_re.comp_continuousOn ((N.contR h3).comp Complex.continuous_ofReal.continuousOn
      fun x hx => N54_1Fin.real_mem_cdisk.2 (abs_le.2 (Ioo_subset_Icc_self hx)))
  have hinv : Function.Injective fun x : ℝ => -x⁻¹ := fun a b e => inv_injective (neg_injective e)
  have hFin : ({0} ∪ {x : ℝ | -x⁻¹ ∈ R.b.changes} ∪ {x : ℝ | x ∈ Ioo (-(3 * ρ)) (3 * ρ) ∧ x ≠ 0 ∧ (chg R.f Q.f ((-x⁻¹ : ℝ) : ℂ)).re ∈ Q.b.changes} ∪
      {x : ℝ | R.chart u (realPt (-x⁻¹)) = pole}).Finite := by
    refine (((finite_singleton 0).union ((R.b.changes.finite_toSet).preimage hinv.injOn)).union ?_).union (Set.Subsingleton.finite ?_)
    · refine Set.Finite.of_finite_image (f := fun x : ℝ => -((Inv' (chg R.f Q.f) x).re)⁻¹) (Q.b.changes.finite_toSet.subset ?_) ?_
      · rintro _ ⟨z, ⟨h1, h2, h4⟩, rfl⟩
        show -((Inv' (chg R.f Q.f) z).re)⁻¹ ∈ _
        rw [← (N.real_eq (hsm z h1) h2).2.2]; exact h4
      · exact fun a ha b hb e => hm.injOn ha.1 hb.1 (hinv e)
    · intro a ha b hb
      have h1 := N.tail.inj (N47_2FinLaw.pt_cl (subset_closure_real (-a⁻¹))) (N47_2FinLaw.pt_cl (subset_closure_real (-b⁻¹))) (Eq.trans (show _ = pole from ha) (Eq.symm hb))
      exact hinv (Complex.ofReal_injective (OnePoint.coe_injective h1))
  have key := words_match hK hi.1 hi'.1 hm hc (by simp only [Complex.ofReal_zero, inv_zero, Complex.zero_re]) hFin (fun z hz hz' => by
    simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, not_or, not_and] at hz'
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h4⟩ := hz'
    exact N.ret_eq hi hi' (hsm z hz) h0 h1 (h2 hz h0) h4) hx'
  refine ⟨key.1, ⟨0, tendsto_const_nhds, ?_⟩, key.2⟩
  rw [hP]
  exact (N.lft_lim hR hQ ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).mono_left (nhdsWithin_mono _ hs)
where
  subset_closure_real (x : ℝ) : (x : ℂ) ∈ closure H := clH.2 (Complex.ofReal_im x).symm.le

end IGBlueprint.Lib.N47_4Fin
