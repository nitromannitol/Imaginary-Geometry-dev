import IGBlueprint.Lib.N72_6FinHlrWlk
import IGBlueprint.Lib.N77_3FinFirstAcc
import IGBlueprint.Lib.N27_3FinFam

/-!
# Node 72.8, `RunUniq`: no extra turn between a walk and its image

The chart `f` may be wild at the real points of the walk (nothing is assumed of its boundary values there). `turn_ext`: still, the argument of the difference quotients of `f` extends
to the pairs of boundary points with different finite images. `clock_strict`: `f` is not constant on a real interval, so the clock is strictly increasing. `walk_turn`: hence along the
whole piece the secants of the image are those of the walk plus the turn of `f`, without extra turns when the pair is calibrated.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Run

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_6Fin.Car (pl int_zero)
open IGBlueprint.Lib.N27_4Fin (quot quot_cont argOf_rot)
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated)
open IGBlueprint.Lib.N57_2Fin (Arc0)

variable {f : SphereMap} {F : ℂ → ℂ} {K : Set ℂ} {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {R B : Curve} {α β : ℝ → ℝ → ℝ} {q w l r : ℝ} {κ : ℝ → ℝ}

/-- The pairs of different points of the half-plane. -/
def Off : Set (ℂ × ℂ) := {p | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2}

/-- The pairs of points with different images. -/
def Dif (F : ℂ → ℂ) (K : Set ℂ) : Set (ℂ × ℂ) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ F p.1 ≠ F p.2}

theorem dif_ne {p : ℂ × ℂ} (hp : p ∈ Dif F K) : p.1 ≠ p.2 := fun e => hp.2.2 (by rw [e])

theorem dif_cl (hK : K ⊆ closure H) : Dif F K ⊆ closure Off := fun p hp => by
  have h1 : p ∈ closure (H ×ˢ H) := by rw [closure_prod_eq]; exact ⟨hK hp.1, hK hp.2.1⟩
  have h2 : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  refine closure_mono ?_ (h2.inter_closure ⟨dif_ne hp, h1⟩)
  exact fun p hp => ⟨hp.2.1, hp.2.2, hp.1⟩

/-- **The turn of a chart extends to the pairs of boundary points** with different images. -/
theorem turn_ext (hc : ContinuousOn F K) (hHK : H ⊆ K) (hK : K ⊆ closure H) (hT : PairLift H F T) : ∃ S : ℂ × ℂ → ℝ, ContinuousOn S (Dif F K) ∧
    (∀ p ∈ Dif F K, ArgOf (S p) (quot F p.1 p.2)) ∧ (∀ z ∈ H, ∀ w ∈ H, z ≠ w → S (z, w) = T z w) ∧
    ∀ p ∈ Dif F K, Tendsto (Function.uncurry T) (𝓝[Off] p) (𝓝 (S p)) := by
  have hOK : Off ⊆ {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} := fun p hp => ⟨hHK hp.1, hHK hp.2.1, hp.2.2⟩
  have key : ∀ p ∈ Dif F K, ∃ y, Tendsto (Function.uncurry T) (𝓝[Off] p) (𝓝 y) ∧ ArgOf y (quot F p.1 p.2) := fun p hp => by
    have hne := dif_ne hp
    have hq0 : quot F p.1 p.2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hp.2.2.symm) (sub_ne_zero.2 hne.symm)
    set b := (quot F p.1 p.2).arg with hb
    have h1 : Tendsto (fun p : ℂ × ℂ => cis (-b) * quot F p.1 p.2) (𝓝[Off] p) (𝓝 (cis (-b) * quot F p.1 p.2)) :=
      ((quot_cont hc p ⟨hp.1, hp.2.1, hne⟩).mono hOK).const_mul _
    have h2 : cis (-b) * quot F p.1 p.2 = (‖quot F p.1 p.2‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (quot F p.1 p.2)]
      rw [mul_left_comm, cis, ← hb, ← Complex.exp_add]
      simp
    have hs : ∀ {y : ℂ}, 0 < y.re → y ∈ Complex.slitPlane := fun h => Or.inl h
    have h3 : 0 < (cis (-b) * quot F p.1 p.2).re := by rw [h2, Complex.ofReal_re]; exact norm_pos_iff.2 hq0
    have h4 : {y : ℂ | 0 < y.re} ∈ 𝓝 (cis (-b) * quot F p.1 p.2) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h3
    have h5 : ∀ᶠ p' in 𝓝[Off] p, 0 < (cis (-b) * quot F p'.1 p'.2).re := h1.eventually h4
    have h6 : ∀ᶠ p' : ℂ × ℂ in 𝓝 p, p'.1 ≠ p'.2 := (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 h5).and h6)
    set S := ball p ε ∩ H ×ˢ H with hS
    have hSO : ∀ p' ∈ S, p' ∈ Off := fun p' h => ⟨h.2.1, h.2.2, (h7 p' h.1).2⟩
    have hSc : Convex ℝ S := (convex_ball _ _).inter (N27_1Fin.convex_H.prod N27_1Fin.convex_H)
    obtain ⟨j, hj⟩ := N29_7Fin.arg_const hSc.isPreconnected (x := Function.uncurry T) (y := fun p' => b + (cis (-b) * quot F p'.1 p'.2).arg) (z := fun p' => quot F p'.1 p'.2)
      (hT.1.mono hSO) (fun p' h => by
        have h8 : ContinuousWithinAt (fun p : ℂ × ℂ => cis (-b) * quot F p.1 p.2) S p' :=
          ((quot_cont hc p' (hOK (hSO p' h))).mono fun x hx => hOK (hSO x hx)).const_mul _
        exact continuousWithinAt_const.add (ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun p : ℂ × ℂ => cis (-b) * quot F p.1 p.2)
          (Complex.continuousAt_arg (hs ((h7 p' h.1).1 (hSO p' h)))) h8))
      (fun p' h => (hT.2 _ h.2.1 _ h.2.2 (hSO p' h).2.2).1) fun p' h => argOf_rot fun e => by
        have := (h7 p' h.1).1 (hSO p' h); rw [e, mul_zero] at this; exact lt_irrefl _ this
    refine ⟨b + (cis (-b) * quot F p.1 p.2).arg + j * (2 * π), ?_, N27_3Fin.argOf_add_turn (argOf_rot hq0) j⟩
    refine (((((Complex.continuousAt_arg (hs h3)).tendsto.comp h1).const_add b).add_const (j * (2 * π)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hε)] with p' h8 h9
    exact (hj p' ⟨h9, h8.1, h8.2.1⟩).symm
  have hcl := dif_cl (F := F) hK
  have hex : ∀ p ∈ Dif F K, Tendsto (Function.uncurry T) (𝓝[Off] p) (𝓝 (extendFrom Off (Function.uncurry T) p)) := fun p hp =>
    tendsto_extendFrom ((key p hp).imp fun _ h => h.1)
  refine ⟨extendFrom Off (Function.uncurry T), continuousOn_extendFrom hcl fun p hp => (key p hp).imp fun _ h => h.1, fun p hp => ?_, fun z hz w hw hzw => ?_, hex⟩
  · obtain ⟨y, h1, h2⟩ := key p hp
    rw [extendFrom_eq (hcl hp) h1]; exact h2
  · have h1 : ((z, w) : ℂ × ℂ) ∈ Off := ⟨hz, hw, hzw⟩
    exact extendFrom_eq (subset_closure h1) (hT.1 _ h1)

/-- **The turn near a point at which the argument of the derivative is known.** -/
theorem turn_near (hd : DifferentiableOn ℂ F H) (hT : PairLift H F T) (hdg : ∀ u ∈ H, Tendsto (T u) (𝓝[≠] u) (𝓝 (a u))) (ha : Lift H F a) {z₀ : ℂ} {δ A : ℝ}
    (h : ∀ z ∈ H, ‖z - z₀‖ < δ → |A - a z| < 1) : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → ‖z - z₀‖ < δ → ‖w - z₀‖ < δ → |T z w - A| ≤ π := by
  intro z hz w hw hzw hz' hw'
  set O := ball z₀ δ ∩ H with hO
  have hb : ∀ {y : ℂ}, ‖y - z₀‖ < δ → y ∈ ball z₀ δ := fun h => by rwa [mem_ball, dist_eq_norm]
  have hzO : z ∈ O := ⟨hb hz', hz⟩
  have hwO : w ∈ O := ⟨hb hw', hw⟩
  have h1 : ∀ y ∈ O, |A - a y| < 1 := fun y hy => h y hy.2 (by rw [← dist_eq_norm]; exact hy.1)
  have h2 : ∀ y ∈ O, 0 < (cis (-A) * deriv F y).re := fun y hy => by
    obtain ⟨h3, h4⟩ := ha.2 y hy.2
    have h5 : cis (-A) * deriv F y = (‖deriv F y‖ : ℂ) * Complex.exp (((a y - A : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [h4]
      rw [mul_left_comm, cis, cis, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h5, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have h6 := abs_lt.1 (h1 y hy)
    exact mul_pos (norm_pos_iff.2 h3) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  have hOH : O ⊆ H := inter_subset_right
  obtain ⟨c, c1, c2⟩ := N27_4Fin.local_diag (isOpen_ball.inter N59_2Fin.isOpen_uh) ((convex_ball _ _).inter N27_1Fin.convex_H) ⟨z, hzO⟩ (hd.mono hOH) h2 (N27_4Fin.PairLift.mono' hT hOH)
    (α := fun y => A + (cis (-A) * deriv F y).arg) fun _ _ => rfl
  have h3 : a z = A + (cis (-A) * deriv F z).arg + c := tendsto_nhds_unique (hdg z hz) (c2 z hzO)
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (ha.2 z hz) (argOf_rot (β := A) (ha.2 z hz).1)
  have hj' : c = j * (2 * π) := by have : fullTurn = 2 * π := rfl; rw [← this]; linarith
  have h4 := abs_lt.1 (h1 z hzO)
  have h5 := Complex.neg_pi_lt_arg (cis (-A) * deriv F z)
  have h6 := Complex.arg_le_pi (cis (-A) * deriv F z)
  have hj0 : j = 0 := by
    by_contra hn
    have h7 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h8 : |c| < 1 + π := by rw [abs_lt]; constructor <;> linarith
    rw [hj', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h8
    nlinarith [Real.pi_gt_three]
  have hc0 : c = 0 := by rw [hj', hj0]; simp
  rw [c1 z hzO w hwO hzw, hc0, show ∀ x : ℝ, A + x + 0 - A = x from fun x => by ring]
  exact Complex.abs_arg_le_pi _

/-- **The clock is strictly increasing**: the chart is not constant on a real interval. -/
theorem clock_strict (hf : Sem f) (hR : R.Simple) (hcl : R.trace ⊆ closure half) (hq : 0 ≤ q) (hw : w ≤ 1) (hne : ∀ v ∈ Ioo q w, R.run v ≠ pole)
    (hm : MonotoneOn κ (Icc q w)) (hrun : ∀ v ∈ Icc q w, B.run (κ v) = f (R.run v)) : StrictMonoOn κ (Icc q w) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hm hx hy hxy.le) fun e => ?_
  have hin : ∀ v ∈ Icc x y, v ∈ Icc q w := fun v hv => ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
  have h01 : ∀ v ∈ Icc x y, v ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨hq.trans (hin v hv).1, (hin v hv).2.trans hw⟩
  have hc : ∀ v ∈ Icc x y, f (R.run v) = B.run (κ x) := fun v hv => by
    rw [← hrun v (hin v hv), le_antisymm (e ▸ hm (hin v hv) hy hv.2) (hm hx (hin v hv) hv.1)]
  have hcont := N17_2Window.continuous_run R
  have hreal : ∀ v ∈ Ioo x y, R.run v = realPt (pl R v).re := fun v hv => by
    rcases N7_3Fin.closed_cases (hcl ⟨v, h01 v (Ioo_subset_Icc_self hv), rfl⟩) with h | h | ⟨t, h⟩
    · exfalso
      have h1 : ∀ᶠ o in 𝓝 v, R.run o ∈ half := hcont.continuousAt.eventually (N1_1.isOpen_half.mem_nhds h)
      obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (Ioo_mem_nhds hv.1 hv.2))
      obtain ⟨h3, h4⟩ := h2 (v + δ / 2) (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      have h5 := hR (h01 _ (Ioo_subset_Icc_self h4)) (h01 v (Ioo_subset_Icc_self hv))
        (hf.injh h3 h ((hc _ (Ioo_subset_Icc_self h4)).trans (hc v (Ioo_subset_Icc_self hv)).symm))
      linarith
    · exact absurd h (hne v ⟨hx.1.trans_lt hv.1, hv.2.trans_le hy.2⟩)
    · have h1 : pl R v = (t : ℂ) := by show value (R.run v) = _; rw [h]; rfl
      rw [h1, Complex.ofReal_re]; exact h
  obtain ⟨m₁, p1, p2⟩ := exists_between hxy
  obtain ⟨m₂, p3, p4⟩ := exists_between p2
  have hsub : uIcc m₁ m₂ ⊆ Ioo x y := by rw [uIcc_of_le p3.le]; exact fun v hv => ⟨p1.trans_le hv.1, hv.2.trans_lt p4⟩
  have hg : ContinuousOn (fun v => (pl R v).re) (uIcc m₁ m₂) := fun v hv => by
    have hv' := hsub hv
    exact (Complex.continuous_re.continuousAt.comp ((N59_2Fin.continuousAt_value' (hne v ⟨hx.1.trans_lt hv'.1, hv'.2.trans_le hy.2⟩)).comp hcont.continuousAt)).continuousWithinAt
  have hivt := intermediate_value_uIcc hg
  have hr12 : (pl R m₁).re ≠ (pl R m₂).re := fun h => by
    have i1 : m₁ ∈ Ioo x y := ⟨p1, p2⟩
    have i2 : m₂ ∈ Ioo x y := ⟨p1.trans p3, p4⟩
    exact p3.ne (hR (h01 _ (Ioo_subset_Icc_self i1)) (h01 _ (Ioo_subset_Icc_self i2)) ((hreal _ i1).trans ((congrArg realPt h).trans (hreal _ i2).symm)))
  refine N77_3Fin.Sup.not_const hf (min_lt_max.2 hr12) (B.run (κ x)) fun t ht => ?_
  obtain ⟨v, hv, e'⟩ := hivt (Ioo_subset_Icc_self ht)
  have e'' : (pl R v).re = t := e'
  rw [← e'', ← hreal v (hsub hv)]
  exact hc v (Ioo_subset_Icc_self (hsub hv))

/-- The facts on a chart used below. -/
theorem sem_of {U : Region} (hf : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) : Sem f :=
  ⟨hf.1.2, hf.1.1.2.2.1.injOn, fun _ hz => hU (hf.1.1.2.2.1.mapsTo hz), (N72_6Fin.Car.chart_facts hf hU).2.1⟩

/-- The points of the closed half-plane with a finite image. -/
def Cl (f : SphereMap) : Set ℂ := {z | 0 ≤ z.im ∧ f (pt z) ≠ pole}

theorem cl_cont (hf : Sem f) : ContinuousOn (localCoord f) (Cl f) := fun z hz => by
  have h1 : ContinuousWithinAt (fun z => f (pt z)) (Cl f) z :=
    (hf.cont (pt z) (N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hz.1))).comp OnePoint.continuous_coe.continuousWithinAt fun _ hw => N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hw.1)
  exact (N59_2Fin.continuousAt_value' hz.2).comp_continuousWithinAt (f := fun z => f (pt z)) h1

/-- **The secants of the image of a walk**, without extra turns. -/
theorem walk_turn (hf : Sem f) (ha : Lift H (localCoord f) a) (hR : R.Simple) (h0 : R.run 0 = pt 0) (hcl : R.trace ⊆ closure half) (hB : Arc0 B)
    (hq : 0 ≤ q) (hqw : q ≤ w) (hw : w ≤ 1) (hl : 0 < l) (hlr : l < r) (hr : r < 1) (e : (R.part q w).map f = B.part l r)
    (hα : SecantLift B α) (hcal : Calibrated f a B R (Ioo l r) (Ioo q w)) :
    ∃ β κ T, SecantLift R β ∧ ContinuousOn κ (Icc q w) ∧ StrictMonoOn κ (Icc q w) ∧ κ q = l ∧ κ w = r ∧ (∀ v ∈ Icc q w, B.run (κ v) = f (R.run v)) ∧
      PairLift H (localCoord f) T ∧ (∀ u ∈ H, Tendsto (T u) (𝓝[≠] u) (𝓝 (a u))) ∧
      ∀ o ∈ Ioo q w, ∀ o' ∈ Ioo o w, pl R o ∈ H → pl R o' ∈ H → α (κ o) (κ o') = β o o' + T (pl R o) (pl R o') := by
  obtain ⟨α', β, hα', hβ, t₀, ht₀, v₀, hv₀, e₀, hc₀⟩ := hcal
  have ht := N15_1.trace_part R hq hqw hw
  have hin : ∀ v ∈ Icc q w, v ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨hq.trans hv.1, hv.2.trans hw⟩
  have hfc : ContinuousOn f (R.part q w).trace := hf.cont.mono (by rw [ht]; rintro _ ⟨v, hv, rfl⟩; exact hcl ⟨v, hin v hv, rfl⟩)
  obtain ⟨hlt, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock hR hB.simple hq hqw hw hl.le hlr hr.le hfc e
  have hne : ∀ v ∈ Ioo q w, R.run v ≠ pole := fun v hv => N72_6Fin.Car.run_ne hβ h0 ⟨hq.trans_lt hv.1, hv.2.trans_le hw⟩
  have hs := clock_strict hf hR hcl hq hw hne k2 k5
  have hmem : MapsTo κ (Icc q w) (Ioo 0 1) := fun v hv =>
    ⟨hl.trans_le (k3 ▸ k2 (left_mem_Icc.2 hqw) hv hv.1), (k4 ▸ k2 hv (right_mem_Icc.2 hqw) hv.2 : κ v ≤ r).trans_lt hr⟩
  obtain ⟨T, hT, hdg⟩ := N27_3Fin.exists_turn hf.diff (fun z hz z' hz' h => OnePoint.coe_injective (hf.injh ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    ((hf.pt_eq hz).trans ((congrArg pt h).trans (hf.pt_eq hz').symm)))) ha
  have hHK : H ⊆ Cl f := fun z hz => ⟨le_of_lt hz, by rw [hf.pt_eq hz]; exact OnePoint.coe_ne_infty _⟩
  obtain ⟨S, s1, s2, s3, s4⟩ := turn_ext (cl_cont hf) hHK (fun _ hz => N47_2FinLaw.cl_iff.2 hz.1) hT
  -- the walk in the plane
  have hI : ∀ v ∈ Ioo q w, v ∈ Icc q w := fun v hv => Ioo_subset_Icc_self hv
  have hval : ∀ v ∈ Ioo q w, pt (pl R v) = R.run v := fun v hv => N57_2Fin.pt_value (hne v hv)
  have hfin : ∀ v ∈ Ioo q w, f (R.run v) ≠ pole := fun v hv => by rw [← k5 v (hI v hv)]; exact hB.fin _ (Ioo_subset_Ico_self (hmem (hI v hv)))
  have hKm : ∀ v ∈ Ioo q w, pl R v ∈ Cl f := fun v hv =>
    ⟨N72_6Fin.Car.im_cl (by rw [hval v hv]; exact hcl ⟨v, hin v (hI v hv), rfl⟩), by rw [hval v hv]; exact hfin v hv⟩
  have hco : ∀ v ∈ Ioo q w, localCoord f (pl R v) = pl B (κ v) := fun v hv => by
    show value (f (pt (pl R v))) = value (B.run (κ v)); rw [hval v hv, k5 v (hI v hv)]
  have hRc : ContinuousOn (pl R) (Ioo q w) := fun v hv =>
    ((N59_2Fin.continuousAt_value' (hne v hv)).comp (N17_2Window.continuous_run R).continuousAt).continuousWithinAt
  set D : Set (ℝ × ℝ) := {o | o.1 ∈ Ioo q w ∧ o.2 ∈ Ioo q w ∧ o.1 < o.2} with hD
  have hDc : Convex ℝ D := by
    have h1 : Convex ℝ {o : ℝ × ℝ | o.1 < o.2} := by
      have : {o : ℝ × ℝ | o.1 < o.2} = (fun o : ℝ × ℝ => o.2 - o.1) ⁻¹' Ioi 0 := by ext o; simp
      rw [this]
      exact (convex_Ioi 0).is_linear_preimage ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    have h2 : D = (Ioo q w ×ˢ Ioo q w) ∩ {o : ℝ × ℝ | o.1 < o.2} := by ext o; simp [hD, and_assoc]
    rw [h2]; exact ((convex_Ioo q w).prod (convex_Ioo q w)).inter h1
  have hDif : MapsTo (fun o : ℝ × ℝ => (pl R o.1, pl R o.2)) D (Dif (localCoord f) (Cl f)) := fun o ho => by
    refine ⟨hKm _ ho.1, hKm _ ho.2.1, ?_⟩
    dsimp only
    rw [hco _ ho.1, hco _ ho.2.1]
    exact fun h => (hs (hI _ ho.1) (hI _ ho.2.1) ho.2.2).ne (N72_6Fin.Car.arc_inj hB (Ioo_subset_Ico_self (hmem (hI _ ho.1))) (Ioo_subset_Ico_self (hmem (hI _ ho.2.1))) h)
  have h01 : ∀ o ∈ D, o ∈ secantDomain (Ico (0 : ℝ) 1) := fun o ho =>
    ⟨⟨(hin _ (hI _ ho.1)).1, ho.1.2.trans_le hw⟩, ⟨(hin _ (hI _ ho.2.1)).1, ho.2.1.2.trans_le hw⟩, ho.2.2⟩
  have hκD : ∀ o ∈ D, (κ o.1, κ o.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun o ho =>
    ⟨Ioo_subset_Ico_self (hmem (hI _ ho.1)), Ioo_subset_Ico_self (hmem (hI _ ho.2.1)), hs (hI _ ho.1) (hI _ ho.2.1) ho.2.2⟩
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const hDc.isPreconnected (x := fun o => α (κ o.1) (κ o.2)) (y := fun o => β o.1 o.2 + S (pl R o.1, pl R o.2))
    (z := fun o => pl B (κ o.2) - pl B (κ o.1))
    (hα.1.1.comp (f := fun o : ℝ × ℝ => (κ o.1, κ o.2)) ((k1.comp continuousOn_fst fun o ho => hI _ ho.1).prodMk (k1.comp continuousOn_snd fun o ho => hI _ ho.2.1)) hκD)
    ((hβ.1.1.mono h01).add (s1.comp ((hRc.comp continuousOn_fst fun o ho => ho.1).prodMk (hRc.comp continuousOn_snd fun o ho => ho.2.1)) hDif))
    (fun o ho => hα.1.2 _ (hκD o ho)) fun o ho => by
      have h1 := N27_3Fin.argOf_mul (hβ.1.2 _ (h01 o ho)) (s2 _ (hDif ho))
      have h2 : pl R o.2 - pl R o.1 ≠ 0 := (hβ.1.2 _ (h01 o ho)).1
      dsimp only [quot] at h1
      rw [mul_div_cancel₀ _ h2, hco _ ho.1, hco _ ho.2.1] at h1
      exact h1
  -- the calibration
  have hj0 : j = 0 := by
    obtain ⟨δ, hδ, h1⟩ := hc₀ 1 one_pos
    have h3 : κ v₀ = t₀ := hB.simple (Ioo_subset_Icc_self (hmem (hI _ hv₀))) ⟨(hl.trans ht₀.1).le, (ht₀.2.trans hr).le⟩ ((k5 v₀ (hI _ hv₀)).trans e₀)
    have c1 : ContinuousAt κ v₀ := k1.continuousAt (Icc_mem_nhds hv₀.1 hv₀.2)
    have c2 : ContinuousAt (pl R) v₀ := hRc.continuousAt (Ioo_mem_nhds hv₀.1 hv₀.2)
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((c1.eventually (gt_mem_nhds (show κ v₀ < t₀ + δ by linarith))).and
      ((c2.eventually (ball_mem_nhds _ hδ)).and ((show ∀ᶠ v in 𝓝 v₀, v ∈ Ioo q w from Ioo_mem_nhds hv₀.1 hv₀.2).and (gt_mem_nhds (show v₀ < v₀ + δ by linarith)))))
    obtain ⟨p1, p2, p3, p4⟩ := h2 (v₀ + η / 2) (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; exact half_lt_self hη)
    set o' := v₀ + η / 2 with ho'
    have hvo : v₀ < o' := by linarith
    have hoD : (v₀, o') ∈ D := ⟨hv₀, p3, hvo⟩
    have hAα : α (κ v₀) (κ o') = α' (κ v₀) (κ o') :=
      N72_6Fin.Hlr.sec_uniq hB hα hα' (hmem (hI _ hv₀)).1.le (hs (hI _ hv₀) (hI _ p3) hvo) (hmem (hI _ p3)).2
    have hA : ∀ z ∈ H, ‖z - pl R v₀‖ < δ → |(α (κ v₀) (κ o') - β v₀ o') - a z| < 1 := fun z hz hzd => by
      rw [hAα, h3]
      exact h1 t₀ ⟨by linarith, by linarith⟩ (κ o') ⟨by rw [← h3]; exact hs (hI _ hv₀) (hI _ p3) hvo, p1⟩ v₀ ⟨by linarith, by linarith⟩ o' ⟨hvo, p4⟩ e₀ (k5 _ (hI _ p3)).symm z hz hzd
    have hn := turn_near hf.diff hT hdg ha hA
    have h5 := s4 _ (hDif hoD)
    have h6 : (𝓝[Off] ((pl R v₀, pl R o') : ℂ × ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dif_cl (fun _ hz => N47_2FinLaw.cl_iff.2 hz.1) (hDif hoD))
    have h7 : ∀ᶠ p in 𝓝[Off] ((pl R v₀, pl R o') : ℂ × ℂ), |Function.uncurry T p - (α (κ v₀) (κ o') - β v₀ o')| ≤ π := by
      have h8 : ball (pl R v₀) δ ×ˢ ball (pl R v₀) δ ∈ 𝓝 ((pl R v₀, pl R o') : ℂ × ℂ) := (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hδ, p2⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h8] with p h9 h10
      exact hn _ h9.1 _ h9.2.1 h9.2.2 (by rw [← dist_eq_norm]; exact h10.1) (by rw [← dist_eq_norm]; exact h10.2)
    have h9 := le_of_tendsto ((h5.sub_const _).abs) h7
    have h10 := hj _ hoD
    dsimp only at h9 h10
    refine int_zero ?_
    rw [show (j : ℝ) * (2 * π) = -(S (pl R v₀, pl R o') - (α (κ v₀) (κ o') - β v₀ o')) by linarith, abs_neg]
    linarith [Real.pi_lt_d2]
  refine ⟨β, κ, T, hβ, k1, hs, k3, k4, k5, hT, hdg, fun o ho o' ho' hz hz' => ?_⟩
  have hoD : (o, o') ∈ D := ⟨ho, ⟨ho.1.trans ho'.1, ho'.2⟩, ho'.1⟩
  have h1 := hj _ hoD
  dsimp only at h1
  rw [h1, hj0, s3 _ hz _ hz' (dif_ne (hDif hoD))]
  simp

end IGBlueprint.Lib.N72_8Fin.Run
