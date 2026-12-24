import IGBlueprint.Lib.N11_4TgkSep

/-!
# Node 11.4, `LaneOrder`: a crosscut with a connected set separates

`f` is a chart of `U ⊆ half`.
* `theta`: `C` is a closed connected set off `U` which contains `f x`, `f x'`, `x < x'`; `M` is a compact connected set in `H ∪ {x, x'}` which contains `x` and `x'`.
  Then `C ∪ f '' M` separates the values of `f` near a real point between `x` and `x'` from the values far away. Proof: otherwise the quotient of two linear factors
  has a logarithm on `C ∪ f '' M` (`sep_log`), and always on the complement of `U`; both differ by a constant on `C`, hence `(z - P₀) / (z - Q₀)` has a logarithm on
  `M ∪ [x, x']` (`pull_log`), against Eilenberg's criterion.
* `twice`: if `f` has the same value `p` at `x₁ < x₃`, a connected set off `U` which contains `f x₂`, `x₁ < x₂ < x₃`, and `f pole`, contains `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Tgk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open QuantumZipper.CA.Topo

variable {f : SphereMap} {U : Region}

/-- **A crosscut with a connected set separates.** -/
theorem theta (hf : Extended f half U) (hU : U ⊆ half) {x z₀ x' : ℝ} (h1 : x < z₀) (h2 : z₀ < x') {M : Set ℂ} (Mc : IsCompact M) (Mp : IsPreconnected M)
    (MH : ∀ w ∈ M, w = x ∨ w = x' ∨ w ∈ H) (xM : (x : ℂ) ∈ M) (xM' : (x' : ℂ) ∈ M) {C : Set Sph} (Cc : IsClosed C) (Cp : IsPreconnected C)
    (CU : Disjoint C U) (hx : f (realPt x) ∈ C) (hx' : f (realPt x') ∈ C) :
    ∃ ρ > 0, ∃ R : ℝ, ∀ P ∈ ball (z₀ : ℂ) ρ, P ∈ H → ∀ Q ∈ H, R < ‖Q‖ → Q ∉ M → ∀ S : Set Sph, IsOpen S → IsPreconnected S →
      Disjoint S (C ∪ (fun z : ℂ => f (pt z)) '' M) → f (pt P) ∈ S → f (pt Q) ∉ S := by
  classical
  obtain ⟨ρ, hρ, R, hc⟩ := cell h1 h2 Mc Mp MH xM xM'
  refine ⟨ρ, hρ, R, fun P hP hPH Q hQH hQR hQM S So Sp Sd hPS hQS => ?_⟩
  obtain ⟨hPM, hV⟩ := hc P hP hPH
  set J : Set ℂ := Complex.ofReal '' Icc x x' with hJ
  have Jc : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have offJ : ∀ w ∈ H, w ∉ J := by
    rintro w hw ⟨t, -, rfl⟩; exact absurd (show (0 : ℝ) < (t : ℂ).im from hw) (by simp)
  have MHc : M ⊆ Hc := fun w hw => by
    rcases MH w hw with rfl | rfl | k
    · exact show (0 : ℝ) ≤ (x : ℂ).im by simp
    · exact show (0 : ℝ) ≤ (x' : ℂ).im by simp
    · exact H_sub k
  have JHc : J ⊆ Hc := by rintro _ ⟨t, -, rfl⟩; exact show (0 : ℝ) ≤ (t : ℂ).im by simp
  have hPV : P ∈ closure (connectedComponentIn (M ∪ J)ᶜ P) := subset_closure (mem_connectedComponentIn fun k => k.elim hPM (offJ P hPH))
  have hQV : Q ∉ closure (connectedComponentIn (M ∪ J)ᶜ P) := fun k => absurd (hV Q k) (not_le.2 hQR)
  have hne : P ≠ Q := fun e => hQV (e ▸ hPV)
  obtain ⟨c1, -, -⟩ := coord hf hU
  obtain ⟨e, ec, ee⟩ := pull_log hf hU hPH hQH hne
  have fc := chart_cont hf
  have Kc : IsClosed (C ∪ (fun z : ℂ => f (pt z)) '' M) := Cc.union (Mc.image_of_continuousOn (fc.mono MHc)).isClosed
  obtain ⟨l, lc, le⟩ := sep_log Kc So Sp Sd (c1 P hPH ▸ hPS) (c1 Q hQH ▸ hQS)
  obtain ⟨m, mc, me⟩ := sep_log (X := Uᶜ) hf.1.2.1.1.isClosed_compl hf.1.2.1.1 hf.1.2.1.2.isPreconnected disjoint_compl_right
    (c1 P hPH ▸ mem_reg hf hPH) (c1 Q hQH ▸ mem_reg hf hQH)
  have CU' : C ⊆ Uᶜ := fun w hw k => disjoint_left.1 CU hw k
  have hconst := log_const' Cp (lc.mono subset_union_left) (mc.mono CU') (fun w hw => (le w (Or.inl hw)).trans (me w (CU' hw)).symm) hx hx'
  set k := l (f (realPt x)) - m (f (realPt x)) with hk
  have hk1 : Complex.exp k = 1 := by
    rw [hk, Complex.exp_sub, le _ (Or.inl hx), me _ (CU' hx), div_self]
    rw [← me _ (CU' hx)]; exact Complex.exp_ne_zero _
  let A : ℂ → ℂ := fun z => l (f (pt z)) - k - e z
  let B : ℂ → ℂ := fun z => m (f (pt z)) - e z
  have JU : ∀ z ∈ J, f (pt z) ∈ Uᶜ := fun z hz => line_off hf (JHc hz) fun h => offJ z h hz
  have Ac : ContinuousOn A M := ((lc.comp (fc.mono MHc) fun z hz => Or.inr ⟨z, hz, rfl⟩).sub continuousOn_const).sub (ec.mono MHc)
  have Bc : ContinuousOn B J := (mc.comp (fc.mono JHc) JU).sub (ec.mono JHc)
  have AB : ∀ z ∈ J, z ∈ M → A z = B z := fun z hz hzM => by
    have h3 : l (f (pt z)) - m (f (pt z)) = k := by
      rcases MH z hzM with rfl | rfl | h
      · rfl
      · exact hconst.symm
      · exact absurd hz (offJ z h)
    show l (f (pt z)) - k - e z = m (f (pt z)) - e z
    linear_combination h3
  let L : ℂ → ℂ := fun z => if z ∈ M then A z else B z
  have LM : EqOn L A M := fun z hz => ite_eq_left hz
  have LJ : EqOn L B J := fun z hz => by
    by_cases h : z ∈ M
    · exact (LM h).trans (AB z hz h)
    · exact ite_eq_right h
  have Lc : ContinuousOn L (M ∪ J) := (Ac.congr LM).union_of_isClosed (Bc.congr LJ) Mc.isClosed Jc.isClosed
  have Lz : ∀ z ∈ M ∪ J, Complex.exp (L z) = (z - P) ^ 1 * (z - Q)⁻¹ := fun z hz => by
    have zP : z ≠ P := fun k => hz.elim (fun h => hPM (k ▸ h)) fun h => offJ P hPH (k ▸ h)
    have zQ : z ≠ Q := fun k => hz.elim (fun h => hQM (k ▸ h)) fun h => offJ Q hQH (k ▸ h)
    have zH : z ∈ Hc := hz.elim (fun h => MHc h) fun h => JHc h
    have h3 : ∀ v : ℂ, Complex.exp v = rat (localCoord f P) (localCoord f Q) (f (pt z)) → Complex.exp (v - e z) = (z - P) ^ 1 * (z - Q)⁻¹ := fun v hv => by
      rw [Complex.exp_sub, hv, ee z zH zP zQ, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), pow_one, div_eq_mul_inv]
    by_cases hzM : z ∈ M
    · rw [LM hzM]
      refine h3 _ ?_
      rw [Complex.exp_sub, hk1, div_one]; exact le _ (Or.inr ⟨z, hzM, rfl⟩)
    · have hzJ := hz.resolve_left hzM
      rw [LJ hzJ]; exact h3 _ (me _ (JU z hzJ))
  refine N51_3Fin.no_log (J := M ∪ J) (a := P) (q := fun z => (z - Q)⁻¹) one_ne_zero (Mc.union Jc).isClosed (fun k => k.elim hPM (offJ P hPH))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw => mem_closedBall_zero_iff.2 (hV w (subset_closure hw)))
    (fun z hz => ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 fun k : z = Q => hQV (k ▸ hz))).continuousWithinAt)
    (fun z hz => inv_ne_zero (sub_ne_zero.2 fun k => hQV (k ▸ hz))) ⟨L, Lc, Lz⟩

/-- Near a real point the chart has values in the half plane near the value there. -/
theorem near_line (hf : Extended f half U) (x : ℝ) : Tendsto (fun z : ℂ => f (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (f (realPt x))) :=
  ((chart_cont hf x (show (0 : ℝ) ≤ (x : ℂ).im by simp)).mono H_sub).tendsto

instance line_neBot (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
  exact show (0 : ℝ) ≤ (x : ℂ).im by simp

/-- Points of the upper axis go to the value at infinity. -/
theorem far_up (hf : Extended f half U) : Tendsto (fun r : ℝ => f (pt (r * Complex.I))) atTop (𝓝[U] (f pole)) := by
  have h1 : Tendsto (fun r : ℝ => pt (r * Complex.I)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun y => ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
    exact OnePoint.tendsto_coe_infty.comp h1
  have h2 : ∀ᶠ r : ℝ in atTop, (r : ℂ) * Complex.I ∈ H := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    show (0 : ℝ) < ((r : ℂ) * Complex.I).im; simpa using hr
  refine tendsto_nhdsWithin_iff.2 ⟨?_, h2.mono fun r hr => mem_reg hf hr⟩
  exact (hf.2 pole N4_5.pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, h2.mono fun r hr => subset_closure ⟨_, hr, rfl⟩⟩)

/-- **A value taken twice cuts off the points between.** -/
theorem twice (hf : Extended f half U) (hU : U ⊆ half) {x₁ x₂ x₃ : ℝ} (h1 : x₁ < x₂) (h2 : x₂ < x₃) {p : Sph} (e1 : f (realPt x₁) = p)
    (e3 : f (realPt x₃) = p) {N : Set Sph} (Np : IsPreconnected N) (NU : Disjoint N U) (hN : f (realPt x₂) ∈ N) (hg : f pole ∈ N) : p ∈ N := by
  by_contra hp
  set v : ℂ := x₂ + Complex.I with hv
  have vH : v ∈ H := show (0 : ℝ) < v.im by simp [hv]
  have seg : ∀ y : ℝ, ∀ w ∈ segment ℝ (y : ℂ) v, w = y ∨ w ∈ H := by
    rintro y w ⟨t, t', ht, ht', htt, rfl⟩
    rcases ht'.eq_or_lt with k | k
    · left
      rw [← k, add_zero] at htt
      rw [← k, htt]; simp
    · refine Or.inr ?_
      show 0 < (t • (y : ℂ) + t' • v).im
      have h3 : 0 < v.im := vH
      simp only [Complex.real_smul, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, zero_add]
      positivity
  set M : Set ℂ := segment ℝ (x₁ : ℂ) v ∪ segment ℝ (x₃ : ℂ) v with hM
  have Mc : IsCompact M := (N11_4Aco.seg_compact _ _).union (N11_4Aco.seg_compact _ _)
  have Mp : IsPreconnected M := (convex_segment _ _).isPreconnected.union v (right_mem_segment _ _ _) (right_mem_segment _ _ _) (convex_segment _ _).isPreconnected
  have MH : ∀ w ∈ M, w = x₁ ∨ w = x₃ ∨ w ∈ H := fun w hw => hw.elim (fun k => (seg _ w k).imp_right Or.inr) fun k => Or.inr (seg _ w k)
  have MHc : M ⊆ Hc := fun w hw => by
    rcases MH w hw with rfl | rfl | k
    · exact show (0 : ℝ) ≤ (x₁ : ℂ).im by simp
    · exact show (0 : ℝ) ≤ (x₃ : ℂ).im by simp
    · exact H_sub k
  have hpU : p ∉ U := e1 ▸ line_off hf (z := x₁) (show (0 : ℝ) ≤ (x₁ : ℂ).im by simp) fun h => absurd (show (0 : ℝ) < (x₁ : ℂ).im from h) (by simp)
  obtain ⟨ρ, hρ, R, key⟩ := theta hf hU h1 h2 Mc Mp MH (Or.inl (left_mem_segment _ _ _)) (Or.inr (left_mem_segment _ _ _)) (C := {p}) isClosed_singleton
    isPreconnected_singleton (disjoint_singleton_left.2 hpU) (mem_singleton_iff.2 e1) (mem_singleton_iff.2 e3)
  set K : Set Sph := {p} ∪ (fun z : ℂ => f (pt z)) '' M with hK
  have Kc : IsClosed K := isClosed_singleton.union (Mc.image_of_continuousOn ((chart_cont hf).mono MHc)).isClosed
  have NK : N ⊆ Kᶜ := by
    rintro w hw (k | ⟨z, hz, k⟩)
    · exact hp (mem_singleton_iff.1 k ▸ hw)
    · have k : f (pt z) = w := k
      rcases MH z hz with rfl | rfl | h
      · exact hp (e1 ▸ k ▸ hw)
      · exact hp (e3 ▸ k ▸ hw)
      · exact disjoint_left.1 NU hw (k ▸ mem_reg hf h)
  set S := connectedComponentIn Kᶜ (f pole) with hS
  have So : IsOpen S := Kc.isOpen_compl.connectedComponentIn
  have NS : N ⊆ S := Np.subset_connectedComponentIn hg NK
  obtain ⟨P, ⟨hP1, hP2⟩, hPH⟩ := (((near_line hf x₂).eventually (So.mem_nhds (NS hN))).and
    (nhdsWithin_le_nhds (ball_mem_nhds (x₂ : ℂ) hρ)) |>.and eventually_mem_nhdsWithin).exists
  obtain ⟨R', hR'⟩ := Mc.isBounded.exists_norm_le
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := ((((far_up hf).mono_right nhdsWithin_le_nhds).eventually (So.mem_nhds (NS hg))).and
    ((eventually_gt_atTop 0).and ((eventually_gt_atTop R).and (eventually_gt_atTop R')))).exists
  have hn : ‖(r : ℂ) * Complex.I‖ = r := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr2.le]
  exact key P hP2 hPH (r * Complex.I) (show (0 : ℝ) < ((r : ℂ) * Complex.I).im by simpa using hr2) (hr3.trans_eq hn.symm) (fun k => absurd (hR' _ k) (not_le.2 (hr4.trans_eq hn.symm)))
    S So isPreconnected_connectedComponentIn (disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw) hP1 hr1

end IGBlueprint.Lib.N11_4Tgk
