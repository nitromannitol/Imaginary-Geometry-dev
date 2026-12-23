import IGBlueprint.Lib.N72_6FinCarTrn
import IGBlueprint.Lib.N72_6FinCarClk
import IGBlueprint.Lib.N72_5FinDefs

/-!
# Node 72.6, `CarryStep`: the piece of the walk

`trk_of`: the piece `[q, w]` of a simple walk `R` in the closed half-plane goes by the chart `f` to the piece `[l, r]` of the bank, with a clock. `zero_of`: when the pair is
calibrated there is no extra turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Car

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated)

variable {f : SphereMap} {a : ℂ → ℝ} {U O : Region} {R B : Curve} {α β : ℝ → ℝ → ℝ} {q w l r v : ℝ}

theorem im_cl {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N47_2FinLaw.cl_iff.1 (N47_2FinLaw.cl_iff.2 (N47_2Fin.mem_chalf.1 h))

/-- The facts on the chart. -/
theorem chart_facts (hf : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) :
    (∀ z ∈ H, f (pt z) = pt (localCoord f z)) ∧ DifferentiableOn ℂ (localCoord f) H ∧ MapsTo (localCoord f) H H ∧ InjOn (localCoord f) H := by
  have h1 : ∀ z ∈ H, f (pt z) ∈ half := fun z hz => hU (hf.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  have h2 : ∀ z ∈ H, f (pt z) ≠ pole := fun z hz e => N17_2Comp.pole_not_mem_half (e ▸ h1 z hz)
  have h3 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz => (N57_2Fin.pt_value (h2 z hz)).symm
  refine ⟨h3, fun z hz => (hf.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (h2 z hz)).differentiableWithinAt, fun z hz => ?_, fun z hz z' hz' e => ?_⟩
  · obtain ⟨y, hy, e⟩ := h1 z hz
    rw [h3 z hz] at e; exact OnePoint.coe_injective e ▸ hy
  · refine OnePoint.coe_injective (hf.1.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ ?_)
    exact (h3 z hz).trans ((congrArg pt e).trans (h3 z' hz').symm)

/-- The walk is not at `∞` before its end. -/
theorem run_ne (hβ : SecantLift R β) (h0 : R.run 0 = pt 0) (hv : v ∈ Ioo (0 : ℝ) 1) : R.run v ≠ pole := fun e => by
  have := (hβ.1.2 (0, v) ⟨⟨le_rfl, zero_lt_one⟩, ⟨hv.1.le, hv.2⟩, hv.1⟩).1
  dsimp only at this
  rw [e, h0] at this
  exact this (by simp [value, pole, pt])

/-- **The local inverse along the walk.** -/
theorem loc_of (hf : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) (ha : Lift H (localCoord f) a) (hO : IsOpen O)
    (hre : ∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) {z₀ : ℂ} (hz : 0 ≤ z₀.im) (hzO : pt z₀ ∈ O) (hp : f (pt z₀) ≠ pole) :
    ∃ V ψ T b, Inv f a V ψ T b ∧ localCoord f z₀ ∈ V ∧ ∀ᶠ z in 𝓝 z₀, 0 ≤ z.im → localCoord f z ∈ V ∧ ψ (localCoord f z) = z := by
  obtain ⟨-, hd, hm, hi⟩ := chart_facts hf hU
  rcases hz.eq_or_lt with h | h
  · obtain ⟨x₀, rfl⟩ : ∃ x₀ : ℝ, z₀ = x₀ := ⟨z₀.re, Complex.ext (by simp) (by simp [← h])⟩
    have hcf : ∀ z : ℂ, 0 ≤ z.im → ContinuousWithinAt (fun z => f (pt z)) {z : ℂ | 0 ≤ z.im} z := fun z hz =>
      (hf.1.2 (pt z) (N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hz))).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hw)
    have h1 : ∀ᶠ z in 𝓝 (x₀ : ℂ), 0 ≤ z.im → f (pt z) ≠ pole :=
      eventually_nhdsWithin_iff.1 ((hcf x₀ (by simp)).eventually (isOpen_ne.mem_nhds hp))
    have h2 : ∀ᶠ z in 𝓝 (x₀ : ℂ), pt z ∈ O := OnePoint.continuous_coe.continuousAt.eventually (hO.mem_nhds hzO)
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    have h4 : ∀ z ∈ base ρ, (x₀ : ℂ) + z ∈ ball (x₀ : ℂ) ρ := fun z hz => by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz.2
    refine inv_real hd hi hm ha hρ (fun z hz => ?_) fun x hx => ?_
    · have h5 : 0 ≤ ((x₀ : ℂ) + z).im := by simpa using hz.1
      exact (N59_2Fin.continuousAt_value' ((h3 _ (h4 z hz)).1 h5)).comp_continuousWithinAt (f := fun z => f (pt z)) (hcf _ h5)
    · obtain ⟨h5, h6⟩ := h3 _ (h4 _ (mem_base hx))
      have h7 : f (pt ((x₀ : ℂ) + (x : ℝ))) ≠ pole := h5 (by simp)
      have h8 : f (pt ((x₀ : ℂ) + (x : ℝ))) ∈ frontier half := by
        rw [← Complex.ofReal_add] at h6 ⊢; exact hre _ h6
      obtain ⟨y, hy⟩ := (N66_1Fin.front_real h7).1 h8
      show (value (f (pt ((x₀ : ℂ) + (x : ℝ))))).im = 0
      rw [← hy]; exact Complex.ofReal_im y
  · exact inv_in hd hi ha h

/-- **The piece of the walk and its clock.** -/
theorem trk_of (hf : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) (ha : Lift H (localCoord f) a) (hO : IsOpen O)
    (hre : ∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) (hR : R.Simple) (h0 : R.run 0 = pt 0) (hcl : R.trace ⊆ closure half) (hB : Arc0 B)
    (hq : 0 ≤ q) (hqw : q ≤ w) (hw : w ≤ 1) (hl : 0 < l) (hlr : l < r) (hr : r < 1) (hsub : (R.part q w).trace ⊆ O) (e : (R.part q w).map f = B.part l r)
    (hβ : SecantLift R β) (hα : SecantLift B α) :
    ∃ κ, Trk f a R B α β q w κ ∧ κ q = l ∧ κ w = r ∧ (∀ v ∈ Icc q w, B.run (κ v) = f (R.run v)) ∧ ∀ v ∈ Ioo q w, R.run v ≠ pole ∧ R.run v ∈ O := by
  have ht := N15_1.trace_part R hq hqw hw
  have hin : ∀ v ∈ Icc q w, v ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨hq.trans hv.1, hv.2.trans hw⟩
  have hfc : ContinuousOn f (R.part q w).trace := hf.1.2.mono (by rw [ht]; rintro _ ⟨v, hv, rfl⟩; exact hcl ⟨v, hin v hv, rfl⟩)
  obtain ⟨hlt, κ, k1, k2, k3, k4, k5⟩ := exists_clock hR hB.simple hq hqw hw hl.le hlr hr.le hfc e
  have hmem : MapsTo κ (Icc q w) (Ioo 0 1) := fun v hv =>
    ⟨hl.trans_le (k3 ▸ k2 (left_mem_Icc.2 hqw) hv hv.1), (k4 ▸ k2 hv (right_mem_Icc.2 hqw) hv.2 : κ v ≤ r).trans_lt hr⟩
  have hne : ∀ v ∈ Ioo q w, R.run v ≠ pole := fun v hv => run_ne hβ h0 ⟨hq.trans_lt hv.1, hv.2.trans_le hw⟩
  have hvO : ∀ v ∈ Icc q w, R.run v ∈ O := fun v hv => hsub (by rw [ht]; exact ⟨v, hv, rfl⟩)
  have hval : ∀ v ∈ Ioo q w, pt (pl R v) = R.run v := fun v hv => N57_2Fin.pt_value (hne v hv)
  have him : ∀ v ∈ Ioo q w, 0 ≤ (pl R v).im := fun v hv => im_cl (by rw [hval v hv]; exact hcl ⟨v, hin v (Ioo_subset_Icc_self hv), rfl⟩)
  have hco : ∀ v ∈ Ioo q w, localCoord f (pl R v) = pl B (κ v) := fun v hv => by
    show value (f (pt (pl R v))) = value (B.run (κ v))
    rw [hval v hv, k5 v (Ioo_subset_Icc_self hv)]
  have hloc : ∀ v ∈ Ioo q w, ∃ V ψ T b, Inv f a V ψ T b ∧ pl B (κ v) ∈ V ∧ ∀ᶠ o in 𝓝 v, pl B (κ o) ∈ V ∧ ψ (pl B (κ o)) = pl R o := fun v hv => by
    have hp : f (pt (pl R v)) ≠ pole := by
      rw [hval v hv, ← k5 v (Ioo_subset_Icc_self hv)]; exact hB.fin _ (Ioo_subset_Ico_self (hmem (Ioo_subset_Icc_self hv)))
    obtain ⟨V, ψ, T, b, N, n1, n2⟩ := loc_of hf hU ha hO hre (him v hv) (by rw [hval v hv]; exact hvO v (Ioo_subset_Icc_self hv)) hp
    refine ⟨V, ψ, T, b, N, by rw [← hco v hv]; exact n1, ?_⟩
    have hc : ContinuousAt (pl R) v := (N59_2Fin.continuousAt_value' (hne v hv)).comp (N17_2Window.continuous_run R).continuousAt
    filter_upwards [hc.eventually n2, Ioo_mem_nhds hv.1 hv.2] with o ho hov
    rw [← hco o hov]; exact ho (him o hov)
  have hmono : StrictMonoOn κ (Icc q w) := by
    refine strict_clock k2 fun v hv => ?_
    obtain ⟨V, ψ, T, b, -, -, n2⟩ := hloc v hv
    obtain ⟨δ, hδ, n3⟩ := Metric.eventually_nhds_iff_ball.1 (n2.and (Ioo_mem_nhds hv.1 hv.2))
    rw [Real.ball_eq_Ioo] at n3
    refine ⟨δ, hδ, fun o ho o' ho' h => ?_⟩
    obtain ⟨⟨-, a1⟩, a2⟩ := n3 o ho.1
    obtain ⟨⟨-, b1⟩, b2⟩ := n3 o' ho'.1
    refine hR (hin o ho.2) (hin o' ho'.2) ?_
    rw [← hval o a2, ← hval o' b2, ← a1, ← b1, h]
  exact ⟨κ, ⟨hq, hlt, hw, (chart_facts hf hU).2.2.2, hB, k1, hmono, hmem, hβ.1, hα.1, hloc⟩, k3, k4, k5, fun v hv => ⟨hne v hv, hvO v (Ioo_subset_Icc_self hv)⟩⟩

/-- **No extra turn on a calibrated piece.** -/
theorem zero_of {k o₀ : ℝ} (hk : 0 < chi k) {κ : ℝ → ℝ} (h : Trk f a R B α β q w κ) (hrun : ∀ v ∈ Icc q w, B.run (κ v) = f (R.run v)) {t v₀ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv₀ : v₀ ∈ Ioo q w) (e : f (R.run v₀) = B.run t)
    (hc : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo (t-δ) (t+δ), ∀ s' ∈ Ioo s (t+δ), ∀ o ∈ Ioo (v₀-δ) (v₀+δ), ∀ o' ∈ Ioo o (v₀+δ), f (R.run o) = B.run s → f (R.run o') = B.run s' →
      ∀ z ∈ H, ‖z-value (R.run v₀)‖ < δ → |α s s'-β o o'-a z| < ε) : ∀ v ∈ Ioo q w, Wd k o₀ f a R B α β q w κ 0 v := by
  obtain ⟨δ, hδ, h1⟩ := hc 1 one_pos
  have h2 := hrun v₀ (Ioo_subset_Icc_self hv₀)
  have h3 : κ v₀ = t := h.arc.simple (Ioo_subset_Icc_self (h.mem (Ioo_subset_Icc_self hv₀))) (Ioo_subset_Icc_self ht) (h2.trans e)
  exact h.all_zero hk hv₀ fun m hm => h.cal hk hv₀ hm (fun o ho => (hrun o ho).symm) h3 hδ h1

end IGBlueprint.Lib.N72_6Fin.Car
