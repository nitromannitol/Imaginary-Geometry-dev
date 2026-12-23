import IGBlueprint.Lib.N18_1FinDefs
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N5_3FinDisk
import IGBlueprint.Lib.N8_1FinTop
import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N14_1RecordLimit
import InteractingSLE.Foundations.OrientationWinding

/-!
# Node 18.1: the winding side is stable

* `turns_iff`: for a closed curve off the point, `turns` reads the winding number `windNum`.
* `wind_near`: the winding number of the round image of a closed curve of the closed half-plane is
  the same for all closed curves of the closed half-plane which are close to it.
* `indexStable`: the step `IndexStable`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open InteractingSLE.Orientation (windNum windNum_spec windNum_eq_of_norm_sub_lt' exists_lift)

attribute [local instance] CurveBorel.sphMetric

theorem cayley_eq : IGBlueprint.cayley = N5_3Fin.toRound := rfl

/-- The turns of a closed curve off the point are counted by the winding number. -/
theorem turns_iff {v : ℝ → ℂ} {w : ℂ} (hv : ContinuousOn v (Icc 0 1)) (hw : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ w)
    (hl : v 0 = v 1) (n : ℤ) : turns v w n ↔ windNum v w = n := by
  constructor
  · rintro ⟨a, ha, hA, he⟩
    have hs : ContinuousOn (fun t => v t - w) (Icc 0 1) := hv.sub continuousOn_const
    have hL : ContinuousOn (fun t => ((Real.log ‖v t - w‖ : ℝ) : ℂ) + (a t : ℂ) * Complex.I) (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hs.norm.log fun t ht => norm_ne_zero_iff.2 (sub_ne_zero.2 (hw t ht)))).add
        ((Complex.continuous_ofReal.comp_continuousOn ha).mul continuousOn_const)
    have h := windNum_spec hv hw hl hL fun t ht => by
      have h0 : 0 < ‖v t - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (hw t ht))
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h0]
      exact (hA t ht).2.symm
    have h2 := congrArg Complex.im h
    simp only [hl] at h2
    have h3 : a 1 - a 0 = windNum v w * (2 * π) := by simpa using h2
    have h4 : (windNum v w : ℝ) * (2 * π) = n * (2 * π) := by rw [← h3, he]; ring
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) h4
  · rintro rfl
    obtain ⟨L, hL, he⟩ := exists_lift hv hw
    refine ⟨fun t => (L t).im, Complex.continuous_im.comp_continuousOn hL, fun t ht => ?_, ?_⟩
    · refine ⟨sub_ne_zero.2 (hw t ht), ?_⟩
      rw [← he t ht, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    · have h := congrArg Complex.im (windNum_spec hv hw hl hL he)
      have h3 : (L 1).im - (L 0).im = windNum v w * (2 * π) := by simpa using h
      show (L 1).im - (L 0).im = _
      rw [h3]; ring

/-- The winding number does not see the clock. -/
theorem windNum_comp {v : ℝ → ℂ} {w : ℂ} (hv : ContinuousOn v (Icc 0 1))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ w) (hl : v 0 = v 1) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 1))
    (hm : MapsTo s (Icc 0 1) (Icc 0 1)) (h0 : s 0 = 0) (h1 : s 1 = 1) :
    windNum (v ∘ s) w = windNum v w := by
  obtain ⟨L, hL, he⟩ := exists_lift hv hw
  have e1 := windNum_spec hv hw hl hL he
  have e2 := windNum_spec (hv.comp hs hm) (fun t ht => hw _ (hm ht)) (by simp [h0, h1, hl])
    (hL.comp hs hm) fun t ht => he _ (hm ht)
  simp only [Function.comp, h0, h1] at e2
  rw [e1] at e2
  exact_mod_cast (mul_right_cancel₀ QuantumZipper.CA.Topo.two_pi_I_ne_zero' e2).symm

/-- A raw curve in round coordinates, on the line. -/
def rnd (p : RawCurve) (t : ℝ) : ℂ := IGBlueprint.cayley (p (projIcc 0 1 zero_le_one t))

theorem continuous_rnd {p : RawCurve} (hp : ∀ u, p u ∈ closure half) : Continuous (rnd p) :=
  N5_3Fin.continuousOn_toRound.comp_continuous (p.continuous.comp continuous_projIcc) fun _ => hp _

theorem rnd_loop {p : RawCurve} (h : p 0 = p 1) : rnd p 0 = rnd p 1 := by
  unfold rnd; rw [projIcc_left, projIcc_right]; exact congrArg _ h

/-- **Close closed curves wind equally.** -/
theorem wind_near {p : RawCurve} (hp : ∀ u, p u ∈ closure half) (hl : p 0 = p 1) {w : ℂ}
    (hw : ∀ u, IGBlueprint.cayley (p u) ≠ w) : ∃ δ > 0, ∀ q : RawCurve, (∀ u, q u ∈ closure half) →
      q 0 = q 1 → matchCost p q < δ → (∀ u, IGBlueprint.cayley (q u) ≠ w) ∧ windNum (rnd p) w = windNum (rnd q) w := by
  have hpc := continuous_rnd hp
  obtain ⟨t₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    ⟨0, left_mem_Icc.2 zero_le_one⟩ (hpc.sub continuous_const).norm.continuousOn
  set m := ‖rnd p t₀ - w‖
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (hw _))
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous N5_3Fin.continuousOn_toRound) m hm
  refine ⟨δ, hδ, fun q hq hql hpq => ?_⟩
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hpq
  have hcl : ∀ u, dist (IGBlueprint.cayley (p u)) (IGBlueprint.cayley (q (e u))) < m := fun u =>
    hU _ (hp u) _ (hq _) ((CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc p q e u).trans_lt he))
  have hge : ∀ u : unitInterval, m ≤ ‖IGBlueprint.cayley (p u) - w‖ := fun u => by
    have h : m ≤ ‖rnd p u - w‖ := hmin u.2
    simpa only [rnd, projIcc_val] using h
  have hqw : ∀ u, IGBlueprint.cayley (q u) ≠ w := fun u h => by
    have h1 := hcl (e.symm u)
    rw [OrderIso.apply_symm_apply, h, dist_eq_norm] at h1
    exact (hge _).not_gt h1
  refine ⟨hqw, ?_⟩
  set s : ℝ → ℝ := fun t => (e (projIcc 0 1 zero_le_one t) : ℝ)
  have hs : Continuous s := continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)
  have hqc := continuous_rnd hq
  have h0 : s 0 = 0 := by simp [s, N1_2.orderIso_zero]
  have h1 : s 1 = 1 := by simp [s, N1_2.orderIso_one]
  rw [← windNum_comp hqc.continuousOn (fun t _ => hqw _) (rnd_loop hql) hs.continuousOn (fun t _ => (e _).2) h0 h1]
  refine (windNum_eq_of_norm_sub_lt' (hqc.comp hs).continuousOn hpc.continuousOn ?_ (rnd_loop hl)
    fun t ht => ?_).symm
  · simp only [Function.comp, h0, h1]; exact rnd_loop hql
  · have h2 := hcl (projIcc 0 1 zero_le_one t)
    rw [dist_comm, dist_eq_norm] at h2
    have h3 : (rnd q ∘ s) t = IGBlueprint.cayley (q (e (projIcc 0 1 zero_le_one t))) := by
      simp only [Function.comp, rnd, s, projIcc_val]
    rw [h3]
    exact h2.trans_le (hge _)

/-! ### The closed chord -/

/-- The chord closed along the left ray. -/
def shut (c : Curve) : Curve := c.join (alongRay .left).rev

theorem shut_fit {c : Curve} (hc : halfChord c) : c.finish = (alongRay .left).rev.start := by
  rw [N31_6.start_rev, N14_1.alongRay_finish]; exact hc.2.1

theorem shut_loop {c : Curve} (hc : halfChord c) : (shut c).rep 0 = (shut c).rep 1 := by
  rw [N9_4Fin.rep_zero, N9_4Fin.rep_one, shut, N31_6.start_join (shut_fit hc),
    N31_6.finish_join (shut_fit hc), N31_6.finish_rev, N14_1.alongRay_start]
  exact hc.1

theorem ray_half : (alongRay .left).rev.trace ⊆ closure half :=
  N3_2.trace_rev_subset isClosed_closure (N7_3Fin.last_alongRay .left).walk.sub

theorem ray_rev_trace : (alongRay .left).rev.trace = (alongRay .left).trace :=
  N14_1.trace_rev_eq _

theorem shut_half {c : Curve} (hc : halfChord c) (u : unitInterval) : (shut c).rep u ∈ closure half := by
  have h := N17_2Chart.rep_mem_trace (shut c) u
  rw [shut, N7_3Fin.trace_join (shut_fit hc)] at h
  exact h.elim (fun h => hc.2.2 h) fun h => ray_half h

/-- The closed chord misses the points of the open half-plane off the chord. -/
theorem shut_miss {c : Curve} (hc : halfChord c) {z : ℂ} (hz : z ∈ IGBlueprint.H) (hn : pt z ∉ c.trace)
    (u : unitInterval) : IGBlueprint.cayley ((shut c).rep u) ≠ IGBlueprint.cayley (pt z) := fun he => by
  have h1 := N5_3Fin.injOn_toRound (shut_half hc u) (subset_closure (N4_5.pt_mem_half hz)) he
  have h := N17_2Chart.rep_mem_trace (shut c) u
  rw [h1, shut, N7_3Fin.trace_join (shut_fit hc), ray_rev_trace, N7_3Fin.alongRay_trace] at h
  rcases h with h | h | ⟨x, -, hx⟩
  · exact hn h
  · exact OnePoint.coe_ne_infty _ h
  · have h2 : (x : ℂ) = z := OnePoint.coe_injective hx
    have h3 : 0 < z.im := hz
    rw [← h2] at h3; simp at h3

/-- **The winding side is read off the winding number.** -/
theorem onLeft_iff {c : Curve} (hc : halfChord c) {z : ℂ} (hz : z ∈ points Vstrip)
    (hn : pt (stripToH z) ∉ c.trace) :
    onLeft c z ↔ windNum (rnd (shut c).rep) (IGBlueprint.cayley (pt (stripToH z))) = 1 := by
  have e : (IGBlueprint.cayley ∘ (shut c).run) = rnd (shut c).rep := funext fun t => by
    show IGBlueprint.cayley _ = IGBlueprint.cayley _
    rw [N17_2Window.run_eq]
  show turns (IGBlueprint.cayley ∘ (shut c).run) _ 1 ↔ _
  rw [e]
  exact turns_iff (continuous_rnd (shut_half hc)).continuousOn
    (fun t _ => shut_miss hc (N9_5Fin.toH_mem hz) hn _) (rnd_loop (shut_loop hc)) 1

/-- **The step `IndexStable`.** -/
theorem indexStable : IndexStable := by
  intro c hc z hz hn
  obtain ⟨δ, hδ, h⟩ := wind_near (shut_half hc) (shut_loop hc) (shut_miss hc (N9_5Fin.toH_mem hz) hn)
  refine ⟨δ, hδ, fun y hy hcy => ?_⟩
  have h1 : matchCost (shut c).rep (shut y).rep < δ := by
    have h2 : dist (shut c) (shut y) ≤ c.fd y := by
      refine (CurveMeas.dist_join_le (shut_fit hc) (shut_fit hy)).trans ?_
      rw [dist_self]
      exact max_le le_rfl (show 0 ≤ dist c y from dist_nonneg)
    have h3 : dist (shut c) (shut y) = matchCost (shut c).rep (shut y).rep := by
      rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    rw [← h3]
    exact h2.trans_lt hcy
  obtain ⟨h4, h5⟩ := h _ (shut_half hy) (shut_loop hy) h1
  have h6 : pt (stripToH z) ∉ y.trace := fun hm => by
    have h7 : pt (stripToH z) ∈ (shut y).trace := by
      rw [shut, N7_3Fin.trace_join (shut_fit hy)]; exact Or.inl hm
    obtain ⟨t, ht, he⟩ := h7
    exact h4 ⟨t, ht⟩ (congrArg _ ((N17_2Chart.run_coe _ ⟨t, ht⟩).symm.trans he))
  rw [onLeft_iff hc hz hn, onLeft_iff hy hz h6, h5]

end IGBlueprint.Lib.N18_1Fin
