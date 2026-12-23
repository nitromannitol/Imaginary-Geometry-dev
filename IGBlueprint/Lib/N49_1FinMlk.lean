import IGBlueprint.Lib.N49_1FinLnk
import IGBlueprint.Lib.N49_1FinAcf
import IGBlueprint.Lib.GapContraction
import IGBlueprint.Lib.GapPath

/-!
# Node 49.1, change of the target: the closing mark

`mark_link`: **the closing mark of the branch to `v` is the image of the closing mark of the branch to `u`** under the moving Möbius map, as
long as `v` survives. The difference of the two is absolutely continuous and its derivative has the opposite sign.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.GapPath (antitoneOn_cot_half')

variable {u v ζ : ℂ} {W : Angle} {T : ℝ≥0} {y : ℝ → ℂ} {b₀ : ℝ}

theorem Old.clock (h : Old W T ζ y) : Clock (rho W T y) (fun r => rr (pv W T y r)) := by
  obtain ⟨c, hc, hl⟩ := h.exists_low
  exact ⟨h.rho_deriv, fun r => hc.trans_le (hl r), rho_zero⟩

theorem ac_const (c t : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 t :=
  (LipschitzOnWith.of_dist_le_mul (K := 0) (s := uIcc 0 t) (f := fun _ : ℝ => c) (by simp)).absolutelyContinuousOnInterval

theorem Old.ac_bet (h : Old W T ζ y) (t : ℝ) : AbsolutelyContinuousOnInterval (bet W T y b₀) 0 t :=
  (ac_const b₀ t).add ((h.cont_bbp.intervalIntegrable 0 t).absolutelyContinuousOnInterval_intervalIntegral (by simp))

theorem Old.y_deriv (h : Old W T ζ y) {r : ℝ} (hr : r ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt y (y r * radQ (pv W T y r)) (Icc 0 (T:ℝ)) r := by
  have := h.sol.2.2 r hr
  unfold pv; rwa [cl_eq hr]

theorem Old.ac_y (h : Old W T ζ y) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ T) : AbsolutelyContinuousOnInterval y 0 t := by
  have hc : ContinuousOn (fun r => y r * radQ (pv W T y r)) (Icc 0 (T:ℝ)) := by
    refine h.cont_y.mul (Continuous.continuousOn ?_)
    unfold radQ
    exact (continuous_const.add h.cont_pv).div (continuous_const.sub h.cont_pv) fun r => ne_one (h.pv_lt r)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h1 := (convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun r hr => h.y_deriv hr) (C := C.toNNReal) fun r hr => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (hC r hr).trans (Real.le_coe_toNNReal C)
  exact (h1.mono (by rw [uIcc_of_le h0]; exact Icc_subset_Icc_right ht)).absolutelyContinuousOnInterval

/-- The gap density of a branch. -/
def ct2 (r : Radial) (x : ℝ) : ℝ := Real.cot (gp r x.toNNReal / 2)

theorem Fine.int {r : Radial} (F : Fine v r) (t : ℝ≥0) : IntervalIntegrable (ct2 r) volume 0 t :=
  GapContraction.intervalIntegrable_cot ((F.cV 1).sub F.cW) (F.free t)

theorem Fine.mark' {r : Radial} (F : Fine v r) {x : ℝ} (hx : 0 ≤ x) : r.V 1 x.toNNReal = 2*π + ∫ s in (0:ℝ)..x, ct2 r s := by
  rw [F.mark]; unfold cotInt ct2; rw [Real.coe_toNNReal x hx]

theorem mark_link {r r' : Radial} (hr : Whole r) (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H) {A : Curve} (h0 : A.start = pt 0)
    (htr : A.trace = closure half) (hp : A.projectsTo half (pt u) (r.path.map (diskToHalf u)))
    (hq : A.projectsTo half (pt v) (r'.path.map (diskToHalf v))) (F : Fine u r) (F' : Fine v r')
    (h : Old r.W T (cz u v) y) {s : ℝ≥0} (hsT : s ≤ T) :
    r'.V 1 (rho r.W T y s).toNNReal = mm (bet r.W T y (ang u v) s) (y s) (r.V 1 s) := by
  have hsT' : (s:ℝ) ≤ T := by exact_mod_cast hsT
  set ρ := rho r.W T y
  set k := fun x => rr (pv r.W T y x)
  have K : Clock ρ k := h.clock
  set F1 : ℝ → ℝ := fun x => mm (bet r.W T y (ang u v) x) (y x) (r.V 1 x.toNNReal)
  set F2 : ℝ → ℝ := fun x => r'.V 1 (ρ x).toNNReal
  have hu1 : uIcc 0 (s:ℝ) = Icc 0 (s:ℝ) := uIcc_of_le s.coe_nonneg
  have i1 := F.int s
  have i2 : IntervalIntegrable (ct2 r') volume 0 (ρ s) := by
    have := F'.int (ρ s).toNNReal
    rwa [Real.coe_toNNReal _ (K.nonneg s.coe_nonneg)] at this
  have i3 := (K.prim s.coe_nonneg).1 i2
  -- the two primitives
  have p1 : EqOn (fun x => 2*π + ∫ z in (0:ℝ)..x, ct2 r z) (fun x => r.V 1 x.toNNReal) (Icc 0 s) := fun x hx => (F.mark' hx.1).symm
  have p2 : EqOn (fun x => 2*π + ∫ z in (0:ℝ)..x, k z * ct2 r' (ρ z)) F2 (Icc 0 s) := fun x hx => by
    show _ = r'.V 1 (ρ x).toNNReal
    rw [F'.mark' (K.nonneg hx.1), (K.prim hx.1).2]
  have a1 : AbsolutelyContinuousOnInterval (fun x : ℝ => r.V 1 x.toNNReal) 0 s :=
    ((ac_const (2*π) s).add (i1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr (by rw [hu1]; exact p1)
  have a2 : AbsolutelyContinuousOnInterval F2 0 s :=
    ((ac_const (2*π) s).add (i3.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr (by rw [hu1]; exact p2)
  obtain ⟨m, hm, hb⟩ := diskSol_bound h.sol h.sol
  have a3 : AbsolutelyContinuousOnInterval F1 0 s := ac_mm (h.ac_bet s) (h.ac_y s.coe_nonneg hsT') a1 hm fun x hx => by
    rw [hu1] at hx; exact (hb x ⟨hx.1, hx.2.trans hsT'⟩).1
  have hD := a3.sub a2
  have h00 : F1 0 - F2 0 = 0 := by
    show mm (bet r.W T y (ang u v) 0) (y 0) (r.V 1 (0:ℝ).toNNReal) - r'.V 1 (ρ 0).toNNReal = 0
    rw [bet_zero, h.sol.1, K.zero, F.mark' le_rfl, F'.mark' le_rfl, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero, mm_two_pi, sub_self]
  have hne : ∀ᵐ x ∂volume.restrict (Icc 0 (s:ℝ)), x ∈ Ioo 0 (s:ℝ) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have d1 : ∀ᵐ x ∂volume.restrict (Icc 0 (s:ℝ)), HasDerivAt (fun x => ∫ z in (0:ℝ)..x, ct2 r z) (ct2 r x) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [i1.ae_hasDerivAt_integral] with x h5 hx
    exact h5 (by rwa [hu1]) 0 (by simp)
  have d2 : ∀ᵐ x ∂volume.restrict (Icc 0 (s:ℝ)), HasDerivAt (fun x => ∫ z in (0:ℝ)..x, k z * ct2 r' (ρ z)) (k x * ct2 r' (ρ x)) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [i3.ae_hasDerivAt_integral] with x h5 hx
    exact h5 (by rwa [hu1]) 0 (by simp)
  have g2 : ∀ᵐ x ∂volume.restrict (Icc 0 (s:ℝ)), gp r' (ρ x).toNNReal ∈ Ioo 0 (2*π) := by
    have := (F'.free (ρ s).toNNReal).1
    rw [Real.coe_toNNReal _ (K.nonneg s.coe_nonneg)] at this
    exact K.null (P := fun x => gp r' x.toNNReal ∈ Ioo 0 (2*π)) this
  have key := zero_of_ac (d := fun x => k x * Real.cot ((F1 x - mm (bet r.W T y (ang u v) x) (y x) (r.W x.toNNReal)) / 2) - k x * ct2 r' (ρ x))
    s.coe_nonneg hD h00 (by
    filter_upwards [hne, d1, d2, (F.free s).1, g2] with x hx e1 e2 e3 e4
    have hxI : x ∈ Icc 0 (s:ℝ) := Ioo_subset_Icc_self hx
    have hxT : x ∈ Icc 0 (T:ℝ) := ⟨hxI.1, hxI.2.trans hsT'⟩
    have hpv : pv r.W T y x = y x * cis (-r.W x.toNNReal) := by unfold pv; rw [cl_eq hxT]
    have n1 : Icc (0:ℝ) s ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have n2 : Icc (0:ℝ) T ∈ 𝓝 x := Icc_mem_nhds hx.1 (hx.2.trans_le hsT')
    have f1 : HasDerivAt (fun x : ℝ => r.V 1 x.toNNReal) (ct2 r x) x :=
      (e1.const_add (2*π)).congr_of_eventuallyEq (eventually_of_mem n1 fun z hz => (p1 hz).symm)
    have f2 : HasDerivAt F2 (k x * ct2 r' (ρ x)) x :=
      (e2.const_add (2*π)).congr_of_eventuallyEq (eventually_of_mem n1 fun z hz => (p2 hz).symm)
    have f3 := mark_deriv (S := univ) (s := x) (w := r.W x.toNNReal) (y := y) (b := bet r.W T y (ang u v)) (V := fun x : ℝ => r.V 1 x.toNNReal)
      uniqueDiffWithinAt_univ f1.hasDerivWithinAt (by rw [← hpv]; exact ((h.y_deriv hxT).hasDerivAt n2).hasDerivWithinAt)
      (by rw [← hpv]; exact (h.bet_deriv x).hasDerivWithinAt) (h.y_lt hxT) e3
    rw [← hpv] at f3
    refine ⟨(f3.hasDerivAt univ_mem).sub f2, ?_⟩
    have w1 : r'.W (ρ x).toNNReal = mm (bet r.W T y (ang u v) x) (y x) (r.W x.toNNReal) := by
      have := (drv_link hr hu hr' hv h0 htr hp hq F.start F'.start h (s := ⟨x, hxT.1⟩) (by exact_mod_cast hxT.2)).2.2
      have e : (⟨x, hxT.1⟩ : ℝ≥0) = x.toNNReal := (Real.toNNReal_of_nonneg hxT.1).symm
      rw [e, Real.coe_toNNReal _ hxT.1] at this
      exact this
    have g1 := (mm_gap' (h.y_lt hxT) (bet r.W T y (ang u v) x)).2 e3
    set w := mm (bet r.W T y (ang u v) x) (y x) (r.W x.toNNReal)
    have g3 : F2 x - w ∈ Ioo 0 (2*π) := by rw [← w1]; exact e4
    have g4 : ct2 r' (ρ x) = Real.cot ((F2 x - w) / 2) := by rw [← w1]; rfl
    show (k x * Real.cot ((F1 x - w) / 2) - k x * ct2 r' (ρ x)) * (F1 x - F2 x) ≤ 0
    rw [g4, ← mul_sub, mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos (K.pos x).le ?_
    rcases le_total (F1 x) (F2 x) with h7 | h7
    · have := antitoneOn_cot_half' g1 g3 (show F1 x - w ≤ F2 x - w by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 this) (by linarith)
    · have := antitoneOn_cot_half' g3 g1 (show F2 x - w ≤ F1 x - w by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) (by linarith))
  have h9 : F1 s - F2 s = 0 := key
  have h10 : F1 s = mm (bet r.W T y (ang u v) s) (y s) (r.V 1 s) := by show mm _ _ (r.V 1 (s:ℝ).toNNReal) = _; rw [Real.toNNReal_coe]
  rw [← h10]; exact (sub_eq_zero.1 h9).symm

end IGBlueprint.Lib.N49_1Fin
