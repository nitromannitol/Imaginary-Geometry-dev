import IGBlueprint.Lib.N9_2Ext
import QuantumZipper.Proofs.RS.RealAlive
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 9.2: the unhit real interval, avoidance, and the Koebe distance bound

IG.tex 3594-3597. For a real forward solution `uy` from `0 < y` and `uf` from `x > y` on `[0, t]`
(so `uy t = g_t(y) - W_t`, `uf t = g_t(x) - W_t`):

* every real `b > uy t` is not hit by the reverse flow of the time-reversed increment on `[0, t]`
  (`unhit`), by comparison with the reversed forward solution from `uy t`
  (`exists_isRealRevSol_of_lt`, the reverse analogue of Leo's `exists_isForwardSol_of_lt`, through
  a tamed reverse field);
* the extended inverse map sends `ℍ̄ ∩ B(a, r)` with `a - r ≥ uy t` into
  `(ℍ \ K_t) ∪ (y, ∞)` (`avoid`);
* hence (`koebe_dist`, with `r = uf t - uy t`, a lower bound for `H = g_t(x) - R_t`)
  `c₀ (uf t - uy t) / g_t'(x) ≤ dist(x, K)` for every nonempty `K ⊆ ℍ̄` whose points in `ℍ` lie in
  the closure of the hull and whose real points lie in `(-∞, y]`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory intervalIntegral
open scoped NNReal
open QuantumZipper (H Hbar IsRealRevSol realRevMap fwdHull revMap fwdMapInv)

namespace IGBlueprint.Lib.N9_2Unhit

open IGBlueprint.Lib.N9_2Ext
open QuantumZipper.RS (realDrift realDrift_of_le abs_realDrift_le lipschitz_realDrift)

/-! ### The tamed reverse field -/

/-- The tamed reverse field `z ↦ -2 / max (z - V t) c`. -/
def revVf (V : ℝ → ℝ) (c t z : ℝ) : ℝ := -realDrift c (z - V t)

theorem lipschitz_revVf {c : ℝ} (hc : 0 < c) (V : ℝ → ℝ) (t : ℝ) :
    LipschitzWith (Real.toNNReal (2 / c ^ 2)) (revVf V c t) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    have := (lipschitz_realDrift hc).dist_le_mul (a - V t) (b - V t)
    rw [dist_sub_right] at this
    simp only [revVf, dist_neg_neg]
    exact this

theorem continuous_revVf_time {V : ℝ → ℝ} (hV : Continuous V) {c : ℝ} (hc : 0 < c) (z : ℝ) :
    Continuous fun t => revVf V c t z :=
  ((lipschitz_realDrift hc).continuous.comp (continuous_const.sub hV)).neg

/-- Global existence for the tamed reverse field (Picard–Lindelöf). -/
theorem exists_revVf_sol {V : ℝ → ℝ} (hV : Continuous V) {c : ℝ} (hc : 0 < c) {T : ℝ}
    (hT : 0 ≤ T) (x : ℝ) :
    ∃ v : ℝ → ℝ, v 0 = x ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (revVf V c t (v t)) (Icc 0 T) t := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl 0, hT⟩
  set t0 : Icc (0 : ℝ) T := ⟨0, h0mem⟩ with ht0_def
  have ht0_coe : (t0 : ℝ) = 0 := rfl
  have hf : IsPicardLindelof (revVf V c) t0 x (Real.toNNReal (2 / c * T)) 0
      (Real.toNNReal (2 / c)) (Real.toNNReal (2 / c ^ 2)) := by
    refine ⟨fun t _ => (lipschitz_revVf hc V t).lipschitzOnWith,
      fun z _ => (continuous_revVf_time hV hc z).continuousOn, ?_, ?_⟩
    · intro t _ z _
      rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs, revVf, abs_neg]
      exact abs_realDrift_le hc _
    · simp only [ht0_coe, sub_zero, NNReal.coe_zero, max_eq_left hT,
        Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 2 / c),
        Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 2 / c * T), le_refl]
  have hx : x ∈ Metric.closedBall x ((0 : ℝ≥0) : ℝ) := Metric.mem_closedBall_self (le_refl _)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, ?_⟩
  · show α.compProj (t0 : ℝ) = x
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t0.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
      x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- A continuous nonvanishing function on `[0, T]`, positive at `0`, is positive. -/
theorem pos_of_ne {f : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hne : ∀ s ∈ Icc (0 : ℝ) T, f s ≠ 0) (h0 : 0 < f 0) : ∀ s ∈ Icc (0 : ℝ) T, 0 < f s := by
  intro s hs
  by_contra hneg
  push Not at hneg
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1 (hc.mono (Icc_subset_Icc_right hs.2))
    (show (0 : ℝ) ∈ Icc (f s) (f 0) from ⟨hneg, h0.le⟩)
  exact hne r ⟨hr.1, hr.2.trans hs.2⟩ hr0

/-- **Comparison for the real reverse flow.** If `b₀ > V 0` is not hit on `[0, T]` and `b > b₀`,
then `b` is not hit on `[0, T]`. -/
theorem exists_isRealRevSol_of_lt {V : ℝ → ℝ} (hV : Continuous V) {T b₀ b : ℝ} (hT : 0 ≤ T)
    (hb₀ : V 0 < b₀) (hb : b₀ < b) {u : ℝ → ℝ} (hu : IsRealRevSol V b₀ T u) :
    ∃ w, IsRealRevSol V b T w := by
  have hu0 : u 0 = b₀ - V 0 := QuantumZipper.RealLine.isRealRevSol_zero hu hT
  have hpos := pos_of_ne hu.1 (fun s hs => (hu.2 s hs).1) (by rw [hu0]; linarith)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hu.1
  set c := u t₀ with hc_def
  have hc : 0 < c := hpos t₀ ht₀
  have hcle : ∀ t ∈ Icc (0 : ℝ) T, c ≤ u t := fun t ht => hmin ht
  set V2 : ℝ → ℝ := fun s => u s + V s with hV2_def
  have hV2 : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt V2 (revVf V c t (V2 t)) (Icc 0 T) t := by
    intro t ht
    have hval : revVf V c t (V2 t) = -2 / u t := by
      simp only [revVf, hV2_def, add_sub_cancel_right, realDrift_of_le (hcle t ht), neg_div]
    rw [hval]
    exact QuantumZipper.RealLine.isRealRevSol_hasDerivWithinAt hu ht
  obtain ⟨V1, hV10, hV1⟩ := exists_revVf_sol hV hc hT b
  have hV1c : ContinuousOn V1 (Icc 0 T) := fun t ht => (hV1 t ht).continuousWithinAt
  have hV2c : ContinuousOn V2 (Icc 0 T) := fun t ht => (hV2 t ht).continuousWithinAt
  have hd0 : V2 0 < V1 0 := by
    show u 0 + V 0 < V1 0
    rw [hu0, hV10]
    linarith
  have hclaim : ∀ t ∈ Icc (0 : ℝ) T, V2 t < V1 t := by
    intro t ht
    by_contra hcon'
    have hcon := not_lt.1 hcon'
    obtain ⟨t1, ht1, ht1eq⟩ : ∃ t1 ∈ Icc 0 t, (fun s => V1 s - V2 s) t1 = 0 := by
      have := intermediate_value_Icc' ht.1 ((hV1c.sub hV2c).mono (Icc_subset_Icc_right ht.2))
      exact this ⟨by show V1 t - V2 t ≤ 0; linarith, by show 0 ≤ V1 0 - V2 0; linarith⟩
    simp only at ht1eq
    have ht1pos : 0 < t1 := lt_of_le_of_ne ht1.1 (fun h => by rw [← h] at ht1eq; linarith)
    have hsub : Icc 0 t1 ⊆ Icc 0 T := Icc_subset_Icc_right (ht1.2.trans ht.2)
    have hIic : ∀ {f : ℝ → ℝ},
        (∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (revVf V c s (f s)) (Icc 0 T) s) →
        ∀ s ∈ Ioc (0 : ℝ) t1, HasDerivWithinAt f (revVf V c s (f s)) (Iic s) s :=
      fun h s hs => (h s (hsub (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE hs.1)
          (Icc_subset_Icc_right (hs.2.trans (ht1.2.trans ht.2))))
    have heq := ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun s _ => (lipschitz_revVf hc V s).lipschitzOnWith)
      (hV1c.mono hsub) (hIic hV1) (fun _ _ => mem_univ _)
      (hV2c.mono hsub) (hIic hV2) (fun _ _ => mem_univ _) (by linarith : V1 t1 = V2 t1)
    have := heq ⟨le_rfl, ht1pos.le⟩
    linarith
  have hwc : ∀ t ∈ Icc (0 : ℝ) T, c ≤ V1 t - V t := fun t ht => by
    have h1 := hclaim t ht
    have h2 := hcle t ht
    simp only [hV2_def] at h1
    linarith
  set w : ℝ → ℝ := fun s => V1 s - V s with hw_def
  have hwcont : ContinuousOn w (Icc 0 T) := hV1c.sub hV.continuousOn
  refine ⟨w, hwcont, fun t ht => ⟨(hc.trans_le (hwc t ht)).ne', ?_⟩⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt V1 (-2 / w s) s := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have h := (hV1 s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have e : revVf V c s (V1 s) = -2 / w s := by
      simp only [revVf, hw_def, realDrift_of_le (hwc s hsT), neg_div]
    rwa [e] at h
  have hint : IntervalIntegrable (fun s => -2 / w s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_const.div (hwcont.mono hsub)
      fun s hs => (hc.trans_le (hwc s (hsub hs))).ne'
  have key := integral_eq_sub_of_hasDerivAt_of_le ht.1 (hV1c.mono hsub) hderiv hint
  have hneg : (∫ s in (0 : ℝ)..t, -2 / w s) = -∫ s in (0 : ℝ)..t, 2 / w s := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    ring
  rw [hV10] at key
  show V1 t - V t = b - V t - ∫ s in (0 : ℝ)..t, 2 / w s
  linarith

/-! ### Forward real solutions -/

/-- A real forward solution from `x` on `[0, t]`: `uf s = g_s(x) - W_s`. -/
def FwdSol (W : ℝ → ℝ) (x t : ℝ) (uf : ℝ → ℝ) : Prop :=
  ContinuousOn uf (Icc 0 t) ∧
    ∀ s ∈ Icc (0 : ℝ) t, uf s ≠ 0 ∧ uf s = x - W s + ∫ r in (0 : ℝ)..s, 2 / uf r

variable {W : ℝ → ℝ} {x y t : ℝ} {uf uy : ℝ → ℝ}

theorem FwdSol.zero (hW0 : W 0 = 0) (ht : 0 ≤ t) (h : FwdSol W x t uf) : uf 0 = x := by
  rw [(h.2 0 ⟨le_rfl, ht⟩).2, integral_same, hW0]
  ring

theorem FwdSol.rev (ht : 0 ≤ t) (h : FwdSol W x t uf) :
    IsRealRevSol (rev W t) (uf t) t (fun s => uf (t - s)) :=
  isRealRevSol_timeRev ht h.1 h.2

theorem FwdSol.pos (hW0 : W 0 = 0) (ht : 0 ≤ t) (hx : 0 < x) (h : FwdSol W x t uf) :
    0 < uf t :=
  pos_of_ne h.1 (fun s hs => (h.2 s hs).1) (by rw [h.zero hW0 ht]; exact hx) t ⟨ht, le_rfl⟩

/-- Leo's forward solution from a real point is real: its real part is a `FwdSol`. -/
theorem fwdSol_of_isForwardSol (hW : Continuous W) (ht : 0 ≤ t) {v : ℝ → ℂ}
    (hv : QuantumZipper.IsForwardSol W (x : ℂ) t v) : FwdSol W x t (fun s => (v s).re) := by
  have him := QuantumZipper.im_isForwardSol_real hW ht hv
  have hreal : ∀ s ∈ Icc (0 : ℝ) t, v s = (((v s).re : ℝ) : ℂ) := fun s hs =>
    Complex.ext (by simp) (by simp [him s hs])
  refine ⟨Complex.continuous_re.comp_continuousOn hv.1, fun s hs => ⟨?_, ?_⟩⟩
  · intro h0
    have h0' : (v s).re = 0 := h0
    apply (hv.2 s hs).1
    rw [hreal s hs, h0', Complex.ofReal_zero]
  · have hsub : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hcongr : (∫ r in (0 : ℝ)..s, (2 : ℂ) / v r) =
        ∫ r in (0 : ℝ)..s, (((2 / (v r).re : ℝ)) : ℂ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      rw [hreal r (hsub hr), Complex.ofReal_re]
      norm_cast
    have e := (hv.2 s hs).2
    rw [hcongr, intervalIntegral.integral_ofReal] at e
    have e' := congrArg Complex.re e
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at e'
    exact e'

theorem rev_zero (t : ℝ) : rev W t 0 = 0 := by
  simp [rev]

/-- Forward real solutions keep their order. -/
theorem FwdSol.lt (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy : FwdSol W y t uy)
    (hx : FwdSol W x t uf) (hyx : y < x) : uy t < uf t := by
  have Rx := hx.rev ht
  have Ry := hy.rev ht
  by_contra hcon
  push Not at hcon
  rcases hcon.lt_or_eq with hlt | heq
  · have h := QuantumZipper.RealLine.isRealRevSol_lt (continuous_rev hW t) ht Rx Ry hlt
    simp only [sub_self] at h
    rw [hx.zero hW0 ht, hy.zero hW0 ht] at h
    linarith
  · rw [heq] at Rx
    have h := QuantumZipper.RealLine.isRealRevSol_unique (continuous_rev hW t) ht Rx Ry
      ⟨ht, le_rfl⟩
    simp only [sub_self] at h
    rw [hx.zero hW0 ht, hy.zero hW0 ht] at h
    linarith

/-- **The unhit real interval.** Every real `b > g_t(y) - W_t` (`y > 0` not swallowed by time `t`)
is not hit by the reverse flow of the time-reversed increment on `[0, t]`. -/
theorem unhit (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy0 : 0 < y)
    (hy : FwdSol W y t uy) {b : ℝ} (hb : uy t < b) : ∃ u, IsRealRevSol (rev W t) b t u :=
  exists_isRealRevSol_of_lt (continuous_rev hW t) ht
    (by rw [rev_zero]; exact hy.pos hW0 ht hy0) hb (hy.rev ht)

/-- The real reverse map sends `b > g_t(y) - W_t` to the right of `y`. -/
theorem lt_realRevMap (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy : FwdSol W y t uy)
    {b : ℝ} (hb : uy t < b) {u : ℝ → ℝ} (hu : IsRealRevSol (rev W t) b t u) :
    y < realRevMap (rev W t) t b := by
  rw [QuantumZipper.RealLine.realRevMap_eq (continuous_rev hW t) hu ht le_rfl]
  have h := QuantumZipper.RealLine.isRealRevSol_lt (continuous_rev hW t) ht (hy.rev ht) hu hb
  simp only [sub_self] at h
  rwa [hy.zero hW0 ht] at h

theorem re_gt {a r : ℝ} {z : ℂ} (hz : z ∈ ball ((a : ℝ) : ℂ) r) : a - r < z.re := by
  rw [mem_ball, Complex.dist_eq] at hz
  have h1 := Complex.abs_re_le_norm (z - a)
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  have h2 := neg_abs_le (z.re - a)
  linarith

/-! ### Avoidance -/

/-- **Avoidance.** The extended inverse map at time `t` sends `ℍ̄ ∩ B(a, r)`, with
`a - r ≥ g_t(y) - W_t`, off every set whose points in `ℍ` lie in the closure of the hull and
whose real points lie in `(-∞, y]`. -/
theorem avoid (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy0 : 0 < y)
    (hy : FwdSol W y t uy) {a r : ℝ} (hra : uy t ≤ a - r) {K : Set ℂ}
    (hKhull : ∀ w ∈ K, 0 < w.im → w ∈ closure (fwdHull W t))
    (hKreal : ∀ w ∈ K, w.im ≤ 0 → w.re ≤ y) :
    ∀ z ∈ Hbar ∩ ball ((a : ℝ) : ℂ) r, ext (rev W t) t z ∉ K := by
  rintro z ⟨-, hzb⟩ hzK
  by_cases hz : 0 < z.im
  · rw [ext_of_pos hz] at hzK
    have hzH : z ∈ H := hz
    have e : revMap (rev W t) t z = fwdMapInv W t z :=
      (QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 ht hzH).symm
    rw [e] at hzK
    have hmem := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hzH
    have hcl := hKhull _ hzK hmem.1
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hcl _
      (QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW ht) hmem
    exact hw1.2 hw2
  · rw [ext_of_nonpos (not_lt.1 hz)] at hzK
    have hb : uy t < z.re := lt_of_le_of_lt hra (re_gt hzb)
    obtain ⟨u, hu⟩ := unhit hW hW0 ht hy0 hy hb
    have h1 := lt_realRevMap hW hW0 ht hy hb hu
    have h2 := hKreal _ hzK (by rw [Complex.ofReal_im])
    rw [Complex.ofReal_re] at h2
    linarith

/-- **The Koebe step** (IG.tex 3595-3596). For `0 < y < x` not swallowed by time `t`, with
`r = (g_t(x) - W_t) - (g_t(y) - W_t)`:
`c₀ r / g_t'(x) ≤ dist(x, K)` for every nonempty `K ⊆ ℍ̄` whose points in `ℍ` lie in the
closure of the hull and whose real points lie in `(-∞, y]`. -/
theorem koebe_dist (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hy0 : 0 < y) (hyx : y < x)
    (hx : FwdSol W x t uf) (hy : FwdSol W y t uy) {K : Set ℂ} (hKne : K.Nonempty)
    (hKH : ∀ w ∈ K, 0 ≤ w.im) (hKhull : ∀ w ∈ K, 0 < w.im → w ∈ closure (fwdHull W t))
    (hKreal : ∀ w ∈ K, w.im ≤ 0 → w.re ≤ y) :
    QuantumZipper.CA.Koebe.koebeCovConst * (uf t - uy t) *
        Real.exp (∫ s in (0 : ℝ)..t, 2 / (uf s) ^ 2) ≤ infDist (x : ℂ) K := by
  have hlt := hy.lt hW hW0 ht hx hyx
  have hra : uy t ≤ uf t - (uf t - uy t) := by linarith
  refine koebe_fwd hW hW0 ht (sub_pos.2 hlt) hx.1 hx.2 (fun b hb => ?_) hKne hKH
    (avoid hW hW0 ht hy0 hy hra hKhull hKreal)
  have h := re_gt hb
  rw [Complex.ofReal_re] at h
  exact unhit hW hW0 ht hy0 hy (by linarith)

end IGBlueprint.Lib.N9_2Unhit
