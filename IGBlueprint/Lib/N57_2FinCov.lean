import IGBlueprint.Lib.N57_2FinInD
import IGBlueprint.Lib.N60_2FinCov
import IGBlueprint.Lib.N23_1FinFold

/-!
# Node 57.2: the lift of a radial path to the cover

`wp w` is the point of the cover with the coordinate `w` (the closed upper half-plane, `wp 0 = pole`, `wp ∞ = 0`). `lc r t`: the lifted tip,
which starts at `0`. `liftF r`: the lifted path on the clock of `r.path`; it ends at `0`. `lift_ok`: its curve is a lift. `lift_unique`: it is the
only one, since the path rests on no interval. `fullLift_eq`: so the full lift of the tree is this curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N59_2Fin (wc wc_pole continuousAt_wc continuousAt_value value_pt coverDisk_exchange)
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj up_tendsto ofFun_reparam ofFun_run Clk Clocked exists_clocked map_ofFun contOn_image)
open IGBlueprint.Lib.N60_2Fin (up_wc up_closure cis_ne)

/-- The point of the cover with the coordinate `w`. -/
def wp (w : ℂ) : Sph := exchange (pt w)

theorem wp_up (w : ℂ) : wp w = up (Complex.I * w) := by
  unfold wp up
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem wp_zero : wp 0 = pole := N59_2Fin.exchange_zero

theorem wp_cont : Continuous wp := N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe

theorem wp_inj : Function.Injective wp := fun a b h => by
  have := congrArg exchange h
  unfold wp at this
  rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
  exact OnePoint.coe_injective this

theorem wp_ne (w : ℂ) : wp w ≠ pt 0 := by rw [wp_up]; exact up_ne _

theorem wp_wc {x : Sph} (hx : x ≠ pt 0) : wp (wc x) = x := (N59_2Fin.eq_exchange hx).symm

theorem wp_closure {w : ℂ} (h : 0 ≤ w.im) : wp w ∈ closure half := by
  rw [wp_up]; exact up_closure (by simpa using h)

theorem wp_tendsto {ι : Type} {l : Filter ι} {w : ι → ℂ} (h : Tendsto (fun i => ‖w i‖) l atTop) : Tendsto (fun i => wp (w i)) l (𝓝 (pt 0)) := by
  simp only [wp_up]
  exact up_tendsto (by simpa using h)

theorem cover_wp (u w : ℂ) : coverDisk u (wp w) = pt (cis (2 * u.arg) * Complex.exp (Complex.I * w)) := coverDisk_exchange u w

/-! ### The lifted path -/

/-- The lifted tip, moved to start at `0`. -/
def lc (r : Radial) (t : ℝ≥0) : ℂ := radialCoverTip r.W t - r.W 0

/-- The lifted path on the clock of `r.path`. -/
def liftF (r : Radial) (s : ℝ) : Sph := if s < 1 then wp (lc r (s / (1 - s)).toNNReal) else pt 0

/-- The lifted path. -/
def liftC (r : Radial) : Curve := Curve.ofFun (liftF r)

section Lift

variable {r : Radial} (h : Whole r) (hA : AllGen r.W)
include h hA

omit h in
theorem lc_exp (u : ℂ) (h0 : r.W 0 = 2 * u.arg) (t : ℝ≥0) : cis (2 * u.arg) * Complex.exp (Complex.I * lc r t) = r.tip t := by
  show _ = radialTip r.W t
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t)]
  unfold cis lc
  rw [← Complex.exp_add, h0]
  congr 1
  push_cast; ring

omit h in
theorem lc_im (t : ℝ≥0) : 0 ≤ (lc r t).im := by
  have := N23_1Fin.radialCoverTip_im_nonneg' hA 0 t
  rw [N23_1Fin.shiftW_zero] at this
  unfold lc; simpa using this

omit h in
theorem lc_cont : Continuous (lc r) := (continuous_coverTip hA).sub continuous_const

omit h in
theorem lc_zero : lc r 0 = 0 := by unfold lc; rw [radialCoverTip_zero hA.cont (hA.gen0 0), sub_self]

/-- The lifted tip goes to infinity. -/
theorem lc_atTop : Tendsto (fun t => ‖lc r t‖) atTop atTop := by
  have h1 : Tendsto (fun t => ‖r.tip t‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h.lim.norm, Eventually.of_forall fun t => ?_⟩
    show 0 < ‖radialTip r.W t‖
    rw [← radialCoverTip_exp hA.cont (hA.gen0 t)]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  have h2 := (Real.tendsto_log_nhdsGT_zero.comp h1)
  have h3 : ∀ t, Real.log ‖r.tip t‖ = -(lc r t).im := fun t => by
    show Real.log ‖radialTip r.W t‖ = _
    rw [← radialCoverTip_exp hA.cont (hA.gen0 t), N23_1Fin.norm_exp_I_mul, Real.log_exp]; unfold lc; simp
  refine tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_im_le_norm _)) (f := fun t => (lc r t).im) ?_
  have h4 := tendsto_neg_atBot_atTop.comp h2
  refine h4.congr fun t => ?_
  show -Real.log ‖r.tip t‖ = _
  rw [h3, neg_neg]

theorem liftF_cont : ContinuousOn (liftF r) (Icc 0 1) := by
  have hg : Continuous fun t => wp (lc r t) := wp_cont.comp (lc_cont hA)
  intro u hu
  rcases hu.2.lt_or_eq with h1 | h1
  · have hev : liftF r =ᶠ[𝓝 u] fun v => wp (lc r (v/(1-v)).toNNReal) := by
      filter_upwards [Iio_mem_nhds h1] with v hv
      exact ite_eq_left hv
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hev.symm)
    refine hg.continuousAt.comp (f := fun v : ℝ => (v/(1-v)).toNNReal) (continuous_real_toNNReal.continuousAt.comp ?_)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
  · subst h1
    show Tendsto (liftF r) _ (𝓝 (liftF r 1))
    rw [show liftF r 1 = pt 0 from ite_eq_right (lt_irrefl _)]
    have e : Icc (0:ℝ) 1 = Ico 0 1 ∪ {1} := (Ico_union_right zero_le_one).symm
    rw [e, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have h2 : Tendsto (fun v : ℝ => (v/(1-v)).toNNReal) (𝓝[Ico 0 1] 1) atTop := by
        refine tendsto_real_toNNReal_atTop.comp ?_
        have h3 : Tendsto (fun v : ℝ => 1 - v) (𝓝[Ico 0 1] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv => sub_pos.2 hv.2⟩
          have : Tendsto (fun v : ℝ => 1 - v) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h4 : Tendsto (fun v : ℝ => v) (𝓝[Ico 0 1] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
        exact h4.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h3)
      refine (wp_tendsto ((lc_atTop h hA).comp h2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (ite_eq_left hv.2).symm
    · rw [nhdsWithin_singleton]
      have : liftF r 1 = pt 0 := ite_eq_right (lt_irrefl _)
      rw [tendsto_pure_left]; intro s hs; rw [this]; exact mem_of_mem_nhds hs

omit h in
theorem liftF_cover (u : ℂ) (h0 : r.W 0 = 2 * u.arg) (s : ℝ) : coverDisk u (liftF r s) = pathF r s := by
  unfold liftF pathF
  split_ifs
  · rw [cover_wp, lc_exp hA u h0]
  · exact ite_eq_left rfl

omit h hA in
theorem liftF_ne {s : ℝ} (hs : s < 1) : liftF r s ≠ pt 0 := by unfold liftF; rw [ite_eq_left hs]; exact wp_ne _

omit h hA in
theorem liftF_one : liftF r 1 = pt 0 := ite_eq_right (lt_irrefl _)

omit h in
theorem liftF_zero : liftF r 0 = pole := by
  unfold liftF
  rw [ite_eq_left zero_lt_one, zero_div, Real.toNNReal_zero, lc_zero hA, wp_zero]

omit h in
theorem liftF_mem (s : ℝ) : liftF r s ∈ closure half := by
  unfold liftF
  split_ifs
  · exact wp_closure (lc_im hA _)
  · exact StrongMarkov.pt_mem_closure_half' le_rfl

/-- **The curve is a lift**; it ends at `0` and is at `0` only at its end. -/
theorem lift_ok (u : ℂ) (h0 : r.W 0 = 2 * u.arg) : (liftC r).liftsFrom u r.path ∧ (liftC r).finish = pt 0 ∧ (liftC r).times (pt 0) = {1} ∧
    (liftC r).start = pole ∧ (liftC r).trace ⊆ closure half := by
  have hX := liftF_cont h hA
  obtain ⟨φ, hφ⟩ := exists_clocked hX
  obtain ⟨ψ, hψ⟩ := exists_clocked h.cont_path
  have he := liftF_cover hA u h0
  have hP : ContinuousOn (fun s => coverDisk u (liftF r s)) (Icc 0 1) := by simp only [he]; exact h.cont_path
  have hst : (liftC r).start = pole := hφ.start.trans (liftF_zero hA)
  have htr : (liftC r).trace ⊆ closure half := by
    unfold liftC; rw [hφ.trace]; rintro _ ⟨s, hs, rfl⟩; exact liftF_mem hA s
  refine ⟨⟨?_, hst, htr, ?_, ?_, ?_⟩, hφ.finish.trans liftF_one, ?_, hst, htr⟩
  · rw [path_def, hψ.start, ← he, liftF_zero hA, ← wp_zero, cover_wp, mul_zero, Complex.exp_zero, mul_one]; rfl
  · intro h1
    obtain ⟨s, hs, e⟩ := hφ.openTrace h1
    exact liftF_ne hs.2 e
  · unfold liftC; rw [hφ.trace]; exact contOn_image hX hP
  · unfold liftC; rw [map_ofFun hX hP, path_def]; simp only [he]
  · ext t
    constructor
    · rintro ⟨ht, e⟩
      obtain ⟨s, hs, rfl⟩ := hφ.surj ht
      have e : (Curve.ofFun (liftF r)).run (φ s) = pt 0 := e
      rw [hφ.run s hs] at e
      have : s = 1 := le_antisymm hs.2 (not_lt.1 fun h1 => liftF_ne h1 e)
      rw [this]; exact hφ.one
    · intro ht
      rw [mem_singleton_iff.1 ht]
      exact ⟨⟨zero_le_one, le_rfl⟩, hφ.finish.trans liftF_one⟩

/-! ### The lift is unique -/

omit hA in
/-- The clock of the radial path is strictly increasing, so it has an inverse. -/
theorem clock_inv : ∃ φ ι : ℝ → ℝ, Clocked (pathF r) φ ∧ Clk ι ∧ ∀ t ∈ Icc (0:ℝ) 1, φ (ι t) = t := by
  obtain ⟨φ, hφ⟩ := exists_clocked h.cont_path
  have hsm : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => by
    have h1a : 0 < 1 - a := by linarith
    -- a point strictly between
    set m := (a + b) / 2
    have hm : a < m ∧ m < b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have h1m : 0 < 1 - m := by linarith
    have hlt : a / (1 - a) < m / (1 - m) := by rw [div_lt_div_iff₀ h1a h1m]; nlinarith [hm.1]
    have hnn : (a / (1 - a)).toNNReal < (m / (1 - m)).toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff_of_nonneg (div_nonneg ha h1a.le)).2 hlt
    obtain ⟨x, hx, hne⟩ := h.moves hnn
    have hx1 : a / (1 - a) ≤ x := Real.toNNReal_le_iff_le_coe.1 hx.1
    have hx2 : (x:ℝ) ≤ m / (1 - m) := by
      have := NNReal.coe_le_coe.2 hx.2
      rwa [Real.coe_toNNReal _ (div_nonneg (by linarith [hm.1]) h1m.le)] at this
    have hx0 : (0:ℝ) < 1 + x := by positivity
    have e1 : (x:ℝ) / (1 + x) / (1 - x / (1 + x)) = x := by field_simp; ring
    have e2 : (x:ℝ) / (1 + x) < 1 := (div_lt_one hx0).2 (by linarith)
    refine ⟨x / (1 + x), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hx0]; rw [div_le_iff₀ h1a] at hx1; nlinarith
    · refine le_trans ?_ hm.2.le
      rw [div_le_iff₀ hx0]; rw [le_div_iff₀ h1m] at hx2; nlinarith
    · show pathF r _ ≠ pathF r a
      unfold pathF
      rw [ite_eq_left e2, ite_eq_left (by linarith), e1, Real.toNNReal_coe]
      exact fun e => hne (OnePoint.coe_injective e)
  have hinv : ∀ t ∈ Icc (0:ℝ) 1, Function.invFunOn φ (Icc 0 1) t ∈ Icc (0:ℝ) 1 ∧ φ (Function.invFunOn φ (Icc 0 1) t) = t := fun t ht =>
    ⟨Function.invFunOn_mem (hφ.surj ht), Function.invFunOn_eq (hφ.surj ht)⟩
  refine ⟨φ, Function.invFunOn φ (Icc 0 1), hφ, ⟨fun a ha b hb hab => ?_, fun t ht => (hinv t ht).1, fun s hs => ?_⟩, fun t ht => (hinv t ht).2⟩
  · by_contra hn
    have := hsm (hinv b hb).1 (hinv a ha).1 (not_le.1 hn)
    rw [(hinv a ha).2, (hinv b hb).2] at this
    exact absurd hab (not_le.2 this)
  · exact ⟨φ s, hφ.maps hs, hsm.injOn (hinv _ (hφ.maps hs)).1 hs (hinv _ (hφ.maps hs)).2⟩

/-- **The lift is unique.** -/
theorem lift_unique (u : ℂ) (h0 : r.W 0 = 2 * u.arg) {Y : Curve} (hY : Y.liftsFrom u r.path) : Y = liftC r := by
  obtain ⟨-, hst, -, hop, hc, hm⟩ := hY
  obtain ⟨φ, ι, hφ, hι, hi⟩ := clock_inv h
  have hYr := N59_2Fin.continuous_run Y
  have hF : ContinuousOn (fun s => coverDisk u (Y.run s)) (Icc 0 1) := hc.comp hYr.continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_clocked hF
  have hψr : ∀ s ∈ Icc (0:ℝ) 1, r.path.run (ψ s) = coverDisk u (Y.run s) := fun s hs => by
    have h1 := hψ.run s hs
    rwa [show Curve.ofFun (fun s => coverDisk u (Y.run s)) = r.path from hm] at h1
  have hη : Clk (ι ∘ ψ) := ⟨fun a ha b hb hab => hι.mono (hψ.maps ha) (hψ.maps hb) (hψ.mono ha hb hab),
    fun s hs => hι.maps (hψ.maps hs), hι.surj.comp hψ.surj⟩
  have hkey : ∀ s ∈ Icc (0:ℝ) 1, coverDisk u (Y.run s) = pathF r (ι (ψ s)) := fun s hs => by
    rw [← hψr s hs, ← hφ.run _ (hι.maps (hψ.maps hs)), hi _ (hψ.maps hs), ← path_def]
  have hYne : ∀ s ∈ Ico (0:ℝ) 1, Y.run s ≠ pt 0 := fun s hs e => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1] at e
      have h2 : Y.start = pt 0 := e
      rw [hst] at h2
      exact OnePoint.coe_ne_infty _ h2.symm
    · exact hop ⟨s, ⟨h1, hs.2⟩, e⟩
  have hexp : ∀ s ∈ Ico (0:ℝ) 1, coverDisk u (Y.run s) = pt (cis (2 * u.arg) * Complex.exp (Complex.I * wc (Y.run s))) := fun s hs => by
    conv_lhs => rw [← wp_wc (hYne s hs)]
    exact cover_wp u _
  have hη1 : ∀ s ∈ Ico (0:ℝ) 1, ι (ψ s) < 1 := fun s hs => by
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
    refine lt_of_le_of_ne (hη.maps hs').2 fun e => ?_
    have h1 := hkey s hs'
    rw [show ι (ψ s) = 1 from e, hexp s hs] at h1
    unfold pathF at h1
    rw [ite_eq_right (lt_irrefl _)] at h1
    exact mul_ne_zero (cis_ne _) (Complex.exp_ne_zero _) (OnePoint.coe_injective h1)
  have hrun : ∀ s ∈ Icc (0:ℝ) 1, liftF r (ι (ψ s)) = Y.run s := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    · have hsub : ∀ t ∈ Icc (0:ℝ) s, t ∈ Ico (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt h1⟩
      have hsub' : ∀ t ∈ Icc (0:ℝ) s, t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans h1.le⟩
      have hE : ContinuousOn (fun t => lc r (ι (ψ t) / (1 - ι (ψ t))).toNNReal) (Icc 0 s) := by
        refine (lc_cont hA).comp_continuousOn (continuous_real_toNNReal.comp_continuousOn ?_)
        exact (hη.cont.mono hsub').div (continuousOn_const.sub (hη.cont.mono hsub')) fun t ht => (sub_pos.2 (hη1 t (hsub t ht))).ne'
      have hW : ContinuousOn (fun t => wc (Y.run t)) (Icc 0 s) := fun t ht =>
        ContinuousAt.comp_continuousWithinAt (g := wc) (continuousAt_wc (hYne t (hsub t ht))) hYr.continuousWithinAt
      have h2 := N49_3Fin.lift_const (θ := fun t => Complex.I * wc (Y.run t))
        (θ' := fun t => Complex.I * lc r (ι (ψ t) / (1 - ι (ψ t))).toNNReal) (t := s) hs.1 (continuousOn_const.mul hW) (continuousOn_const.mul hE)
        (fun t ht => by
          have h3 := hkey t (hsub' t ht)
          rw [hexp t (hsub t ht)] at h3
          unfold pathF at h3
          rw [ite_eq_left (hη1 t (hsub t ht)), ← lc_exp hA u h0] at h3
          exact mul_left_cancel₀ (cis_ne _) (OnePoint.coe_injective h3)) ⟨hs.1, le_rfl⟩
      have e0 : ι (ψ 0) = 0 := hη.zero
      have e1 : wc (Y.run 0) = 0 := by rw [show Y.run 0 = pole from hst, wc_pole]
      rw [e0, e1, zero_div, Real.toNNReal_zero, lc_zero hA, sub_self] at h2
      have h3 : lc r (ι (ψ s) / (1 - ι (ψ s))).toNNReal = wc (Y.run s) := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
      unfold liftF
      rw [ite_eq_left (hη1 s ⟨hs.1, h1⟩), h3, wp_wc (hYne s ⟨hs.1, h1⟩)]
    · subst h1
      have e0 : ι (ψ 1) = 1 := hη.one
      rw [e0, liftF_one]
      by_contra hne
      have h1 := hkey 1 hs
      rw [e0] at h1
      have hne' : Y.run 1 ≠ pt 0 := fun h => hne h.symm
      unfold pathF at h1
      rw [ite_eq_right (lt_irrefl _), ← wp_wc hne', cover_wp] at h1
      exact mul_ne_zero (cis_ne _) (Complex.exp_ne_zero _) (OnePoint.coe_injective h1)
  exact (ofFun_run Y).symm.trans (ofFun_reparam (liftF_cont h hA) hη hrun)

/-- **The chosen lift is the explicit curve.** -/
theorem trace_eq (u : ℂ) (h0 : r.W 0 = 2 * u.arg) : coverTrace u r.path = liftC r :=
  lift_unique h hA u h0 (Classical.epsilon_spec (p := fun X : Curve => X.liftsFrom u r.path) ⟨_, (lift_ok h hA u h0).1⟩)

end Lift

end IGBlueprint.Lib.N57_2Fin
