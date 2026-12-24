import IGBlueprint.Lib.N72_9FinCovArg
import IGBlueprint.Lib.N72_9FinCovSet
import IGBlueprint.Lib.N77_3FinThr

/-!
# Node 72.9, `CoverStep`: the lifted path up to the full fusion

`lift_axis`: the points of the lifted path on the imaginary axis of the logarithmic coordinate are one closed turn, whose ends are the two lifts of the fusion point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinCov
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.Lib.N72_2Fin.Fo (w_dom w_zero)

local notation "𝕀" => unitInterval

/-- A point of the axis. -/
def ax (y : ℝ) : Sph := kp ((y : ℂ) * Complex.I)

theorem ax_cont : Continuous ax := kp_cont.comp (by fun_prop)

theorem ax_inj : Function.Injective ax := fun a b h => by
  have := mul_right_cancel₀ Complex.I_ne_zero (kp_inj h); exact_mod_cast this

theorem ax_zero : ax 0 = pole := by unfold ax; rw [Complex.ofReal_zero, zero_mul, kp_zero]

theorem proj_ax (y : ℝ) : coneProjection (ax y) = cpt y := proj_kp _

theorem proj_source : coneProjection (pt 0) = pt 0 := by
  show dilation (-1) (coverDisk Complex.I (pt 0)) = _
  unfold coverDisk
  rw [ite_eq_left rfl]
  show pt (((-1 : ℝ) : ℂ) * 0) = _
  rw [mul_zero]

theorem cis_eq_iff {a b : ℝ} : cis a = cis b ↔ ∃ n : ℤ, a = b + n * (2 * π) := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have := congrArg Complex.im h
  simpa using this

theorem cis_ne (y : ℝ) : cis y ≠ 0 := Complex.exp_ne_zero _

/-- **A point of the cover over the circle is on the axis.** -/
theorem ax_of_proj {x : Sph} {y : ℝ} (h : coneProjection x = cpt y) : ∃ n : ℤ, x = ax (y + n * (2 * π)) := by
  have h0 : x ≠ pt 0 := by
    rintro rfl
    rw [proj_source] at h
    exact cis_ne y (OnePoint.coe_injective h).symm
  rw [← kp_kv h0, proj_kp] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h)
  refine ⟨n, ?_⟩
  rw [← kp_kv h0, hn]
  unfold ax
  congr 1; push_cast; ring

theorem kv_ax (y : ℝ) : (kv (ax y)).im = y := by unfold ax; rw [kv_kp]; simp

theorem argOf_kv {x : Sph} {z : ℂ} (h0 : x ≠ pt 0) (h : coneProjection x = pt z) : ArgOf (kv x).im z := by
  rw [← kp_kv h0, proj_kp] at h
  have h1 : Complex.exp (kv x) = z := OnePoint.coe_injective h
  rw [← h1]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

variable {r : Radial} {T : ℝ≥0} {X : Curve}

theorem zero_off (hr : Whole r) (t : ℝ≥0) : (0 : ℂ) ∉ r.trace t := by
  have h := w_zero hr t
  rw [w_dom hr] at h
  exact (connectedComponentIn_subset _ _ h).2

/-- **Two points of the lifted path over one point: one of them is the end.** -/
theorem lift_uni (h : Swept r T) (hc : ContinuousOn coneProjection X.trace) (hX : X.map coneProjection = r.arc T) {s s' : ℝ} (hs : s ∈ 𝕀) (hs' : s' ∈ 𝕀) (hss : s < s')
    (he : coneProjection (X.run s) = coneProjection (X.run s')) (hne : X.run s ≠ X.run s') : X.run s' = X.finish := by
  have hr := h.whole
  obtain ⟨φ, a1, a2, a3, -, a5, -⟩ := N77_3Fin.Sup.map_clock hc
  have hrun := N17_2Window.continuous_run X
  have hmem : ∀ u ∈ 𝕀, X.run u ∈ X.trace := fun u hu => ⟨u, hu, rfl⟩
  have hT0 : 0 < T := by
    rcases eq_zero_or_pos T with h0 | h0
    · exfalso
      obtain ⟨u, hu, e⟩ := h.all 0
      obtain ⟨u', hu', e'⟩ := h.all π
      rw [h0] at hu hu'
      have h1 : u = u' := (le_antisymm hu.2 zero_le).trans (le_antisymm hu'.2 zero_le).symm
      have h2 : cis 0 = cis π := by rw [← e, ← e', h1]
      unfold cis at h2
      rw [Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h2
      norm_num at h2
    · exact h0
  have hnz : ∀ u ∈ 𝕀, X.run u ≠ pt 0 := fun u hu e => by
    have h1 : coneProjection (X.run u) ∈ (r.arc T).trace := by rw [← hX, ← a5 u hu]; exact ⟨φ u, a2 hu, rfl⟩
    rw [e, proj_source, hr.arc_trace] at h1
    obtain ⟨z, hz, e2⟩ := h1
    exact zero_off hr T (by rw [← OnePoint.coe_injective e2]; exact hz)
  have hkv : ContinuousOn (fun u => kv (X.run u)) 𝕀 := fun u hu => ((kv_cont (hnz u hu)).comp hrun.continuousAt).continuousWithinAt
  rcases (a2 hs').2.eq_or_lt with h1 | h1
  · -- the clock is at its end: the path does not move any more
    have hconst : ∀ u ∈ Icc s' 1, coneProjection (X.run u) = coneProjection (X.run s') := fun u hu => by
      have hu' : u ∈ 𝕀 := ⟨hs'.1.trans hu.1, hu.2⟩
      rw [← a5 u hu', ← a5 s' hs', h1, le_antisymm (a2 hu').2 (h1 ▸ a1 hs' hu' hu.1)]
    have hI : Icc s' 1 ⊆ 𝕀 := Icc_subset_Icc_left hs'.1
    obtain ⟨z, hz⟩ : ∃ z, coneProjection (X.run s') = pt z := ⟨_, by rw [← kp_kv (hnz s' hs'), proj_kp]⟩
    have key : ∀ u ∈ Icc s' 1, kv (X.run u) = kv (X.run s') := by
      have hdis : ∀ u ∈ Icc s' 1, ∃ n : ℤ, kv (X.run u) = kv (X.run s') + n * (2 * π * Complex.I) := fun u hu => by
        have e := hconst u hu
        rw [← kp_kv (hnz u (hI hu)), ← kp_kv (hnz s' hs'), proj_kp, proj_kp] at e
        exact Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e)
      have h2 : EqOn (fun u => (kv (X.run u)).im) (fun _ => (kv (X.run s')).im) (Icc s' 1) :=
        N5_3LiftBase.arg_lifts_eqOn (D := Icc s' 1) isPreconnected_Icc (f := fun _ => z) (Complex.continuous_im.comp_continuousOn (hkv.mono hI)) continuousOn_const
          (fun u hu => argOf_kv (hnz u (hI hu)) ((hconst u hu).trans hz)) (fun _ _ => argOf_kv (hnz s' hs') hz) ⟨le_rfl, hs'.2⟩ rfl
      intro u hu
      obtain ⟨n, hn⟩ := hdis u hu
      have h3 := h2 hu
      refine Complex.ext ?_ h3
      rw [hn]; simp
    have h4 := key 1 ⟨hs'.2, le_rfl⟩
    show _ = X.run 1
    rw [← kp_kv (hnz s' hs'), ← kp_kv (hnz 1 ⟨zero_le_one, le_rfl⟩), h4]
  · -- before the end there is a continuous argument
    exfalso
    obtain ⟨ψ, b⟩ := N62_7Fin.exists_clocked (hr.cont_arc T)
    obtain ⟨v, hv, ev⟩ := b.surj (a2 hs')
    have hv1 : v < 1 := hv.2.lt_of_ne fun e => by
      rw [e] at ev
      obtain ⟨w, hw, ew⟩ := b.surj (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      have := b.mono hw ⟨zero_le_one, le_rfl⟩ hw.2
      rw [ew, ev] at this; exact absurd h1 (not_lt.2 this)
    set t : ℝ≥0 := ((T : ℝ) * v).toNNReal with ht
    have htT : t < T := by
      exact (Real.toNNReal_lt_iff_lt_coe (mul_nonneg T.coe_nonneg hv.1)).2 (mul_lt_of_lt_one_right (NNReal.coe_pos.2 hT0) hv1)
    obtain ⟨ω, w1, w2⟩ := h.arg t htT
    have hin : ∀ u ∈ Icc 0 s', ∃ z ∈ r.trace t, coneProjection (X.run u) = pt z := fun u hu => by
      have hu' : u ∈ 𝕀 := ⟨hu.1, hu.2.trans hs'.2⟩
      obtain ⟨q, hq, eq⟩ := b.surj (a2 hu')
      obtain ⟨q', hq', hqv, eq'⟩ : ∃ q' ∈ Icc (0 : ℝ) 1, q' ≤ v ∧ ψ q' = φ u := by
        rcases le_total q v with h2 | h2
        · exact ⟨q, hq, h2, eq⟩
        · refine ⟨v, hv, le_rfl, le_antisymm ?_ ?_⟩
          · rw [← eq]; exact b.mono hv hq h2
          · rw [ev]; exact a1 hu' hs' hu.2
      refine ⟨r.tip ((T : ℝ) * q').toNNReal, ⟨_, ⟨zero_le, ?_⟩, rfl⟩, ?_⟩
      · exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hqv T.2)
      · rw [← a5 u hu', hX, ← eq']; exact b.run q' hq'
    have hP : ContinuousOn (fun u => value (coneProjection (X.run u))) (Icc 0 s') := fun u hu => by
      have hu' : u ∈ 𝕀 := ⟨hu.1, hu.2.trans hs'.2⟩
      have h2 : ContinuousWithinAt (fun u => Complex.exp (kv (X.run u))) (Icc 0 s') u :=
        (Complex.continuous_exp.continuousAt.comp_continuousWithinAt (hkv u hu')).mono (Icc_subset_Icc_right hs'.2)
      refine h2.congr (fun q hq => ?_) ?_
      · have hq' : q ∈ 𝕀 := ⟨hq.1, hq.2.trans hs'.2⟩
        conv_lhs => rw [← kp_kv (hnz q hq'), proj_kp]
        rfl
      · conv_lhs => rw [← kp_kv (hnz u hu'), proj_kp]
        rfl
    have hval : ∀ u ∈ Icc 0 s', value (coneProjection (X.run u)) ∈ r.trace t ∧ coneProjection (X.run u) = pt (value (coneProjection (X.run u))) := fun u hu => by
      obtain ⟨z, hz, e⟩ := hin u hu
      rw [e]; exact ⟨hz, rfl⟩
    set f : ℝ → ℂ := fun u => value (coneProjection (X.run u)) with hf
    have ms : s ∈ Icc 0 s' := ⟨hs.1, hss.le⟩
    have ms' : s' ∈ Icc 0 s' := ⟨hs'.1, le_rfl⟩
    have g1 := argOf_kv (hnz s hs) (hval s ms).2
    obtain ⟨n, hn⟩ := argOf_diff g1 (w2 _ (hval s ms).1)
    have key : EqOn (fun u => (kv (X.run u)).im) (fun u => ω (f u) + n * (2 * π)) (Icc 0 s') :=
      N5_3LiftBase.arg_lifts_eqOn (D := Icc 0 s') isPreconnected_Icc (f := f) (Complex.continuous_im.comp_continuousOn (hkv.mono (Icc_subset_Icc_right hs'.2)))
        ((w1.comp hP fun u hu => (hval u hu).1).add continuousOn_const) (fun u hu => argOf_kv (hnz u ⟨hu.1, hu.2.trans hs'.2⟩) (hval u hu).2)
        (fun u hu => by
          obtain ⟨k1, k2⟩ := w2 _ (hval u hu).1
          refine ⟨k1, k2.trans ?_⟩
          rw [(cis_eq_iff (a := ω (f u) + n * (2 * π)) (b := ω (f u))).2 ⟨n, rfl⟩]) ms hn
    have e1 := key ms
    have e2 := key ms'
    simp only at e1 e2
    have e3 : f s = f s' := by show value _ = value _; rw [he]
    rw [e3, ← e2] at e1
    refine hne ?_
    have e4 := he
    rw [← kp_kv (hnz s hs), ← kp_kv (hnz s' hs'), proj_kp, proj_kp] at e4
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e4)
    rw [← kp_kv (hnz s hs), ← kp_kv (hnz s' hs')]
    refine congrArg kp (Complex.ext ?_ e1)
    rw [hm]; simp

/-- **The lifted path on the axis.** -/
theorem lift_axis (h : Swept r T) (hc : ContinuousOn coneProjection X.trace) (hX : X.map coneProjection = r.arc T) (h0 : X.start = pole) {x₁ : Sph}
    (h1 : x₁ ∈ X.trace) (hne : X.finish ≠ x₁) (he : coneProjection X.finish = coneProjection x₁) {θ : ℝ} (hθ : coneProjection x₁ = cpt θ) (hθ1 : cpt θ ≠ pt 1) :
    ∃ e ∈ Ioo (0 : ℝ) fullTurn, (∀ y : ℝ, ax y ∈ X.trace ↔ y ∈ Icc (e - fullTurn) e) ∧
      ∀ y : ℝ, ax y ∈ X.trace → cis y = cis θ → ax y = X.finish ∨ ax y = x₁ := by
  have hr := h.whole
  obtain ⟨n₀, hn₀⟩ := ax_of_proj (he.trans hθ)
  obtain ⟨n₁, hn₁⟩ := ax_of_proj hθ
  set a := θ + n₀ * (2 * π) with ha
  set b := θ + n₁ * (2 * π) with hb
  set Y : Set ℝ := {y | ax y ∈ X.trace} with hY
  have hfin : X.finish ∈ X.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have htr : coneProjection '' X.trace = pt '' r.trace T := by rw [← hr.arc_trace, ← hX, N61_3Fin.map_trace hc]
  have hnp : ∀ x ∈ X.trace, x ≠ pt 0 := fun x hx e => by
    have h2 := htr.subset (mem_image_of_mem _ hx)
    rw [e, proj_source] at h2
    obtain ⟨z, hz, e2⟩ := h2
    exact zero_off hr T (by rw [← OnePoint.coe_injective e2]; exact hz)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ X.trace, |(kv x).im| ≤ M := by
    have h2 : ContinuousOn (fun x => |(kv x).im|) X.trace := fun x hx =>
      ((Complex.continuous_im.continuousAt.comp (kv_cont (hnp x hx))).abs).continuousWithinAt
    obtain ⟨M, hM⟩ := (N9_8.isClosed_trace X).isCompact.bddAbove_image h2
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  have huni : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ n : ℤ, y' = y + n * (2 * π) → y ≠ y' → y = a ∨ y' = a := by
    intro y hy y' hy' n hn hyy
    obtain ⟨s, hs, es⟩ := hy
    obtain ⟨s', hs', es'⟩ := hy'
    have hp : coneProjection (X.run s) = coneProjection (X.run s') := by
      rw [es, es', proj_ax, proj_ax]; exact congrArg pt (cis_eq_iff.2 ⟨n, hn⟩).symm
    have hd : X.run s ≠ X.run s' := by rw [es, es']; exact fun e => hyy (ax_inj e)
    rcases lt_trichotomy s s' with h2 | h2 | h2
    · right; have := lift_uni h hc hX hs hs' h2 hp hd
      rw [es', hn₀] at this; exact ax_inj this
    · exact absurd (congrArg X.run h2) hd
    · left; have := lift_uni h hc hX hs' hs h2 hp.symm hd.symm
      rw [es, hn₀] at this; exact ax_inj this
  obtain ⟨e, e1, e2, e3⟩ := turn_set (Y := Y) ((N9_8.isClosed_trace X).preimage ax_cont) (M := M) (fun y hy => by have := hM _ hy; rwa [kv_ax] at this)
    (fun y => by
      obtain ⟨x, hx, ex⟩ := htr.symm.subset (mem_image_of_mem pt (h.all y))
      obtain ⟨n, hn⟩ := ax_of_proj ex
      exact ⟨n, show ax _ ∈ X.trace from hn ▸ hx⟩) (a := a) (b := b) (show ax b ∈ X.trace from hn₁ ▸ h1)
    (fun e => hne (by rw [hn₀, hn₁, e])) (k := n₁ - n₀) (by rw [ha, hb]; push_cast; ring) huni
    (show ax 0 ∈ X.trace by rw [ax_zero, ← h0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩) (fun n hn => hθ1 (by
      have h2 : cis θ = cis 0 := cis_eq_iff.2 ⟨n - n₀, by push_cast; linarith⟩
      show pt (cis θ) = _
      rw [h2]; unfold cis; simp))
  refine ⟨e, e1, fun y => (Set.ext_iff.1 e2 y : _), fun y hy hc' => ?_⟩
  obtain ⟨n, hn⟩ := cis_eq_iff.1 hc'
  rw [hn₀, hn₁]
  exact (e3 y hy (n - n₀) (by rw [ha, hn]; push_cast; ring)).imp (congrArg ax) (congrArg ax)

end IGBlueprint.Lib.N72_9FinCov
