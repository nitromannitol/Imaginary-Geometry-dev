import IGBlueprint.Lib.N43_3FinRstLan

/-!
# Node 62.2: the tail of a ray which lands

`Lnd z γ x`: the ray `γ` from `z` tends to the real point `x`. No simplicity is assumed. Near the landing the logarithmic path moves
little (`log_close`), so the late points of the ray are simple points (`tail`). `near_time`: points near a simple point have near times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads LogArc)

variable {z : ℂ} {γ : Ray} {x : ℝ} {k θ : ℝ}

/-- The ray from `z` tends to the real point `x`. -/
structure Lnd (z : ℂ) (γ : Ray) (x : ℝ) : Prop where
  hz : z ∈ H
  fine : N28_2Fin.Fine (around hWin z) γ
  lim : Tendsto (N43_1Fin.pos hWin z γ) (late (Alive (around hWin z) γ)) (𝓝 (x : ℂ))

theorem Lnd.path (h : Lnd z γ x) : Path z (N43_1Fin.pos hWin z γ) (Alive (around hWin z) γ) := path_of_fine h.fine

theorem Lnd.exp (h : Lnd z γ x) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ) :
    cexp (Ray.logPath (around hWin z) γ s) = N43_1Fin.pos hWin z γ s - z := by
  rw [h.fine.walks.exp_logPath hs (h.fine.ne_zero hs)]
  show _ = N25_6Fin.posAt _ _ _ + z - z
  ring

theorem Lnd.ne (h : Lnd z γ x) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ) : N43_1Fin.pos hWin z γ s ≠ z := fun h0 =>
  Complex.exp_ne_zero _ ((h.exp hs).trans (sub_eq_zero.2 h0))

theorem Lnd.x_ne (h : Lnd z γ x) : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 fun h0 => by
  have h1 : 0 < z.im := h.hz
  rw [← h0] at h1; simp at h1

/-- **The logarithmic path moves little near the landing.** -/
theorem Lnd.log_close (hr : Lnd z γ x) : ∃ s₀ ∈ Alive (around hWin z) γ, ∀ s ∈ Alive (around hWin z) γ, s₀ < s →
    ∀ s' ∈ Alive (around hWin z) γ, s₀ < s' →
      |(Ray.logPath (around hWin z) γ s' - Ray.logPath (around hWin z) γ s).im| < π := by
  have hP := hr.path
  set X := N43_1Fin.pos hWin z γ with hX
  have hw := hr.x_ne
  have h1 : Tendsto (fun s => (X s - z) / ((x : ℂ) - z)) (late (Alive (around hWin z) γ)) (𝓝 1) := by
    have := (hr.lim.sub_const z).div_const ((x : ℂ) - z)
    rwa [div_self hw] at this
  obtain ⟨s₀, hs₀, h2⟩ := (mem_late hP.ne).1 (((Complex.continuous_re.tendsto _).comp h1).eventually
    (lt_mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)))
  refine ⟨s₀, hs₀, ?_⟩
  have hpre : IsPreconnected (Alive (around hWin z) γ ∩ Ioi s₀) := (hP.oc.inter ordConnected_Ioi).isPreconnected
  obtain ⟨j, hj⟩ := arg_const hpre (x := fun s => (Ray.logPath (around hWin z) γ s).im)
    (y := fun s => ((X s - z) / ((x : ℂ) - z)).arg + ((x : ℂ) - z).arg) (z := fun s => X s - z)
    (fun s hs => (Complex.continuous_im.continuousAt.comp
      (hr.fine.walks.continuousAt_logPath hs.1 (hr.fine.ne_zero hs.1))).continuousWithinAt)
    (ContinuousOn.add (fun s hs => ContinuousAt.comp_continuousWithinAt (f := fun s => (X s - z) / ((x : ℂ) - z))
      (Complex.continuousAt_arg (Or.inl (h2 hs))) ((((hP.cont s hs.1).mono inter_subset_left).sub continuousWithinAt_const).div_const _))
      continuousOn_const)
    (fun s hs => by
      refine ⟨sub_ne_zero.2 (hr.ne hs.1), ?_⟩
      rw [← hr.exp hs.1, cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im])
    (fun s hs => by
      have h3 : (X s - z) / ((x : ℂ) - z) ≠ 0 := div_ne_zero (sub_ne_zero.2 (hr.ne hs.1)) hw
      have h4 := N29_1.argOf_product (argOf_principal h3) (argOf_principal hw)
      rwa [div_mul_cancel₀ _ hw] at h4)
  intro s hs hs0 s' hs' hs0'
  rw [Complex.sub_im]
  have h3 := hj s ⟨hs, hs0⟩
  have h4 := hj s' ⟨hs', hs0'⟩
  rw [h3, h4]
  have h5 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h2 ⟨hs, hs0⟩)))
  have h6 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h2 ⟨hs', hs0'⟩)))
  rw [abs_lt]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-- The argument of the ray near the landing: continuous, and an argument of the secants. -/
theorem Lnd.arg_late (hr : Lnd z γ x) {s₀ : ℝ} (h0 : ∀ s ∈ Alive (around hWin z) γ, s₀ < s → ∀ s' ∈ Alive (around hWin z) γ, s₀ < s' →
      |(Ray.logPath (around hWin z) γ s' - Ray.logPath (around hWin z) γ s).im| < π) {u : ℝ} (hu : u ∈ Alive (around hWin z) γ)
    (hu0 : s₀ < u) : ContinuousOn ((Passage.ray hWin z γ k θ).arg u) (Alive (around hWin z) γ ∩ Ioi u) ∧
      ∀ s ∈ Alive (around hWin z) γ ∩ Ioi u, ArgOf ((Passage.ray hWin z γ k θ).arg u s)
        (N43_1Fin.pos hWin z γ s - N43_1Fin.pos hWin z γ u) := by
  set v := deck 0 ∘ Ray.logPath (around hWin z) γ with hv
  have hve : ∀ s, v s = Ray.logPath (around hWin z) γ s := fun s => by simp [hv, deck]
  have hA : (Passage.ray hWin z γ k θ).arg u = fun s => logSecants (Alive (around hWin z) γ) v u s + expTurn (v u) (v s) := rfl
  have hL := hr.fine.logArc 0
  have hsp := (LogArc.spec hL).1
  have hcv : ContinuousOn v (Alive (around hWin z) γ) := hL.cont
  have him : ∀ s ∈ Alive (around hWin z) γ ∩ Ioi u, |(v s - v u).im| < π := fun s hs => by
    rw [hve, hve]; exact h0 u hu hu0 s hs.1 (hu0.trans hs.2)
  rw [hA]
  constructor
  · refine ContinuousOn.add ?_ (N27_1Q5.expTurn_cont continuousOn_const (hcv.mono inter_subset_left) him)
    exact hsp.1.comp (f := fun s : ℝ => (u, s)) (by fun_prop) fun s hs => ⟨hu, hs.1, hs.2⟩
  · intro s hs
    have h1 := hsp.2 (u, s) ⟨hu, hs.1, hs.2⟩
    have h2 := N29_1.argOf_product h1 (N27_1Q5.argOf_expTurn (him s hs))
    have hlog : ∀ s ∈ Alive (around hWin z) γ, cexp (v s) = N43_1Fin.pos hWin z γ s - z := fun s hs => by
      rw [hve]; exact hr.exp hs
    have h3 : v s - v u ≠ 0 := h1.1
    convert h2 using 1
    have h4 : v u ≠ v s := fun h => h3 (by rw [h, sub_self])
    unfold N4_2.dd
    rw [ite_eq_right h4, hlog u hu, hlog s hs.1]
    have h5 : v u - v s ≠ 0 := sub_ne_zero.2 h4
    show _ = (v s - v u) * _
    field_simp
    ring

/-- The plane rays which read the ray up to a rational time. -/
def Pl (z : ℂ) (γ : Ray) : Prop :=
  ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q

/-- A rational live time after two given ones. -/
theorem Lnd.exists_rat (hr : Lnd z γ x) {r s : ℝ} (h1 : r ∈ Alive (around hWin z) γ) (h2 : s ∈ Alive (around hWin z) γ) :
    ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ r < q ∧ s < q := by
  have hm : max r s ∈ Alive (around hWin z) γ := by rcases max_choice r s with h | h <;> rw [h] <;> assumption
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hr.path.op _ hm
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max r s < max r s + ε by linarith)
  refine ⟨q, h3 ?_, (le_max_left _ _).trans_lt hq1, (le_max_right _ _).trans_lt hq1⟩
  rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The position of the ray on the plane ray. -/
theorem Lnd.pos_plane (hr : Lnd z γ x) {e : PlaneRay} {q : ℝ} (he : Fine e) (hR : Reads hWin z γ e q) {t : ℝ} (ht : t ≤ q) :
    N43_1Fin.pos hWin z γ t = e.η t + z := by
  rw [← hR.pos (k := 0) (θ := 0) he ht, N43_1Fin.ray_pos_eq hr.fine (hR.low (k := 0) (θ := 0) ht)]

theorem Lnd.trace_iff (hr : Lnd z γ x) {e : PlaneRay} {q : ℝ} (he : Fine e) (hR : Reads hWin z γ e q) {s : ℝ} (hs : s ≤ q) {w : ℂ} :
    w - z ∈ e.trace s ↔ w = z ∨ ∃ t ≤ s, w = N43_1Fin.pos hWin z γ t := by
  show w - z = 0 ∨ w - z ∈ e.η '' Iic s ↔ _
  rw [sub_eq_zero]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by rw [hr.pos_plane he hR (le_trans ht hs), h]; ring⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [hr.pos_plane he hR (ht.trans hs)]; ring⟩

theorem closed_trace {e : PlaneRay} (he : Fine e) (s : ℝ) : IsClosed (e.trace s) := by
  have he0 : e.η = fun t => cexp (e.tipLog t) := funext fun t => (he.exp t).symm
  refine N21_3.isClosed_trace e s ?_ ?_
  · rw [he0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    exact Real.tendsto_exp_atBot.comp he.line.lo
  · rw [he0]; exact (Complex.continuous_exp.comp he.cont).continuousOn

/-- **The past up to `s` is closed**, with the seed. -/
theorem Lnd.closed_past (hr : Lnd z γ x) (hpl : Pl z γ) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ) :
    IsClosed {w | w = z ∨ ∃ t ≤ s, w = N43_1Fin.pos hWin z γ t} := by
  obtain ⟨q, hq, h1, -⟩ := hr.exists_rat hs hs
  obtain ⟨e, he, hR⟩ := hpl q hq
  have h2 := (closed_trace he s).preimage (by fun_prop : Continuous fun w : ℂ => w - z)
  have h3 : {w | w = z ∨ ∃ t ≤ s, w = N43_1Fin.pos hWin z γ t} = (fun w : ℂ => w - z) ⁻¹' e.trace s := by
    ext w; exact (hr.trace_iff he hR h1.le).symm
  rw [h3]; exact h2

/-- The landing point is not in the past. -/
theorem Lnd.x_past (hr : Lnd z γ x) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ) :
    (x : ℂ) ∉ {w | w = z ∨ ∃ t ≤ s, w = N43_1Fin.pos hWin z γ t} := by
  rintro (h | ⟨t, ht, h⟩)
  · exact hr.x_ne (sub_eq_zero.2 h)
  · have h1 : 0 < (N43_1Fin.pos hWin z γ t).im := hr.path.maps (N28_2Fin.low_alive hs ht)
    rw [← h] at h1; simp at h1

/-- **The late points of the ray are simple points.** -/
theorem Lnd.tail (hr : Lnd z γ x) (hpl : Pl z γ) : ∃ s₁ ∈ Alive (around hWin z) γ, ∀ s ∈ Alive (around hWin z) γ, s₁ < s →
    ∀ t ∈ Alive (around hWin z) γ, N43_1Fin.pos hWin z γ t = N43_1Fin.pos hWin z γ s → t = s := by
  obtain ⟨s₀, hs₀, h0⟩ := hr.log_close
  obtain ⟨s₁, hs₁, h1⟩ := (mem_late hr.path.ne).1 (hr.lim.eventually
    ((hr.closed_past hpl hs₀).isOpen_compl.mem_nhds (hr.x_past hs₀)))
  refine ⟨max s₀ s₁, by rcases max_choice s₀ s₁ with h | h <;> rw [h] <;> assumption, fun s hs hs' t ht hst => ?_⟩
  have h2 : s₀ < s := (le_max_left _ _).trans_lt hs'
  have h3 : s₀ < t := by
    by_contra hcon
    exact h1 ⟨hs, (le_max_right _ _).trans_lt hs'⟩ (Or.inr ⟨t, not_lt.1 hcon, hst.symm⟩)
  have h4 := h0 s hs h2 t ht h3
  have h5 : cexp (Ray.logPath (around hWin z) γ t) = cexp (Ray.logPath (around hWin z) γ s) := by rw [hr.exp ht, hr.exp hs, hst]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
  have h6 : (Ray.logPath (around hWin z) γ t - Ray.logPath (around hWin z) γ s).im = n * (2 * π) := by
    rw [hn]; simp
  rw [h6, abs_lt] at h4
  have hpi := Real.pi_pos
  have h7 : (n : ℝ) < 1 := by by_contra hcon; rw [not_lt] at hcon; nlinarith [h4.2]
  have h8 : (-1 : ℝ) < n := by by_contra hcon; rw [not_lt] at hcon; nlinarith [h4.1]
  have h9 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h7
    have a2 : -1 < n := by exact_mod_cast h8
    omega
  rw [h9] at hn
  refine (hr.fine.logArc 0).inj ht hs ?_
  show deck 0 _ = deck 0 _
  rw [hn]; simp

/-- **Points near a simple point have near times.** -/
theorem Lnd.near_time (hr : Lnd z γ x) (hpl : Pl z γ) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ)
    (hi : ∀ t ∈ Alive (around hWin z) γ, N43_1Fin.pos hWin z γ t = N43_1Fin.pos hWin z γ s → t = s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (N43_1Fin.pos hWin z γ s), ∀ t ∈ Alive (around hWin z) γ, w = N43_1Fin.pos hWin z γ t → t ∈ Ioo (s - ε) (s + ε) := by
  set X := N43_1Fin.pos hWin z γ with hX
  have hP := hr.path
  -- the past
  have hs' : s - ε ∈ Alive (around hWin z) γ := N28_2Fin.low_alive hs (show s - ε ≤ s by linarith)
  have e1 : ∀ᶠ w in 𝓝 (X s), w ∉ {w | w = z ∨ ∃ t ≤ s - ε, w = X t} :=
    (hr.closed_past hpl hs').isOpen_compl.mem_nhds (by
      rintro (h | ⟨t, ht, h⟩)
      · exact hr.ne hs h
      · have := hi t (N28_2Fin.low_alive hs' ht) h.symm; linarith)
  -- the late future
  have hxs : (x : ℂ) ≠ X s := fun h => hr.x_past hs (Or.inr ⟨s, le_rfl, h⟩)
  obtain ⟨O, O', hO, hO', hxO, hsO, hd⟩ := t2_separation hxs
  obtain ⟨a, ha, h1⟩ := (mem_late hP.ne).1 (hr.lim (hO.mem_nhds hxO))
  have e2 : ∀ᶠ w in 𝓝 (X s), w ∈ O' := hO'.mem_nhds hsO
  -- the middle
  have hc : IsCompact (X '' Icc (s + ε) a) :=
    isCompact_Icc.image_of_continuousOn (hP.cont.mono fun t ht => N28_2Fin.low_alive ha ht.2)
  have e3 : ∀ᶠ w in 𝓝 (X s), w ∉ X '' Icc (s + ε) a := hc.isClosed.isOpen_compl.mem_nhds (by
    rintro ⟨t, ht, h⟩
    have := hi t (N28_2Fin.low_alive ha ht.2) h; linarith [ht.1])
  filter_upwards [e1, e2, e3] with w a1 a2 a3 t ht hw
  refine ⟨not_le.1 fun h => a1 (Or.inr ⟨t, h, hw⟩), not_le.1 fun h => ?_⟩
  rcases le_or_gt t a with h2 | h2
  · exact a3 ⟨t, ⟨h, h2⟩, hw.symm⟩
  · exact disjoint_left.1 hd (h1 ⟨ht, h2⟩) (show X t ∈ O' by rw [← hw]; exact a2)

end IGBlueprint.Lib.N62_2Fin
