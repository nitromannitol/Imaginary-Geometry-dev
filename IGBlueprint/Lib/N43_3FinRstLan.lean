import IGBlueprint.Lib.N43_3FinRstBnk

/-!
# Node 43.3, the restart: the landing fixes the integer

The clock runs monotonically along each side of the slit and is late at its end. Near the landing the logarithmic path moves
little, and there the terminal index `j` of the ray determines the integer of the side: `-j` on the left, `1 - j` on the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads LogArc)
local notation "QH" => QuantumZipper.H

variable {l : ArmSlit} {c : Curve} {z : ℂ} {γ : Ray} {x : ℝ} {τ : ℝ → ℝ} {e : PlaneRay}
  {q a b : ℝ} {d : Side} {Λ : ℂ × ℂ → ℝ} {k θ : ℝ} {m : ℂ → ℝ}

/-- The points of the side `d` between `t` and its end. -/
def after (l : ArmSlit) (d : Side) (t : ℝ) : Set ℝ := d.select (Ioo t l.other) (Ioo 0 t)

theorem after_sub {t t' : ℝ} (ht : t ∈ sideInt l d) (ht' : t' ∈ after l d t) : t' ∈ sideInt l d := by
  cases d
  · exact ⟨(show t ∈ Ioo l.seed l.other from ht).1.trans (show t' ∈ Ioo t l.other from ht').1, (show t' ∈ Ioo t l.other from ht').2⟩
  · exact ⟨(show t' ∈ Ioo 0 t from ht').1, (show t' ∈ Ioo 0 t from ht').2.trans (show t ∈ Ioo 0 l.seed from ht).2⟩

theorem after_pre (l : ArmSlit) (d : Side) (t : ℝ) : IsPreconnected (after l d t) := by
  cases d
  · exact isPreconnected_Ioo
  · exact isPreconnected_Ioo

theorem after_near {t : ℝ} (ht : t ∈ sideInt l d) {δ : ℝ} (hδ : 0 < δ) : ∃ t' ∈ after l d t, t' ∈ Ioo (t - δ) (t + δ) := by
  cases d
  · obtain ⟨t', h1, h2⟩ := exists_between (lt_min (show t ∈ Ioo l.seed l.other from ht).2 (by linarith : t < t + δ))
    exact ⟨t', ⟨h1, h2.trans_le (min_le_left _ _)⟩, by linarith, h2.trans_le (min_le_right _ _)⟩
  · obtain ⟨t', h1, h2⟩ := exists_between (max_lt (show t ∈ Ioo 0 l.seed from ht).1 (by linarith : t - δ < t))
    exact ⟨t', ⟨(le_max_left _ _).trans_lt h1, h2⟩, (le_max_right _ _).trans_lt h1, by linarith⟩

theorem after_end {t : ℝ} (ht : t ∈ sideInt l d) : (𝓝[after l d t] (ArmSlitEnd l d)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  cases d
  · show l.other ∈ closure (Ioo t l.other)
    rw [closure_Ioo (show t ∈ Ioo l.seed l.other from ht).2.ne]
    exact right_mem_Icc.2 (show t ∈ Ioo l.seed l.other from ht).2.le
  · show 0 ∈ closure (Ioo 0 t)
    rw [closure_Ioo (show t ∈ Ioo 0 l.seed from ht).1.ne]
    exact left_mem_Icc.2 (show t ∈ Ioo 0 l.seed from ht).1.le

/-- **The clock increases towards the end of a side.** -/
theorem clock_mono (hC : Cut l z γ x τ) (hr : Run z γ c x) {n : ℤ} (hn : ∀ t₀ ∈ sideInt l d, ∃ δ, SideNear l z γ τ Λ k θ d t₀ δ n)
    {t t' : ℝ} (ht : t ∈ sideInt l d) (ht' : t' ∈ after l d t) : τ t < τ t' := by
  have hs' := after_sub ht ht'
  -- all points between are older than `t'`
  have hle : ∀ u ∈ sideInt l d, ∀ v ∈ after l d u, τ u ≤ τ v := fun u hu v hv => by
    have hv' := after_sub hu hv
    have hold : localCoord l.f u = z ∨ ∃ r ≤ τ v, localCoord l.f u = N43_1Fin.pos hWin z γ r := by
      cases d
      · exact hC.pastL v hv' u ⟨(show u ∈ Ioo l.seed l.other from hu).1.le, (show v ∈ Ioo u l.other from hv).1.le⟩
      · exact hC.pastR v hv' u ⟨(show v ∈ Ioo 0 u from hv).2.le, (show u ∈ Ioo 0 l.seed from hu).2.le⟩
    have h1 := hC.time u (hC.side_sub hu).1 (hC.side_sub hu).2
    have h2 := hC.time v (hC.side_sub hv').1 (hC.side_sub hv').2
    rcases hold with h3 | ⟨r, hr', h3⟩
    · exact absurd (h1.2.symm.trans h3) (hr.injX.2 _ h1.1)
    · have hP := path_of_fine hr.fine
      have hrI : r ∈ Alive (around hWin z) γ := by
        obtain ⟨n, hn⟩ := h2.1
        exact ⟨n, hr'.trans hn⟩
      rw [hr.injX.1 h1.1 hrI (h1.2.symm.trans h3)]; exact hr'
  refine lt_of_le_of_ne (hle t ht t' ht') fun h => ?_
  obtain ⟨δ, hS⟩ := hn t ht
  obtain ⟨v, hv1, hv2⟩ : ∃ v ∈ after l d t, v ∈ Ioo (t - δ) (t + δ) ∧ (v = t' ∨ t' ∈ after l d v) := by
    obtain ⟨v, hv, hvδ⟩ := after_near (d := d) ht hS.pos
    cases d
    · rcases lt_trichotomy v t' with h1 | h1 | h1
      · exact ⟨v, hv, hvδ, Or.inr ⟨h1, (show t' ∈ Ioo t l.other from ht').2⟩⟩
      · exact ⟨v, hv, hvδ, Or.inl h1⟩
      · exact ⟨t', ht', ⟨by linarith [hS.pos, (show t' ∈ Ioo t l.other from ht').1], h1.trans hvδ.2⟩, Or.inl rfl⟩
    · rcases lt_trichotomy v t' with h1 | h1 | h1
      · exact ⟨t', ht', ⟨hvδ.1.trans h1, by linarith [hS.pos, (show t' ∈ Ioo 0 t from ht').2]⟩, Or.inl rfl⟩
      · exact ⟨v, hv, hvδ, Or.inl h1⟩
      · exact ⟨v, hv, hvδ, Or.inr ⟨(show t' ∈ Ioo 0 t from ht').1, h1⟩⟩
  have h1 := hle t ht v hv1
  have h2 : τ v ≤ τ t' := by
    rcases hv2.2 with h3 | h3
    · rw [h3]
    · exact hle v (after_sub ht hv1) t' h3
  have h3 : τ v = τ t := le_antisymm (h2.trans h.ge) h1
  have h4 := hS.inj hv2.1 ⟨by linarith [hS.pos], by linarith [hS.pos]⟩ h3
  rw [h4] at hv1
  cases d
  · exact lt_irrefl _ (show t ∈ Ioo t l.other from hv1).1
  · exact lt_irrefl _ (show t ∈ Ioo 0 t from hv1).2

/-- **The clock is late at the end of a side.** -/
theorem clock_late (hC : Cut l z γ x τ) (hr : Run z γ c x) (hz : z ∈ H)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q) {t : ℝ} (ht : t ∈ sideInt l d) :
    Tendsto τ (𝓝[after l d t] (ArmSlitEnd l d)) (late (Alive (around hWin z) γ)) := by
  have hP := path_of_fine hr.fine
  intro S hS
  obtain ⟨s, hs, hsS⟩ := (mem_late hP.ne).1 hS
  obtain ⟨q, hq, hsq, -⟩ := exists_rat hr hs hs
  obtain ⟨e, he, hR⟩ := hpl q hq
  have hcl : IsClosed (e.trace q) := by
    have he0 : e.η = fun t => cexp (e.tipLog t) := funext fun t => (he.exp t).symm
    refine N21_3.isClosed_trace e q ?_ ?_
    · rw [he0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [Complex.norm_exp]
      exact Real.tendsto_exp_atBot.comp he.line.lo
    · rw [he0]; exact (Complex.continuous_exp.comp he.cont).continuousOn
  have hx : (x : ℂ) - z ∉ e.trace q := fun h => by
    rcases (trace_sub hr he hR).1 h with h | ⟨t, ht, h⟩
    · have h1 : 0 < z.im := hz
      rw [← h] at h1; simp at h1
    · have h1 : 0 < (N43_1Fin.pos hWin z γ t).im := hP.maps (hR.low (k := 0) (θ := 0) ht)
      rw [← h] at h1; simp at h1
  have hF : Tendsto (fun u : ℝ => localCoord l.f u - z) (𝓝[after l d t] (ArmSlitEnd l d)) (𝓝 ((x : ℂ) - z)) := by
    rw [← hC.atEnd d]
    have h1 := (hC.near.cont (ArmSlitEnd l d : ℂ) (by simp)).tendsto
    refine (h1.comp (tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)).sub_const z
    exact Eventually.of_forall fun u => by show 0 ≤ ((u : ℝ) : ℂ).im; simp
  show ∀ᶠ u in 𝓝[after l d t] (ArmSlitEnd l d), τ u ∈ S
  filter_upwards [hF.eventually (hcl.isOpen_compl.mem_nhds hx), self_mem_nhdsWithin] with u hu hut
  have hu' := after_sub ht hut
  obtain ⟨h1, h2⟩ := hC.time u (hC.side_sub hu').1 (hC.side_sub hu').2
  refine hsS ⟨h1, not_le.1 fun h3 => hu ((trace_sub hr he hR).2 (Or.inr ⟨τ u, h3.trans hsq.le, h2⟩))⟩

/-- **The logarithmic path moves little near the landing.** -/
theorem log_close (hr : Run z γ c x) (hz : z ∈ H) : ∃ s₀ ∈ Alive (around hWin z) γ, ∀ s ∈ Alive (around hWin z) γ, s₀ < s →
    ∀ s' ∈ Alive (around hWin z) γ, s₀ < s' →
      |(Ray.logPath (around hWin z) γ s' - Ray.logPath (around hWin z) γ s).im| < π := by
  have hP := path_of_fine hr.fine
  set X := N43_1Fin.pos hWin z γ with hX
  have hw : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 fun h => by
    have h1 : 0 < z.im := hz
    rw [← h] at h1; simp at h1
  have hXl : Tendsto X (late (Alive (around hWin z) γ)) (𝓝 (x : ℂ)) := by
    have h1 := (N4_5.continuousAt_value (p := realPt x) (OnePoint.coe_ne_infty _)).tendsto.comp hr.land
    exact h1
  have h1 : Tendsto (fun s => (X s - z) / ((x : ℂ) - z)) (late (Alive (around hWin z) γ)) (𝓝 1) := by
    have := (hXl.sub_const z).div_const ((x : ℂ) - z)
    rwa [div_self hw] at this
  obtain ⟨s₀, hs₀, h2⟩ := (mem_late hP.ne).1 (((Complex.continuous_re.tendsto _).comp h1).eventually
    (lt_mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)))
  refine ⟨s₀, hs₀, ?_⟩
  have hpre : IsPreconnected (Alive (around hWin z) γ ∩ Ioi s₀) := (hP.oc.inter ordConnected_Ioi).isPreconnected
  have hlog : ∀ s ∈ Alive (around hWin z) γ, cexp (Ray.logPath (around hWin z) γ s) = X s - z := fun s hs => by
    rw [hr.fine.walks.exp_logPath hs (hr.fine.ne_zero hs)]
    show _ = N25_6Fin.posAt _ _ _ + z - z
    ring
  obtain ⟨j, hj⟩ := arg_const hpre (x := fun s => (Ray.logPath (around hWin z) γ s).im)
    (y := fun s => ((X s - z) / ((x : ℂ) - z)).arg + ((x : ℂ) - z).arg) (z := fun s => X s - z)
    (fun s hs => (Complex.continuous_im.continuousAt.comp
      (hr.fine.walks.continuousAt_logPath hs.1 (hr.fine.ne_zero hs.1))).continuousWithinAt)
    (ContinuousOn.add (fun s hs => ContinuousAt.comp_continuousWithinAt (f := fun s => (X s - z) / ((x : ℂ) - z))
      (Complex.continuousAt_arg (Or.inl (h2 hs))) ((((hP.cont s hs.1).mono inter_subset_left).sub continuousWithinAt_const).div_const _))
      continuousOn_const)
    (fun s hs => by
      refine ⟨sub_ne_zero.2 (hr.injX.2 s hs.1), ?_⟩
      rw [← hlog s hs.1, cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im])
    (fun s hs => by
      have h3 : (X s - z) / ((x : ℂ) - z) ≠ 0 := div_ne_zero (sub_ne_zero.2 (hr.injX.2 s hs.1)) hw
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
theorem arg_late (hr : Run z γ c x) {s₀ : ℝ} (h0 : ∀ s ∈ Alive (around hWin z) γ, s₀ < s → ∀ s' ∈ Alive (around hWin z) γ, s₀ < s' →
      |(Ray.logPath (around hWin z) γ s' - Ray.logPath (around hWin z) γ s).im| < π) {u : ℝ} (hu : u ∈ Alive (around hWin z) γ)
    (hu0 : s₀ < u) : ContinuousOn ((Passage.ray hWin z γ k θ).arg u) (Alive (around hWin z) γ ∩ Ioi u) ∧
      ∀ s ∈ Alive (around hWin z) γ ∩ Ioi u, ArgOf ((Passage.ray hWin z γ k θ).arg u s)
        (N43_1Fin.pos hWin z γ s - N43_1Fin.pos hWin z γ u) := by
  set v := deck 0 ∘ Ray.logPath (around hWin z) γ with hv
  have hve : ∀ s, v s = Ray.logPath (around hWin z) γ s := fun s => by simp [hv, deck]
  have hA : (Passage.ray hWin z γ k θ).arg u = fun s => logSecants (Alive (around hWin z) γ) v u s + expTurn (v u) (v s) := rfl
  have hL := hr.fine.logArc 0
  have hsp := (LogArc.spec hL).1
  have hcv : ContinuousOn v (Alive (around hWin z) γ) := fun s hs => by
    have h1 := hr.fine.walks.continuousAt_logPath hs (hr.fine.ne_zero hs)
    exact (h1.congr (Eventually.of_forall fun s => (hve s).symm)).continuousWithinAt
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
      rw [hve, hr.fine.walks.exp_logPath hs (hr.fine.ne_zero hs)]
      show _ = N25_6Fin.posAt _ _ _ + z - z
      ring
    have h3 : v s - v u ≠ 0 := h1.1
    convert h2 using 1
    have h4 : v u ≠ v s := fun h => h3 (by rw [h, sub_self])
    unfold N4_2.dd
    rw [ite_eq_right h4, hlog u hu, hlog s hs.1]
    have h5 : v u - v s ≠ 0 := sub_ne_zero.2 h4
    show _ = (v s - v u) * _
    field_simp
    ring

/-- **The integer of a side** is fixed by the terminal index of the ray. -/
theorem side_index (hC : Cut l z γ x τ) (hr : Run z γ c x) (hz : z ∈ H) (hΛ : SecArg (localCoord l.f) Λ)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q) {n j : ℤ}
    (hn : ∀ t₀ ∈ sideInt l d, ∃ δ, SideNear l z γ τ Λ k θ d t₀ δ n) (hj : (Passage.ray hWin z γ k θ).terminalIndex x j) :
    n = d.select (-j) (1 - j) := by
  have hP := path_of_fine hr.fine
  have hpi := Real.pi_pos
  have hs1 := hC.seed_pos
  have hs2 := hC.seed_lt
  -- a point near the landing
  obtain ⟨t₀, ht₀⟩ : (sideInt l d).Nonempty := by
    cases d
    · exact nonempty_Ioo.2 hs2
    · exact nonempty_Ioo.2 hs1
  obtain ⟨s₀, hs₀, hlog⟩ := log_close hr hz
  have hτ0 := clock_late hC hr hz hpl ht₀
  have hnb := after_end ht₀
  have hev : ∀ᶠ u in late (Alive (around hWin z) γ), s₀ < u := (mem_late hP.ne).2 ⟨s₀, hs₀, fun u hu => hu.2⟩
  obtain ⟨t, ⟨h1, h2, h3⟩, h4⟩ := ((hτ0.eventually (hev.and hj.2)).and self_mem_nhdsWithin).exists
  have ht : t ∈ sideInt l d := after_sub ht₀ h4
  obtain ⟨m1, m2⟩ := hC.time t (hC.side_sub ht).1 (hC.side_sub ht).2
  obtain ⟨a1, a2⟩ := arg_late (k := k) (θ := θ) hr hlog m1 h1
  have hafter : ∀ t' ∈ after l d t, τ t' ∈ Alive (around hWin z) γ ∩ Ioi (τ t) ∧
      localCoord l.f t' = N43_1Fin.pos hWin z γ (τ t') := fun t' ht' => by
    have h5 := after_sub ht ht'
    obtain ⟨h6, h7⟩ := hC.time t' (hC.side_sub h5).1 (hC.side_sub h5).2
    exact ⟨⟨h6, clock_mono hC hr hn ht ht'⟩, h7⟩
  have hFt : 0 < (localCoord l.f t).im := by rw [m2]; exact hP.maps m1
  have hFne : ∀ t' ∈ after l d t, localCoord l.f t' ≠ localCoord l.f t := fun t' ht' h => by
    rw [(hafter t' ht').2, m2] at h
    exact (hafter t' ht').1.2.ne' (hr.injX.1 (hafter t' ht').1.1 m1 h)
  have hTq : ∀ t' ∈ after l d t, ((t : ℂ), (t' : ℂ)) ∈ Tq (localCoord l.f) := fun t' ht' =>
    Or.inr ⟨by simp, by simp, (hFne t' ht').symm⟩
  have hsd : ∀ t' ∈ after l d t, ((t' - t : ℝ) : ℂ).arg = d.select 0 π ∧ t' - t ≠ 0 := fun t' ht' => by
    cases d
    · have h5 : t < t' := (show t' ∈ Ioo t l.other from ht').1
      exact ⟨Complex.arg_ofReal_of_nonneg (by linarith), by linarith⟩
    · have h5 : t' < t := (show t' ∈ Ioo 0 t from ht').2
      exact ⟨Complex.arg_ofReal_of_neg (by linarith), by linarith⟩
  -- the integer along the rest of the side
  have hcτ : ContinuousOn τ (after l d t) := fun t' ht' => by
    obtain ⟨δ, hS⟩ := hn t' (after_sub ht ht')
    exact (hS.cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hS.pos], by linarith [hS.pos]⟩)).continuousWithinAt
  obtain ⟨i, hi⟩ := arg_const (after_pre l d t) (x := fun t' : ℝ => Λ ((t : ℂ), (t' : ℂ)))
    (y := fun t' => (Passage.ray hWin z γ k θ).arg (τ t) (τ t') - d.select 0 π)
    (z := fun t' : ℝ => dslope (localCoord l.f) t t')
    (hΛ.cont.comp (f := fun t' : ℝ => ((t : ℂ), (t' : ℂ))) (by fun_prop) hTq)
    ((a1.comp hcτ fun t' ht' => (hafter t' ht').1).sub continuousOn_const) (fun t' ht' => hΛ.arg _ (hTq t' ht')) (fun t' ht' => by
      have h5 := a2 _ (hafter t' ht').1
      rw [← m2, ← (hafter t' ht').2] at h5
      have h6 : ((t' - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hsd t' ht').2
      have h7 := argOf_div h5 (argOf_principal h6)
      rw [(hsd t' ht').1] at h7
      have h8 : (t' : ℂ) ≠ t := fun h => (hsd t' ht').2 (sub_eq_zero.2 (Complex.ofReal_injective h))
      rw [dslope_of_ne _ h8, slope_def_field, ← Complex.ofReal_sub]
      exact h7)
  have hin : i = n := by
    obtain ⟨δ, hS⟩ := hn t ht
    obtain ⟨t', h5, h6⟩ := after_near (d := d) ht hS.pos
    have h7 := hS.arg t ⟨by linarith [hS.pos], by linarith [hS.pos]⟩ t' h6 (hafter t' h5).1.2
    have h8 := hi t' h5
    have h9 : ((i : ℝ) - n) * (2 * π) = 0 := by linarith
    have h10 : (i : ℝ) = n := sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_right (by positivity))
    exact_mod_cast h10
  -- the limit at the end
  have hnb' := after_end ht
  have hend : localCoord l.f (ArmSlitEnd l d) = x := hC.atEnd d
  have hreal : (localCoord l.f (ArmSlitEnd l d)).im = 0 := by rw [hend]; simp
  have hne : localCoord l.f t ≠ localCoord l.f (ArmSlitEnd l d) := fun h => by rw [h, hreal] at hFt; exact lt_irrefl _ hFt
  have l1 : Tendsto (fun t' : ℝ => Λ ((t : ℂ), (t' : ℂ))) (𝓝[after l d t] (ArmSlitEnd l d))
      (𝓝 (Λ ((t : ℂ), (ArmSlitEnd l d : ℂ)))) := by
    refine (hΛ.cont _ (Or.inr ⟨by simp, by simp, hne⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun t' : ℝ => ((t : ℂ), (t' : ℂ))).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t' ht' using hTq t' ht'
  have l2 := ((h3.comp (clock_late hC hr hz hpl ht)).sub_const (d.select 0 π)).add_const ((i : ℝ) * (2 * π))
  have h5 := tendsto_nhds_unique l1 (l2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t' ht' using (hi t' ht').symm))
  have hup : MapsTo (localCoord l.f) QH QH := hC.up
  have hmem : ((t : ℂ), (ArmSlitEnd l d : ℂ)) ∈ Tq (localCoord l.f) := Or.inr ⟨by simp, by simp, hne⟩
  rw [sec_symm hΛ hmem, sec_end hC.near hup hΛ hreal (by simp) hne, hend,
    N43_1Fin.ray_pos_eq hr.fine m1, ← m2, hin] at h5
  -- the argument of the opposite vector
  have h6 : ((x : ℂ) - localCoord l.f t).arg = (localCoord l.f t - x).arg - π := by
    rw [← neg_sub (localCoord l.f t) (x : ℂ)]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hFt)
  rw [h6] at h5
  unfold fullTurn at h5
  have key : ∀ i' : ℤ, ((n : ℝ) - i') * (2 * π) = 0 → n = i' := fun i' h => by
    have h7 : (n : ℝ) = i' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by positivity))
    exact_mod_cast h7
  cases d
  · have h7 : ((t : ℂ) - (ArmSlitEnd l .left : ℂ)).arg = π := by
      rw [← Complex.ofReal_sub]
      exact Complex.arg_ofReal_of_neg (sub_neg.2 (show t ∈ Ioo l.seed l.other from ht).2)
    rw [h7] at h5
    have h5' : (localCoord l.f t - x).arg - π = (localCoord l.f t - x).arg - π + j * (2 * π) - 0 + n * (2 * π) := h5
    refine key (-j) ?_
    push_cast; linarith
  · have h7 : ((t : ℂ) - (ArmSlitEnd l .right : ℂ)).arg = 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.arg_ofReal_of_nonneg (sub_nonneg.2 (show t ∈ Ioo 0 l.seed from ht).1.le)
    rw [h7] at h5
    have h5' : (localCoord l.f t - x).arg - 0 = (localCoord l.f t - x).arg - π + j * (2 * π) - π + n * (2 * π) := h5
    refine key (1 - j) ?_
    push_cast; linarith

end IGBlueprint.Lib.N43_3Fin.Rst
