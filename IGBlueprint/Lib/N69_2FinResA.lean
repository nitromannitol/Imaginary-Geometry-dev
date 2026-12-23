import IGBlueprint.Lib.N59_1FinRst
import IGBlueprint.Lib.N62_8FinRig
import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.2: two samples seen in two charts with a common tip

`agree_clock`: two curves which agree up to a change of the clock start with a common piece. **`rigid_tips`**: `fA` and `fB` are charts of 59.1 with the same tip `x`, the
closed sets agree near `x`, and the two samples have the field `g` in the two charts. Then the images of the two paths start with a common piece. The paths may close up
later, so this is not `N59_1Fin.common_go`; it uses the comparison `N62_8Fin.Rigid` instead.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N69_1Fin (arcF arcF_map)
open QuantumZipper (Hbar)

theorem agree_clock {c₁ c₂ : Curve} {F₁ F₂ : SphereMap} (h₁ : ContinuousOn F₁ c₁.trace) (h₂ : ContinuousOn F₂ c₂.trace) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {σ : ℝ → ℝ} (s0 : σ 0 = 0) (sc : ContinuousOn σ (Icc 0 t)) (sm : StrictMonoOn σ (Icc 0 t)) (sI : MapsTo σ (Icc 0 t) (Ico 0 1))
    (he : ∀ u ∈ Icc 0 t, F₁ (c₁.run u) = F₂ (c₂.run (σ u))) (hn : F₁ (c₁.run t) ≠ F₁ (c₁.run 0)) :
    (c₁.map F₁).initialAgreement (c₂.map F₂) := by
  have ht0 := ht.1
  have htI : t ∈ Icc 0 t := ⟨ht0.le, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht0.le⟩
  have hσ : 0 < σ t := by rw [← s0]; exact sm h0I htI ht0
  have r1 : ContinuousOn (F₁ ∘ c₁.run) (Icc 0 1) := h₁.comp (N17_2Window.continuous_run c₁).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have r2 : ContinuousOn (F₂ ∘ c₂.run) (Icc 0 1) := h₂.comp (N17_2Window.continuous_run c₂).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have g1 := r1.mono (Icc_subset_Icc_right ht.2.le)
  have g2 := r2.mono (Icc_subset_Icc_right (sI htI).2.le)
  have e1 : (c₁.part 0 t).map F₁ = arcF (F₁ ∘ c₁.run) 0 t := arcF_map ht0.le (N17_2Window.continuous_run c₁).continuousOn g1
  have e2 : (c₂.part 0 (σ t)).map F₂ = arcF (F₂ ∘ c₂.run) 0 (σ t) := arcF_map hσ.le (N17_2Window.continuous_run c₂).continuousOn g2
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Icc 0 t := fun s hs => ⟨mul_nonneg ht0.le hs.1, mul_le_of_le_one_right ht0.le hs.2⟩
  have e : (c₁.part 0 t).map F₁ = (c₂.part 0 (σ t)).map F₂ := by
    rw [e1, e2]
    refine Eq.trans ?_ (StrongMarkov.ofFun_comp' (F := fun s => (F₂ ∘ c₂.run) (0 + (σ t - 0) * s)) (N69_1Fin.arcF_cont hσ.le g2) (φ := fun s => σ (t * s) / σ t)
      (fun s hs => ?_) ?_ (fun s hs s' hs' h => ?_) (by simp [s0]) (by simp [hσ.ne']))
    · refine N5_2.ofFun_congr fun s hs => ?_
      show F₁ (c₁.run (0 + (t - 0) * s)) = F₂ (c₂.run (0 + (σ t - 0) * (σ (t * s) / σ t)))
      rw [sub_zero, sub_zero, zero_add, zero_add, mul_div_cancel₀ _ hσ.ne']
      exact he _ (hm s hs)
    · have a := sm.monotoneOn h0I (hm s hs) (hm s hs).1
      rw [s0] at a
      exact ⟨div_nonneg a hσ.le, (div_le_one hσ).2 (sm.monotoneOn (hm s hs) htI (hm s hs).2)⟩
    · exact (sc.comp (by fun_prop) hm).div_const _
    · exact div_le_div_of_nonneg_right (sm.monotoneOn (hm s hs) (hm s' hs') (mul_le_mul_of_nonneg_left h ht0.le)) hσ.le
  refine ⟨(c₁.part 0 t).map F₁, ?_, N69_4Fin.map_prefix h₁ ⟨ht0.le, ht.2.le⟩, e ▸ N69_4Fin.map_prefix h₂ ⟨hσ.le, (sI htI).2.le⟩⟩
  show ((c₁.part 0 t).map F₁).trace.Nontrivial
  rw [e1, N69_1Fin.arcF_trace ht0.le g1]
  exact ⟨_, ⟨t, htI, rfl⟩, _, ⟨0, h0I, rfl⟩, hn⟩

/-- A radius below the nonzero marks. -/
theorem below_marks (w : Word) : ∃ δ > 0, ∀ s, ∀ y ∈ w.sites s, |y| < δ → y = 0 := by
  have h1 : (w.marks \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := ((N7_1H.finite_marks w).sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨δ, hδ, fun s y hy hs => ?_⟩
  by_contra hn
  refine h2 (show y ∈ ball (0 : ℝ) δ by rwa [mem_ball_zero_iff, Real.norm_eq_abs]) ⟨?_, hn⟩
  rw [N7_1H.mem_marks]
  obtain ⟨m, hm⟩ := hy
  cases s
  · exact Or.inr (Or.inl ⟨_, hm, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, hm, rfl⟩)

theorem rigid_tips {k : ℝ} (hk : 0 < k) {C : Set Sample} (hR : Rigid k C) (hC : ∀ p ∈ C, Reads k p.1 p.2.2) {r r' x ρ : ℝ} {σ : Side} {T T' : Set ℂ}
    {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} (tA : Tip r σ T x fA θA) (tB : Tip r' σ T' x fB θB) (hρ : 0 < ρ)
    (hT : ∀ z ∈ ball (x : ℂ) ρ, z ∈ T ↔ z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (x : ℂ) ρ → 0 < σ.sign * (v - r')) {g : HField} {w₁ w₂ : Word} {c₁ c₂ : Curve}
    (h₁ : (w₁, (c₁, coordField hWin fA θA (chi k) g)) ∈ C) (h₂ : (w₂, (c₂, coordField hWin fB θB (chi k) g)) ∈ C) (hc0 : c₁.start = pt 0)
    (hs₁ : c₁.trace ⊆ closure half) (hs₂ : c₂.trace ⊆ closure half) {F₁ F₂ : SphereMap} (hF₁ : ∀ z ∈ Hbar, F₁ (pt z) = pt (fA z)) (hF₂ : ∀ z ∈ Hbar, F₂ (pt z) = pt (fB z))
    (hc₁ : ContinuousOn F₁ (closure half)) (hc₂ : ContinuousOn F₂ (closure half)) (hi : InjOn F₁ c₁.trace) :
    (c₁.map F₁).initialAgreement (c₂.map F₂) := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) ρ := mem_ball_self hρ
  set U := zone fA x ρ with hU
  have hO : Over fA fB U := over_zone tA tB hx hT
  set P := trans fA fB with hP
  have hP0 : P 0 = 0 := trans_zero tA tB hx hT hr
  have h0U : (0 : ℂ) ∈ U := zone_zero (by rw [tA.tip]; exact hx)
  have hray : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → P w = ((P w).re : ℂ) ∧ (P w).re ∈ σ.ray := fun w hw hwU => trans_ray tA tB hx hT hr hw hwU
  have hdiff := trans_diff tA.plate tB.plate hO
  have hPeq : ∀ z ∈ U, z ∈ Hbar → fB (P z) = fA z := fun z hz hz' => trans_eq tA.plate tB.plate hO hz hz'
  have hPH : ∀ z ∈ U, z ∈ Hbar → P z ∈ Hbar := fun z hz hz' => by
    by_contra hn
    exact absurd hz' (not_le.2 ((im_sign tA.plate tB.plate hO hz).2.2 (not_le.1 hn)))
  -- free points close to the tip, where the arguments are zero
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto (fun z => θA z - θB (P z)) (𝓝[H] (w : ℂ)) (𝓝 0) := by
    intro V hV h0V
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hV.inter hO.isOpen) 0 ⟨h0V, h0U⟩
    have hs0 : 0 < δ / 2 := by positivity
    obtain ⟨hwV, hwU⟩ := hb (show ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ ball 0 δ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    have hwr := ray_of σ hs0
    set w : ℝ := σ.sign * (δ / 2) with hw
    refine ⟨w, hwV, ?_⟩
    have nz : ∀ {w : ℝ}, w ∈ σ.ray → w ≠ 0 := fun {w} h1 h2 => by
      rw [h2] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
    have h1 := tA.flat w (nz hwr) (tA.free w hwr)
    obtain ⟨h2, h3⟩ := hray w hwr hwU
    have h4 := tB.flat _ (nz h3) (tB.free _ h3)
    rw [← h2] at h4
    have h5 : Tendsto P (𝓝[H] (w : ℂ)) (𝓝[H] (P w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((hdiff.differentiableAt (hO.isOpen.mem_nhds hwU)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.isOpen.mem_nhds hwU)] with z hz hz'
        exact trans_mem hO hz' hz
    have := h1.sub (h4.comp h5)
    rwa [sub_zero] at this
  have hW : N62_4.openingWord w₁ = N62_4.openingWord w₂ := opening_eq tA.plate tB.plate hO h0U hP0 hG hk (hC _ h₁) (hC _ h₂)
  -- a disc for the comparison
  have h0U' : ((0 : ℝ) : ℂ) ∈ U := by rwa [Complex.ofReal_zero]
  obtain ⟨δ, hδ, hδU, -, -, l3⟩ := trans_local tA.plate tB.plate hO h0U'
  rw [Complex.ofReal_zero] at hδU l3
  obtain ⟨δ₁, hδ₁, m1⟩ := below_marks w₁
  obtain ⟨δ₂, hδ₂, m2⟩ := below_marks w₂
  have hPc : ContinuousAt P 0 := (hdiff.differentiableAt (hO.isOpen.mem_nhds h0U)).continuousAt
  obtain ⟨δ₃, hδ₃, m3⟩ := Metric.continuousAt_iff.1 hPc δ₂ hδ₂
  set R := min δ (min δ₁ δ₃) with hRd
  have hR0 : 0 < R := lt_min hδ (lt_min hδ₁ hδ₃)
  have hRδ : ball (0 : ℂ) R ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
  have hRU : ball (0 : ℂ) R ⊆ U := hRδ.trans hδU
  set D := ball (0 : ℂ) R ∩ H with hD
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hl := trans_lift tA.plate tB.plate hO
  have hre : ∀ z ∈ ball (0 : ℂ) R, deriv P z ∈ Complex.slitPlane := fun z hz => Or.inl (l3 z (hRδ hz))
  have hdd : DifferentiableOn ℂ (deriv P) (ball 0 R) := (hdiff.deriv hO.isOpen).mono hRU
  have hcg : ContinuousOn (fun z => Complex.arg (deriv P z)) (ball (0 : ℂ) R) := fun z hz =>
    ((Complex.continuousAt_arg (hre z hz)).comp ((hdd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt)).continuousWithinAt
  have hlift : ∀ z ∈ D, ArgOf (θA z - θB (P z)) (deriv P z) ∧ ArgOf (Complex.arg (deriv P z)) (deriv P z) := fun z hz =>
    ⟨hl.2 z ⟨hRU hz.1, hz.2⟩, N59_2Fin.argOf_principal (Complex.slitPlane_ne_zero (hre z hz.1))⟩
  have hreal : ∀ y : ℝ, |y| < R → (y : ℂ) ∈ ball (0 : ℂ) R := fun y hy => by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have harg : ∀ y : ℝ, |y| < R → Complex.arg (deriv P y) = 0 := fun y hy => by
    have h1 := trans_deriv tA.plate tB.plate hO (hRU (hreal y hy))
    rw [Complex.lt_def] at h1
    exact Complex.arg_eq_zero_iff.2 ⟨h1.1.le, h1.2.symm⟩
  have key : ∀ z ∈ D, Complex.arg (deriv P z) = θA z - θB (P z) := fun z hz => by
    obtain ⟨y, hy, h1⟩ := hG (ball 0 R) isOpen_ball (mem_ball_self hR0)
    have h2 : Tendsto (fun z => Complex.arg (deriv P z)) (𝓝[H] (y : ℂ)) (𝓝 0) := by
      have := (hcg.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      rwa [harg y (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hy)] at this
    have h3 : Tendsto (fun z => θA z - θB (P z) - Complex.arg (deriv P z)) (𝓝[H] (y : ℂ)) (𝓝 0) := by simpa using h1.sub h2
    have h4 : (fun z' => θA z' - θB (P z') - Complex.arg (deriv P z')) =ᶠ[𝓝[H] (y : ℂ)] fun _ => θA z - θB (P z) - Complex.arg (deriv P z) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy)] with z' h5 h6
      exact N4_1Gap.lifts_sub_const hDc (hl.1.mono fun v hv => ⟨hRU hv.1, hv.2⟩) (hcg.mono inter_subset_left) hlift ⟨h6, h5⟩ hz
    have : (𝓝[H] (y : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh (real_mem y))
    have h5 := tendsto_nhds_unique (h3.congr' h4) tendsto_const_nhds
    linarith
  have hpts : points (hCap R) = halfDisk R := N62_8Fin.cap_pts R
  obtain ⟨t, ht, s, s0, sc, sm, sI, hrun, z₁, hz₁, hz₁'⟩ := hR w₁ w₂ c₁ c₂ _ _ h₁ h₂ hW P (fun z => Complex.log (deriv P z)) R hR0 (hdiff.mono hRU)
    ((trans_inj tA.plate tB.plate hO).mono hRU) hP0 (fun z hz => trans_mem hO (hRU hz.2) hz.1) (hdd.clog hre)
    (fun z hz => Complex.exp_log (Complex.slitPlane_ne_zero (hre z hz)))
    (fun y hy => ⟨trans_real tA.plate tB.plate hO (hRU (hreal y hy)), by rw [Complex.log_im]; exact harg y hy⟩)
    (fun s y hy h => m1 s y hy (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    (fun s y hy v hv h => m2 s y hy (by
      have h1 := m3 (x := (v : ℂ)) (by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [hP0, dist_zero_right] at h1
      rw [h]; exact (Complex.abs_re_le_norm _).trans_lt h1))
    (by
      have h1 := trans_field tA.plate tB.plate hO (chi k) g
      have hle : hCap R ≤ upWin hO.isOpen := fun z hz => by
        have h2 : z ∈ halfDisk R := hpts ▸ hz
        exact ⟨hRU h2.2, h2.1⟩
      have hUH : upWin hO.isOpen ≤ hWin := fun z hz => hz.2
      have h2 := congrArg (restrictField (hCap R)) h1
      rw [N21_2.restrictField_trans hle hUH] at h2
      rw [h2]
      refine (N21_2.restrictField_pullAdd (U := hWin) hle (hdiff.mono fun z (hz : z ∈ U ∩ H) => hz.1)
        ((trans_inj tA.plate tB.plate hO).mono fun z (hz : z ∈ U ∩ H) => hz.1) (fun z hz => trans_mem hO hz.1 hz.2)
        (continuousOn_const.mul hl.1) _).trans ?_
      refine N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun z hz => ?_
      have h3 : z ∈ halfDisk R := hpts ▸ hz
      show -chi k * (θA z - θB (P z)) = -chi k * (Complex.log (deriv P z)).im
      rw [Complex.log_im, key z ⟨h3.2, h3.1⟩])
    (R / 2) ⟨by positivity, by linarith⟩
  refine agree_clock (hc₁.mono hs₁) (hc₂.mono hs₂) ht s0 sc sm sI (fun u hu => ?_) fun h => ?_
  · obtain ⟨z, h1, h2, h3, h4⟩ := hrun u hu
    have h5 : z ∈ U := hRU (mem_ball_zero_iff.2 h2)
    rw [h3, h4, hF₁ z h1, hF₂ _ (hPH z h5 h1), hPeq z h5 h1]
  · have h1 := hi ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ h
    rw [hz₁, show c₁.run 0 = pt 0 from hc0] at h1
    rw [OnePoint.coe_injective h1, norm_zero] at hz₁'
    linarith

end IGBlueprint.Lib.N69_2Fin
