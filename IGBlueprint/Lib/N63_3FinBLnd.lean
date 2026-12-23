import IGBlueprint.Lib.N63_3FinBLan

/-!
# Node 63.3: a launch along a landing

**`out_land`**: a launch whose chart `M₁` follows, on one side, the past of a stage at a landing on a genuine shore, and on the other side the line
beyond the landing point, goes on together with the stage, when both have the same weights.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)

variable {M₁ M₂ : SphereMap} {s : Side} {p₀ k φ q : ℝ} {S : Set Sample} {U : Window} {O : SphereMap} {h : Fld U} {w₁ w : Word} {c₁ c : Curve}
  {g₁ g : HField} {X : Stage} {τ₀ x₀ : ℝ}

theorem Str.cl (St : Str k S w g c X) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : c.run u ∈ closure half := by
  have h1 := St.good.upper
  rw [St.path] at h1; exact h1 ⟨u, hu, rfl⟩

theorem Str.inj (St : Str k S w g c X) : InjOn c.run (Ico 0 1) := by
  have h1 := St.good.inj
  rwa [St.path] at h1

theorem Str.run0 (St : Str k S w g c X) : c.run 0 = pt 0 := by
  have h1 := St.good.start
  rwa [St.path] at h1

/-- **A launch along a landing.** -/
theorem out_land (hk : flowing k) (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) (I₁ : N63_1Fin.Inc M₁) (I₂ : N63_1Fin.Inc M₂)
    (h₁ : (w₁, (c₁, g₁)) ∈ S) (a₁ : w₁.cum s 0 = q) (b₁ : w₁.cum s.opp 0 = 0) (hc₁ : InjOn c₁.run (Ico 0 1)) (hs₁ : c₁.run 0 = pt 0)
    (St : Str k S w g c X) (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) (hx : c.run τ₀ = realPt x₀) (hxs : x₀ ∈ s.ray) (hxm : x₀ ∉ w.marks) (hq : w.cum s |x₀| = q)
    (hy : ∀ᶠ x in 𝓝 x₀, M₂ (realPt x) ∈ range realPt) (hl : ∃ r < τ₀, ∀ u ∈ Ioo r τ₀, c.run u ∈ half)
    (B : Bk (fun u => M₂ (c.run u)) τ₀ M₁ s) (F : Fw M₁ s p₀)
    (f₁ : Rdg (chi k) φ (localCoord (O ∘ M₁)) g₁ h) (f₂ : Rdg (chi k) φ (localCoord (O ∘ M₂)) g h) :
    Out (fun u => M₁ (c₁.run u)) (fun u => M₂ (c.run u)) 0 τ₀ := by
  have hG := St.good
  have hcinj := St.inj
  have hcc : Continuous c.run := N60_4Fin.run_cont c
  have h01 : Icc 0 τ₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hτ.2.le
  have h0 : M₁ (pt 0) = M₂ (realPt x₀) := B.val.trans (by show M₂ (c.run τ₀) = _; rw [hx])
  have hp₀ : M₂ (realPt x₀) = realPt p₀ := h0.symm.trans F.1
  -- off the past
  have hP : ContinuousOn (fun u => M₂ (c.run u)) (Icc 0 τ₀) := I₂.cont.comp hcc.continuousOn fun u hu => St.cl (h01 hu)
  have hne : ∀ r ∈ Ico 0 τ₀, M₂ (c.run r) ≠ M₂ (c.run τ₀) := fun r hr => by
    rw [hx]
    refine I₂.sep hy (St.cl ⟨hr.1, (hr.2.trans hτ.2).le⟩) fun e => ?_
    exact hr.2.ne (hcinj ⟨hr.1, hr.2.trans hτ.2⟩ ⟨hτ.1.le, hτ.2⟩ (e.trans hx.symm))
  obtain ⟨ε₁, hε₁, hoff⟩ := off_past I₁ B hP hne
  -- the neighbourhood of the landing point
  have hmk : ∀ᶠ x in 𝓝 x₀, x ∉ w.marks := (N4_1.marks_finite w).isClosed.isOpen_compl.mem_nhds hxm
  have hry : ∀ᶠ x in 𝓝 x₀, 0 < s.sign * x := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hxs
  obtain ⟨δ', hδ', hN⟩ := Metric.eventually_nhds_iff_ball.1 (hy.and (hmk.and hry))
  obtain ⟨r₂, hr₂, hr₂', hi, δ, hδ, T₀, T0, Tc, Td, Tu, Te⟩ := exists_tra I₁ I₂ hy h0 (half_pos hδ')
  have hreN : ∀ z ∈ closedBall (x₀ : ℂ) r₂, z.re ∈ ball x₀ δ' := fun z hz => by
    rw [mem_ball, Real.dist_eq]
    have h3 : |z.re - x₀| ≤ ‖z - (x₀ : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (x₀ : ℂ))
    rw [mem_closedBall, Complex.dist_eq] at hz
    linarith [half_lt_self hδ']
  -- late times of the stage
  obtain ⟨a₀, ha₀, ha₀', hla⟩ : ∃ a₀, 0 ≤ a₀ ∧ a₀ < τ₀ ∧ (∀ r ∈ Ioc a₀ τ₀, c.run r ∈ pt '' (closedBall (x₀ : ℂ) r₂ ∩ closure H)) ∧ ∀ r ∈ Ioo a₀ τ₀, c.run r ∈ half := by
    obtain ⟨r₀, hr₀, h2⟩ := hl
    have h3 : c.run ⁻¹' (pt '' ball (x₀ : ℂ) r₂) ∈ 𝓝 τ₀ := hcc.continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by rw [hx]; exact ⟨x₀, mem_ball_self hr₂, rfl⟩))
    obtain ⟨e, he, h4⟩ := Metric.mem_nhds_iff.1 h3
    refine ⟨max (max r₀ 0) (τ₀ - e), (le_max_right _ _).trans (le_max_left _ _), max_lt (max_lt hr₀ hτ.1) (by linarith), fun r hr => ?_, fun r hr => ?_⟩
    · have h5 : r ∈ ball τ₀ e := by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right (max r₀ 0) (τ₀ - e)).trans_lt hr.1, hr.2]
      obtain ⟨z, hz, e2⟩ := h4 h5
      have h6 : c.run r ∈ closure half := St.cl ⟨((le_max_right r₀ 0).trans (le_max_left _ (τ₀ - e))).trans hr.1.le, hr.2.trans hτ.2.le⟩
      rw [← e2] at h6
      exact ⟨z, ⟨ball_subset_closedBall hz, N29_7Fin.mem_clH.2 (N1_1.mem_closure_half h6)⟩, e2⟩
    · exact h2 r ⟨((le_max_left r₀ 0).trans (le_max_left _ (τ₀ - e))).trans_lt hr.1, hr.2⟩
  obtain ⟨ε₂, hε₂, hinj⟩ := start_inj I₁ B F ha₀' (fun r hr => I₂.up (hla.2 r hr)) fun r hr r' hr' e =>
    hcinj ⟨ha₀.trans hr.1.le, hr.2.trans hτ.2⟩ ⟨ha₀.trans hr'.1.le, hr'.2.trans hτ.2⟩ (I₂.inj (hla.2 r hr) (hla.2 r' hr') e)
  obtain ⟨ε₃, hε₃, ρ, -, ρm, ρ0, ρi, ρe⟩ := B.small ha₀'
  obtain ⟨-, ε₄, hε₄, F1⟩ := id F
  -- the scale
  obtain ⟨c₀, hc₀, d1, d2, d3, d4, d5⟩ : ∃ c₀ > 0, c₀ * 2 < ε₁ ∧ c₀ * 2 < ε₂ ∧ c₀ * 2 < ε₃ ∧ c₀ * 2 < ε₄ ∧ c₀ * 2 < δ := by
    have hm : 0 < min (min (min ε₁ ε₂) (min ε₃ ε₄)) δ := lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)) hδ
    set m := min (min (min ε₁ ε₂) (min ε₃ ε₄)) δ with hmd
    have e1 : m ≤ min (min ε₁ ε₂) (min ε₃ ε₄) := min_le_left _ _
    have e2 := e1.trans (min_le_left _ _)
    have e3 := e1.trans (min_le_right _ _)
    refine ⟨m / 4, by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [e2.trans (min_le_left _ _)]
    · linarith [e2.trans (min_le_right _ _)]
    · linarith [e3.trans (min_le_left _ _)]
    · linarith [e3.trans (min_le_right _ _)]
    · linarith [min_le_right (min (min ε₁ ε₂) (min ε₃ ε₄)) δ]
  have hsc : ∀ z ∈ closure (halfDisk 2), 0 ≤ ((c₀ : ℂ) * z).im ∧ ‖(c₀ : ℂ) * z‖ ≤ c₀ * 2 := fun z hz => by
    have h3 : z ∈ closedBall (0 : ℂ) 2 := closure_minimal (fun z hz => ball_subset_closedBall hz.2) isClosed_closedBall hz
    have h4 : 0 ≤ z.im := N29_7Fin.mem_clH.1 (closure_mono (fun z hz => hz.1) hz)
    rw [mem_closedBall_zero_iff] at h3
    refine ⟨by rw [Complex.im_ofReal_mul]; exact mul_nonneg hc₀.le h4, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]; exact mul_le_mul_of_nonneg_left h3 hc₀.le
  set T : ℂ → ℂ := fun z => T₀ ((c₀ : ℂ) * z) with hT
  have hTe : ∀ z ∈ closure (halfDisk 2), T z ∈ closedBall (x₀ : ℂ) r₂ ∧ 0 ≤ (T z).im ∧ M₂ (pt (T z)) = M₁ (pt ((c₀ : ℂ) * z)) := fun z hz =>
    Te _ (hsc z hz).1 ((hsc z hz).2.trans d5.le)
  have hhalf : ∀ z ∈ halfDisk 2, (c₀ : ℂ) * z ∈ halfDisk δ := fun z hz => by
    refine ⟨?_, ?_⟩
    · show 0 < ((c₀ : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hc₀ hz.1
    · rw [mem_ball_zero_iff]; exact (hsc z (subset_closure hz)).2.trans_lt d5
  -- the stage at the landing
  have hL := N4_6PrefixGeom.clock_raw_pos_alive hG.gen hG.contW hG.zero hG.life
  obtain ⟨τ, hcl, hland⟩ := N4_6ClockAlive.landingEnd_of_clock (w := w) (s := s) (v := q) hG.gen hG.contW hG.zero hG.life hG.simple ha₀ ha₀' hτ.2
    (by rw [St.path]; exact hx) hxs hxm hq (by rw [St.path]; exact hla.2)
  have hητ : X.η τ = (x₀ : ℂ) := by
    have h3 := N4_6ClockAlive.run_cl_eq hG.gen hL τ
    rw [hcl, St.path, hx] at h3; exact (OnePoint.coe_injective h3).symm
  have hback : ∀ u ≤ τ, StrongMarkov.cl X u ∈ Icc 0 τ₀ ∧ pt (X.η u) = c.run (StrongMarkov.cl X u) := fun u hu => by
    refine ⟨⟨(StrongMarkov.cl_mem X _).1, ?_⟩, ?_⟩
    · rw [← hcl]; exact StrongMarkov.cl_mono X hu
    · rw [← St.path]; exact (N4_6ClockAlive.run_cl_eq hG.gen hL u).symm
  have hreT : ∀ z ∈ closure (halfDisk 2), (T z).im = 0 → T z = (((T z).re : ℝ) : ℂ) := fun z _ h => Complex.ext (by simp) (by simp [h])
  obtain ⟨G, Gd, Gi, G0, GH, Gr, Gz, hτ0, Ge, Gs, Gl⟩ := N62_8Fin.exists_germ (T := T) hG.ready.1 hG.gen hG.contW hG.zero hG.moves.marks hland
    (Tc.comp (by fun_prop) fun z hz => ⟨(hsc z hz).1, (hsc z hz).2.trans d5.le⟩)
    (fun z hz z' hz' e => by
      have h3 : M₁ (pt ((c₀ : ℂ) * z)) = M₁ (pt ((c₀ : ℂ) * z')) := by rw [← (hTe z hz).2.2, ← (hTe z' hz').2.2, e]
      exact mul_left_cancel₀ (by exact_mod_cast hc₀.ne') (hinj ⟨(hsc z hz).1, (hsc z hz).2.trans_lt d2⟩ ⟨(hsc z' hz').1, (hsc z' hz').2.trans_lt d2⟩ h3))
    (Td.comp (by fun_prop) hhalf) (fun z hz => Tu (hhalf z hz)) (by show T₀ ((c₀ : ℂ) * 0) = _; rw [mul_zero, T0, hητ])
    (fun x hxr hx2 => by
      have hz := N36_1Fin.real_mem_cap (abs_le.1 hx2)
      obtain ⟨h3, h4, h5⟩ := hTe _ hz
      have h6 : 0 < s.sign * x := hxr
      have h7 : s.sign * x = |x| := by
        cases s <;> simp only [Side.sign, one_mul, neg_mul, neg_pos] at h6 ⊢
        · exact (abs_of_neg h6).symm
        · exact (abs_of_pos h6).symm
      obtain ⟨y, h8, h9⟩ := F1 (c₀ * (s.sign * x)) ⟨mul_pos hc₀ h6, by rw [h7]; exact (mul_le_mul_of_nonneg_left hx2 hc₀.le).trans_lt d4⟩
      rw [show s.sign * (c₀ * (s.sign * x)) = c₀ * x by rw [mul_left_comm, sg_sq]] at h9
      have h10 : M₁ (pt ((c₀ : ℂ) * (x : ℂ))) = realPt y := by rw [← h9, ← Complex.ofReal_mul]; rfl
      rw [h10] at h5
      have h11 := rl_of I₂ h4 h5
      refine ⟨h11, ?_⟩
      have hJ := I₂.mono (J := ball x₀ δ') isOpen_ball (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo) fun y hy => (hN y hy).1
      rw [hreT _ hz h11] at h5
      have e1 : (value (M₂ (realPt x₀))).re = p₀ := by rw [hp₀]; rfl
      have e2 : (value (M₂ (realPt (T x).re))).re = y := by rw [show M₂ (realPt (T x).re) = realPt y from h5]; rfl
      have h12 := hJ.lt_iff_lt (mem_ball_self hδ') (hreN _ h3)
      have h13 := hJ.lt_iff_lt (hreN _ h3) (mem_ball_self hδ')
      simp only [e1, e2] at h12 h13
      rw [hητ, Complex.ofReal_re]
      revert h8
      cases s <;> simp only [Side.sign, one_mul, neg_mul, neg_lt_neg_iff]
      · exact h13.1
      · exact h12.1)
    (fun x hxr hx2 => by
      have hz := N36_1Fin.real_mem_cap (abs_le.1 hx2)
      obtain ⟨h3, h4, h5⟩ := hTe _ hz
      have h6 : 0 < -(s.sign * x) := by
        have : 0 < s.opp.sign * x := hxr
        cases s <;> simp only [Side.sign, Side.opp] at this ⊢ <;> linarith
      have h7 : -(s.sign * x) ≤ 2 := by
        have := abs_le.1 hx2
        cases s <;> simp only [Side.sign] <;> linarith [this.1, this.2]
      have h8 : c₀ * -(s.sign * x) ∈ Icc 0 ε₃ := ⟨(mul_pos hc₀ h6).le, (mul_le_mul_of_nonneg_left h7 hc₀.le).trans d3.le⟩
      have h9 := ρe _ h8
      rw [show -(s.sign * (c₀ * -(s.sign * x))) = c₀ * x by rw [mul_neg, mul_neg, neg_neg, mul_left_comm, sg_sq]] at h9
      have h10 : M₁ (pt ((c₀ : ℂ) * (x : ℂ))) = M₂ (c.run (ρ (c₀ * -(s.sign * x)))) := by rw [← h9, ← Complex.ofReal_mul]; rfl
      rw [h10] at h5
      have h11 := hi ⟨_, ⟨h3, N29_7Fin.mem_clH.2 h4⟩, rfl⟩ (hla.1 _ (ρi _ h8)) h5
      have h12 := ρi _ h8
      obtain ⟨τ', i1, i2, i3⟩ := N4_6LandingDensity.exists_alive_time_of_run hG.gen hG.contW hG.zero hG.life
        (t := ρ (c₀ * -(s.sign * x))) ⟨ha₀.trans h12.1.le, h12.2.trans_lt hτ.2⟩
      rw [St.path, ← h11] at i3
      refine ⟨τ', show τ' ≤ τ from not_lt.1 fun hlt => ?_, (OnePoint.coe_injective i3).symm⟩
      have := N4_6ClockAlive.cl_strict hG.gen hG.simple hL hland.1 i1 hlt
      rw [hcl, i2] at this
      exact absurd h12.2 (not_le.2 this))
    (fun z hz u hu e => by
      obtain ⟨h3, h4⟩ := hback u hu
      refine hoff ((c₀ : ℂ) * z) (hhalf z hz).1 ((hsc z (subset_closure hz)).2.trans_lt d1) _ h3 ?_
      show _ = M₂ (c.run _)
      rw [← h4, ← e]; exact (hTe z (subset_closure hz)).2.2.symm)
    (fun z hz h3 => ⟨(hN _ (hreN _ (hTe z hz).1)).2.1, (hN _ (hreN _ (hTe z hz).1)).2.2⟩)
  have H2 : Gm G 2 := ⟨two_pos, Gd, Gi, G0, GH, Gr, Gl⟩
  have H' := H2.scale hc₀
  obtain ⟨⟨hq1, hq2⟩, -⟩ := N62_8Fin.landing_facts hG.ready.1 hG.gen hG.contW hG.zero hG.moves.marks hland
  obtain ⟨b, gb, Wb, b0, bl, bs⟩ := hG.moves.restart _ _ _ hland
  have R₀ : N43_1Fin.Rst X b τ := ⟨hG.gen, gb, hG.contW, Wb, hG.zero, b0, hτ0, hland.1, bl, bs, hG.simple.1⟩
  have hc' : ((c₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc₀.ne'
  -- the relation of the charts
  have hrel : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < c₀ * 2 → X.zipChart τ (pt (G (((c₀⁻¹ : ℝ) : ℂ) * z))) = pt (T₀ z) := fun z hz hlt => by
    rw [Gz _ ⟨by rw [Complex.im_ofReal_mul]; exact mul_nonneg (inv_pos.2 hc₀).le hz, by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc₀), inv_mul_lt_iff₀ hc₀]; exact hlt⟩]
    show pt (T₀ _) = _
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ hc']
  have f₂' := (active_rdg R₀ k g).comp f₂
  rw [zero_add] at f₂'
  obtain ⟨t₁, ht₁, σ, σ0, -, σm, σr, σa⟩ := two_go hk hR hRd h₁ (hG.landing _ _ _ hland) a₁ b₁ hq1 hq2 f₁ f₂' H' fun z hz => by
    have h3 := hrel z (le_of_lt hz.1) (by have := hz.2; rwa [mem_ball_zero_iff] at this)
    have h4 : pt (X.unzip τ (G (((c₀⁻¹ : ℝ) : ℂ) * z))) = pt (T₀ z) := by rw [← h3, R₀.unzip_spec.2 _ (H'.up hz)]
    show value (O (M₁ (pt z))) = value (O (M₂ (pt (X.unzip τ (G (((c₀⁻¹ : ℝ) : ℂ) * z))))))
    rw [h4, (Te z (le_of_lt hz.1) (by have := hz.2; rw [mem_ball_zero_iff] at this; linarith)).2.2]
  -- the clock
  obtain ⟨Θ, Θm, Θe⟩ := N62_8Fin.stage_times R₀ hG.simple
  have hrun : ∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < c₀ * 2 ∧ c₁.run u = pt z ∧ c.run (Θ (σ u)) = pt (T₀ z) := fun u hu => by
    obtain ⟨z, z1, z2, z3, z4⟩ := σa u hu
    refine ⟨z, z1, z2, z3, ?_⟩
    rw [← hrel z z1 z2, ← St.path]
    exact (Θe _ (σr hu)).2 _ z4
  have i0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.1.le⟩
  have hmφ : MonotoneOn (Θ ∘ σ) (Icc 0 t₁) := fun u hu v hv huv => Θm (σr hu) (σr hv) (σm.monotoneOn hu hv huv)
  have hend : Θ (σ t₁) < 1 := (Θe (σ t₁) (σr (show t₁ ∈ Icc 0 t₁ from ⟨ht₁.1.le, le_rfl⟩))).1.2
  have hsub : Icc 0 (Θ (σ t₁)) ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hend⟩
  have hstart : Θ (σ 0) = τ₀ := by
    obtain ⟨z, -, -, z3, z4⟩ := hrun 0 i0
    rw [hs₁] at z3
    rw [← show (0 : ℂ) = z from OnePoint.coe_injective z3, T0] at z4
    exact hcinj (Θe _ (σr i0)).1 ⟨hτ.1.le, hτ.2⟩ (z4.trans hx.symm)
  have hA := time_agr (f := fun u => pt (T₀ (value (c₁.run u)))) (g := c.run) (φ := Θ ∘ σ) (a := 0) (b := t₁) (c := 0) (d := Θ (σ t₁)) (by
      have h3 : ContinuousOn (fun u => value (c₁.run u)) (Icc 0 t₁) := fun u hu => by
        obtain ⟨z, -, -, z3, -⟩ := hrun u hu
        refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (N60_4Fin.run_cont c₁).continuousWithinAt
        rw [z3]; exact N1_1.continuousAt_value _
      refine OnePoint.continuous_coe.comp_continuousOn (Tc.comp h3 fun u hu => ?_)
      obtain ⟨z, z1, z2, z3, -⟩ := hrun u hu
      show 0 ≤ (value (c₁.run u)).im ∧ ‖value (c₁.run u)‖ ≤ δ
      rw [z3]; exact ⟨z1, by show ‖z‖ ≤ δ; linarith⟩)
    (fun u hu v hv e => by
      obtain ⟨z, z1, z2, z3, -⟩ := hrun u hu
      obtain ⟨z', z1', z2', z3', -⟩ := hrun v hv
      have e : pt (T₀ (value (c₁.run u))) = pt (T₀ (value (c₁.run v))) := e
      rw [z3, z3'] at e
      have h3 : M₁ (pt z) = M₁ (pt z') := by
        rw [← (Te z z1 (by linarith)).2.2, ← (Te z' z1' (by linarith)).2.2]; exact congrArg M₂ e
      have h4 : z = z' := hinj ⟨z1, z2.trans d2⟩ ⟨z1', z2'.trans d2⟩ h3
      exact hc₁ ⟨hu.1, hu.2.trans_lt ht₁.2⟩ ⟨hv.1, hv.2.trans_lt ht₁.2⟩ (by rw [z3, z3', h4]))
    hcc.continuousOn (hcinj.mono hsub) hmφ
    (fun u hu => ⟨(Θe _ (σr hu)).1.1, hmφ hu (show t₁ ∈ Icc 0 t₁ from ⟨ht₁.1.le, le_rfl⟩) hu.2⟩) fun u hu => by
      obtain ⟨z, -, -, z3, z4⟩ := hrun u hu
      show pt (T₀ (value (c₁.run u))) = c.run (Θ (σ u))
      rw [z3, z4]; rfl
  refine ⟨t₁, ht₁.1, Θ (σ t₁), Θ ∘ σ, hA.cont, hA.mono, hstart, rfl, fun u hu => ?_⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := hrun u hu
  show M₁ (c₁.run u) = M₂ (c.run (Θ (σ u)))
  rw [z3, z4]; exact (Te z z1 (by linarith)).2.2.symm

end IGBlueprint.Lib.N63_3Fin
