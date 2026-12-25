import IGBlueprint.Lib.PrintedHeightJumpJoin
import IGBlueprint.Lib.PrintedHeightJumpReflect

/-! A chart of a component is continued past `0` through its change of chart with the two arms. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint IGBlueprint.Lib.N27_2

/-- A chart of a component which overlaps a chart of the two arms is continued past `0` along the other
arm. -/
theorem glue {A : ℝ → ℂ} {Ia : Set ℝ} {s r3 : ℝ} (r30 : 0 < r3) {φ ψ : ℂ → ℂ} {g h : ℝ → ℝ}
    (φc : ContinuousOn φ (kd 0 r3)) (φi : InjOn φ (kd 0 r3)) (φd : DifferentiableOn ℂ φ (hd 0 r3))
    (ψd : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im}) (ψc : ContinuousOn ψ (dom 0 1))
    (ψi : InjOn ψ (dom 0 1)) (gc : ContinuousOn g (Icc (-r3) r3))
    (gm : StrictMonoOn g (Icc (-r3) r3)) (g0 : g 0 = 0)
    (hcont : ContinuousOn h (Icc 0 r3)) (hmono : StrictMonoOn h (Icc 0 r3)) (h00 : h 0 = 0)
    (h01 : MapsTo h (Icc 0 r3) (Icc 0 1)) (he : ∀ x ∈ Icc 0 r3, φ x = ψ (h x))
    (φA : ∀ x ∈ Icc (-r3) 0, s - g x ∈ Ia ∧ φ x = A (s - g x))
    (sub : φ '' hd 0 r3 ⊆ ψ '' {z : ℂ | 0 < z.im})
    (edge : ∀ x ∈ Ioo (-r3) r3, φ x ∉ ψ '' {z : ℂ | 0 < z.im})
    (ψ0 : ψ 0 = A s) (avoid : ∀ z : ℂ, 0 < z.im → ψ z ∉ A '' Ia) :
    ∃ ψ' : ℂ → ℂ, EqOn ψ' ψ (dom 0 1) ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ τa : ℝ → ℝ, τa 0 = s ∧
      ContinuousOn ψ' (dom (-ρ) ρ) ∧ InjOn ψ' (dom (-ρ) ρ) ∧ ContinuousOn τa (Icc (-ρ) 0) ∧
      StrictAntiOn τa (Icc (-ρ) 0) ∧ MapsTo τa (Icc (-ρ) 0) Ia ∧
      ∀ x ∈ Icc (-ρ) 0, ψ' (x:ℂ) = A (τa x) := by
  -- the change of charts and the continuation
  obtain ⟨ρ0, ρ00, R, Rc, R0, Rm, Rr, Rmono⟩ := reflect r30 φc φi φd ψd ψc ψi sub edge
    hcont hmono h00 h01 he
  set ρ := min (ρ0/2) (1/2) with hρ
  have ρp : 0 < ρ := lt_min (half_pos ρ00) (by norm_num)
  have ρ1 : ρ ≤ 1/2 := min_le_right _ _
  have ρρ : ρ ≤ ρ0/2 := min_le_left _ _
  set ψ' : ℂ → ℂ := fun z => if z.im = 0 ∧ z.re < 0 then φ (R z) else ψ z with hψ'
  have same : ∀ z : ℂ, 0 < z.im → ψ' z = ψ z := by
    intro z hz
    exact if_neg fun c => by rw [c.1] at hz; exact lt_irrefl _ hz
  have samer : ∀ x : ℝ, 0 ≤ x → ψ' x = ψ x := by
    intro x hx
    refine if_neg fun c => ?_
    have := c.2
    rw [ofReal_re] at this
    linarith
  have eq1 : EqOn ψ' ψ (dom 0 1) := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact same z hz
    · exact samer x hx.1
  have kR : ∀ x : ℝ, |x| ≤ ρ → (x:ℂ) ∈ kd 0 ρ0 := by
    intro x hx
    refine ⟨by simp, ?_⟩
    rw [ofReal_zero, sub_zero, norm_real, Real.norm_eq_abs]
    linarith
  have Ux : ∀ x : ℝ, 0 ≤ x → x ≤ ρ → ψ x = φ (R x) := by
    intro x x0 xρ
    have eqs : EqOn ψ (φ ∘ R) (hd 0 ρ0) := fun z hz => (Rm z hz).2
    have c1 : ContinuousOn ψ (kd 0 (ρ0/2) ∩ dom 0 1) := ψc.mono inter_subset_right
    have xab : |x| ≤ ρ := abs_le.2 ⟨by linarith, xρ⟩
    have xk : (x:ℂ) ∈ kd 0 ρ0 := kR x xab
    have xd : (x:ℂ) ∈ dom 0 1 := Or.inr ⟨x, ⟨x0, by linarith⟩, rfl⟩
    have hsub : hd 0 ρ0 ⊆ dom 0 1 := fun z hz => Or.inl hz.1
    have hsk : hd 0 ρ0 ⊆ kd 0 ρ0 := hd_sub 0 ρ0
    have t1 : Tendsto ψ (𝓝[hd 0 ρ0] (x:ℂ)) (𝓝 (ψ x)) := (ψc x xd).mono hsub
    have maps : MapsTo R (kd 0 ρ0) (closure (hd 0 r3)) → True := fun _ => trivial
    have cR : ContinuousWithinAt R (hd 0 ρ0) (x:ℂ) := (Rc x xk).mono hsk
    have Rx := Rr x ⟨by linarith, by linarith⟩
    have Rk : R x ∈ kd 0 r3 := by
      refine ⟨by rw [Rx.1], ?_⟩
      have : R x = ((R x).re : ℂ) := by
        refine Complex.ext (by simp) ?_
        rw [Rx.1, ofReal_im]
      rw [ofReal_zero, sub_zero, this, norm_real, Real.norm_eq_abs]
      exact Rx.2.le
    have t2 : Tendsto (φ ∘ R) (𝓝[hd 0 ρ0] (x:ℂ)) (𝓝 (φ (R x))) := by
      refine (φc (R x) Rk).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨cR, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hd_sub 0 r3 (Rm z hz).1
    have : (𝓝[hd 0 ρ0] (x:ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : (x:ℂ) ∈ closure {w : ℂ | 0 < w.im} := by
        rw [Complex.closure_setOf_lt_im]; simp
      have h2 : (x:ℂ) ∈ ball (0:ℂ) ρ0 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; linarith
      refine closure_mono ?_ (isOpen_ball.inter_closure ⟨h2, h1⟩)
      exact fun w hw => ⟨hw.2, by simpa using hw.1⟩
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (eqs hz).symm
  have Rreal : ∀ x : ℝ, |x| ≤ ρ → R x = ((R x).re : ℂ) ∧ |(R x).re| < r3 := by
    intro x hx
    have h1 := abs_le.1 hx
    have Rx := Rr x ⟨by linarith, by linarith⟩
    refine ⟨Complex.ext (by simp) ?_, Rx.2⟩
    rw [Rx.1, ofReal_im]
  have Rk : ∀ x : ℝ, |x| ≤ ρ → R x ∈ kd 0 r3 := by
    intro x hx
    obtain ⟨e, lt⟩ := Rreal x hx
    rw [e]
    refine ⟨by simp, ?_⟩
    rw [ofReal_zero, sub_zero, norm_real, Real.norm_eq_abs]; exact lt.le
  have Rneg : ∀ x ∈ Icc (-ρ) 0, (R x).re ∈ Icc (-r3) 0 ∧ (x < 0 → (R x).re < 0) := by
    intro x hx
    have xm : x ∈ Icc (-ρ0) ρ0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have zm : (0:ℝ) ∈ Icc (-ρ0) ρ0 := ⟨by linarith, ρ00.le⟩
    have h1 := (Rreal x (abs_le.2 ⟨hx.1, by linarith [hx.2]⟩)).2
    have R00 : (R ((0:ℝ):ℂ)).re = 0 := by rw [ofReal_zero, R0, zero_re]
    have h2 : (R x).re ≤ 0 := R00 ▸ Rmono.monotoneOn xm zm hx.2
    refine ⟨⟨by linarith [(abs_lt.1 h1).1], h2⟩, fun x0 => ?_⟩
    exact R00 ▸ Rmono xm zm x0
  set τa : ℝ → ℝ := fun x => s - g (R x).re with hτa
  have τaA : ∀ x ∈ Icc (-ρ) 0, ψ' x = A (τa x) := by
    intro x hx
    have xa : |x| ≤ ρ := abs_le.2 ⟨hx.1, by linarith [hx.2]⟩
    rcases hx.2.lt_or_eq with x0 | x0
    · have e1 : ψ' x = φ (R x) := if_pos ⟨ofReal_im x, by rwa [ofReal_re]⟩
      rw [e1, (Rreal x xa).1, (φA _ (Rneg x hx).1).2]
    · rw [x0, samer 0 le_rfl, ofReal_zero, ψ0]
      simp only [hτa, ofReal_zero, R0, zero_re, g0, sub_zero]
  have eqφ : ∀ z ∈ dom (-ρ) ρ, ‖z‖ < 3*ρ0/4 → z ∈ kd 0 ρ0 ∧ ψ' z = φ (R z) := by
    intro z hz zn
    rcases hz with hz | ⟨x, hx, rfl⟩
    · have z0 : (0:ℝ) < z.im := hz
      have zh : z ∈ hd 0 ρ0 := ⟨z0, by rw [ofReal_zero, sub_zero]; linarith⟩
      exact ⟨hd_sub 0 ρ0 zh, by rw [same z z0, (Rm z zh).2]⟩
    · have xa : |x| ≤ ρ := abs_le.2 hx
      refine ⟨kR x xa, ?_⟩
      by_cases x0 : x < 0
      · exact if_pos ⟨ofReal_im x, by rwa [ofReal_re]⟩
      · rw [samer x (not_lt.1 x0), Ux x (not_lt.1 x0) hx.2]
  have Rmaps : ∀ z ∈ kd 0 ρ0, ‖z‖ < 3*ρ0/4 → z ∈ dom (-ρ) ρ → R z ∈ kd 0 r3 := by
    intro z _ zn hz
    rcases hz with hz | ⟨x, hx, rfl⟩
    · have zh : z ∈ hd 0 ρ0 := ⟨hz, by rw [ofReal_zero, sub_zero]; linarith⟩
      exact hd_sub 0 r3 (Rm z zh).1
    · exact Rk x (abs_le.2 hx)
  have ψ'c : ContinuousOn ψ' (dom (-ρ) ρ) := by
    intro z hz
    by_cases zn : ‖z‖ < 3*ρ0/4
    · have nb : dom (-ρ) ρ ∩ ball (0:ℂ) (3*ρ0/4) ∈ 𝓝[dom (-ρ) ρ] z :=
        inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 zn)))
      have sub1' : dom (-ρ) ρ ∩ ball (0:ℂ) (3*ρ0/4) ⊆ kd 0 ρ0 :=
        fun w hw => (eqφ w hw.1 (mem_ball_zero_iff.1 hw.2)).1
      have c1 : ContinuousOn (φ ∘ R) (dom (-ρ) ρ ∩ ball (0:ℂ) (3*ρ0/4)) :=
        φc.comp (Rc.mono sub1') fun w hw =>
          Rmaps w (sub1' hw) (mem_ball_zero_iff.1 hw.2) hw.1
      have c2 : ContinuousOn ψ' (dom (-ρ) ρ ∩ ball (0:ℂ) (3*ρ0/4)) :=
        c1.congr fun w hw => (eqφ w hw.1 (mem_ball_zero_iff.1 hw.2)).2
      exact (c2 z ⟨hz, mem_ball_zero_iff.2 zn⟩).mono_of_mem_nhdsWithin nb
    · have z0 : 0 < z.im := by
        rcases hz with hz | ⟨x, hx, rfl⟩
        · exact hz
        · refine absurd ?_ zn
          rw [norm_real, Real.norm_eq_abs]
          have := abs_le.2 hx
          linarith
      have nb : {w : ℂ | 0 < w.im} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_im).mem_nhds z0
      refine ContinuousAt.continuousWithinAt ?_
      refine ((ψd.differentiableAt nb).continuousAt).congr ?_
      filter_upwards [nb] with w hw using (same w hw).symm
  have ψ'i : InjOn ψ' (dom (-ρ) ρ) := by
    have split : ∀ z ∈ dom (-ρ) ρ, (z ∈ dom 0 1 ∧ ψ' z = ψ z) ∨
        ∃ x : ℝ, x ∈ Icc (-ρ) 0 ∧ x < 0 ∧ z = x := by
      rintro z (hz | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨Or.inl hz, same z hz⟩
      · by_cases x0 : x < 0
        · exact Or.inr ⟨x, ⟨hx.1, x0.le⟩, x0, rfl⟩
        · have x0' := not_lt.1 x0
          exact Or.inl ⟨Or.inr ⟨x, ⟨x0', by linarith [hx.2]⟩, rfl⟩, samer x x0'⟩
    have mixed : ∀ z ∈ dom (-ρ) ρ, z ∈ dom 0 1 → ψ' z = ψ z → ∀ x ∈ Icc (-ρ) 0, x < 0 →
        ψ' x ≠ ψ' z := by
      intro z hz z1 ez x hx x0 e
      have xa : |x| ≤ ρ := abs_le.2 ⟨hx.1, by linarith⟩
      rcases z1 with z1 | ⟨y, hy, rfl⟩
      · rw [ez, τaA x hx] at e
        have h1 := (Rneg x hx).1
        exact avoid z z1 ⟨_, (φA _ h1).1, e⟩
      · have yρ : y ≤ ρ := by
          rcases hz with hz | ⟨y', hy', ey⟩
          · have h1 : (0:ℝ) < ((y:ℂ)).im := hz
            rw [ofReal_im] at h1
            exact absurd h1 (lt_irrefl _)
          · rw [← ofReal_inj.1 ey]; exact hy'.2
        have ya : |y| ≤ ρ := abs_le.2 ⟨by linarith [hy.1], yρ⟩
        have e1 : ψ' x = φ (R x) := if_pos ⟨ofReal_im x, by rwa [ofReal_re]⟩
        rw [ez, e1, Ux y hy.1 yρ] at e
        have e2 := φi (Rk x xa) (Rk y ya) e
        have h1 := (Rneg x hx).2 x0
        have h2 : 0 ≤ (R y).re := by
          have R00 : (R ((0:ℝ):ℂ)).re = 0 := by rw [ofReal_zero, R0, zero_re]
          exact R00 ▸ Rmono.monotoneOn ⟨by linarith, ρ00.le⟩
            ⟨by linarith [hy.1], by linarith⟩ hy.1
        rw [e2] at h1
        linarith
    intro z hz w hw e
    rcases split z hz with ⟨z1, ez⟩ | ⟨x, hx, x0, rfl⟩ <;>
      rcases split w hw with ⟨w1, ew⟩ | ⟨y, hy, y0, rfl⟩
    · rw [ez, ew] at e; exact ψi z1 w1 e
    · exact absurd e.symm (mixed z hz z1 ez y hy y0)
    · exact absurd e (mixed w hw w1 ew x hx x0)
    · have xa : |x| ≤ ρ := abs_le.2 ⟨hx.1, by linarith⟩
      have ya : |y| ≤ ρ := abs_le.2 ⟨hy.1, by linarith⟩
      have e1 : ψ' x = φ (R x) := if_pos ⟨ofReal_im x, by rwa [ofReal_re]⟩
      have e2 : ψ' y = φ (R y) := if_pos ⟨ofReal_im y, by rwa [ofReal_re]⟩
      rw [e1, e2] at e
      have e3 := congrArg Complex.re (φi (Rk x xa) (Rk y ya) e)
      have := Rmono.injOn (x₁ := x) ⟨by linarith [hx.1], by linarith⟩ (x₂ := y)
        ⟨by linarith [hy.1], by linarith⟩ e3
      rw [this]
  have Rsub : MapsTo (fun x : ℝ => (x:ℂ)) (Icc (-ρ) 0) (kd 0 ρ0) :=
    fun x hx => kR x (abs_le.2 ⟨hx.1, by linarith [hx.2]⟩)
  have Rg : ∀ x ∈ Icc (-ρ) 0, (R x).re ∈ Icc (-r3) r3 := by
    intro x hx
    have h1 := (Rneg x hx).1
    exact ⟨h1.1, by linarith [h1.2]⟩
  refine ⟨ψ', eq1, ρ, ρp, by linarith, τa, ?_, ψ'c, ψ'i, ?_, ?_, ?_, τaA⟩
  · simp only [hτa, ofReal_zero, R0, zero_re, g0, sub_zero]
  · exact continuousOn_const.sub (gc.comp
      (continuous_re.comp_continuousOn (Rc.comp continuous_ofReal.continuousOn Rsub)) Rg)
  · intro x hx y hy xy
    have h1 : (R x).re < (R y).re := Rmono ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ xy
    have := gm (Rg x hx) (Rg y hy) h1
    show s - g (R y).re < s - g (R x).re
    linarith
  · intro x hx
    exact (φA _ (Rneg x hx).1).1

end IGBlueprint.PrintedHeightJump.Wind
