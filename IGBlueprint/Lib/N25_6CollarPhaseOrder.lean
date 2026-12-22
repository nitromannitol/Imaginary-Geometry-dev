import IGBlueprint.Lib.N25_6TerminalBankMean
import Mathlib.Analysis.Calculus.DSlope

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2

/-- The angular derivative at launch fixes the side of the absolute
circle argument for every sufficiently small real approach. Only
the local derivative and the continuous absolute argument are used. -/
theorem collar_phase_order {G : ℂ→ℂ} {δ : ℂ→ℝ} {r W X d : ℝ}
    (hr : 0<r) (hG : DifferentiableOn ℂ G (ball 0 r))
    (hnorm : ∀ z∈ball 0 r,z.im=0→‖G z‖=1)
    (hder : deriv G 0=(d:ℂ)*I*G 0) (hd : 0<d)
    (hδ : ContinuousOn δ (ball 0 r)) (hδ0 : δ 0=W)
    (harg : ∀ z∈ball 0 r,ArgOf (δ z) (G z))
    (hX : X∈Ioo 0 fullTurn) :
    ∃ ε>0, ε≤r∧
      (∀ t∈Ioo 0 ε,δ t-W∈Ioo 0 (fullTurn-X))∧
      (∀ t∈Ioo (-ε) 0,δ t-W∈Ioo (-X) 0) := by
  have h0B : (0:ℂ)∈ball 0 r:=mem_ball_self hr
  have hG0 : ‖G 0‖=1:=hnorm 0 h0B (by simp)
  have hG0n : G 0≠0:=norm_ne_zero_iff.1 (by rw [hG0];norm_num)
  let f (t:ℝ):=(G t/G 0).im
  have hf0 : f 0=0 := by simp [f,hG0n]
  have hD := ((hG.differentiableAt (ball_mem_nhds 0 hr)).hasDerivAt.div_const (G 0)).const_mul (-I)
  have hdEq : (-I*(deriv G 0/G 0)).re=d := by
    rw [hder,mul_div_cancel_right₀ _ hG0n]
    simp [Complex.mul_re,Complex.mul_im]
  have hfD : HasDerivAt f d 0 := by
    have h:=hD.real_of_complex
    convert h using 1
    · funext t; simp [f,Complex.mul_re,Complex.mul_im]
    · exact hdEq.symm
  have hc := continuousAt_dslope_same.2 hfD.differentiableAt
  have hdS : dslope f 0 0=d := by rw [dslope_same,hfD.deriv]
  obtain ⟨ε₁,hε₁,hεS⟩:=Metric.eventually_nhds_iff.1
    (hc.eventually (Ioi_mem_nhds (by rw [hdS];exact hd)))
  let b := min (π/2) (min X (fullTurn-X))
  have hb : 0<b:=lt_min (half_pos Real.pi_pos) (lt_min hX.1 (sub_pos.2 hX.2))
  have hδc : ContinuousAt (fun t:ℝ=>δ t-W) 0 :=
    by
      have h0 : ContinuousAt δ (((0:ℝ):ℂ)) := by
        rw [Complex.ofReal_zero]; exact hδ.continuousAt (ball_mem_nhds 0 hr)
      exact (h0.comp continuous_ofReal.continuousAt).sub_const W
  obtain ⟨ε₂,hε₂,hεD⟩:=Metric.eventually_nhds_iff.1
    (hδc.eventually (by simp [hδ0];exact ball_mem_nhds (0:ℝ) hb))
  let ε := min r (min ε₁ ε₂)/2
  have hε : 0<ε:=half_pos (lt_min hr (lt_min hε₁ hε₂))
  have hεr : ε≤r:=by dsimp [ε];linarith [min_le_left r (min ε₁ ε₂)]
  have hεs : ε≤ε₁:=by dsimp [ε];linarith [min_le_right r (min ε₁ ε₂),min_le_left ε₁ ε₂]
  have hεd : ε≤ε₂:=by dsimp [ε];linarith [min_le_right r (min ε₁ ε₂),min_le_right ε₁ ε₂]
  have hread (t:ℝ) (ht : |t|<ε) : f t=Real.sin (δ t-W) := by
    have hB : (t:ℂ)∈ball 0 r := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs];exact ht.trans_le hεr
    have hGtrue : G t=cis (δ t) := by
      rw [(harg t hB).2,hnorm t hB (by simp),Complex.ofReal_one,one_mul]
    have hGzero : G 0=cis W := by
      rw [(harg 0 h0B).2,hG0,Complex.ofReal_one,one_mul,hδ0]
    unfold f
    rw [hGtrue,hGzero,show cis (δ t)/cis W=cis (δ t-W) by
      unfold cis;rw [←Complex.exp_sub];push_cast;ring_nf]
    simp [cis,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  have hlocal (t:ℝ) (ht : |t|<ε) (hne : t≠0) :
      0<f t/t∧|δ t-W|<b := by
    have hs:=hεS (ball_subset_ball hεs (mem_ball_zero_iff.2 (by simpa using ht)))
    rw [dslope_of_ne _ hne,slope_def_field,sub_zero,hf0,sub_zero] at hs
    have hδt:=hεD (ball_subset_ball hεd (mem_ball_zero_iff.2 (by simpa using ht)))
    exact ⟨hs,by simpa [mem_ball_zero_iff,Real.norm_eq_abs] using hδt⟩
  refine ⟨ε,hε,hεr,?_,?_⟩
  · intro t ht
    have ht' : |t|<ε:=by rw [abs_of_pos ht.1];exact ht.2
    obtain ⟨hs,hb'⟩:=hlocal t ht' ht.1.ne'
    have hf : 0<f t:=(div_pos_iff.1 hs).elim And.left (fun h=>False.elim ((not_lt_of_ge ht.1.le) h.2))
    rw [hread t ht'] at hf
    have hpos : 0<δ t-W := by
      by_contra! h
      rcases h.eq_or_lt with he|he
      · rw [he,Real.sin_zero] at hf;exact lt_irrefl _ hf
      · exact (not_lt_of_ge (Real.sin_neg_of_neg_of_neg_pi_lt he (by
          have hl : -π/2<δ t-W:=by linarith [abs_lt.1 hb',min_le_left (π/2) (min X (fullTurn-X))]
          linarith [Real.pi_pos])).le) hf
    exact ⟨hpos,by linarith [(abs_lt.1 hb').2,min_le_right (π/2) (min X (fullTurn-X)),min_le_right X (fullTurn-X)]⟩
  · intro t ht
    have ht' : |t|<ε:=by rw [abs_of_neg ht.2];linarith [ht.1]
    obtain ⟨hs,hb'⟩:=hlocal t ht' ht.2.ne
    have hf : f t<0:=(div_pos_iff.1 hs).elim (fun h=>False.elim ((not_lt_of_ge ht.2.le) h.2)) And.left
    rw [hread t ht'] at hf
    have hneg : δ t-W<0 := by
      by_contra! h
      rcases h.eq_or_lt with he|he
      · rw [←he,Real.sin_zero] at hf;exact lt_irrefl _ hf
      · exact (not_lt_of_ge (Real.sin_pos_of_pos_of_lt_pi he (by
          have hu:= (abs_lt.1 hb').2
          dsimp [b] at hu
          linarith [min_le_left (π/2) (min X (fullTurn-X)),Real.pi_pos])).le) hf
    exact ⟨by linarith [(abs_lt.1 hb').1,min_le_right (π/2) (min X (fullTurn-X)),min_le_left X (fullTurn-X)],hneg⟩

end IGBlueprint.Lib.N25_6
