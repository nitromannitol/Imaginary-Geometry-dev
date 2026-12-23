import IGBlueprint.Lib.N78_MccTrn
import IGBlueprint.Lib.N78_MccWrd
import IGBlueprint.Lib.N78_MccMea
import IGBlueprint.Lib.N78_MrlCht
import IGBlueprint.Lib.N79_1CloTwo

/-!
# Node 78.1, `CatchContStep`: the lines in one field

`slt`: the slit chart from the chosen corner. `catch_det`: if the path `c` in the slit visits the free side at once and the lines are regular, all lines of the field from
rational points of the free side near the landing point run into the image of `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N62_6Fin (run_c)
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N59_2Fin (hf ext)

attribute [-instance] curveTopology

variable {q : ℝ} {w : Word} {L : Curve} {z : ℂ} {γ : Ray} {xL p : ℝ} {e : Side → ℝ} {σ : Side}

/-- **The slit chart from a corner.** -/
theorem slt (S : Slit L z xL e p) (hy : Hyd z γ L xL (e .left) (e .right)) (σ : Side) :
    Slt σ (Uy L (e σ)) fun v => L.hydroArg (v + (e σ : ℂ)) where
  diff := (Uy_conf S (e σ)).hol
  inj := (Uy_conf S (e σ)).inj
  maps := (Uy_conf S (e σ)).maps
  cont := S.cont.comp (N78_Mrl.shift_cont (e σ)).continuousOn fun v hv => by
    have h1 : 0 ≤ v.im := hv
    show 0 ≤ (v + (e σ : ℂ)).im
    simpa using h1
  lift := by
    obtain ⟨l1, l2⟩ := hy.lift.1
    refine ⟨l1.comp (N78_Mrl.shift_cont (e σ)).continuousOn fun v hv => add_mem _ hv, fun v hv => ?_⟩
    have h1 : deriv (Uy L (e σ)) v = deriv (hf L) (v + (e σ : ℂ)) := deriv_comp_add_const (hf L) (e σ : ℂ) v
    rw [h1]; exact l2 _ (add_mem _ hv)
  real := fun t ht => by
    show (hf L ((t : ℂ) + (e σ : ℂ))).im = 0
    rw [← Complex.ofReal_add]
    exact N62_1Fin.out_im hy (side_out S σ ht).2
  van := fun t ht => by
    refine (N62_1Fin.out_arg hy (side_out S σ ht).2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 := (N78_Mrl.shift_cont (e σ)).tendsto (t : ℂ)
      rw [← Complex.ofReal_add] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using add_mem _ hu

theorem my_eq (q : ℝ) (L : Curve) (y : ℝ) (h : HField) :
    coordField hWin (Uy L y) (fun v => L.hydroArg (v + (y : ℂ))) (chi q) h = pullAdd hWin (Uy L y) (my q L y) h := by
  unfold coordField
  refine congrArg (fun b => pullAdd hWin (Uy L y) b h) (funext fun v => ?_)
  unfold my; ring

theorem opp_sign (σ : Side) : σ.opp.sign = -σ.sign := by cases σ <;> simp [Side.opp, Side.sign]

/-- **One field.** -/
theorem catch_det {U : TestFamily} (hU : MarkSet q U) (S : Slit L z xL e p) (hy : Hyd z γ L xL (e .left) (e .right)) (hx : 0 < σ.sign * xL) {c : Curve}
    (hcW : c.trace ⊆ closure half) (h0 : c.run 0 = pt 0) {m : ℝ} (hm : 0 < σ.opp.sign * m) (hoff : ∀ y ∈ uIcc m 0 \ {0}, realPt y ∉ c.trace)
    (hsm : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0:ℝ) (min 1 ε), c.run t ∈ σ.physicalRay) {h : HField}
    (hN : ∀ y : ℚ, ∀ t : ℝ, 0 < σ.sign * t → (hf L ((t + e σ : ℝ) : ℂ)).re = y → ∃ W' β',
      (W', (β', moveField hWin (t:ℂ) 0 (pullAdd hWin (Uy L (e σ)) (my q L (e σ)) h))) ∈ U ∧ Near c t (β'.map (translate t)))
    (hP : ∀ y : ℚ, 0 < σ.sign * (y : ℝ) → ((N7_1H.stepsOf q w).word q y 0).ready ∧ ∃ W β,
      (W, (β, moveField hWin (((y : ℚ) : ℝ):ℂ) 0 h)) ∈ U ∧ (N7_1H.stepsOf q w).line q y 0 h = β.map (translate (((y : ℚ) : ℝ) : ℂ))) :
    Ct q w h xL (c.map (Fy L (e σ))) := by
  intro ε hε
  have hT := slt S hy σ
  have hs2 := sgn_sq' σ
  let ψ : ℝ → ℝ := fun t => (hf L ((t + e σ : ℝ) : ℂ)).re
  have hUr : ∀ t : ℝ, Uy L (e σ) (t : ℂ) = hf L ((t + e σ : ℝ) : ℂ) := fun t => by
    show hf L ((t : ℂ) + (e σ : ℂ)) = _; rw [← Complex.ofReal_add]
  have hc0 : hf L ((0 + e σ : ℝ) : ℂ) = (xL : ℂ) := by
    have h1 : L.hydroChart (realPt (0 + e σ)) = realPt xL := (S.corner _).2 (by rw [zero_add]; cases σ; exacts [.inl rfl, .inr rfl])
    rw [S.f_real] at h1
    exact OnePoint.coe_injective h1
  have hψ0 : ψ 0 = xL := by show (hf L ((0 + e σ : ℝ) : ℂ)).re = xL; rw [hc0, Complex.ofReal_re]
  have hψc : Continuous ψ := by
    have h1 : Continuous fun t : ℝ => hf L ((t : ℝ) : ℂ) := S.cont.comp_continuous Complex.continuous_ofReal fun t => by
      show 0 ≤ ((t : ℝ) : ℂ).im
      simp
    exact Complex.continuous_re.comp (h1.comp (by fun_prop : Continuous fun t : ℝ => t + e σ))
  -- the chart near the corner
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.continuousWithinAt_iff.1 (hT.cont (0:ℂ) (show 0 ≤ (0:ℂ).im by simp)) ε hε
  have hg0 : Uy L (e σ) 0 = (xL : ℂ) := by have := hUr 0; rw [Complex.ofReal_zero] at this; rw [this, hc0]
  have hm0 : 0 < |m| := abs_pos.2 fun h => by rw [h, mul_zero] at hm; exact lt_irrefl _ hm
  set ρ := min (ρ₀ / 3) |m| with hρd
  have hρ : 0 < ρ := lt_min (by linarith) hm0
  have hO : IsOpen (pt '' ball (0:ℂ) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨δ, hδ, hcδ⟩ := Metric.eventually_nhds_iff.1 ((run_c c).continuousAt.eventually (hO.mem_nhds (show c.run 0 ∈ _ from h0 ▸ mem_image_of_mem _ (mem_ball_self hρ))))
  obtain ⟨T, hT0, y₁, hy₁, hhit⟩ := hsm δ hδ
  have hT1 : T ∈ Ioo (0:ℝ) 1 := ⟨hT0.1, hT0.2.trans_le (min_le_left _ _)⟩
  have hside : 0 < σ.sign * y₁ := by
    cases σ <;> simpa [Side.ray, Side.sign] using hy₁
  have hsmall : c.run '' Icc 0 T ⊆ pt '' ball (0:ℂ) ρ := by
    rintro _ ⟨t, ht, rfl⟩
    refine hcδ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (hT0.2.trans_le (min_le_right _ _))
  have hA : Arc σ c y₁ T ρ := ⟨hT1, hhit.symm, hside, hsmall, fun y hy hmem => by
    obtain ⟨u, hu, e1⟩ := hsmall hmem
    have e2 : u = (y : ℂ) := OnePoint.coe_injective e1
    have h1 : |y| < |m| := by
      rw [e2, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hu
      exact hu.trans_le (min_le_right _ _)
    refine hoff y ⟨?_, fun h => ?_⟩ ?_
    · rw [opp_sign] at hm
      rw [mem_uIcc]
      rcases sgn_cases σ with hs | hs <;> rw [hs] at hm hy
      · have h2 : m < 0 := by linarith
        have h3 : y < 0 := by linarith
        rw [abs_of_neg h2, abs_of_neg h3] at h1
        exact .inl ⟨by linarith, h3.le⟩
      · have h2 : 0 < m := by linarith
        have h3 : 0 < y := by linarith
        rw [abs_of_pos h2, abs_of_pos h3] at h1
        exact .inr ⟨h3.le, h1.le⟩
    · rw [show y = 0 from h, mul_zero] at hy; exact lt_irrefl _ hy
    · obtain ⟨t, ht, e3⟩ := hmem
      exact ⟨t, ⟨ht.1, ht.2.trans hT1.2.le⟩, e3⟩⟩
  -- the points near the landing point
  have hy1 := (side_out S σ hside).1
  have hη : 0 < |ψ y₁ - xL| := abs_pos.2 fun h => by
    have : 0 < σ.sign * (ψ y₁ - xL) := hy1
    rw [h, mul_zero] at this; exact lt_irrefl _ this
  refine ⟨|ψ y₁ - xL|, hη, fun y hy2 hy3 => ?_⟩
  have hys : 0 < σ.sign * ((y : ℝ) - xL) := by
    rcases sgn_cases σ with hs | hs <;> rw [hs] at hx ⊢
    · have : 0 < xL := by linarith
      have := (pos_iff_pos_of_mul_pos hy2).1 this
      linarith
    · have : xL < 0 := by linarith
      have := (neg_iff_neg_of_mul_pos hy2).1 this
      linarith
  obtain ⟨t, ht, hty⟩ : ∃ t ∈ uIcc 0 y₁, ψ t = y := by
    refine intermediate_value_uIcc hψc.continuousOn ?_
    rw [hψ0, mem_uIcc]
    have hy1 : 0 < σ.sign * (ψ y₁ - xL) := hy1
    rcases sgn_cases σ with hs | hs <;> rw [hs] at hy1 hys
    · rw [abs_of_pos (show 0 < (y:ℝ) - xL by linarith), abs_of_pos (show 0 < ψ y₁ - xL by linarith)] at hy3
      exact .inl ⟨by linarith, by linarith⟩
    · rw [abs_of_neg (show (y:ℝ) - xL < 0 by linarith), abs_of_neg (show ψ y₁ - xL < 0 by linarith)] at hy3
      exact .inr ⟨by linarith, by linarith⟩
  have ht0 : t ≠ 0 := fun h => by
    rw [h, hψ0] at hty; rw [← hty, sub_self, mul_zero] at hys; exact lt_irrefl _ hys
  have ht1 : t ≠ y₁ := fun h => by rw [h] at hty; rw [hty] at hy3; exact lt_irrefl _ hy3
  have hts : 0 < σ.sign * t ∧ |t| < |y₁| := by
    rw [mem_uIcc] at ht
    rcases sgn_cases σ with hs | hs <;> rw [hs] at hside ⊢
    · have h1 : 0 < y₁ := by linarith
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩
      · have h2 := lt_of_le_of_ne a ht0.symm
        exact ⟨by linarith, by rw [abs_of_pos h2, abs_of_pos h1]; exact lt_of_le_of_ne b ht1⟩
      · linarith
    · have h1 : y₁ < 0 := by linarith
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩
      · linarith
      · have h2 := lt_of_le_of_ne b ht0
        exact ⟨by linarith, by rw [abs_of_neg h2, abs_of_neg h1]; exact neg_lt_neg (lt_of_le_of_ne a ht1.symm)⟩
  obtain ⟨W', β', m', hNr⟩ := hN y t hts.1 hty
  obtain ⟨r, s₁, u, u₁, r0, r1, s1, u0, -, u1, hL, hcl⟩ := trap hNr hA hts.1 hts.2
  have hy' : Uy L (e σ) (t : ℂ) = (((y : ℚ) : ℝ) : ℂ) := by
    rw [of_im (hT.real t hts.1), hUr]
    exact congrArg _ hty
  have hyp : 0 < σ.sign * (y : ℝ) := by
    have := mul_sub σ.sign (y:ℝ) xL
    linarith
  obtain ⟨hr, W, β, m1, hline⟩ := hP y hyp
  rw [← my_eq] at m'
  obtain ⟨a, b, c', d, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := transfer hU hT (Fy_cont S (e σ)) (fun v hv => S.f_pt (show 0 ≤ (v + (e σ : ℂ)).im by simpa using hv))
    hcW hNr.upper hNr.simple hNr.start hts.1 hy' m' m1 r0 r1 s1 u0 u1 hL hcl
  refine ⟨hr, a, b, c', d, k1, k2, k3, k4, k5, k6, ?_, ?_, ?_⟩
  · rw [hline]; exact k7
  · rw [hline]; exact k8
  · rw [hline]
    refine k9.trans ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨Uy L (e σ) v, ?_, (S.f_pt (show 0 ≤ (v + (e σ : ℂ)).im by simpa using hv.1)).symm⟩
    have h1 := hball (x := v) hv.1 (by
      rw [dist_zero_right]
      refine hv.2.1.trans_le ?_
      have := min_le_left (ρ₀ / 3) |m|
      rw [← hρd] at this; linarith)
    rw [hg0] at h1
    exact h1

end IGBlueprint.Lib.N78_Mcc
