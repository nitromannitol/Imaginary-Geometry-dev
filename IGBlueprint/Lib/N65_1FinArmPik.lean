import IGBlueprint.Lib.N65_1FinArmCht
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N63_3FinRay

/-!
# Node 65.1, `ArmStep`: the line from the image point contains the image of the chord

`Tie.pick`: the chord `c` in the field `F`, which is the field `H₀` read through the map `Φ`, visits both sides of the flat point `x` between the times
`p₀` and `p`, and it stays near `x` until the time `p'`. Then the line of `H₀` from `ξ = Φ x` contains the image of the piece of `c` from `p` to `p'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd scale_sym)
open IGBlueprint.Lib.N63_3Fin (Rdg)

variable {Φ : SphereMap} {x ρ ξ : ℝ}

theorem tr_cont (y : ℂ) {K : Set Sph} : ContinuousOn (translate y) K := (N5_2.continuous_translate y).continuousOn

theorem trace_part0 (c : Curve) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : (c.part 0 q).trace = c.run '' Icc 0 q := N15_1.trace_part c le_rfl hq.1 hq.2

theorem map_tr (c : Curve) (F : SphereMap) (h : ContinuousOn F c.trace) : (c.map F).trace = F '' c.trace := (N7_4Fin.map_facts' h).2.2

/-- **The line from the image point contains the image of the chord.** -/
theorem Tie.pick {k φ : ℝ} (hk : 0 < k) {U : Set (Word × (Curve × HField))} (hU : MarkSet k U) (hΦ : N63_1Fin.Inc Φ) {F H₀ : HField}
    (R : Rdg (chi k) φ (localCoord Φ) F H₀) {c βx β : Curve} {v cw : Word} {r h₀ e q' : ℝ} (hr : 0 < r)
    (T : Tie c (βx.map (translate x)) x (3*r)) (hp : (lw k v x, (βx, moveField hWin (x:ℂ) 0 F)) ∈ U) (hF : Flat k v x (3*r) h₀)
    (hre : ∀ y : ℝ, |y - x| < 3*r → ∃ y' : ℝ, Φ (realPt y) = realPt y') (hξ : Φ (realPt x) = realPt ξ)
    (hq : (cw, (β, moveField hWin (ξ:ℂ) 0 (shift H₀ e))) ∈ U) (hcw : ∀ y : ℝ, y ≠ 0 → y ∉ cw.marks ∧ cw.heights k y = h₀)
    {p₀ p p' y₁ y₂ s₁ s₂ : ℝ} (hrx : 2*r < |x|) (h0 : 0 ≤ p₀) (hpp : p < p') (hp1 : p' < 1)
    (hin : c.run '' Icc p₀ p' ⊆ pt '' hdat x (2*r)) (hs₁ : s₁ ∈ Icc p₀ p) (e₁ : c.run s₁ = realPt y₁) (hy₁ : y₁ ≤ x)
    (hs₂ : s₂ ∈ Icc p₀ p) (e₂ : c.run s₂ = realPt y₂) (hy₂ : x ≤ y₂) (hball : ∀ z ∈ hdat x (2*r), Φ (pt z) ∈ pt '' hdat ξ q') :
    ∃ S ∈ Icc (0:ℝ) 1, (β.part 0 S).trace ⊆ pt '' hdat 0 q' ∧ ((c.part p p').map Φ).subarc ((β.part 0 S).map (translate ξ)) := by
  have hpI : p ∈ Icc (0:ℝ) 1 := ⟨h0.trans (hs₁.1.trans hs₁.2), (hpp.trans hp1).le⟩
  have hR : (0:ℝ) < 3*r := by linarith
  have hRC : ((3*r : ℝ):ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  obtain ⟨q₀, q, hq0, hq0q, hq1, hDin, hLk⟩ := T.catch (by linarith) hrx h0 hpp.le hp1 hin hs₁ e₁ hy₁ hs₂ e₂ hy₂
  set D := βx.map (translate x) with hD
  have iA : InjOn c.run (Icc 0 1) := T.good.1
  have hqI : q ∈ Icc (0:ℝ) 1 := ⟨hq0.trans hq0q, hq1.le⟩
  have hne : q₀ < q := lt_of_le_of_ne hq0q fun h => by
    have h1 := hLk.bot.trans (h ▸ hLk.top.symm)
    exact hpp.ne (iA hpI ⟨hpI.1.trans hpp.le, hp1.le⟩ h1)
  -- the piece of the chord is a piece of `D`
  have hpart : c.part p p' = D.part q₀ q := by
    have h1 := part_of_lk (ψ := id) (c := c) (V := D) hLk hpI.1 hpp hp1.le hq0 hne hq1.le continuousOn_id
      (iA.mono (Icc_subset_Icc hpI.1 hp1.le)) T.simple
    rwa [N1_1.map_id] at h1
  -- the clock of `D`
  obtain ⟨κ, -, -, -, ks, -, kp⟩ := N77_3Fin.Sup.map_clock (c := βx) (F := translate x) (tr_cont _)
  obtain ⟨w, hw, rfl⟩ := ks q hqI
  have hDw := kp w hw
  -- the line stays in the window
  have hwin : βx.run '' Icc 0 w ⊆ (fun u => pt (((3*r:ℝ):ℂ)*u)) '' hd (2/3) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : translate x (βx.run t) ∈ (D.part 0 (κ w)).trace := by
      rw [← hDw, map_tr _ _ (tr_cont _), trace_part0 _ hw]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [trace_part0 _ hqI] at h1
    obtain ⟨z, hz, e⟩ := hDin h1
    have h2 : βx.run t = pt (z - x) := by
      have := congrArg (translate (-(x:ℂ))) e
      rw [trn_back] at this
      rw [← this]; show pt (z + -(x:ℂ)) = _; rw [sub_eq_add_neg]
    refine ⟨((3*r:ℝ):ℂ)⁻¹ * (z - x), ⟨?_, ?_⟩, ?_⟩
    · rw [← ofReal_inv, im_ofReal_mul, sub_im, ofReal_im, sub_zero]; exact mul_nonneg (inv_nonneg.2 hR.le) hz.1
    · rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR]
      exact hz.2.trans (by linarith)
    · show pt _ = _
      rw [mul_inv_cancel_left₀ hRC, h2]
  -- the chart
  obtain ⟨L, θ, S, hL⟩ := exists_chart hΦ hR hre hξ
  obtain ⟨cc, hcc⟩ := chart_field R hR S hL e
  have hsame := hU.same _ hp _ hq _ _ _ _ cc (scale_sym hR) S hcc
  have hc0 : cc = 0 := by
    -- a small real point off the marks
    have h2 : (1/2:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
    have e1 : ((((3*r:ℝ):ℂ) * ((1/2:ℝ):ℂ))).re = 3*r*(1/2) := by rw [← ofReal_mul, ofReal_re]
    have hL0 : (L ((1/2:ℝ):ℂ)).re ≠ 0 := fun h => by
      have h3 : L ((1/2:ℝ):ℂ) = 0 := by rw [S.real h2, h]; simp
      have h4 := S.inj (N63_6Fin.real_ball h2) (mem_ball_self one_pos) (h3.trans S.zero.symm)
      norm_num at h4
    have hR2 : |3*r*(1/2)| < 3*r := by rw [abs_of_pos (by linarith)]; linarith
    have h3 := hsame.1 (1/2) h2 (by
      show ((((3*r:ℝ):ℂ) * ((1/2:ℝ):ℂ))).re ∉ (lw k v x).marks
      rw [e1]; intro hm; have := lw_marks hF hR2 hm; linarith) (hcw _ hL0).1
    have h4 : (lw k v x).heights k ((((3*r:ℝ):ℂ) * ((1/2:ℝ):ℂ))).re = h₀ := by rw [e1]; exact lw_heights hk hF (by linarith) hR2
    have h5 : cw.heights k (L ((1/2:ℝ):ℂ)).re = h₀ := (hcw _ hL0).2
    have h6 : h₀ = h₀ + cc := by
      have h7 : (lw k v x).heights k ((((3*r:ℝ):ℂ) * ((1/2:ℝ):ℂ))).re = cw.heights k (L ((1/2:ℝ):ℂ)).re + cc := h3
      rwa [h4, h5] at h7
    linarith
  obtain ⟨δ, hδ, -, hδ1, S', hS', hδ2⟩ := hsame.2 hc0 (2/3) (by constructor <;> norm_num) w hw hwin
  have hub : ∀ {u : ℂ}, u ∈ hd (2/3) → u ∈ ball (0:ℂ) 1 := fun hu => by
    rw [mem_ball_zero_iff]; exact hu.2.trans_lt (by norm_num)
  have hLu : ∀ u ∈ hd (2/3), pt ((ξ:ℂ) + L u) ∈ pt '' hdat ξ q' ∧ Φ (pt ((x:ℂ) + ((3*r:ℝ):ℂ)*u)) = pt ((ξ:ℂ) + L u) := fun u hu => by
    have h1 := hL u (hub hu) hu.1
    refine ⟨h1 ▸ hball _ ⟨?_, ?_⟩, h1⟩
    · rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_nonneg hR.le hu.1
    · rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR]
      have := mul_le_mul_of_nonneg_left hu.2 hR.le; linarith
  have cL : ContinuousOn (lft L) δ.trace := (N63_6Fin.lft_cont S.hol.continuousOn (by norm_num : (2/3:ℝ) < 1)).mono hδ
  have cR : ContinuousOn (lft fun u => ((3*r:ℝ):ℂ)*u) δ.trace := (N63_6Fin.lft_cont (by fun_prop) (by norm_num : (2/3:ℝ) < 1)).mono hδ
  refine ⟨S', hS', ?_, ?_⟩
  · rw [← hδ2, map_tr _ _ cL]
    rintro _ ⟨_, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hδ hz
    obtain ⟨z, hz, e⟩ := (hLu u hu).1
    have e' : z = (ξ:ℂ) + L u := OnePoint.coe_injective e
    subst e'
    refine ⟨L u, ⟨?_, ?_⟩, rfl⟩
    · have := hz.1; rwa [add_im, ofReal_im, zero_add] at this
    · have := hz.2; rw [add_sub_cancel_left] at this; rwa [ofReal_zero, sub_zero]
  · -- the image of the line
    have e1 : (β.part 0 S').map (translate ξ) = (D.part 0 (κ w)).map Φ := by
      have cT : ContinuousOn (translate x ∘ lft fun u => ((3*r:ℝ):ℂ)*u) δ.trace := (N5_2.continuous_translate _).comp_continuousOn cR
      have hsub : (translate x ∘ lft fun u => ((3*r:ℝ):ℂ)*u) '' δ.trace ⊆ closure half := by
        rintro _ ⟨_, hz, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hδ hz
        show pt (((3*r:ℝ):ℂ)*u + x) ∈ closure half
        rw [add_comm]; exact bar_aff hR hu.1
      rw [← hDw, ← hδ1, ← hδ2, N60_4Fin.map_comp cL (tr_cont _), N60_4Fin.map_comp cR (tr_cont _), N60_4Fin.map_comp cT (hΦ.cont.mono hsub)]
      refine N60_4Fin.map_congr fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := hδ hz
      show pt (L u + ξ) = Φ (pt (((3*r:ℝ):ℂ)*u + x))
      rw [add_comm, ← (hLu u hu).2, add_comm (((3*r:ℝ):ℂ)*u)]
    rw [e1, hpart]
    refine N60_1Fin.subarc_map (N63_3Fin.part_sub D hq0 hne.le le_rfl (hq0.trans_lt hne)) (hΦ.cont.mono ?_)
    rw [trace_part0 _ hqI]
    rintro _ ⟨t, ht, rfl⟩
    exact T.upper ⟨t, ⟨ht.1, ht.2.trans hqI.2⟩, rfl⟩

end IGBlueprint.Lib.N65_1Fin.ArmS
