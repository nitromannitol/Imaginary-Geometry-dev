import IGBlueprint.Lib.N72_4FinUseFld
import IGBlueprint.Lib.N72_4FinHrdAsm
import IGBlueprint.Lib.N65_1FinSam
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 72.4, the restarts: one piece of a path is an ordinary graph

`piece`: a sample `(C₁, G₁)` with a past chart and a partner sample; as long as `C₁` stays in the half disc of radius `r/4`, its image in the window is an
ordinary graph of the word of the partner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin.Prb
open IGBlueprint.Lib.N63_6Fin (lft hd)

theorem lft_cont {L θ : ℂ → ℂ} (h : N63_6Fin.Sym L θ) {A : Set Sph} (hA : A ⊆ pt '' hd (1/2)) : ContinuousOn (lft L) A := by
  refine ContinuousOn.mono ?_ hA
  rintro _ ⟨y, hy, rfl⟩
  have hb : y ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hy.2.trans_lt (by norm_num))
  refine ContinuousAt.continuousWithinAt ?_
  have e : ContinuousAt (fun w : ℂ => pt (L w)) y :=
    OnePoint.continuous_coe.continuousAt.comp ((h.hol.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt)
  exact (OnePoint.continuousAt_coe (f := lft L)).2 e

theorem le_norm {y : ℂ} (hy : ‖y‖ ≤ 1/2) : ‖le y‖ < 1/3 := by
  rw [le_jh]
  have h1 : ‖y/2‖ ≤ 1/4 := by rw [norm_div]; norm_num; linarith
  have h2 : 15/16 ≤ ‖1 + (y/2)^2‖ := by
    have h3 := norm_sub_norm_le (1:ℂ) (-(y/2)^2)
    rw [norm_neg, norm_one, norm_pow, sub_neg_eq_add] at h3
    nlinarith [norm_nonneg (y/2)]
  unfold jh
  rw [norm_div, div_lt_iff₀ (by linarith)]
  linarith

theorem ivs_le' {y : ℂ} (hy : y ∈ hd (1/2)) : ivs (pt (le y)) = y/2 := by
  have h1 : ‖y/2‖ ≤ 1/4 := by rw [norm_div]; have := hy.2; norm_num; linarith
  rw [le_jh]
  refine iv_jh ⟨?_, h1.trans (by norm_num)⟩ (sq_ne (h1.trans_lt (by norm_num)))
  have e : (y/2).im = y.im/2 := by simp
  rw [e]; exact div_nonneg hy.1 (by norm_num)

theorem nw_legal {h h' r a b : ℝ} (hr : 0 < r) (hh : -2 < h) (hh' : -2 < h') (ha : a ≤ 0) (hb : 0 ≤ b) : (nw h h' r a b).legal := by
  refine ⟨(nw_ready hr hh hh' ha hb).1, fun s x _ => ?_⟩
  rw [nw_eq]
  cases s
  · rw [tw_cum_left]; split_ifs <;> linarith
  · rw [tw_cum_right]; split_ifs <;> linarith

variable {k h h' r z R a b t : ℝ} {G G₁ : HField} {Z : SphereMap} {u : ℂ → ℂ} {α : ℂ → ℝ} {S U : Set (Word × (Curve × HField))} {w₁ : Word} {C₁ : Curve}

/-- **One piece.** -/
theorem piece (hU : N65_1Fin.MarkSet k U) (hSU : S ⊆ U) (hpol : ∀ p ∈ S, p.1.legal → p.2.1.finish = pole)
    (hh : -2 < h) (hh' : -2 < h') (ha : a ≤ 0) (hb0 : 0 ≤ b) (hr : 0 < r) (P : Past k G G₁ Z u α) (hC : (w₁, (C₁, G₁)) ∈ U)
    (hL : Loc k h h' r S a b G₁) (hs : ∀ y ∈ H, ‖y‖ < r → ‖u y‖ < R) {f : Fld (hb z R)}
    (hf : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    (ht : t ∈ Ioo (0:ℝ) 1) (hin : C₁.run '' Icc 0 t ⊆ pt '' ball 0 (r/4)) :
    Rg k S f (nw h h' r a b) (((C₁.part 0 t).map Z).map (translate (z : ℂ))) fun _ F C v =>
      ∃ y ∈ hd (1/2), C₁.run t = pt (ln r y) ∧ C.run v = pt (le y) ∧ F (pt (le y)) = translate (z : ℂ) (Z (C₁.run t)) := by
  obtain ⟨g, hg, hE⟩ := hL
  set w := nw h h' r a b with hw
  set C := jointGraph ((k, w), g) with hCd
  have hwr : w.ready := nw_ready hr hh hh' ha hb0
  have g1 := (hU.good _ hC).1
  have g2 := (hU.good _ (hSU hg)).1
  have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hin' : C₁.run '' Icc 0 t ⊆ (fun y => pt (ln r y)) '' hd (1/2) := by
    rintro p ⟨s, hs1, rfl⟩
    obtain ⟨y, hy, e⟩ := hin ⟨s, hs1, rfl⟩
    have hcl : pt y ∈ closure half := by
      rw [e]; exact g1.upper ⟨s, ⟨hs1.1, hs1.2.trans ht.2.le⟩, rfl⟩
    have him : 0 ≤ y.im := N6_4Fin.im_of_closure hcl
    have e2 : ln r (((2/r : ℝ) : ℂ) * y) = y := by
      unfold ln
      rw [← mul_assoc, ← Complex.ofReal_mul, show r/2*(2/r) = 1 by field_simp, Complex.ofReal_one, one_mul]
    refine ⟨((2/r : ℝ) : ℂ) * y, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.im_ofReal_mul]; exact mul_nonneg (by positivity) him
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have := mem_ball_zero_iff.1 hy
      calc 2/r*‖y‖ ≤ 2/r*(r/4) := by gcongr
        _ = 1/2 := by field_simp; norm_num
    · show pt (ln r _) = _; rw [e2, e]
  have hsm := (hU.same _ hC _ (hSU hg) (ln r) (ln' r) le le' 0 (symB_ln hr) symB_le (by rw [N25_2Pin.shift_zero]; exact hE)).2 rfl (1/2) ⟨by norm_num, by norm_num⟩
  obtain ⟨d, d1, -, d3, v, hv, d4⟩ := hsm t ht' hin'
  have c1 : ContinuousOn (lft (ln r)) d.trace := lft_cont (symB_ln hr) d1
  have c2 : ContinuousOn (lft le) d.trace := lft_cont symB_le d1
  have m2 : lft le '' d.trace ⊆ closure half := by
    rw [← N62_6Fin.trace_map' c2, d4, N15_1.trace_part _ le_rfl hv.1 hv.2]
    exact (image_mono (Icc_subset_Icc_right hv.2)).trans g2.upper
  have m1 : lft (ln r) '' d.trace ⊆ closure half := by
    rw [← N62_6Fin.trace_map' c1, d3, N15_1.trace_part _ le_rfl ht.1.le ht.2.le]
    exact (image_mono (Icc_subset_Icc_right ht.2.le)).trans g1.upper
  obtain ⟨y, hy, ey⟩ := d1 (show d.finish ∈ d.trace from ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  obtain ⟨y0, hy0, ey0⟩ := d1 (show d.start ∈ d.trace from ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have f1 : C₁.run t = pt (ln r y) := by
    have := congrArg Curve.finish d3
    rw [N62_6Fin.finish_map' c1, N60_4Fin.part_finish, ← ey] at this; exact this.symm
  have f2 : C.run v = pt (le y) := by
    have := congrArg Curve.finish d4
    rw [N62_6Fin.finish_map' c2, N60_4Fin.part_finish, ← ey] at this; exact this.symm
  have s1 : C₁.run 0 = pt (ln r y0) := by
    have := congrArg Curve.start d3
    rw [N62_6Fin.start_map' c1, N60_4Fin.part_start, ← ey0] at this; exact this.symm
  have s2 : C.run 0 = pt (le y0) := by
    have := congrArg Curve.start d4
    rw [N62_6Fin.start_map' c2, N60_4Fin.part_start, ← ey0] at this; exact this.symm
  have bb : ∀ {y : ℂ}, y ∈ hd (1/2) → y ∈ ball (0:ℂ) 1 := fun hy => mem_ball_zero_iff.2 (hy.2.trans_lt (by norm_num))
  have v0 : 0 < v := by
    refine lt_of_le_of_ne hv.1 fun e => ?_
    rw [← e, s2] at f2
    have e1 := symB_le.inj (bb hy0) (bb hy) (OnePoint.coe_injective f2)
    rw [e1, ← f1] at s1
    exact ht.1.ne (g1.simple ⟨le_rfl, zero_le_one⟩ ht' s1)
  have v1 : v < 1 := by
    refine lt_of_le_of_ne hv.2 fun e => ?_
    have h1 : C.finish = pole := hpol _ hg (nw_legal hr hh hh' ha hb0)
    rw [e] at f2
    exact OnePoint.coe_ne_infty _ (f2.symm.trans h1)
  have key : ∀ q ∈ d.trace, chF r z Z (lft le q) = translate (z:ℂ) (Z (lft (ln r) q)) := fun q hq => by
    obtain ⟨y, hy, rfl⟩ := d1 hq
    show translate (z:ℂ) (Z (pt ((r:ℂ) * ivs (pt (le y))))) = translate (z:ℂ) (Z (pt (ln r y)))
    rw [ivs_le' hy]
    congr 3
    unfold ln; push_cast; ring
  have cF := (chF_sem (z := z) hr P).cont
  have cT := N5_2.continuous_translate (z:ℂ)
  have hsem := chF_sem (z := z) hr P
  refine ⟨chF r z Z '' half, chF r z Z, cha r α, N6_3Nest.semiCap (1/3), C, g, hwr, hg, rfl, N77_3Fin.Sup.sem_cht hsem, ?_, chF_lift hr P,
    N6_3Nest.semiCap_valid (by norm_num), ?_, chF_field hr P hE hs hf, v, ⟨v0, v1⟩, ?_, ?_, y, hy, f1, f2, ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [chF_pt hr P hy]
    have q1 := rv_mem hr hy
    refine ⟨_, ?_, rfl⟩
    rw [points_hb]
    refine ⟨?_, ?_⟩
    · show 0 < (u (rv r y) + (z:ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact P.maps q1.1
    · show u (rv r y) + (z:ℂ) ∈ _
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hs _ q1.1 q1.2
  · show points (hCap (1/3)) ⊆ H
    rw [N5_2Fin.points_hCap]; exact inter_subset_left
  · rw [← d3, ← d4, N67_1Fin.map_map' c2 (cF.mono m2), N67_1Fin.map_map' c1 (P.sem.cont.mono m1),
      N67_1Fin.map_map' ((P.sem.cont.mono m1).comp c1 (mapsTo_image _ _)) cT.continuousOn]
    exact (N67_1Fin.map_congr' ((cF.mono m2).comp c2 (mapsTo_image _ _)) fun q hq => key q hq).symm
  · rw [← d4, N62_6Fin.trace_map' c2]
    rintro _ ⟨q, hq, rfl⟩
    have hcl := m2 ⟨q, hq, rfl⟩
    obtain ⟨y, hy, rfl⟩ := d1 hq
    have hn := le_norm hy.2
    refine ⟨?_, fun hm => ?_⟩
    · show pt (le y) ∈ closure (onSphere (hCap (1/3)))
      rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi (by norm_num)]
      exact ⟨_, ⟨N6_4Fin.im_of_closure hcl, hn.le⟩, rfl⟩
    · obtain ⟨s, -, e⟩ := N6_3Nest.mem_arc_trace hm
      have e' : le y = N6_3Nest.arcF (1/3) s := OnePoint.coe_injective e
      rw [e', N6_3Nest.norm_arcF (by norm_num)] at hn
      exact lt_irrefl _ hn
  · have := key d.finish ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [← ey] at this
    rw [f1]; exact this

end IGBlueprint.Lib.N72_4Fin.Use
