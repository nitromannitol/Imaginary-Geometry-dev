import IGBlueprint.Lib.N72_5FinTpj
import IGBlueprint.Lib.N61_2FinNst
import IGBlueprint.Lib.N61_2FinAcc

/-!
# Node 72.5, `TipStep`: where the path is at the collision

For `crit K < p.c` the tip is in the open disk, for `p.c = crit K` it is on the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N61_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N72_3Fin (I_H Fit T rad cH hK0 Pth to_path markedWord fusionTime)

variable {p : ConeProfile} {r : Radial}

/-- The visited boundary points have null accesses. -/
theorem acc_null_ae (hp : Fit p) (t : ℝ≥0) : ∀ᵐ r ∂rad p, t < T p r → circleNull (Acc Complex.I r t) := by
  filter_upwards [N72_3Fin.bad_null hp t, N72_3Fin.ae_pth hp] with r h1 h2 ht
  refine acc_null h2.whole I_H t (measure_mono_null (t := {x : ℝ | (x, cH t r) ∈ Bad Complex.I} ∪ {x : ℝ | realPt x = (cH t r).finish}) (fun x hx => ?_)
    (measure_union_null (h1 ht) ((Set.Subsingleton.finite fun x hx y hy => ?_).measure_zero _)))
  · by_cases h : realPt x = (cH t r).finish
    · exact Or.inr h
    · refine Or.inl ⟨?_, hx.2, h⟩
      show realPt x ∈ closure ((cH t r).atPoint Complex.I)
      unfold cH
      rw [N51_1Fin.cell_eq h2.tame h2.gen h2.whole I_H t]; exact hx.1
  · exact Complex.ofReal_injective (OnePoint.coe_injective (show realPt x = realPt y from hx.trans hy.symm))

/-- What is used of almost every path. -/
structure Usd (p : ConeProfile) (t : ℝ≥0) (r : Radial) : Prop where
  pth : Pth r
  good : r.fullFusion (markedWord p) (T p r) → N72_3Fin.Good p r
  span : ∀ t, r.beforeFusion (markedWord p) t → r.untouched (markedWord p) t
  null : t < T p r → circleNull (Acc Complex.I r t)
  snd : N72_3Fin.Sound p r

theorem ae_usd (hp : Fit p) (t : ℝ≥0) : ∀ᵐ r ∂rad p, Usd p t r := by
  filter_upwards [N72_3Fin.ae_pth hp, N72_3Fin.ae_good N72_3Fin.used72 hp, acc_null_ae hp t, N72_3Fin.sound' p hp,
    to_path hp (A := fun r => ∀ t, r.beforeFusion (markedWord p) t → r.untouched (markedWord p) t) (N72_2Fin.spanStep p hp.1 (N72_3Fin.low hp))] with r a b c d e
  exact ⟨a, b, e, c, d⟩

theorem cut_total (r : Radial) (a : CircleWord) (t : ℝ≥0) : (r.atCut a t).total = a.total :=
  (Fintype.sum_equiv (N21_1Pair.cutLabel r a t) _ _ fun i => (N21_1Pair.cutLabel_ρ r a t i).symm).symm

theorem untouched_lt {t : ℝ≥0} (h : Usd p t r) {s : ℝ≥0} (hs : s < T p r) : r.untouched (markedWord p) s := by
  refine h.span s (N72_2Fin.before_of_lt ?_)
  show (s : ℝ≥0∞) < fusionTime p r
  rw [← ENNReal.coe_toNNReal h.snd.fuse.ne]
  exact ENNReal.coe_lt_coe.2 hs

/-- The tip at the collision, from the time `t`. -/
theorem tip_from (h : Pth r) {t T : ℝ≥0} (ht : t < T) : r.tip T = r.inv t (radialTip (shiftW r.W t) (T - t)) := by
  have h2 := RadSew.radialTip_add h.gen.cont (s := t) (r := T - t) (h.whole.gen t).1 ((whole_rest h.whole h.gen t).gen (T - t)).1
  rw [add_tsub_cancel_of_le ht.le] at h2
  exact h2

/-- Inside one conditional law. -/
theorem land_use {t : ℝ≥0} (h : Usd p t r) (hf : r.fullFusion (markedWord p) (T p r)) (hN : Near (markedWord p) r t) {N : Set Sph}
    (hL : LandP p.K (r.atCut (markedWord p) t) N (shiftW r.W t)) : ∃ m ψ, r.tip (T p r) = r.inv t (cis (r.W t + ψ)) ∧
      r.V 0 t < r.V ((markedWord p).data.length - 1) t ∧ r.W t + m ∈ Icc (r.V 0 t) (r.V ((markedWord p).data.length - 1) t) ∧
      (m = ψ → p.c ≤ crit p.K) ∧ (m ≠ ψ → crit p.K < p.c ∧ cpt (r.W t + ψ) ∉ N) := by
  have hG := h.good hf
  have htT : t < T p r := by rw [← hG.first]; exact hN.2.1
  obtain ⟨s, g, m, ψ, hg, hfree, hfar, hland, h1, h2⟩ := near_land (by unfold markedWord; simp) N72_3Fin.all_offset hG.mono hG.run hN
  rw [hG.first] at hfree hland
  have h3 := hL (T p r - t) s g m ψ (tsub_pos_of_lt htT) hg hfree hfar hland
  rw [cut_total, show (markedWord p).total = p.c from N72_2Fin.marked_total p] at h3
  exact ⟨m, ψ, by rw [tip_from h.pth htT, hland.tip], h1, h2, h3⟩

/-- **At a near time: no landing at a visited boundary point for a sum above the critical one.** -/
theorem no_hit (hp : Fit p) (hc : crit p.K < p.c) (t : ℝ≥0) : ∀ᵐ r ∂rad p, r ∉ Evt p t hitSet := by
  have hK : 4 < p.K := hp.1.1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (a := markedWord p) (N72_2Fin.marked_legal hp.1 (N72_3Fin.low hp))
  refine markov_null (hK0 hp) hε hcl t (evt_meas hp t meas_hitSet) (ae_usd hp t) fun J r₀ hJ hleg hpast hm hl hA => ?_
  let N := if circleNull (Acc Complex.I r₀ t) then Acc Complex.I r₀ t else ∅
  have hN : circleNull N := by
    show circleNull (if _ then _ else _)
    split_ifs with h
    exacts [h, by simp [circleNull]]
  have h1 := land_real hK hleg hN hm hl (by
    filter_upwards [hA] with c hc
    exact hc.pth.gen.cont.comp (continuous_const.add continuous_id))
  filter_upwards [h1, hA, hpast] with c h2 h3 h4 ⟨hf, hNe, hH⟩
  set r := N21_1Pair.decodeRadial c with hr
  obtain ⟨e1, e2, -⟩ := cut_past h4 (markedWord p)
  have eA : Acc Complex.I r t = Acc Complex.I r₀ t := acc_congr e2
  have hG := h3.good hf
  have h5 := h3.null (by rw [← hG.first]; exact hNe.2.1)
  rw [eA] at h5
  have eN : N = Acc Complex.I r t := by rw [eA]; exact ite_eq_left h5
  rw [← e1] at h2
  obtain ⟨m, ψ, k1, -, -, k2, k3⟩ := land_use h3 hf hNe h2
  by_cases hm : m = ψ
  · exact absurd hc (not_lt.2 (k2 hm))
  · refine (k3 hm).2 ?_
    rw [eN]
    refine ⟨r.W t + ψ, rfl, ?_⟩
    rw [← k1, ← hG.first]
    exact hH

/-- **At a near time: no landing in the interior for the critical sum.** -/
theorem no_mid (hp : Fit p) (hc : p.c = crit p.K) (t : ℝ≥0) : ∀ᵐ r ∂rad p, r ∉ Evt p t midSet := by
  have hK : 4 < p.K := hp.1.1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (a := markedWord p) (N72_2Fin.marked_legal hp.1 (N72_3Fin.low hp))
  refine markov_null (hK0 hp) hε hcl t (evt_meas hp t meas_midSet) (ae_usd hp t) fun J r₀ hJ hleg hpast hm hl hA => ?_
  have h1 := land_real hK hleg (N := ∅) (by simp [circleNull]) hm hl (by
    filter_upwards [hA] with c hc
    exact hc.pth.gen.cont.comp (continuous_const.add continuous_id))
  filter_upwards [h1, hA, hpast] with c h2 h3 h4 ⟨hf, hNe, hH⟩
  set r := N21_1Pair.decodeRadial c with hr
  obtain ⟨e1, -, -⟩ := cut_past h4 (markedWord p)
  have hG := h3.good hf
  have htT : t < T p r := by rw [← hG.first]; exact hNe.2.1
  rw [← e1] at h2
  obtain ⟨m, ψ, k1, k0, k4, k2, k3⟩ := land_use h3 hf hNe h2
  by_cases hm : m = ψ
  · subst hm
    have hu := untouched_lt h3 htT
    have hcont : Continuous fun x : ℝ => r.inv t (cis x) := by
      rw [← continuousOn_univ]
      exact (h3.pth.whole.gen t).1.comp continuous_cis.continuousOn fun x _ => RadSew.mem_closure_D_cis _
    have hcl : IsClosed {x : ℝ | ‖r.inv t (cis x)‖ = 1} := isClosed_eq hcont.norm continuous_const
    have h5 : closure (Ioo (r.V 0 t) (r.V ((markedWord p).data.length - 1) t)) ⊆ {x : ℝ | ‖r.inv t (cis x)‖ = 1} :=
      closure_minimal (fun x hx => mem_sphere_zero_iff_norm.1 (hu.2.2.2 x hx).1.1) hcl
    rw [closure_Ioo k0.ne] at h5
    have h6 : ‖r.tip (T p r)‖ = 1 := by rw [k1]; exact h5 k4
    have h7 := N72_3Fin.toH_circle h6
    rw [N17_2Far.isOpen_half.frontier_eq] at h7
    rw [← hG.first] at h7
    exact h7.2 hH
  · exact absurd (k3 hm).1 (by rw [hc]; exact lt_irrefl _)

/-- **The tip at the collision.** -/
theorem tip_main (hp : Fit p) : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
    (crit p.K < p.c → ‖r.tip (T p r)‖ < 1) ∧ (p.c = crit p.K → ‖r.tip (T p r)‖ = 1) := by
  have h1 : ∀ᵐ r ∂rad p, crit p.K < p.c → ∀ q : ℚ, r ∉ Evt p (q : ℝ).toNNReal hitSet := by
    by_cases hc : crit p.K < p.c
    · filter_upwards [ae_all_iff.2 fun q : ℚ => no_hit hp hc (q : ℝ).toNNReal] with r h _ using h
    · exact ae_of_all _ fun r h => absurd h hc
  have h2 : ∀ᵐ r ∂rad p, p.c = crit p.K → ∀ q : ℚ, r ∉ Evt p (q : ℝ).toNNReal midSet := by
    by_cases hc : p.c = crit p.K
    · filter_upwards [ae_all_iff.2 fun q : ℚ => no_mid hp hc (q : ℝ).toNNReal] with r h _ using h
    · exact ae_of_all _ fun r h => absurd h hc
  filter_upwards [h1, h2, ae_usd hp 0] with r h3 h4 h5 hf
  have hG := h5.good hf
  have hn := N49_3Fin.norm_tip h5.pth.gen (T p r)
  obtain ⟨s, hs, hs1, hs2⟩ := tendStep _ _ hG.run
  constructor
  · intro hc
    refine lt_of_le_of_ne hn fun h => ?_
    obtain ⟨v, hv, he⟩ := hG.lg_end
    have he' : r.tip (T p r) = r.tip ((T p r : ℝ) * v).toNNReal := by
      have h6 := congrArg Complex.exp he
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hG.lg_exp, hG.lg_exp, mul_one, Real.toNNReal_coe] at h6
      exact h6
    have hvT : ((T p r : ℝ) * v).toNNReal < r.firstFull (markedWord p) := by
      rw [hG.first, Real.toNNReal_lt_iff_lt_coe (mul_nonneg hG.T_pos.le hv.1)]
      exact mul_lt_of_lt_one_right hG.T_pos hv.2
    obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs hvT)
    refine h3 hc q ⟨hf, hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3, Or.inr ⟨?_, ?_⟩⟩
    · show toH Complex.I (r.tip (r.firstFull (markedWord p))) ∈ frontier half
      rw [hG.first]; exact N72_3Fin.toH_circle h
    · show toH Complex.I (r.tip (r.firstFull (markedWord p))) ∈ ((r.arc (q : ℝ).toNNReal).map (diskToHalf Complex.I)).trace
      rw [half_trace h5.pth.whole I_H, hG.first, he']
      exact mem_image_of_mem _ ⟨_, ⟨zero_le, ((le_max_right _ _).trans_lt hq1).le⟩, rfl⟩
  · intro hc
    obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ hs
    by_contra h
    refine h4 hc q ⟨hf, hs1 _ hq1 hq2 hq3, ?_⟩
    show toH Complex.I (r.tip (r.firstFull (markedWord p))) ∈ half
    rw [hG.first]
    exact N49_3Fin.toH_mem_half I_H (mem_ball_zero_iff.2 (lt_of_le_of_ne hn h))

end IGBlueprint.Lib.N72_5Fin
