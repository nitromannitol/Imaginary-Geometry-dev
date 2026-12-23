import IGBlueprint.Lib.N49_3FinMrk
import IGBlueprint.Lib.N58_1FinDefs

/-!
# Node 58.1, `SkipStep`: lines of the boundary flow

`between_at`: a line between two lines with a given end. `free_of_line`: the start of a line which keeps off the driver is free. `glue`: two
lines one after the other. `near_free`: a free point which the tip does not reach has a neighbourhood of free points, uniformly in the time.
`order`: lines do not cross.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

section Line

variable {w x y : ℝ → ℝ} {T : ℝ}

/-- **A line between two lines with a given end**, which keeps off the driver (the proof of `N49_3Fin.between` with a free end). -/
theorem between_at {p q : ℝ → ℝ} (hT : 0 ≤ T) (hw : Continuous w) (hp : Flow w p T) (hq : Flow w q T) (hlow : ∀ r ∈ Icc 0 T, w r ≤ p r)
    (hhigh : ∀ r ∈ Icc 0 T, q r ≤ w r + 2 * π) {ξ : ℝ} (h1ξ : p T < ξ) (h2ξ : ξ < q T) :
    ∃ θ : ℝ → ℝ, θ T = ξ ∧ ∃ ε ∈ Ioo 0 π, (∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - w r) / 2)) (Icc 0 T) r) ∧
      ∀ r ∈ Icc 0 T, θ r - w r ∈ Icc ε (2 * π - ε) := by
  have hpi := Real.pi_gt_three
  have hlt : p T < q T := h1ξ.trans h2ξ
  set c := min (ξ - p T) (q T - ξ) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  have hc1 : c ≤ ξ - p T := min_le_left _ _
  have hc2 : c ≤ q T - ξ := min_le_right _ _
  set ε := min c 1 with hε
  have hε0 : 0 < ε := lt_min hc0 one_pos
  have hεc : ε ≤ c := min_le_left _ _
  have hεπ : ε < π := (min_le_right _ _).trans_lt (by linarith)
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hpq := back hT hp.cont hq.cont hp.int hq.int (fun a ha => hp.sub ha.1 ha.2 le_rfl) (fun a ha => hq.sub ha.1 ha.2 le_rfl)
    (by filter_upwards [hp.off, hq.off] with r h1 h2 hr h3
        exact N34_5Fin.cot_anti (by linarith [(h1 hr).1]) (by linarith) (by linarith [(h2 hr).2])) hlt
  have hb0 : Admissible (gDrift 1 0 ε) := admissible_gDrift zero_le_one hε0 hεπ
  have hb : Admissible (fun z => -gDrift 1 0 ε z) := by
    obtain ⟨⟨K, hK⟩, M, hM⟩ := hb0
    exact ⟨⟨K, hK.neg⟩, M, fun z => by rw [abs_neg]; exact hM z⟩
  have hrev : Continuous fun s : ℝ => -w (T - s) := (hw.comp (continuous_const.sub continuous_id)).neg
  set V := uncSol (fun z => -gDrift 1 0 ε z) ξ (fun s => -w (T - s)) with hV
  have hV0 : V 0 = ξ := uncSol_zero hb hrev
  have hVd := uncSol_hasDerivWithinAt (x := ξ) hb hrev hT
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set θ : ℝ → ℝ := fun r => V (T - r) with hθ
  have hθd : ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (gDrift 1 0 ε (θ r - w r)) (Icc 0 T) r := fun r hr => by
    have h1 := (hVd (T - r) (hmaps hr)).scomp r (((hasDerivAt_id r).const_sub T).hasDerivWithinAt) hmaps
    refine h1.congr_deriv ?_
    show (-1 : ℝ) • -gDrift 1 0 ε (V (T - r) + -w (T - (T - r))) = _
    rw [sub_sub_cancel, neg_smul_neg, one_smul]; rfl
  have hθc : ContinuousOn θ (Icc 0 T) := fun r hr => (hθd r hr).continuousWithinAt
  have hGc : ContinuousOn (fun r => gDrift 1 0 ε (θ r - w r)) (Icc 0 T) :=
    (continuous_gDrift zero_le_one hε0 hεπ).comp_continuousOn (hθc.sub hw.continuousOn)
  have hGi : IntervalIntegrable (fun r => gDrift 1 0 ε (θ r - w r)) volume 0 T := hGc.intervalIntegrable_of_Icc hT
  have hθi : ∀ a ∈ Icc 0 T, θ T - θ a = ∫ r in a..T, gDrift 1 0 ε (θ r - w r) := fun a ha => by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha.2 (hθc.mono (Icc_subset_Icc_left ha.1)) (fun r hr => ?_)
      ((hGc.mono (Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc ha.2)).symm
    exact ((hθd r ⟨ha.1.trans hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds (ha.1.trans_lt hr.1) hr.2)).hasDerivWithinAt
  have hθT : θ T = ξ := by show V (T - T) = ξ; rw [sub_self, hV0]
  have hdr : ∀ z, gDrift 1 0 ε z = Real.cot (clampE ε z / 2) := fun z => by unfold gDrift; ring
  have hcl := fun z => clampE_mem hεπ.le z
  have h1 := back hT hp.cont hθc hp.int hGi (fun a ha => hp.sub ha.1 ha.2 le_rfl) hθi (by
    filter_upwards [hp.off] with r h1 hr h3
    rw [hdr]
    refine N34_5Fin.cot_anti (by linarith [(h1 hr).1]) ?_ (by linarith [(hcl (θ r - w r)).2])
    have h4 := hpq r hr
    have h5 := hhigh r hr
    have : p r - w r ≤ clampE ε (θ r - w r) := le_max_of_le_right (le_min (by linarith) (by linarith))
    linarith) (by rw [hθT]; linarith)
  have h2 := back hT hθc hq.cont hGi hq.int hθi (fun a ha => hq.sub ha.1 ha.2 le_rfl) (by
    filter_upwards [hq.off] with r h1 hr h3
    rw [hdr]
    refine N34_5Fin.cot_anti (by linarith [(hcl (θ r - w r)).1]) ?_ (by linarith [(h1 hr).2])
    have h4 := hpq r hr
    have h5 := hlow r hr
    have : clampE ε (θ r - w r) ≤ q r - w r := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith) (by rw [hθT]; linarith)
  have hgap : ∀ r ∈ Icc 0 T, θ r - w r ∈ Icc ε (2 * π - ε) := fun r hr => by
    have k1 := h1 r hr
    have k2 := h2 r hr
    rw [hθT] at k1 k2
    have k3 := hlow r hr
    have k4 := hhigh r hr
    constructor <;> linarith
  refine ⟨θ, hθT, ε, ⟨hε0, hεπ⟩, fun r hr => ?_, hgap⟩
  have := hθd r hr
  rwa [hdr, clampE_of_mem (hgap r hr)] at this

/-- **Lines do not cross.** -/
theorem order (hT : 0 ≤ T) (hw : ContinuousOn w (Icc 0 T)) (hx : Flow w x T) (hy : Flow w y T)
    (hg : ∀ r ∈ Icc 0 T, x r - w r ∈ Ioo 0 (2 * π)) (h0 : x 0 < y 0) : x T < y T := by
  by_contra h
  obtain ⟨s, hs, he, hlt⟩ := exists_first hT hx.cont hy.cont h0 (not_lt.1 h)
  have hsm : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  exact no_meet (hw.mono (Icc_subset_Icc_right hs.2)) (hx.mono hsm) (hy.mono hsm) hs.1 (fun r hr => (hlt r hr).ne) he (hg s hsm)

/-- A gap which stays inside the open sheet on a compact interval keeps a distance from its ends. -/
theorem gap_unif {g : ℝ → ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) (h : ∀ r ∈ Icc 0 T, g r ∈ Ioo 0 (2 * π)) :
    ∃ ε ∈ Ioo 0 π, ∀ r ∈ Icc 0 T, g r ∈ Icc ε (2 * π - ε) := by
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg
  refine ⟨min (min (g a) (2 * π - g b)) 1, ⟨lt_min (lt_min (h a ha).1 (by linarith [(h b hb).2])) one_pos, ?_⟩,
    fun r hr => ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (hmin hr), ?_⟩⟩
  · exact (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  · have h1 : g r ≤ g b := hmax hr
    have := (min_le_left (min (g a) (2 * π - g b)) 1).trans (min_le_right (g a) (2 * π - g b))
    linarith

end Line

section Domain

variable {W : Angle}

/-- **The start of a line which keeps off the driver is free.** -/
theorem free_of_line (hA : AllGen W) {t : ℝ≥0} {θ : ℝ → ℝ} {ε : ℝ} (hε : ε ∈ Ioo 0 π)
    (hd : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc (0 : ℝ) t) r)
    (hg : ∀ r ∈ Icc (0 : ℝ) t, θ r - W r.toNNReal ∈ Icc ε (2 * π - ε)) : Free W t (θ 0) := by
  have hW := hA.cont
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  have hsin : ∀ r ∈ Icc (0 : ℝ) t, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := fun r hr =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hg r hr).1, hε.1]) (by linarith [(hg r hr).2, hε.1])).ne'
  refine ⟨fun s hs he => ?_, ?_⟩
  · -- the access to the point is unique
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs)
    have h1 := N20_1J.circle_traj (W := W) (T := s) (fun r hr => (hd r (hsub hr)).mono hsub) (fun r hr => hsin r (hsub hr))
    have hκ : 0 < 2 * Real.sin (ε / 2) := by
      have := Real.sin_pos_of_pos_of_lt_pi (half_pos hε.1) (by linarith [hε.2, Real.pi_pos]); positivity
    have h2 := N20_1.eq_terminal_of_radialInv_eq hW (hA.gen0 s).1 h1 hκ (fun r hr => by
      rw [cis_mul_cis, ← sub_eq_add_neg]; exact N20_1J.sep_of_gap hε.1 (hg r (hsub hr))) (RadSew.mem_closure_D_cis (W s)) he
    have hsm : (s : ℝ) ∈ Icc (0 : ℝ) t := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
    have h3 := N20_1J.sep_of_gap hε.1 (hg s hsm)
    have h4 : cis (θ s - W (s : ℝ).toNNReal) = 1 := by
      rw [Real.toNNReal_coe, sub_eq_add_neg, ← cis_mul_cis, ← h2, cis_mul_cis, add_neg_cancel]; simp [cis]
    rw [h4, sub_self, norm_zero] at h3
    linarith
  · have h1 := (N20_1J.inv_circle hw.continuousOn hd hε.1 hε.2 hg).2
    rw [← h1]
    have h2 := (hA.gen0 t).1 (cis (θ t)) (RadSew.mem_closure_D_cis _)
    exact closure_mono (hA.gen0 t).2.2.1.mapsTo.image_subset (h2.mono subset_closure |>.mem_closure_image (RadSew.mem_closure_D_cis _))

/-- **A free point which the tip does not reach has a neighbourhood of free points**, uniformly in the time. -/
theorem near_free (hA : AllGen W) {σ : ℝ≥0} {a : ℝ} (hno : ∀ v ≤ σ, radialTip W v ≠ cis a) (h : ∀ v < σ, Free W v a) :
    ∃ δ > 0, ∀ x, |x - a| < δ → ∀ v < σ, Free W v x := by
  have hK : IsCompact (radialTip W '' Icc 0 σ) := isCompact_Icc.image hA.tip0
  have ha : cis a ∈ (radialTip W '' Icc 0 σ)ᶜ := by rintro ⟨v, hv, he⟩; exact hno v hv.2 he
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ ha
  have hc : Continuous cis := by unfold cis; fun_prop
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hc a ρ hρ
  refine ⟨δ, hδ, fun x hx v hv => ?_⟩
  have hxb : cis x ∈ Metric.ball (cis a) ρ := hδ' x (by rwa [Real.dist_eq])
  refine ⟨fun s hs he => hball hxb ⟨s, ⟨bot_le, hs.trans hv.le⟩, he⟩, ?_⟩
  set N := Metric.ball (cis a) ρ ∩ D with hN
  have hU : radialDomain W v = connectedComponentIn (D \ radialTip W '' Icc 0 v) 0 := (hA.gen0 v).2.2.2.2.2
  have hNsub : N ⊆ D \ radialTip W '' Icc 0 v := fun z hz =>
    ⟨hz.2, fun h1 => hball hz.1 (image_mono (Icc_subset_Icc_right hv.le) h1)⟩
  have hNc : IsPreconnected N := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨z, hzb, hz⟩ := mem_closure_iff.1 (h v hv).2 _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
  rw [hU] at hz
  have hzN : z ∈ N := ⟨hzb, (connectedComponentIn_subset _ _ hz).1⟩
  have hsub : N ⊆ radialDomain W v := by
    rw [hU, connectedComponentIn_eq hz]
    exact hNc.subset_connectedComponentIn hzN hNsub
  refine closure_mono hsub ?_
  exact Metric.isOpen_ball.inter_closure ⟨hxb, RadSew.mem_closure_D_cis x⟩

/-- **Two lines one after the other.** -/
theorem glue {s v : ℝ≥0} {θ η : ℝ → ℝ} (h1 : RadialChordal.MarkFlow W s θ) (h2 : RadialChordal.MarkFlow (shiftW W s) v η)
    (he : η 0 = θ s) : RadialChordal.MarkFlow W (s + v : ℝ≥0) (fun r => if r ≤ s then θ r else η (r - s)) := by
  intro r hr
  set f : ℝ → ℝ := fun r => if r ≤ s then θ r else η (r - s) with hf
  have e1 : EqOn f θ (Icc 0 (s : ℝ)) := fun r hr => ite_eq_left hr.2
  have e2 : EqOn f (fun r => η (r - s)) (Icc (s : ℝ) (s + v)) := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · subst h; show (if (s : ℝ) ≤ s then θ s else _) = η ((s : ℝ) - s); rw [ite_eq_left le_rfl, sub_self, he]
    · exact ite_eq_right (not_le.2 h)
  have hcov : Icc (0 : ℝ) (s + v : ℝ≥0) = Icc 0 (s : ℝ) ∪ Icc (s : ℝ) (s + v) := by
    rw [NNReal.coe_add]; exact (Icc_union_Icc_eq_Icc s.2 (le_add_of_nonneg_right v.2)).symm
  have k1 : r ∈ Icc 0 (s : ℝ) → HasDerivWithinAt f (Real.cot ((f r - W r.toNNReal) / 2)) (Icc 0 (s : ℝ)) r := fun hr => by
    rw [e1 hr]; exact (h1 r hr).congr_of_mem e1 hr
  have k2 : r ∈ Icc (s : ℝ) (s + v) → HasDerivWithinAt f (Real.cot ((f r - W r.toNNReal) / 2)) (Icc (s : ℝ) (s + v)) r := fun hr => by
    rw [e2 hr]
    have hm : r - s ∈ Icc (0 : ℝ) v := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h3 := (h2 (r - s) hm).scomp r (((hasDerivAt_id r).sub_const (s : ℝ)).hasDerivWithinAt)
      (show MapsTo (fun u : ℝ => id u - s) (Icc (s : ℝ) (s + v)) (Icc (0 : ℝ) v) from
        fun u hu => ⟨by simp only [id]; linarith [hu.1], by simp only [id]; linarith [hu.2]⟩)
    have h4 : shiftW W s (r - s).toNNReal = W r.toNNReal := by
      unfold shiftW; rw [← RadSew.toNNReal_add hm.1]; congr 2; ring
    rw [h4, one_smul] at h3
    exact h3.congr_of_mem e2 hr
  rw [hcov]
  by_cases h3 : r ≤ s
  · by_cases h4 : (s : ℝ) ≤ r
    · exact (k1 ⟨hr.1, h3⟩).union (k2 ⟨h4, by linarith [v.2]⟩)
    · refine (k1 ⟨hr.1, h3⟩).union ?_
      exact (hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure (by rw [isClosed_Icc.closure_eq]; exact fun h => h4 h.1)))
  · have h5 : r ∈ Icc (s : ℝ) (s + v) := ⟨(not_le.1 h3).le, by have := hr.2; rwa [NNReal.coe_add] at this⟩
    exact (hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure (by rw [isClosed_Icc.closure_eq]; exact fun h => h3 h.2))).union (k2 h5)

end Domain

end IGBlueprint.Lib.N58_1Fin
