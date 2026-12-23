import IGBlueprint.Lib.N37_4FinBnkStp
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N24_3FinMean
import IGBlueprint.Lib.N73_1FinGood

/-!
# Node 37.4, `OrbitStep`: the window seen in the exterior chart

`orbK e s V`: the preimage of the closed window under the exterior chart of the ray `e` at the time `s`. It is compact. If the ray is free at the
time `s`, this set does not separate the driver from the centre (`orb_opn`). If the radial path after `s` misses it, the ray misses the window
after `s` (`orb_miss`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Hull hull_trace mapOf mapOf_trace)
open IGBlueprint.Lib.N28_1Fin (GoodPlane)

variable {e : PlaneRay} {s : ℝ} {V : Window}

/-- The closed window in the exterior chart. -/
def orbK (e : PlaneRay) (s : ℝ) (V : Window) : Set ℂ := {z | z ∈ closure D ∧ ∃ w ∈ closure (points V), e.inv s (pt z) = pt w}

theorem orbK_sub : orbK e s V ⊆ closure D := fun _ h => h.1

theorem orbK_compact (he : e.generated) (hV : Bornology.IsBounded (points V)) : IsCompact (orbK e s V) := by
  have hf := (N21_2Fin.rd he s).1
  have hcD : IsCompact (closure D) := by rw [N24_3Fin.closure_D]; exact isCompact_closedBall _ _
  have h1 : ContinuousOn (fun z : ℂ => e.inv s (pt z)) (closure D) := by
    refine hf.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact map_mem_closure OnePoint.continuous_coe hz fun x hx => ⟨x, hx, rfl⟩
  have h2 : IsClosed (pt '' closure (points V)) := (hV.isCompact_closure.image OnePoint.continuous_coe).isClosed
  have h3 : orbK e s V = closure D ∩ (fun z : ℂ => e.inv s (pt z)) ⁻¹' (pt '' closure (points V)) := by
    ext z
    refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩⟩
  rw [h3]
  exact hcD.of_isClosed_subset (h1.preimage_isClosed_of_isClosed isClosed_closure h2) inter_subset_left

/-- **If the radial path misses the set, the ray misses the window.** -/
theorem orb_miss (he : e.generated) (h : ∀ t, (e.inward s).tip t ∉ orbK e s V) : ∀ t ≥ s, e.η t ∉ closure (points V) := by
  intro t ht hm
  have h1 := N73_1Fin.chart_tip he s (t - s).toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.2 ht), add_sub_cancel] at h1
  exact h _ ⟨N28_1Fin.tip_closure he s _, _, hm, h1⟩

/-- **The limit of the coordinate at the tip.** -/
theorem orb_tip (h : GoodPlane e) (s : ℝ) :
    Tendsto (N24_3Fin.J (e.trace s)) (𝓝[N24_3Fin.ext (e.trace s)] (e.η s)) (𝓝 (cis (e.w s))) := by
  have hK := hull_trace (h.gen s) le_rfl
  have hp : e.η s ∈ e.trace s := mem_insert_of_mem _ ⟨s, self_mem_Iic, rfl⟩
  refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_ fun u _ hu => ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mem_closedBall_zero_iff.2 (N24_3Fin.mem_punc.1 (hK.J_mem hx)).1.le
  · obtain ⟨U, hU, h1⟩ := mapClusterPt_iff_ultrafilter.1 hu
    have h2 : ‖u‖ = 1 := by
      have hn : Tendsto (fun x => ‖N24_3Fin.J (e.trace s) x‖) (𝓝[N24_3Fin.ext (e.trace s)] (e.η s)) (𝓝 1) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, h3⟩ := hK.J_near (ρ := 1 - ε) (by linarith)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (e.η s) hδ)] with x hx hx'
        have h4 := h3 x hx ⟨_, hp, hx'⟩
        have h5 := (N24_3Fin.mem_punc.1 (hK.J_mem hx)).1
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact tendsto_nhds_unique h1.norm (hn.mono_left hU)
    have h0 : u ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
    have hx : ∀ᶠ x in (U : Filter ℂ), x ∈ N24_3Fin.ext (e.trace s) := hU self_mem_nhdsWithin
    have h3 : Tendsto (fun x => N24_3Fin.F (e.trace s) (N24_3Fin.J (e.trace s) x)) U (𝓝 (N24_3Fin.F (e.trace s) u)) := by
      refine (hK.F_cont u ⟨mem_closedBall_zero_iff.2 h2.le, h0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
      filter_upwards [hx] with x hx
      have := N24_3Fin.mem_punc.1 (hK.J_mem hx)
      exact ⟨mem_closedBall_zero_iff.2 this.1.le, this.2⟩
    have h4 : N24_3Fin.F (e.trace s) u = e.η s := by
      refine tendsto_nhds_unique (h3.congr' ?_) (tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds))
      filter_upwards [hx] with x hx using hK.F_J hx
    refine N28_1Fin.access_unique h s (by simpa [circle] using h2) ?_
    rw [← mapOf_trace (h.gen s) le_rfl, hK.mapOf_eq h2.le h0, h4]

/-- A path to infinity off the past is in the exterior. -/
theorem orb_ext {γ : ℝ → ℂ} (hc : Continuous γ) (ht : Tendsto γ atTop (Bornology.cobounded ℂ)) (hγ : ∀ u > 0, γ u ∉ e.trace s) {u : ℝ}
    (hu : 0 < u) : γ u ∈ e.exterior s := by
  let S : Set Sph := insert pole ((fun u => pt (γ u)) '' Ioi 0)
  have h1 : Tendsto (fun u => pt (γ u)) atTop (𝓝 pole) := by
    have h2 := (OnePoint.tendsto_coe_infty (X := ℂ))
    rw [Metric.cobounded_eq_cocompact] at ht
    rw [Filter.coclosedCompact_eq_cocompact] at h2
    exact h2.comp ht
  have h2 : IsPreconnected S := by
    refine ((isPreconnected_Ioi (a := (0 : ℝ))).image _ (OnePoint.continuous_coe.comp hc).continuousOn).subset_closure (subset_insert _ _) ?_
    refine insert_subset ?_ subset_closure
    exact mem_closure_of_tendsto h1 ((eventually_gt_atTop 0).mono fun u hu => ⟨u, hu, rfl⟩)
  have h3 : S ⊆ (pt '' e.trace s)ᶜ := by
    rintro _ (rfl | ⟨u, hu, rfl⟩) ⟨x, hx, he⟩
    · exact OnePoint.coe_ne_infty _ he
    · exact hγ u hu (OnePoint.coe_injective he ▸ hx)
  exact h2.subset_connectedComponentIn (mem_insert _ _) h3 (mem_insert_of_mem _ ⟨u, hu, rfl⟩)

/-- **A free position.** The window in the chart does not separate the driver from the centre. -/
theorem orb_opn (h : GoodPlane e) (hη : e.η s ∉ closure (points V)) (hf : Free e s V) : Opn (orbK e s V) (e.w s) := by
  obtain ⟨γ, hc, h0, hi, hγ⟩ := hf
  have hK := hull_trace (h.gen s) le_rfl
  have hr := N24_3Fin.ray_trace (h.gen s) le_rfl
  have hx : ∀ u > 0, γ u ∈ N24_3Fin.ext (e.trace s) := fun u hu => orb_ext hc hi (fun u hu => (hγ u hu).2) hu
  let ζ : ℝ → ℂ := fun t => if t ≤ 0 then cis (e.w s) else if t < 1 then N24_3Fin.J (e.trace s) (γ (t / (1 - t))) else 0
  have z0 : ζ 0 = cis (e.w s) := ite_eq_left le_rfl
  have z1 : ζ 1 = 0 := (ite_eq_right (by norm_num)).trans (ite_eq_right (lt_irrefl _))
  have zm : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ζ t = N24_3Fin.J (e.trace s) (γ (t / (1 - t))) := fun {t} ht =>
    (ite_eq_right (not_le.2 ht.1)).trans (ite_eq_left ht.2)
  have hpos : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 0 < t / (1 - t) := fun ht => div_pos ht.1 (by linarith [ht.2])
  have hq : ∀ t : ℝ, t < 1 → ContinuousAt (fun t : ℝ => t / (1 - t)) t := fun t ht =>
    ContinuousAt.div continuousAt_id (continuousAt_const.sub continuousAt_id) (by linarith)
  have hD : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ‖ζ t‖ < 1 ∧ ζ t ≠ 0 := fun ht => by
    rw [zm ht]; exact N24_3Fin.mem_punc.1 (hK.J_mem (hx _ (hpos ht)))
  have hout : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → e.inv s (pt (ζ t)) = pt (γ (t / (1 - t))) := fun ht => by
    rw [← mapOf_trace (h.gen s) le_rfl, hK.mapOf_eq (hD ht).1.le (hD ht).2, zm ht, hK.F_J (hx _ (hpos ht))]
  refine ⟨ζ, fun t ht => ?_, z0, z1, ?_, fun t ht => ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | h1
    · have h2 : Tendsto ζ (𝓝[>] 0) (𝓝 (ζ 0)) := by
        rw [z0]
        have h3 : Tendsto (fun t : ℝ => γ (t / (1 - t))) (𝓝[>] 0) (𝓝[N24_3Fin.ext (e.trace s)] (e.η s)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h4 := (hc.continuousAt.comp (f := fun t : ℝ => t / (1 - t)) (hq 0 one_pos)).tendsto
            simp only [Function.comp_def, zero_div, h0] at h4
            exact h4.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using hx _ (hpos ht)
        refine ((orb_tip h s).comp h3).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using (zm ht).symm
      refine ContinuousWithinAt.mono (t := insert 0 (Ioi (0 : ℝ))) ?_ fun x hx => ?_
      · exact continuousWithinAt_insert_self.2 h2
      · exact (eq_or_lt_of_le hx.1).imp (fun h => h.symm) id
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · have h2 : Tendsto ζ (𝓝[<] 1) (𝓝 (ζ 1)) := by
        rw [z1]
        have h3 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
          refine Tendsto.pos_mul_atTop (C := 1) one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
          refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (show t < 1 from ht)
        have h4 := N21_3.tendsto_jCoord (N21_2Fin.rd h.gen s)
        rw [hr.2.2, ← Metric.cobounded_eq_cocompact] at h4
        refine ((h4.comp hi).comp h3).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using (zm ht).symm
      refine ContinuousWithinAt.mono (t := insert 1 (Iio (1 : ℝ))) ?_ fun x hx => ?_
      · exact continuousWithinAt_insert_self.2 h2
      · exact (eq_or_lt_of_le hx.2).imp id id
    · have h3 : ContinuousAt (fun t : ℝ => N24_3Fin.J (e.trace s) (γ (t / (1 - t)))) t := by
        have h4 := (hK.J_diff _ (hx _ (hpos ⟨h1, h2⟩))).differentiableAt (hK.isOpen_ext.mem_nhds (hx _ (hpos ⟨h1, h2⟩)))
        exact ContinuousAt.comp (f := fun t : ℝ => γ (t / (1 - t))) h4.continuousAt
          (hc.continuousAt.comp (f := fun t : ℝ => t / (1 - t)) (hq t h2))
      refine (h3.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds h1 h2] with u hu using (zm hu).symm
  · rintro ⟨-, w, hw, he⟩
    have h1 := (N24_5Ray.atTip_of_generated h.gen s).2
    have h2 : pt (e.η s) = pt w := h1.symm.trans he
    exact hη (OnePoint.coe_injective h2 ▸ hw)
  · rcases eq_or_lt_of_le ht.2 with rfl | h2
    · rw [z1]
      refine ⟨Metric.mem_ball_self one_pos, ?_⟩
      rintro ⟨-, w, hw, he⟩
      rw [(N21_2Fin.rd h.gen s).2.1] at he
      exact OnePoint.infty_ne_coe _ he
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, h2⟩
      refine ⟨mem_ball_zero_iff.2 (hD ht').1, ?_⟩
      rintro ⟨-, w, hw, he⟩
      rw [hout ht'] at he
      exact (hγ _ (hpos ht')).1 (OnePoint.coe_injective he ▸ hw)

end IGBlueprint.Lib.N37_4Fin
