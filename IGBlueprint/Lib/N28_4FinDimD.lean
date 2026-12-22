import IGBlueprint.Lib.N28_4FinDimC

/-!
# Companion of node 28.4: the trace of the whole-plane path

`ae_dimH_range`: the trace of the whole-plane path with one force point has dimension at most
`1 + κ/8`. A first visit to a point is an interior point of the reciprocal chart at every earlier
rational cut, and the chart is conformal there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin

theorem ae_mem_dimEv {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.W ∈ DimEv (1+q/8) := by
  filter_upwards [ae_radial_dim (μ := μ) (w := w) hq hρ hx, ae_coverTip_injective (μ := μ) (w := w) hq hρ hx,
    ChartInst.ae_valid_radial (μ := μ) (w := w) hq.1 hρ hx] with r hr hc hv
  refine mem_dimEv (by linarith [hq.1]) hc.1.cont hc.1.gen0 ?_ hr
  exact continuousOn_univ.1 (hv.2.1.mono fun t _ => show (t : ℝ≥0∞) < r.life by
    rw [hv.1]; exact ENNReal.coe_lt_top)

/-- The first visit to a point is an interior point of the chart at every earlier cut. -/
theorem tip_mem_D {e : PlaneRay} (he : e.generated) (hne : ∀ t, e.η t ≠ 0) {c : ℝ} {v : ℝ≥0}
    (hfirst : ∀ r ≤ c, e.η r ≠ e.η (c+v)) : radialTip (e.inward c).W v ∈ D := by
  let W := (e.inward c).W
  obtain ⟨hWc,hvalid,hlife⟩ := N29_1.inward_good_at he c
  have hgen : ∀ v, diskGenerated W v := fun v => hvalid.2 v (by rw [hlife]; exact ENNReal.coe_lt_top)
  have hf := (N24_5Ray.atTip_of_generated he c).1
  have hstep : e.inv c (pt (radialTip W v)) = pt (e.η (c+v)) :=
    ((he (c+v)).2.2.2 c (by linarith [v.coe_nonneg])).2.2.2 v le_rfl |>.2.1
  have hcl : radialTip W v ∈ closure D :=
    RadSew.radialInv_mem_closure hWc (hgen v).1 (RadSew.mem_closure_D_cis _)
  by_contra hD
  rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
  have hn : ‖radialTip W v‖ = 1 := le_antisymm hcl (not_lt.1 fun h => hD (mem_ball_zero_iff.2 h))
  have hb := ArcNonconstancy.mapsTo_frontier hf.1
    (show pt (radialTip W v) ∈ unitCircle from ⟨_,mem_sphere_zero_iff_norm.2 hn,rfl⟩)
  rw [hstep] at hb
  have hK : IsCompact (pt '' e.trace c) := by
    rw [←N24_5Ray.image_arcFun e c]
    exact (isCompact_Icc.image_of_continuousOn (N24_5Ray.continuousOn_arcFun he c)).image
      OnePoint.continuous_coe
  have hm : pt (e.η (c+v)) ∈ pt '' e.trace c := by
    by_contra hn
    exact frontier_component_subset hK.isClosed.isOpen_compl _ hb hn
  obtain ⟨z,hz,hzv⟩ := hm
  have hzv' : z = e.η (c+v) := OnePoint.coe_injective hzv
  rcases hz with hz | ⟨r,hr,hrz⟩
  · exact hne _ (hzv'.symm.trans hz)
  · exact hfirst r hr (hrz.trans hzv')

/-- Every value has a first visit. -/
theorem exists_first {e : PlaneRay} (he : e.generated) (hne : ∀ t, e.η t ≠ 0) (u : ℝ) :
    ∃ t, e.η t = e.η u ∧ ∀ r < t, e.η r ≠ e.η u := by
  have hηc := N24_5.continuous_η_of_generated he
  have hsmall : ∀ᶠ r in atBot, ‖e.η r‖ < ‖e.η u‖ := by
    have h := (he 0).1.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (norm_pos_iff.2 (hne u)))
  obtain ⟨R,hR⟩ := eventually_atBot.1 hsmall
  let S : Set ℝ := e.η ⁻¹' {e.η u}
  have hS : IsClosed S := isClosed_singleton.preimage hηc
  have hb : BddBelow S := ⟨R,fun r hr => by
    by_contra! hrR
    have := hR r hrR.le
    rw [show e.η r = e.η u from hr] at this
    exact lt_irrefl _ this⟩
  have h0 : sInf S ∈ S := hS.csInf_mem ⟨u,rfl⟩ hb
  exact ⟨sInf S,h0,fun r hr h => not_lt_of_ge (csInf_le hb h) hr⟩

theorem dimH_range_le {e : PlaneRay} (he : e.generated) (hne : ∀ t, e.η t ≠ 0) {d : ℝ} (hd : 0 ≤ d)
    (hev : ∀ s : ℚ, (e.inward (s : ℝ)).W ∈ DimEv d) : dimH (range e.η) ≤ ENNReal.ofReal d := by
  have hηc := N24_5.continuous_η_of_generated he
  have hcU : Continuous e.U := N24_5.continuous_U_of_generated he
  let A : ℚ → ℚ → Set ℂ := fun s T =>
    radialTip (e.inward (s : ℝ)).W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D
  let g : ℚ → ℂ → ℂ := fun s z => (N24_5Ray.recip (e.inv (s : ℝ)) z)⁻¹
  let Q : Set (ℚ × ℚ) := {x | dimH (A x.1 x.2) ≤ ENNReal.ofReal d}
  have hsub : range e.η ⊆ ⋃ x ∈ Q, g x.1 '' (A x.1 x.2 ∩ {z | N24_5Ray.recip (e.inv (x.1 : ℝ)) z ≠ 0}) := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨t,ht,hfirst⟩ := exists_first he hne u
    obtain ⟨δ,hδ,hδc⟩ := Metric.continuousAt_iff.1 (hcU.continuousAt (x := t)) (π/18) (by positivity)
    obtain ⟨T,hT0,hT1⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (π/16) from lt_min hδ (by positivity))
    obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (show t - T < t by linarith)
    have hTδ : (T : ℝ) < δ := hT1.trans_le (min_le_left _ _)
    let v : ℝ≥0 := (t - s).toNNReal
    have hv : (s : ℝ) + v = t := by
      change (s : ℝ) + ((t-s).toNNReal : ℝ) = t
      rw [Real.coe_toNNReal _ (by linarith)]; ring
    obtain ⟨hWc,hvalid,hlife⟩ := N29_1.inward_good_at he (s : ℝ)
    have hgen : ∀ v, diskGenerated (e.inward (s : ℝ)).W v := fun v => hvalid.2 v (by rw [hlife]; exact ENNReal.coe_lt_top)
    have htipc : Continuous (radialTip (e.inward (s : ℝ)).W) := by
      have h : {v : ℝ≥0 | (v : ℝ≥0∞) < (e.inward (s : ℝ)).life} = univ := by ext v; simp [hlife]
      exact continuousOn_univ.1 (h ▸ hvalid.1)
    have hstep : e.inv (s : ℝ) (pt (radialTip (e.inward (s : ℝ)).W v)) = pt (e.η (s+v)) :=
      ((he (s+v)).2.2.2 (s : ℝ) (by linarith [v.coe_nonneg])).2.2.2 v le_rfl |>.2.1
    have hD : radialTip (e.inward (s : ℝ)).W v ∈ D := tip_mem_D he hne fun r hr => by
      rw [hv,ht]; exact hfirst r (by linarith)
    have hrec : N24_5Ray.recip (e.inv (s : ℝ)) (radialTip (e.inward (s : ℝ)).W v) = (e.η u)⁻¹ := by
      rw [N24_5Ray.recip_apply,hstep,hv,ht]; rfl
    have hQ : (s,T) ∈ Q := by
      refine dim_of_mem hd hWc hgen htipc (hev s) (by exact_mod_cast hT0)
        (hT1.le.trans (min_le_right _ _)) fun r hr => ?_
      have hrs : (s : ℝ) + (rt r : ℝ≥0) = s + r := by rw [rt,Real.coe_toNNReal _ hr.1]
      change |(e.w s - (e.U ((s : ℝ)+(rt r : ℝ≥0)) - e.U s)) - (e.w s - (e.U ((s : ℝ)+((0 : ℝ≥0) : ℝ)) - e.U s))| ≤ _
      rw [hrs,NNReal.coe_zero,add_zero]
      have h1 := hδc (x := (s : ℝ)+r) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hr.1,hr.2])
      have h2 := hδc (x := (s : ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq,abs_lt] at h1 h2
      rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    refine mem_iUnion₂.2 ⟨(s,T),hQ,radialTip (e.inward (s : ℝ)).W v,⟨⟨mem_image_of_mem _ ?_,hD⟩,?_⟩,?_⟩
    · change (v : ℝ) ≤ T; linarith
    · change N24_5Ray.recip _ _ ≠ 0
      rw [hrec]; exact inv_ne_zero (hne u)
    · change (N24_5Ray.recip _ _)⁻¹ = _
      rw [hrec,inv_inv]
  refine (dimH_mono hsub).trans ?_
  rw [dimH_bUnion (to_countable Q)]
  refine iSup₂_le fun x hx => ?_
  refine (DifferentiableOn.dimH_image_le (𝕜 := ℂ) fun z hz => ?_).trans ((dimH_mono inter_subset_left).trans hx)
  have hrd := N24_5Ray.differentiableOn_recip (N24_5Ray.atTip_of_generated he (x.1 : ℝ)).1
    (N24_5Ray.zero_mem_trace e (x.1 : ℝ))
  exact ((hrd.differentiableAt (isOpen_ball.mem_nhds hz.1.2)).inv hz.2).differentiableWithinAt

/-- **The trace of the whole-plane path has dimension at most `1 + κ/8`.** -/
theorem ae_dimH_range {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, dimH (range e.η) ≤ ENNReal.ofReal (1 + p.q/8) := by
  have hP := N24_5.planeLaw_rayLaw hp
  filter_upwards [hP.2.1,ae_nonzero_rayLaw hp,
    ae_inward_mem hp.2 hP (measurableSet_dimEv (1+p.q/8)) fun w x hx =>
      ae_mem_dimEv (μ := -p.μ) (w := w) ⟨hp.1,hq⟩ hp.2 hx] with e he hn hev
  exact dimH_range_le he.1 hn (by linarith [hp.1]) hev

end IGBlueprint.Lib.N28_4Fin
