import IGBlueprint.Lib.N15_8FinRoot
import IGBlueprint.Lib.N15_8FinContract
import IGBlueprint.Lib.N15_5Closed
import IGBlueprint.Lib.N15_6S

/-!
# Node 15.8: the exchange of the strip arms

`pairLaw k`: the law of the half-plane pair as an image of a product (`pair_plane`, with node 15.5
`pair_swap`). `measurable_reflect`: the reflection of the arms is a measurable involution.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {k ρ : ℝ}

theorem dual_range {K : ℝ} (hK : narrow K) : flowing (dual K) ∧ 2 < dual K := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk2 : 2 < dual K := (lt_div_iff₀ hK0).2 (by linarith [hK.2])
  have hk4 : dual K < 4 := (div_lt_iff₀ hK0).2 (by linarith [hK.1])
  exact ⟨⟨by linarith, hk4⟩, hk2⟩

theorem par_near {K : ℝ} (hK : narrow K) : Par (dual K) (dual K / 2 - 2) := by
  obtain ⟨h1, h2⟩ := dual_range hK
  have h4 := h1.2
  exact ⟨h1, h2, by linarith, by linarith, by linarith, (N15_6P.n15_6_run K hK 0).2⟩

theorem par_far {K : ℝ} (hK : narrow K) : Par (dual K) (dual K - 4) := by
  obtain ⟨h1, h2⟩ := dual_range hK
  have h4 := h1.2
  exact ⟨h1, h2, by linarith, by linarith, by linarith, (N15_6P.n15_6_run K hK 0).2⟩

theorem adj_of_three (hk : 0 < k) (a c : ℝ) : chordal k (three a 0 c) = adjLaw k a c := by
  refine N14_1.chordal_eq_of_cum hk (three_ordered _ _ _) (ordered_adj _ _) fun s r hr => ?_
  cases s with
  | left =>
    rw [three_cum_left _ _ _ hr, add_zero, ite_self, N14_1.cum_list']
    show _ = (if |(0 : ℝ)| ≤ r then a else 0) + 0
    rw [abs_zero, ite_eq_left hr, add_zero]
  | right =>
    rw [three_cum_right _ _ _ hr, N14_1.cum_list']
    show _ = (if |(0 : ℝ)| ≤ r then c else 0) + 0
    rw [abs_zero, ite_eq_left hr, add_zero]

theorem near_law (hk : 0 < k) : chordal k (near k (k/2 - 2)) = adjLaw k (k/2 - 2) (-k/2) := by
  rw [near_eq, show k/2 - 2 - avoid k = 0 from sub_self _]
  exact adj_of_three hk _ _

theorem far_law (hk : 0 < k) : chordal k (far k (k - 4)) = adjLaw k (k - 4) (-k/2) := by
  rw [far_eq, sub_self]
  exact adj_of_three hk _ _

theorem mid_law : chordal k (far k (k/2 - 2)) = chordal k (near k (k - 4)) := by
  rw [far_eq, near_eq]
  rfl

section Rev

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem measurable_rev : Measurable fun c : Curve => c.rev := N17_2Rev.continuous_rev.measurable

end Rev

/-- The pair in a half-plane from its second path and the coordinate of the first. -/
def glueArms (q : Curve × Curve) : Arms := ((inread q).rev, q.1)

theorem measurable_glueArms : Measurable glueArms :=
  (measurable_rev.comp measurable_inread).prodMk measurable_fst

/-- The law of the pair in a half-plane. -/
def pairLaw (k : ℝ) : Measure Arms :=
  ((adjLaw k (k/2 - 2) (-k/2)).prod (adjLaw k (k - 4) (-k/2))).map glueArms

theorem open_line (hk : flowing k) : ∀ᵐ c ∂adjLaw k (k/2 - 2) (-k/2), N15_5Fin.Open .left c := by
  have h := N15_5Fin.open_ae (r := -k/2) hk ⟨by linarith [hk.2], le_rfl⟩
  rwa [show -2 - -k/2 = k/2 - 2 by ring] at h

theorem inread_open {c d : Curve} (h : N15_5Fin.Open .left c) (hd : d.trace ⊆ closure half) :
    inread (c, d) = d.map (incomingChart c) := by
  have ht : (d.map exchange).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange]
    rintro _ ⟨z, hz, rfl⟩
    exact N3_2.mapsTo_exchange (hd hz)
  rw [inread, N15_5Fin.join, ite_eq_left (show (d.map exchange).trace ⊆ closure half from ht)]
  show (d.map exchange).map (fillChart (wallChart .left c)) = _
  rw [N3_2.wall_eq h.spec]
  exact cmap_comp hd N17_2Rev.continuous_exchange.continuousOn (fun _ hz => N3_2.mapsTo_exchange hz)
    h.spec.1.2.2.2.2.1.1.1.2

/-- **The law of the pair is the law of node 15.5.** -/
theorem pair_plane (hk : flowing k) : PlaneArms k (-k/2) (pairLaw k) := by
  have p1 : IsProbabilityMeasure (adjLaw k (k/2 - 2) (-k/2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have p2 : IsProbabilityMeasure (adjLaw k (k - 4) (-k/2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  set A := adjLaw k (k/2 - 2) (-k/2)
  set B := adjLaw k (k - 4) (-k/2)
  have hp : IsProbabilityMeasure (pairLaw k) :=
    (Measure.isProbabilityMeasure_map_iff measurable_glueArms.aemeasurable).2 inferInstance
  have hsnd : (pairLaw k).map Prod.snd = A := by
    unfold pairLaw
    rw [Measure.map_map measurable_snd measurable_glueArms]
    show (A.prod B).map Prod.fst = A
    exact Measure.map_fst_prod.trans (by simp)
  let κ : Curve → Measure Curve := fun c => B.map fun d => (inread (c, d)).rev
  have hr : Measurable fun q : Curve × Curve => (inread q).rev :=
    measurable_rev.comp measurable_inread
  have hκ : Measurable κ := by
    have : κ = fun c => (B.map (Prod.mk c)).map fun q => (inread q).rev := by
      funext c
      rw [Measure.map_map hr measurable_prodMk_left]; rfl
    rw [this]
    exact (Measure.measurable_map _ hr).comp Measurable.map_prodMk_left
  have hK : (fun c => (inChart ((incident c (-1)).chart ∘ exchange) B).map Curve.rev) =ᵐ[A] κ := by
    filter_upwards [open_line hk] with c hc
    have h1 : ∀ᵐ d ∂B, d.trace ⊆ closure half := N3_2.ae_trace hk.1 (ordered_adj _ _)
    have h2 : inChart ((incident c (-1)).chart ∘ exchange) B = B.map fun d => inread (c, d) :=
      Measure.map_congr (h1.mono fun d hd => (inread_open hc hd).symm)
    rw [h2]
    exact Measure.map_map measurable_rev
      (show Measurable fun d => inread (c, d) from measurable_inread.comp measurable_prodMk_left)
  refine ⟨hp, ⟨measurable_snd.aemeasurable, ?_⟩, measurable_snd.aemeasurable,
    measurable_fst.aemeasurable, ?_, ?_, fun S T hS hT => ?_⟩
  · rw [hsnd, show -2 - -k/2 = k/2 - 2 by ring]
  · rw [hsnd]; exact hκ.aemeasurable.congr hK.symm
  · rw [hsnd]
    filter_upwards [hK] with c hc
    rw [hc]
    exact (Measure.isProbabilityMeasure_map_iff
      (hr.comp measurable_prodMk_left).aemeasurable).2 inferInstance
  · have e1 : ∫⁻ ω in Prod.snd ⁻¹' S, ((inChart ((incident ω.2 (-1)).chart ∘ exchange) B).map
        Curve.rev) T ∂pairLaw k = ∫⁻ c in S, κ c T ∂A := by
      rw [← hsnd, setLIntegral_map (f := fun c => κ c T) hS
        ((Measure.measurable_coe hT).comp hκ) measurable_snd]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      rw [← hsnd] at hK
      exact (ae_of_ae_map measurable_snd.aemeasurable hK).mono fun ω h =>
        congrArg (fun m : Measure Curve => m T) h
    show pairLaw k (Prod.snd ⁻¹' S ∩ Prod.fst ⁻¹' T) = _
    rw [e1]
    unfold pairLaw
    rw [Measure.map_apply measurable_glueArms ((measurable_snd hS).inter (measurable_fst hT)),
      Measure.prod_apply (measurable_glueArms ((measurable_snd hS).inter (measurable_fst hT))),
      ← lintegral_indicator hS]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ S
    · rw [indicator_of_mem hc]
      show _ = (B.map fun d => (inread (c, d)).rev) T
      rw [Measure.map_apply (show Measurable fun d => (inread (c, d)).rev from
        hr.comp measurable_prodMk_left) hT]
      congr 1
      ext d
      exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
    · rw [indicator_of_notMem hc]
      convert measure_empty (μ := B)
      ext d
      exact ⟨fun h => hc h.1, fun h => h.elim⟩

theorem pair_swap {K : ℝ} (hK : narrow K) :
    (pairLaw (dual K)).map exchangeArms = pairLaw (dual K) := by
  obtain ⟨h1, -⟩ := dual_range hK
  exact ((N15_5Fin.n15_5 K hK (-dual K/2) ⟨by linarith [h1.2], le_rfl⟩).2 _ (pair_plane h1)).2.1 rfl

/-! ### The reflection of the strip arms -/

theorem reflect_invol (a : Arms) : reflectArms (reflectArms a) = a := by
  have h : ∀ c : Curve, ((c.rev.map stripMirror).rev).map stripMirror = c := by
    intro c
    rw [N3_2.rev_map isCompact_univ (subset_univ _) sm_cont.continuousOn, N14_1.rev_rev_curve,
      map_comp sm_cont sm_cont]
    exact map_ident c sm_invol
  exact Prod.ext (h a.1) (h a.2)

theorem measurable_reflect : Measurable reflectArms :=
  (((N61_1.measurable_cmap sm_cont).comp measurable_rev).comp measurable_snd).prodMk
    (((N61_1.measurable_cmap sm_cont).comp measurable_rev).comp measurable_fst)

end IGBlueprint.Lib.N15_8Fin
