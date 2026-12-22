import IGBlueprint.Lib.N15_8FinRest
import IGBlueprint.Lib.N15_8FinBack

/-!
# Node 15.8: the rest of the path in the pocket, read in the pocket of the arm

`inread (r,d)`, `outread (x,l)`, `pread (y,e)`: the three readings as measurable maps of pairs of curves.
`strip_eq`: the law `stripArms` is the image of a product of two chordal laws.
`rest_law`: for fixed good `y` and cut `c`, the law of the rest of the path, read in the pocket of `y`, is
the law of the second arm of `r`, read in the pocket of `x`.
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

theorem cmap_comp {c : Curve} (hc : c.trace ⊆ closure half) {f g : SphereMap}
    (hf : ContinuousOn f (closure half)) (hm : MapsTo f (closure half) (closure half))
    (hg : ContinuousOn g (closure half)) : (c.map f).map g = c.map (g ∘ f) :=
  N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc hf hm hg

/-- The path `d` in the pocket of `r`. -/
def inread (q : Curve × Curve) : Curve := N15_5Fin.join .left (q.1, q.2.map exchange)

theorem measurable_inread : Measurable inread :=
  (N15_5Fin.measurable_join .left).comp (measurable_fst.prodMk
    ((N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp measurable_snd))

theorem Inc.fill {r : Curve} {q : Pocket} (h : Inc r q) :
    fillChart (wallChart .left r) = q.chart := by
  have hp : N9_8.ispec r (Side.left).sign q := by
    rw [show Side.left.sign = -1 from rfl]; exact h.spec
  exact N3_2.wall_eq hp

theorem Inc.cont {r : Curve} {q : Pocket} (h : Inc r q) :
    ContinuousOn (incomingChart r) (closure half) := h.strip.1.1.2

theorem Inc.maps {r : Curve} {q : Pocket} (h : Inc r q) :
    MapsTo (incomingChart r) (closure half) (closure half) :=
  N17_2Comp.chart_mapsTo h.strip ((N6_6Region.dom_in h.spec.1).trans sdiff_subset)

theorem inread_eq {r d : Curve} {q : Pocket} (h : Inc r q) (hd : d.trace ⊆ closure half) :
    inread (r, d) = d.map (incomingChart r) := by
  have ht : (d.map exchange).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange]
    rintro _ ⟨z, hz, rfl⟩
    exact N3_2.mapsTo_exchange (hd hz)
  rw [inread, N15_5Fin.join, ite_eq_left (show (d.map exchange).trace ⊆ closure half from ht)]
  show (d.map exchange).map (fillChart (wallChart .left r)) = _
  rw [h.fill, h.eq]
  exact cmap_comp hd N17_2Rev.continuous_exchange.continuousOn (fun _ hz => N3_2.mapsTo_exchange hz)
    h.spec.1.2.2.2.2.1.1.1.2

/-- The path `l` in the pocket of `x`. -/
def outread (q : Curve × Curve) : Curve := N15_5Fin.join .right (q.1, q.2.map up)

theorem measurable_outread : Measurable outread :=
  (N15_5Fin.measurable_join .right).comp (measurable_fst.prodMk
    ((N61_1.measurable_cmap cont_up).comp measurable_snd))

theorem outread_eq {x l : Curve} (hl : l.trace ⊆ closure half) : outread (x, l) = l.map (out x) :=
  join_out hl

/-- The path `e` in the pocket of `y`. -/
def pread (q : Curve × Curve) : Curve := (N15_5Fin.join .left (q.1, q.2.map turn)).map up

theorem measurable_pread : Measurable pread :=
  (N61_1.measurable_cmap cont_up).comp ((N15_5Fin.measurable_join .left).comp (measurable_fst.prodMk
    ((N61_1.measurable_cmap cont_turn).comp measurable_snd)))

theorem pread_eq {y e : Curve} {p : Pocket} (h : Inn y p) (he : e.trace ⊆ closure half) :
    pread (y, e) = e.map (up ∘ inn y) := join_inn h he

theorem incoming_eq {r : Curve} {q : Pocket} (h : Inc r q) : incoming k r = endw k 1 := by
  unfold incoming endw
  rw [h.old]

theorem endw_sub (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ d ∂chordal k (endw k a), d.trace ⊆ closure half := N3_2.ae_trace hk (endw_ordered ha)

theorem endw_prob (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) : IsProbabilityMeasure (chordal k (endw k a)) :=
  StageLaw.isProbabilityMeasure_chordal hk (endw_ordered ha)

theorem read_law (hk : 0 < k) {r : Curve} (h : landed r) :
    chordIn (incomingChart r) k (incoming k r) =
      (chordal k (endw k 1)).map fun d => inread (r, d) := by
  have hi := exists_inc h
  rw [incoming_eq hi]
  show (chordal k (endw k 1)).map _ = _
  exact Measure.map_congr ((endw_sub hk zero_le_one).mono fun d hd => (inread_eq hi hd).symm)

theorem out_ordered : (outgoing k).ordered := by
  rw [outgoing_eq]; exact three_ordered _ _ _

/-- **The strip arms as an image of a product.** -/
theorem strip_eq (hk : 0 < k) (hO : ∀ᵐ c ∂chordal k (outgoing k), landed c) :
    stripArms k = ((chordal k (outgoing k)).prod (chordal k (endw k 1))).map
      fun z => (z.1, inread z) := by
  have p1 : IsProbabilityMeasure (chordal k (outgoing k)) :=
    StageLaw.isProbabilityMeasure_chordal hk out_ordered
  have p2 := endw_prob (k := k) hk zero_le_one
  set μ := chordal k (outgoing k)
  set ν := chordal k (endw k 1)
  have hsec : ∀ r, Measurable fun d => inread (r, d) := fun r =>
    measurable_inread.comp measurable_prodMk_left
  have hm : Measurable fun z : Curve × Curve => (z.1, inread z) :=
    measurable_fst.prodMk measurable_inread
  have e : (fun r => (chordIn (incomingChart r) k (incoming k r)).map (Prod.mk r)) =ᵐ[μ]
      fun r => (ν.map (Prod.mk r)).map (fun z => (z.1, inread z)) := by
    filter_upwards [hO] with r hr
    rw [read_law hk hr, Measure.map_map measurable_prodMk_left (hsec r),
      Measure.map_map hm measurable_prodMk_left]
    rfl
  show μ.bind _ = _
  have hK : Measurable fun r => (ν.map (Prod.mk r)).map fun z : Curve × Curve => (z.1, inread z) :=
    (Measure.measurable_map _ hm).comp Measurable.map_prodMk_left
  refine Measure.ext fun A hA => ?_
  rw [Measure.bind_apply hA (hK.aemeasurable.congr e.symm), Measure.map_apply hm hA,
    Measure.prod_apply (hm hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [e] with r hr
  rw [hr, Measure.map_apply hm hA, Measure.map_apply measurable_prodMk_left (hm hA)]

theorem dil_endw {d a : ℝ} (h : d * a = 1) : N61_1.wdil d (endw k a) = endw k 1 := by
  simp [N61_1.wdil, endw, h]

/-- **The rest of the path, read in the pocket of `y`, is the second arm of `r`, read in the pocket
of `x`.** -/
theorem rest_law (hk : 0 < k) {y v x r : Curve} {p₁ p₂ q : Pocket} {υ σ τ : ℝ} (h1 : Inn y p₁)
    (hav : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace) (h2 : Out x p₂) (hq : Inc r q) (hv : Good v)
    (hc : Cut v υ) (hJ : Joined x (y.map up) σ τ)
    (hs : (v.part 0 υ).map (up ∘ inn y) = x.part 0 σ)
    (hr : r.map (out x) = (y.map up).part 0 τ) {U : Region} {f : SphereMap} {a : ℝ}
    (hU : IsComp (half \ (v.part 0 υ).trace) U) (hf : ChordChart f U (v.part 0 υ).finish pole)
    (hm : CarriesMark f (v.part 0 υ) 0 a) {ν : Measure Curve}
    (hν : HasLawOn (chordal k (endw k a)) (fun d => d.map f) ν) :
    ν.map (fun e => pread (y, e)) =
      (chordal k (endw k 1)).map fun d => outread (x, inread (r, d)) := by
  obtain ⟨d, hd, hda, hE⟩ := tail_charts h1 hav h2 hq hv hc hJ hs hr hU hf hm
  have ha : 0 ≤ a := hm.1
  have hfm : MapsTo f (closure half) (closure half) := by
    have h3 := (show MapsTo f half (closure half) from fun z hz =>
      subset_closure ((comp_closed hU).1 (hf.1.1.2.2.1.mapsTo hz)).1).closure_of_continuousOn hf.1.2
    rwa [closure_closure] at h3
  have hcd : Continuous (dilation d) := N17_2Rev.continuous_dilation hd
  have hP : Measurable fun e => pread (y, e) := measurable_pread.comp measurable_prodMk_left
  have hG : Measurable fun d => outread (x, inread (r, d)) :=
    measurable_outread.comp (measurable_const.prodMk (measurable_inread.comp measurable_prodMk_left))
  rw [← hν.2, AEMeasurable.map_map_of_aemeasurable hP.aemeasurable hν.1, ← dil_endw hda,
    N61_1.chordal_wdil' hk (endw_ordered ha) hd, Measure.map_map hG (N61_1.measurable_cmap hcd)]
  refine Measure.map_congr ?_
  filter_upwards [endw_sub hk ha] with e he
  have he1 : (e.map f).trace ⊆ closure half := by
    rw [N6_4Fin.trace_map_on isClosed_closure.isCompact he hf.1.2]
    rintro _ ⟨z, hz, rfl⟩
    exact hfm (he hz)
  have he2 : (e.map (dilation d)).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of hcd]
    rintro _ ⟨z, hz, rfl⟩
    exact N15_6P.dil_closure hd (he hz)
  have he3 : ((e.map (dilation d)).map (incomingChart r)).trace ⊆ closure half := by
    rw [N6_4Fin.trace_map_on isClosed_closure.isCompact he2 hq.cont]
    rintro _ ⟨z, hz, rfl⟩
    exact hq.maps (he2 hz)
  show pread (y, e.map f) = outread (x, inread (r, e.map (dilation d)))
  rw [pread_eq h1 he1, inread_eq hq he2, outread_eq he3, cmap_comp he hf.1.2 hfm h1.pcont,
    cmap_comp he2 hq.cont hq.maps h2.cont,
    cmap_comp he hcd.continuousOn (N15_6P.dil_closure hd) (h2.cont.comp hq.cont hq.maps)]
  exact N17_2Chart.map_congr he hE

end IGBlueprint.Lib.N15_8Fin
