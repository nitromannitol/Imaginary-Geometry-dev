import MoT.S03A8B
import MoT.S03A6B

/-!
# 12.N, part B: a fixed null set has no area and no length

First the free field: the mean of its area is absolutely continuous (3.A5), and the same for the length of the lateral field on `ℝ ∖ {0}`; the
point `0` is no atom (3.A5). Then the local field of a cell, which is the free field plus a continuous function (3.F2), and from it the class,
by `S03A2.dom_event`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S12N

open MoT.Anc MoT.S03A2 MoT.S03A1B

variable {γ : ℝ} {U V : Window}

/-! ## Area -/

/-- The field is good and `N` has no area. -/
def GoodA (γ : ℝ) (N : Set ℂ) {U : Window} (h : Fld U) : Prop := AreaGood γ h ∧ qArea γ h N = 0

theorem GoodA.add {N : Set ℂ} {h : Fld U} (H : GoodA γ N h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : GoodA γ N (h + regular U u) :=
  ⟨(area_weyl H.1 hu).1, S03A8.add_ac H.1 hu H.2⟩

theorem GoodA.loc {N : Set ℂ} (hVU : V ≤ U) {h : Fld U} (H : GoodA γ N h) : GoodA γ N (restrictField V h) := by
  refine ⟨(area_loc hVU H.1).1, ?_⟩
  rw [(area_loc hVU H.1).2]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self H.2

theorem goodA_glue {N : Set ℂ} {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i)) {h : Fld U}
    (H : ∀ i, GoodA γ N (restrictField (W i) h)) : GoodA γ N h := by
  have G : AreaGood γ h := area_glue hW hUW fun i => (H i).1
  refine ⟨G, measure_mono_null (t := (points U)ᶜ ∪ ⋃ i, N ∩ points (W i)) (fun z hz => ?_)
    (measure_union_null G.lim.1 (measure_iUnion_null fun i => ?_))⟩
  · by_cases hU : z ∈ points U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW hU)
      exact Or.inr (mem_iUnion.2 ⟨i, hz, hi⟩)
    · exact Or.inl hU
  · have h1 := (H i).2
    rw [(area_loc (hW i) G).2, Measure.restrict_apply' (show MeasurableSet (points (W i)) from (W i).isOpen.measurableSet)] at h1
    exact h1

/-- The free field on the plane: by the mean formula. -/
theorem free_area (hγ : γ ∈ Ioo 0 2) {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) : ∀ᵐ h ∂S03A8.freeLaw, GoodA γ N h := by
  let g : ℂ → ℂ → ℝ := fun z w => -S03F1.pot S03F1.kerC S03F1.circ z - S03F1.pot S03F1.kerC S03F1.circ w +
    ∫ u, S03F1.pot S03F1.kerC S03F1.circ u ∂S03F1.circ
  have hc := S03F1.circ_pin.1.cont
  have hg : Cont2 g (points ⊤) :=
    (((hc.comp continuous_fst).neg.sub (hc.comp continuous_snd)).add continuous_const).continuousOn
  have hk : S03F1.pinKer S03F1.kerC S03F1.circ = bulkKer g := by
    funext z w; simp only [S03F1.pinKer, bulkKer, g, S03F1.kerC]; ring
  have h1 := (S03A5.mean hγ).1 ⊤ g S03A8.freeLaw hg (hk ▸ S03A8.freeLaw_gauss) S03A8.freeLaw_loc N (subset_univ _) hN
  rw [setLIntegral_measure_zero _ _ h0] at h1
  filter_upwards [area_class hγ ⊤ S03A8.freeLaw S03A8.freeLaw_loc,
    (lintegral_eq_zero_iff ((Measure.measurable_coe hN).comp ((S03A2M.choice_borel γ).1 ⊤).1)).1 h1] with h h2 h3
  exact ⟨h2.self, h3⟩

theorem zb_area (hγ : γ ∈ Ioo 0 2) {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) {z : ℂ} {r : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fld (ballW z r)} (hZ : LQGMetric.IsZeroBoundaryGFF (ballW z r) Z P) : ∀ᵐ ω ∂P, GoodA γ N (Z ω) := by
  have := S03A8.freeLaw_gauss.1
  obtain ⟨Y, u, hY, hu, he⟩ := S03S2.split_cell .plane S03A8.freeLaw_free (.disk z r) le_top le_top
  have h1 : ∀ᵐ h ∂S03A8.freeLaw, GoodA γ N (U := ballW z r) (Y h) := by
    filter_upwards [he, free_area hγ hN h0] with h h2 h3
    obtain ⟨g, c, hg, e⟩ := hu h
    have hw : ContinuousOn (u h) (points (ballW z r)) := by
      rw [e]
      refine ContinuousOn.add ?_ continuousOn_const
      rcases hg with hg | rfl
      · exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
      · exact continuousOn_const
    have h4 := S03A8.fld_cancel (U := ballW z r) hw h2
    rw [h4]
    exact (h3.loc (V := ballW z r) le_top).add hw.neg
  have hY' : LQGMetric.IsZeroBoundaryGFF (ballW z r) Y S03A8.freeLaw := hY
  have h2 := S03F2.ae_law hY'.measurable h1
  rw [LQGMetric.IsZeroBoundaryGFF.map_eq hY' hZ] at h2
  exact ae_of_ae_map hZ.measurable.aemeasurable h2

/-- **A fixed null set has no area**, for almost every field of the class. -/
theorem area_null (hγ : γ ∈ Ioo 0 2) {μ : Measure (Fld U)} (hμ : LocGFF U μ) {N : Set ℂ} (h0 : volume N = 0) :
    ∀ᵐ h ∂μ, qArea γ h N = 0 := by
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ h ∂μ, GoodA γ (toMeasurable volume N) (restrictField (ballW (z i) (r i)) h) := fun i => by
    have : LocallyCompactSpace (points (ballW (z i) (r i))) := (ballW (z i) (r i)).isOpen.locallyCompactSpace
    refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable ?_
    exact dom_event (A := points (ballW (z i) (r i))) (E := id) (Good := fun h => GoodA γ (toMeasurable volume N) h)
      (ballW (z i) (r i)).isOpen.measurableSet subset_rfl subset_closure measurable_id (fun h u hu hh => hh.add hu)
      (fun Ω _ P Z hZ => zb_area hγ (measurableSet_toMeasurable _ _) (by rwa [measure_toMeasurable]) (S03S2.gff_iff_zb.1 hZ).2)
      (S03S2.domGFF_iff.1 (hd i))
  filter_upwards [ae_all_iff.2 h1] with h hh
  exact measure_mono_null (subset_toMeasurable _ _) (goodA_glue hW hc hh).2

/-! ## Length -/

/-- The field is good at the edge `J` and `N` has no length. -/
def GoodE (γ : ℝ) (J N : Set ℝ) {U : Window} (h : Fld U) : Prop := EdgeEvent γ J h ∧ edgeLen γ J h N = 0

theorem GoodE.add {J N : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : GoodE γ J N h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U ∪ onLine J)) : GoodE γ J N (h + regular U u) := by
  refine ⟨(edge_weyl hJ H.1 hu).1, ?_⟩
  rw [(edge_weyl hJ H.1 hu).2]
  exact withDensity_absolutelyContinuous _ _ H.2

theorem GoodE.loc {I J N : Set ℝ} (hVU : V ≤ U) (hI : FlatEdge V I) (hIJ : I ⊆ J) {h : Fld U} (H : GoodE γ J N h) :
    GoodE γ I N (restrictField V h) := by
  refine ⟨(edge_loc hVU hI hIJ H.1).1, ?_⟩
  rw [(edge_loc hVU hI hIJ H.1).2]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self H.2

/-- The other way: `h` is `h + u` minus `u`. -/
theorem GoodE.sub {J N : Set ℝ} (hJ : FlatEdge U J) {h k : Fld U} {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J))
    (he : k = h + regular U u) (H : GoodE γ J N k) : GoodE γ J N h := by
  rw [S03A8.fld_cancel (hu.mono subset_union_left) he]
  exact H.add hJ hu.neg

/-- The law of the free field on the half-plane, pinned at the unit half-circle. -/
def freeH : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)

theorem freeH_free : S03F1.IsFree hWin S03F1.kerH freeH (id : HField → HField) := (S03S2.free_pinned .half S03F1.semi_pin.1).2

/-- The lateral field on `ℝ ∖ {0}`: by the mean formula. -/
theorem lat_edge (hγ : γ ∈ Ioo 0 2) {N : Set ℝ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ h ∂gaussField hWin latH, GoodE γ {0}ᶜ N h := by
  have hg : Cont2 (fun z w => 2 * S03A6B.lm z w) (points hWin ∪ onLine {0}ᶜ) := continuousOn_const.mul (S03A6B.lm_cont S03A6B.half_ne0)
  have hB : N ∩ {0}ᶜ ⊆ ({0}ᶜ : Set ℝ) := inter_subset_right
  have hBm : MeasurableSet (N ∩ {0}ᶜ : Set ℝ) := hN.inter (measurableSet_singleton 0).compl
  have h1 := (S03A5.mean hγ).2 hWin {0}ᶜ _ _ S03A6B.flat0 hg S03A6B.gauss_latH S03S2.edge_latH _ hB hBm
  rw [setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left h0)] at h1
  filter_upwards [edge_class hγ hWin {0}ᶜ _ S03A6B.flat0 S03S2.edge_latH,
    (lintegral_eq_zero_iff ((Measure.measurable_coe hBm).comp ((S03A2M.choice_borel γ).2 hWin {0}ᶜ S03A6B.flat0).1)).1 h1] with h h2 h3
  refine ⟨h2.self, measure_mono_null (t := N ∩ {0}ᶜ ∪ ({0}ᶜ)ᶜ) (fun x hx => ?_) (measure_union_null h3 h2.self.lim.1)⟩
  by_cases h : x ∈ ({0}ᶜ : Set ℝ)
  exacts [Or.inl ⟨hx, h⟩, Or.inr h]

/-- The free field on the whole line; `0` is not an atom. -/
theorem free_edge (hγ : γ ∈ Ioo 0 2) {N : Set ℝ} (hN : MeasurableSet N) (h0 : volume N = 0) : ∀ᵐ h ∂freeH, GoodE γ univ N h := by
  have hloc : LocGFFEdge hWin univ freeH := by
    have := S03S2.edge_free freeH_free univ
    rwa [Measure.map_id] at this
  have hflat : FlatEdge hWin univ := ⟨isOpen_univ, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩
  obtain ⟨R, mR, hR⟩ := S03S2.lat_half
  have hP : IsProbabilityMeasure freeH := freeH_free.prob
  have hu : ∀ k : HField, ContinuousOn (fun z : ℂ => -(R k (Real.log ‖z‖))) (points hWin ∪ onLine {0}ᶜ) := fun k =>
    ((S03S2.log_cont (R k)).mono S03S2.half_edge).neg
  have h1 := lat_edge hγ hN h0
  rw [hR] at h1
  have h2 := ae_of_ae_map (S03S2.aem_add aemeasurable_id (fun z => (S03S2.meas_path mR _).neg)
    fun k => (hu k).mono subset_union_left) h1
  filter_upwards [h2, edge_class hγ hWin univ freeH hflat hloc, (S03A5.diffuse_support hγ).2 hWin univ freeH hflat hloc] with k h3 h4 h5
  have h6 : GoodE γ {0}ᶜ N k := h3.sub S03A6B.flat0 (hu k) rfl
  have h7 := (edge_loc le_rfl S03A6B.flat0 (subset_univ _) h4.self).2
  rw [Lib.N21_2.restrictField_self] at h7
  refine ⟨h4.self, measure_mono_null (t := N ∩ {0}ᶜ ∪ {0}) (fun x hx => ?_) (measure_union_null ?_ (h5.1 0))⟩
  · by_cases h : x = 0
    exacts [Or.inr h, Or.inl ⟨hx, h⟩]
  · rw [← Measure.restrict_apply' (measurableSet_singleton (0 : ℝ)).compl, ← h7]; exact h6.2

theorem half_sub (x r : ℝ) : points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r)) ⊆ halfA x r := by
  refine union_subset (fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨mem_ball_iff_norm.2 ?_, by simp⟩
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem mixed_edge (hγ : γ ∈ Ioo 0 2) {N : Set ℝ} (hN : MeasurableSet N) (h0 : volume N = 0) {x r : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fld (ballW x r)} (hE : Measurable (S03F1.evenFld (U := ballW x r) (halfBallW x r)))
    (hZ : LQGMetric.IsZeroBoundaryGFF (ballW x r) Z P) :
    ∀ᵐ ω ∂P, GoodE γ (Ioo (x - r) (x + r)) N (S03F1.evenFld (halfBallW x r) (Z ω)) := by
  have hP : IsProbabilityMeasure freeH := freeH_free.prob
  have hle : halfBallW x r ≤ hWin := inf_le_right
  obtain ⟨Y, u, hY, hu, he⟩ := S03S2.split_cell .half freeH_free (.half x r) rfl hle
  have h1 : ∀ᵐ h ∂freeH, GoodE γ (Ioo (x - r) (x + r)) N (U := halfBallW x r) (Y h) := by
    filter_upwards [he, free_edge hγ hN h0] with h h2 h3
    obtain ⟨g, c, hg, e⟩ := hu h
    have hw : ContinuousOn (u h) (points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r))) := by
      rw [e]
      refine ContinuousOn.add ?_ continuousOn_const
      rcases hg with hg | rfl
      · exact fun w hw => (hg.1 w (half_sub x r hw).1).1.continuousAt.continuousWithinAt
      · exact continuousOn_const
    exact (h3.loc hle (flat_half x r) (subset_univ _)).sub (flat_half x r) hw h2
  obtain ⟨hYm, Ω', _, P', Z', hZ', hl⟩ := hY
  have h2 := S03F2.ae_law hYm h1
  have hl' : freeH.map Y = P.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω) := by
    refine hl.trans ?_
    have e1 := Measure.map_map (μ := P') hE hZ'.measurable
    have e2 := Measure.map_map (μ := P) hE hZ.measurable
    exact e1.symm.trans ((congrArg (Measure.map (S03F1.evenFld (halfBallW x r))) (LQGMetric.IsZeroBoundaryGFF.map_eq hZ' hZ)).trans e2)
  rw [hl'] at h2
  exact ae_of_ae_map (hE.comp hZ.measurable).aemeasurable h2

/-- **A fixed null set has no length** on a flat free edge, for almost every field of the class. -/
theorem edge_null (hγ : γ ∈ Ioo 0 2) {J : Set ℝ} {μ : Measure (Fld U)} (hJ : FlatEdge U J) (hμ : LocGFFEdge U J μ) {N : Set ℝ}
    (h0 : volume N = 0) : ∀ᵐ h ∂μ, edgeLen γ J h N = 0 := by
  have hgood := edge_class hγ U J μ hJ hμ
  obtain ⟨x, r, hW, hc, hd⟩ := hμ
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have h1 : ∀ i, ∀ᵐ h ∂μ, GoodE γ (Ioo (x i - r i) (x i + r i)) (toMeasurable volume N) (restrictField (halfBallW (x i) (r i)) h) :=
      fun i => by
    have : LocallyCompactSpace (halfA (x i) (r i)) :=
      (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
    have hs : MapsTo star (points (ballW (x i) (r i))) (points (ballW (x i) (r i))) := fun z hz => by
      have h1 : ‖z - x i‖ < r i := mem_ball_iff_norm.1 hz
      refine mem_ball_iff_norm.2 ?_
      rwa [← norm_star, star_sub, star_star, show star (x i : ℂ) = x i from Complex.conj_ofReal _]
    have hE := S03F1.measurable_evenFld hs (V := halfBallW (x i) (r i)) fun z hz => hz.1
    refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable ?_
    exact dom_event (A := halfA (x i) (r i)) (Good := fun h => GoodE γ (Ioo (x i - r i) (x i + r i)) (toMeasurable volume N) h)
      (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet) (subset_union_left.trans (half_sub _ _)) (halfA_closure _ _) hE
      (fun h u hu hh => hh.add (flat_half _ _) (hu.mono (half_sub _ _)))
      (fun Ω _ P Z hZ => mixed_edge hγ (measurableSet_toMeasurable _ _) (by rwa [measure_toMeasurable]) hE (S03S2.gff_iff_zb.1 hZ).2)
      (S03S2.domMixed_iff.1 (hd i))
  filter_upwards [ae_all_iff.2 h1, hgood] with h hh hG
  refine measure_mono_null (subset_toMeasurable volume N) ?_
  refine measure_mono_null (t := Jᶜ ∪ ⋃ i, toMeasurable volume N ∩ (J ∩ Ioo (x i - r i) (x i + r i))) (fun y hy => ?_)
    (measure_union_null hG.self.lim.1 (measure_iUnion_null fun i => ?_))
  · by_cases hyJ : y ∈ J
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hyJ)
      exact Or.inr (mem_iUnion.2 ⟨i, hy, hyJ, hi⟩)
    · exact Or.inl hyJ
  · have hI : FlatEdge (halfBallW (x i) (r i)) (J ∩ Ioo (x i - r i) (x i + r i)) :=
      ⟨hJ.1.inter isOpen_Ioo, fun y hy => (flat_half (x i) (r i)).2 y hy.2⟩
    rw [← Measure.restrict_apply' hI.1.measurableSet, ← (edge_loc (hW i) hI inter_subset_left hG.self).2]
    have h2 := (hh i).loc le_rfl hI inter_subset_right
    rw [Lib.N21_2.restrictField_self] at h2
    exact h2.2

end MoT.S12N
