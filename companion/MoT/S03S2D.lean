import MoT.S03S2C

/-!
# 3.S2, part D: covers; the class is stable under random continuous additions

`locGFF_of`, `locGFFEdge_of`: enough is one cell around each point. `locGFF_add`, `locGFFEdge_add`: additions.
`locGFF_chg`: charts in the interior.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

/-! ## Empty cells and covers -/

theorem dom_empty {D B : Window} (E : Fld D → Fld B) (A : Set ℂ) (μ : Measure (Fld B)) (hB : points B = ∅)
    (hD : Bornology.IsBounded (points D)) : Dom D B E A μ := by
  have hs : ∀ a b : Fld B, a = b := fun a b => fext fun φ => by
    have h : φ = 0 := by
      ext z
      exact S03F1.test_off φ (by rw [hB]; exact notMem_empty z)
    rw [h, map_zero, map_zero]
  have : Subsingleton (Fld B) := ⟨hs⟩
  have hG := Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded hD) (zero_loc D)
  have hP := hG.1
  have hm : Measurable fun ω => E (id ω) + regular B ((fun _ _ => 0 : Fld D → ℂ → ℝ) ω) := measurable_of_subsingleton_codomain _
  refine ⟨Fld D, inferInstance, gffLaw D fun _ => 0, id, fun _ _ => 0, hG, fun _ => continuousOn_const, hm.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs' h0 => ?_
  rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, measure_empty]
  · exfalso
    have hu : s = univ := eq_univ_of_forall fun b => hs a b ▸ ha
    rw [Measure.map_apply hm hs', hu, preimage_univ, measure_univ] at h0
    exact one_ne_zero h0

theorem empty_ball (z : ℂ) : points (ballW z (-1)) = ∅ := Metric.ball_eq_empty.2 (by norm_num)

theorem empty_half (x : ℝ) : points (halfBallW x (-1)) = ∅ :=
  eq_empty_of_subset_empty fun z hz => by have := (half_le x (-1)) hz; rw [← empty_ball (x : ℂ)]; exact this

theorem locGFF_of {U : Window} {μ : Measure (Fld U)}
    (h : ∀ z ∈ points U, ∃ r > 0, Metric.closedBall z r ⊆ points U ∧ DomGFF (ballW z r) (μ.map (restrictField (ballW z r)))) :
    LocGFF U μ := by
  choose! r h1 h2 h3 using h
  obtain ⟨t, htU, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := points U) (f := fun z => Metric.ball z (r z))
    fun z hz => nhdsWithin_le_nhds (Metric.ball_mem_nhds z (h1 z hz))
  rcases t.eq_empty_or_nonempty with h0 | h0
  · refine ⟨fun _ => 0, fun _ => -1, fun _ => ?_, ?_, fun _ => ?_⟩
    · rw [Metric.closedBall_eq_empty.2 (by norm_num)]; exact empty_subset _
    · rw [h0] at ht
      exact ht.trans (by simp)
    · exact domGFF_iff.2 (dom_empty _ _ _ (empty_ball 0) (by rw [empty_ball]; exact Bornology.isBounded_empty))
  · obtain ⟨f, hf⟩ := htc.exists_eq_range h0
    have hU : ∀ i, f i ∈ points U := fun i => htU (hf ▸ mem_range_self i)
    refine ⟨f, fun i => r (f i), fun i => h2 _ (hU i), ht.trans ?_, fun i => h3 _ (hU i)⟩
    rw [hf, biUnion_range]

theorem locGFFEdge_of {U : Window} {J : Set ℝ} {μ : Measure (Fld U)}
    (h : ∀ x ∈ J, ∃ r > 0, points (halfBallW x r) ⊆ points U ∧ DomMixed x r (μ.map (restrictField (halfBallW x r)))) :
    LocGFFEdge U J μ := by
  choose! r h1 h2 h3 using h
  obtain ⟨t, htU, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := J) (f := fun x => Ioo (x - r x) (x + r x))
    fun x hx => nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [h1 x hx]) (by linarith [h1 x hx]))
  rcases t.eq_empty_or_nonempty with h0 | h0
  · refine ⟨fun _ => 0, fun _ => -1, fun _ => ?_, ?_, fun _ => ?_⟩
    · rw [empty_half]; exact empty_subset _
    · rw [h0] at ht
      exact ht.trans (by simp)
    · exact domMixed_iff.2 (dom_empty _ _ _ (empty_half 0) (by rw [empty_ball]; exact Bornology.isBounded_empty))
  · obtain ⟨f, hf⟩ := htc.exists_eq_range h0
    have hU : ∀ i, f i ∈ J := fun i => htU (hf ▸ mem_range_self i)
    refine ⟨f, fun i => r (f i), fun i => h2 _ (hU i), ht.trans ?_, fun i => h3 _ (hU i)⟩
    rw [hf, biUnion_range]

/-! ## Random additions -/

section Add
variable {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {u : Ω → ℂ → ℝ}

theorem meas_reg_cont (mu : ∀ z, Measurable fun ω => u ω z) (cu : ∀ ω, ContinuousOn (u ω) (points U)) :
    Measurable fun ω => regular U (u ω) := by
  have : LocallyCompactSpace (points U) := U.isOpen.locallyCompactSpace
  have h1 := (meas_reg_fromC (W := U) (A := points U) U.isOpen.measurableSet (subset_refl (points U))).comp (meas_toC mu cu)
  convert h1 using 2 with ω
  exact reg_congr (fromC_toC (cu ω)).symm

theorem aem_add (hh : AEMeasurable h P) (mu : ∀ z, Measurable fun ω => u ω z) (cu : ∀ ω, ContinuousOn (u ω) (points U)) :
    AEMeasurable (fun ω => h ω + regular U (u ω)) P := by
  have hr := meas_reg_cont mu cu
  have h1 : Measurable fun p : Fld U × Fld U => p.1 + p.2 := meas_add measurable_fst measurable_snd
  exact h1.comp_aemeasurable (hh.prodMk hr.aemeasurable)

/-- One cell. -/
theorem dom_cell [SFinite P] {D B : Window} {E : Fld D → Fld B} {A : Set ℂ} [LocallyCompactSpace A] (hA : MeasurableSet A)
    (hBU : B ≤ U) (hBA : points B ⊆ A) (hh : AEMeasurable h P) (mu : ∀ z, Measurable fun ω => u ω z)
    (cu : ∀ ω, ContinuousOn (u ω) (points U)) (cA : ∀ ω, ContinuousOn (u ω) A)
    (H : Dom D B E A ((P.map h).map (restrictField B))) :
    Dom D B E A ((P.map fun ω => h ω + regular U (u ω)).map (restrictField B)) := by
  have hr := Lib.N2_3R.measurable_restrictField hBU
  rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hh] at H
  rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (aem_add hh mu cu)]
  have h1 := Dom.add hA hBA (hr.comp_aemeasurable hh) (meas_toC mu cA) H
  convert h1 using 2
  funext ω
  show restrictField B (h ω + regular U (u ω)) = restrictField B (h ω) + _
  rw [rest_add hBU, rest_reg hBU (loc_cont (cu ω)), reg_congr ((fromC_toC (cA ω)).mono hBA)]

theorem locGFF_add' [SFinite P] (hh : AEMeasurable h P) (mu : ∀ z, Measurable fun ω => u ω z)
    (cu : ∀ ω, ContinuousOn (u ω) (points U)) (H : LocGFF U (P.map h)) :
    LocGFF U (P.map fun ω => h ω + regular U (u ω)) := by
  obtain ⟨z, r, h1, h2, h3⟩ := H
  refine ⟨z, r, h1, h2, fun i => ?_⟩
  have hB : ballW (z i) (r i) ≤ U := Metric.ball_subset_closedBall.trans (h1 i)
  have : LocallyCompactSpace (points (ballW (z i) (r i))) := (ballW (z i) (r i)).isOpen.locallyCompactSpace
  exact domGFF_iff.2 (dom_cell (ballW (z i) (r i)).isOpen.measurableSet hB subset_rfl hh mu cu (fun ω => (cu ω).mono hB)
    (domGFF_iff.1 (h3 i)))

/-- At a point of the edge all small half-disks are cells. -/
theorem edge_pt {J : Set ℝ} {μ : Measure (Fld U)} (H : LocGFFEdge U J μ) {x : ℝ} (hx : x ∈ J) :
    ∃ ρ > 0, ∀ r ≤ ρ, points (halfBallW x r) ⊆ points U ∧ DomMixed x r (μ.map (restrictField (halfBallW x r))) := by
  obtain ⟨y, s, h1, h2, h3⟩ := H
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 hx)
  have hxb : (x : ℂ) ∈ Metric.ball (y i : ℂ) (s i) := by
    rw [Metric.mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball _ hxb
  refine ⟨ρ, hρ, fun r hr => ?_⟩
  have hs : Metric.ball (x : ℂ) r ⊆ Metric.ball (y i : ℂ) (s i) := (Metric.ball_subset_ball hr).trans hb
  have hle : halfBallW x r ≤ halfBallW (y i) (s i) := inf_le_inf_right _ hs
  refine ⟨fun z hz => h1 i (hle hz), ?_⟩
  have h4 := domMixed_chg 1 (Ψ := id) (x := y i) (r := s i) (y := x) (s := r) (conf_incl hs) (fun z hz => ⟨hs hz.1, hz.2⟩)
    (fun z hz => hle hz) (fun z _ => rfl) (h3 i)
  have e : (chg 1 (halfBallW x r) id : Fld (halfBallW (y i) (s i)) → _) = restrictField (halfBallW x r) :=
    funext fun k => chg_incl 1 hle k
  rw [e, Measure.map_map (Lib.N2_3R.measurable_restrictField hle) (Lib.N2_3R.measurable_restrictField (h1 i))] at h4
  convert h4 using 2
  funext k
  exact (rest_rest hle (h1 i) k).symm

theorem locGFFEdge_add' [SFinite P] {J : Set ℝ} (hJ : IsOpen J) (hh : AEMeasurable h P) (mu : ∀ z, Measurable fun ω => u ω z)
    (cu : ∀ ω, ContinuousOn (u ω) (points U ∪ onLine J)) (H : LocGFFEdge U J (P.map h)) :
    LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω)) := by
  refine locGFFEdge_of fun x hx => ?_
  obtain ⟨ρ, hρ, h1⟩ := edge_pt H hx
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hJ x hx
  obtain ⟨h3, h4⟩ := h1 (min ρ δ) (min_le_left _ _)
  refine ⟨min ρ δ, lt_min hρ hδ, h3, ?_⟩
  set r := min ρ δ
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have : LocallyCompactSpace (Metric.ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} : Set ℂ) :=
    (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
  refine domMixed_iff.2 (dom_cell (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet) h3
    (fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩) hh mu (fun ω => (cu ω).mono subset_union_left)
    (fun ω => (cu ω).mono fun z hz => ?_) (domMixed_iff.1 h4))
  rcases (show 0 ≤ z.im from hz.2).lt_or_eq with h0 | h0
  · exact Or.inl (h3 ⟨hz.1, h0⟩)
  · refine Or.inr ⟨z.re, h2 ?_, Complex.ext (by simp) (by simpa using h0)⟩
    have h5 : dist z x < r := hz.1
    have h6 : dist z.re x ≤ dist z x := by
      rw [Real.dist_eq, Complex.dist_eq]; simpa using Complex.abs_re_le_norm (z - x)
    exact Metric.mem_ball.2 ((h6.trans_lt h5).trans_le (min_le_right _ _))

/-- Almost sure continuity is enough. -/
theorem fix_ae {A : Set ℂ} (mu : ∀ z, Measurable fun ω => u ω z) (cu : ∀ᵐ ω ∂P, ContinuousOn (u ω) A) :
    ∃ u' : Ω → ℂ → ℝ, (∀ z, Measurable fun ω => u' ω z) ∧ (∀ ω, ContinuousOn (u' ω) A) ∧ ∀ᵐ ω ∂P, u' ω = u ω := by
  obtain ⟨G, hG, mG, hG0⟩ := ae_iff_exists_measurableSet_conull cu
  refine ⟨fun ω z => if ω ∈ G then u ω z else 0, fun z => Measurable.ite mG (mu z) measurable_const, fun ω => ?_, ?_⟩
  · by_cases h : ω ∈ G
    · simpa only [h, ↓reduceIte] using hG ω h
    · simp only [h, ↓reduceIte]; exact continuousOn_const
  · filter_upwards [hG0] with ω h
    simp only [h, ↓reduceIte]

theorem locGFF_add [SFinite P] (hh : AEMeasurable h P) (mu : ∀ z, Measurable fun ω => u ω z)
    (cu : ∀ᵐ ω ∂P, ContinuousOn (u ω) (points U)) (H : LocGFF U (P.map h)) :
    LocGFF U (P.map fun ω => h ω + regular U (u ω)) := by
  obtain ⟨u', h1, h2, h3⟩ := fix_ae mu cu
  have he : (fun ω => h ω + regular U (u ω)) =ᵐ[P] fun ω => h ω + regular U (u' ω) := h3.mono fun ω h => by simp only [h]
  rw [Measure.map_congr he]
  exact locGFF_add' hh h1 h2 H

theorem locGFFEdge_add [SFinite P] {J : Set ℝ} (hJ : IsOpen J) (hh : AEMeasurable h P) (mu : ∀ z, Measurable fun ω => u ω z)
    (cu : ∀ᵐ ω ∂P, ContinuousOn (u ω) (points U ∪ onLine J)) (H : LocGFFEdge U J (P.map h)) :
    LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω)) := by
  obtain ⟨u', h1, h2, h3⟩ := fix_ae mu cu
  have he : (fun ω => h ω + regular U (u ω)) =ᵐ[P] fun ω => h ω + regular U (u' ω) := h3.mono fun ω h => by simp only [h]
  rw [Measure.map_congr he]
  exact locGFFEdge_add' hJ hh h1 h2 H

end Add

/-! ## Charts in the interior -/

theorem locGFF_chg (γ : ℝ) {U V : Window} {μ : Measure (Fld U)} {ψ : ℂ → ℂ} (hψ : Conf ψ V U) (H : LocGFF U μ) :
    LocGFF V (μ.map (chg γ V ψ)) := by
  obtain ⟨z, r, h1, h2, h3⟩ := H
  refine locGFF_of fun w hw => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 (hψ.maps hw))
  have hB : ballW (z i) (r i) ≤ U := Metric.ball_subset_closedBall.trans (h1 i)
  have ho : IsOpen (points V ∩ ψ ⁻¹' Metric.ball (z i) (r i)) :=
    hψ.diff.continuousOn.isOpen_inter_preimage V.isOpen Metric.isOpen_ball
  obtain ⟨s, hs, hsb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds ⟨hw, hi⟩)
  have hsV : Metric.closedBall w s ⊆ points V := hsb.trans inter_subset_left
  have hle : ballW w s ≤ V := Metric.ball_subset_closedBall.trans hsV
  have hc : Conf ψ (ballW w s) (ballW (z i) (r i)) :=
    ⟨hψ.diff.mono hle, hψ.inj.mono hle, fun y hy => (hsb (Metric.ball_subset_closedBall hy)).2⟩
  refine ⟨s, hs, hsV, ?_⟩
  have h4 := domGFF_chg γ (show Bornology.IsBounded (points (ballW (z i) (r i))) from Metric.isBounded_ball) hc (h3 i)
  rw [Measure.map_map (measurable_chg γ hc) (Lib.N2_3R.measurable_restrictField hB)] at h4
  rw [Measure.map_map (Lib.N2_3R.measurable_restrictField hle) (measurable_chg γ hψ)]
  convert h4 using 2
  funext k
  exact (rest_chg γ hψ hle k).trans (chg_rest γ hc hB k).symm

end MoT.S03S2
