import MoT.S03A8A
import MoT.S03S2
import MoT.S03A5

/-!
# 3.A8, part B: sections of the free field on the plane, and passage to the class (text 05-field 380-389)

A section is a level set of a continuous function `s` (`Re z`, or `|z - z₀|`) all of whose level sets have Lebesgue measure zero.
`Null γ s h`: the field is good (3.A2) and has no section of positive area. This is kept by continuous additions (`Null.add`), passes to
windows (`Null.loc`) and back from a countable cover (`null_glue`).
For the free field on the whole plane the two independent zero boundary fields come from 3.F2 (`null_plane`). Each disk with its
zero boundary field is a window of the plane up to a harmonic function, so `S03A2.dom_event` gives the class.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A8

open MoT.Anc MoT.S03A2 MoT.S03F1

variable {γ : ℝ} {s : ℂ → ℝ} {U V : Window}

/-- The field is good, and no level set of `s` has positive area. -/
def Null (γ : ℝ) (s : ℂ → ℝ) {U : Window} (h : Fld U) : Prop := AreaGood γ h ∧ ∀ c : ℝ, qArea γ h (s ⁻¹' {c}) = 0

theorem add_ac {h : Fld U} (H : AreaGood γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    qArea γ (h + regular U u) ≪ qArea γ h := by
  rw [(area_weyl H hu).2]; exact withDensity_absolutelyContinuous _ _

theorem Null.add {h : Fld U} (H : Null γ s h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : Null γ s (h + regular U u) :=
  ⟨(area_weyl H.1 hu).1, fun c => add_ac H.1 hu (H.2 c)⟩

theorem Null.loc (hVU : V ≤ U) {h : Fld U} (H : Null γ s h) : Null γ s (restrictField V h) := by
  refine ⟨(area_loc hVU H.1).1, fun c => ?_⟩
  rw [(area_loc hVU H.1).2]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (H.2 c)

theorem null_glue (hs : Continuous s) {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i)) {h : Fld U}
    (H : ∀ i, Null γ s (restrictField (W i) h)) : Null γ s h := by
  have G : AreaGood γ h := area_glue hW hUW fun i => (H i).1
  refine ⟨G, fun c => ?_⟩
  have hm : MeasurableSet (s ⁻¹' {c}) := hs.measurable (measurableSet_singleton c)
  refine measure_mono_null (t := (points U)ᶜ ∪ ⋃ i, s ⁻¹' {c} ∩ points (W i)) (fun z hz => ?_)
    (measure_union_null G.lim.1 (measure_iUnion_null fun i => ?_))
  · by_cases hU : z ∈ points U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW hU)
      exact Or.inr (mem_iUnion.2 ⟨i, hz, hi⟩)
    · exact Or.inl hU
  · rw [← Measure.restrict_apply hm, ← (area_loc (hW i) G).2]
    exact (H i).2 c

theorem fld_cancel {a b : Fld U} {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) (h : a = b + regular U w) :
    b = a + regular U fun z => -w z := by
  refine S03S2.fext fun φ => ?_
  have hn : ContinuousOn (fun z => -w z) (points U) := hw.neg
  rw [h, S03S2.add_app, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hw), S03S2.reg_apply (S03S2.loc_cont hn)]
  simp only [neg_mul, integral_neg]
  ring

/-- The area is finite on compact sets of the window, whether the limit exists or not. -/
theorem area_fin (γ : ℝ) (h : Fld U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) : qArea γ h K < ⊤ := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ
  · obtain ⟨μ, hμ⟩ := H
    exact (qArea_eq hμ).2.1 K hK hKU
  · unfold qArea; rw [dite_eq_right H]; simp

/-! ## The free field on the plane -/

/-- The law of the free field on the plane, pinned at the unit circle. -/
def freeLaw : Measure PlaneField := gaussField ⊤ (pinKer kerC circ)

theorem freeLaw_gauss : IsGaussField ⊤ (pinKer kerC circ) freeLaw := isGaussField_pin .plane circ_pin.1

theorem freeLaw_free : IsFree ⊤ kerC freeLaw (id : PlaneField → PlaneField) := by
  have := freeLaw_gauss.1
  have h1 : IsGauss ⊤ (pinKer kerC circ) freeLaw (id : PlaneField → PlaneField) :=
    (isGauss_iff_law aemeasurable_id).2 (by rw [Measure.map_id]; exact freeLaw_gauss)
  exact h1.free (ker_kerC ⊤) (good_of_pin .plane circ_pin.1)

theorem freeLaw_loc : LocGFF ⊤ freeLaw := (S03S2.fields (γ := 1) ⟨one_pos, one_lt_two⟩).1 ⊤ kerC circ .plane circ_pin.1

/-- "No fixed atom by the mean formula" (3.A5b). -/
theorem free_fixed (hγ : γ ∈ Ioo 0 2) {A : Set ℂ} (hA : MeasurableSet A) (h0 : volume A = 0) : ∀ᵐ h ∂freeLaw, qArea γ h A = 0 := by
  let g : ℂ → ℂ → ℝ := fun z w => -pot kerC circ z - pot kerC circ w + ∫ u, pot kerC circ u ∂circ
  have hc := circ_pin.1.cont
  have hg : Cont2 g (points ⊤) :=
    (((hc.comp continuous_fst).neg.sub (hc.comp continuous_snd)).add continuous_const).continuousOn
  have hk : pinKer kerC circ = bulkKer g := by
    funext z w; simp only [pinKer, bulkKer, g, kerC]; ring
  have h1 := (MoT.S03A5.mean hγ).1 ⊤ g freeLaw hg (hk ▸ freeLaw_gauss) freeLaw_loc A (subset_univ _) hA
  rw [setLIntegral_measure_zero _ _ h0] at h1
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp ((MoT.S03A2M.choice_borel γ).1 ⊤).1)).1 h1

/-- In one cell the free field is the local field plus a random continuous function. -/
theorem cell_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} (hh : IsFree ⊤ kerC P h) {ι : Type} [Finite ι]
    (z : ι → ℂ) (r : ι → ℝ) (hd : Pairwise fun i j => Disjoint (Metric.ball (z i) (r i)) (Metric.ball (z j) (r j))) :
    ∃ Z : ∀ i, Ω → Fld (ballW (z i) (r i)), (∀ i, LQGMetric.IsZeroBoundaryGFF (ballW (z i) (r i)) (Z i) P) ∧ iIndepFun Z P ∧
      ∀ i, ∀ᵐ ω ∂P, ∃ w : ℂ → ℝ, ContinuousOn w (points (ballW (z i) (r i))) ∧
        restrictField (ballW (z i) (r i)) (h ω) = Z i ω + regular (ballW (z i) (r i)) w := by
  obtain ⟨c, Z, R, -, S⟩ := S03F2.split_free .plane hh (fun i => S03F2.Cell.disk (z i) (r i)) (fun i => le_top) hd
  refine ⟨Z, S.loc, S.indep, fun i => ?_⟩
  filter_upwards [S.inside i, S.harm i] with ω h1 ⟨g, hg, h2⟩
  have hgc : ContinuousOn g (points (ballW (z i) (r i))) := fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
  have hcc : ContinuousOn (fun _ : ℂ => c ω) (points (ballW (z i) (r i))) := continuousOn_const
  refine ⟨fun w => g w + c ω, hgc.add hcc, S03S2.fext fun φ => ?_⟩
  have e1 := congrArg (fun T : Fld (ballW (z i) (r i)) => T φ) h1
  have e2 := congrArg (fun T : Fld (ballW (z i) (r i)) => T φ) h2
  change restrictField (ballW (z i) (r i)) (shift (h ω) (-c ω)) φ = Z i ω φ + restrictField (ballW (z i) (r i)) (R ω) φ at e1
  change restrictField (ballW (z i) (r i)) (R ω) φ = regular (ballW (z i) (r i)) g φ at e2
  rw [e2, restrict_eval le_top, shift_eval] at e1
  change restrictField (ballW (z i) (r i)) (h ω) φ = Z i ω φ + regular (ballW (z i) (r i)) (fun w => g w + c ω) φ
  rw [S03S2.reg_add (S03S2.loc_cont hgc) (S03S2.loc_cont hcc), S03S2.add_app, restrict_eval le_top,
    S03S2.reg_apply (S03S2.loc_cont hcc), integral_const_mul]
  simp only [asTest_apply (le_top : ballW (z i) (r i) ≤ ⊤)] at e1
  linarith

/-- Two disjoint disks: almost surely no section is charged in both. -/
theorem free_pair (hγ : γ ∈ Ioo 0 2) (hs : Continuous s) (h0 : ∀ c, volume (s ⁻¹' {c}) = 0) {p q : ℂ} {r t : ℝ} (htr : t < r)
    (hd : Disjoint (Metric.ball p r) (Metric.ball q r)) :
    ∀ᵐ h ∂freeLaw, ∀ c, qArea γ h (Metric.closedBall p t ∩ s ⁻¹' {c}) = 0 ∨ qArea γ h (Metric.closedBall q t ∩ s ⁻¹' {c}) = 0 := by
  have := freeLaw_gauss.1
  let z : Bool → ℂ := fun b => cond b p q
  have hd' : Pairwise fun i j => Disjoint (Metric.ball (z i) r) (Metric.ball (z j) r) := by
    intro i j hij
    cases i <;> cases j <;> first | exact absurd rfl hij | exact hd | exact hd.symm
  obtain ⟨Z, hZ, hi, hu⟩ := cell_split freeLaw_free z (fun _ => r) hd'
  let N : Bool → PlaneField → Measure ℝ := fun b h => ((qArea γ (Z b h)).restrict (Metric.closedBall (z b) t)).map s
  have hsc : ∀ c, MeasurableSet (s ⁻¹' {c}) := fun c => hs.measurable (measurableSet_singleton c)
  have meas_restr : ∀ b, Measurable fun m : Measure ℂ => m.restrict (Metric.closedBall (z b) t) := fun b =>
    Measure.measurable_of_measurable_coe _ fun B hB => by
      simp only [Measure.restrict_apply hB]
      exact Measure.measurable_coe (hB.inter Metric.isClosed_closedBall.measurableSet)
  have hF : ∀ b, Measurable fun k : Fld (ballW (z b) r) => ((qArea γ k).restrict (Metric.closedBall (z b) t)).map s := fun b =>
    (Measure.measurable_map s hs.measurable).comp
      ((meas_restr b).comp ((MoT.S03A2M.choice_borel γ).1 _).1)
  have hNm : ∀ b, Measurable (N b) := fun b => (hF b).comp (hZ b).measurable
  have hNe : ∀ b h c, N b h {c} = qArea γ (Z b h) (Metric.closedBall (z b) t ∩ s ⁻¹' {c}) := fun b h c => by
    simp only [N]
    rw [Measure.map_apply hs.measurable (measurableSet_singleton c), Measure.restrict_apply (hsc c), inter_comm]
  have hNf : ∀ b h, N b h univ < ⊤ := fun b h => by
    simp only [N]
    rw [Measure.map_apply hs.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    exact area_fin γ _ (isCompact_closedBall _ _) (Metric.closedBall_subset_ball htr)
  have hrel : ∀ b, ∀ᵐ h ∂freeLaw, ∀ A ⊆ Metric.ball (z b) r, MeasurableSet A → (qArea γ h A = 0 ↔ qArea γ (Z b h) A = 0) := by
    intro b
    filter_upwards [hu b, area_class hγ ⊤ freeLaw freeLaw_loc] with h ⟨w, hw, he⟩ hG A hA hAm
    have hl := area_loc (V := ballW (z b) r) le_top hG.self
    have hZe := fld_cancel hw he
    have hZg : AreaGood γ (Z b h) := by rw [hZe]; exact (area_weyl hl.1 hw.neg).1
    have h3 : qArea γ h A = qArea γ (restrictField (ballW (z b) r) h) A := by
      rw [hl.2, Measure.restrict_apply hAm, inter_eq_left.2 (show A ⊆ points (ballW (z b) r) from hA)]
    rw [h3]
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · rw [hZe]; exact add_ac hl.1 hw.neg h4
    · have he' : restrictField (ballW (z b) r) h = Z b h + regular (ballW (z b) r) w := he
      rw [he']; exact add_ac hZg hw h4
  have hin : ∀ b c, Metric.closedBall (z b) t ∩ s ⁻¹' {c} ⊆ Metric.ball (z b) r := fun b c =>
    inter_subset_left.trans (Metric.closedBall_subset_ball htr)
  have hms : ∀ b c, MeasurableSet (Metric.closedBall (z b) t ∩ s ⁻¹' {c}) := fun b c =>
    Metric.isClosed_closedBall.measurableSet.inter (hsc c)
  have hfix : ∀ c, ∀ᵐ h ∂freeLaw, N true h {c} = 0 := fun c => by
    filter_upwards [hrel true, free_fixed hγ (hsc c) (h0 c)] with h h1 h2
    rw [hNe]
    exact (h1 _ (hin true c) (hms true c)).1 (measure_mono_null inter_subset_right h2)
  have hind : IndepFun (N false) (N true) freeLaw :=
    (hi.indepFun (by decide : false ≠ true)).comp (hF false) (hF true)
  filter_upwards [indep_atoms (hNm true) (hNm false) (hNf true) (hNf false) hind hfix, hrel true, hrel false] with h h1 h2 h3 c
  refine (h1 c).imp (fun h4 => ?_) fun h4 => ?_
  · rw [hNe] at h4; exact (h2 _ (hin true c) (hms true c)).2 h4
  · rw [hNe] at h4; exact (h3 _ (hin false c) (hms false c)).2 h4

theorem null_plane (hγ : γ ∈ Ioo 0 2) (hs : Continuous s) (h0 : ∀ c, volume (s ⁻¹' {c}) = 0) : ∀ᵐ h ∂freeLaw, Null γ s h := by
  let d := TopologicalSpace.denseSeq ℂ
  have h1 : ∀ i j n : ℕ, ∀ᵐ h ∂freeLaw, Disjoint (Metric.ball (d i) ((n : ℝ) + 1)⁻¹) (Metric.ball (d j) ((n : ℝ) + 1)⁻¹) →
      ∀ c, qArea γ h (Metric.closedBall (d i) (((n : ℝ) + 1)⁻¹ / 2) ∩ s ⁻¹' {c}) = 0 ∨
        qArea γ h (Metric.closedBall (d j) (((n : ℝ) + 1)⁻¹ / 2) ∩ s ⁻¹' {c}) = 0 := by
    intro i j n
    by_cases hd : Disjoint (Metric.ball (d i) ((n : ℝ) + 1)⁻¹) (Metric.ball (d j) ((n : ℝ) + 1)⁻¹)
    · filter_upwards [free_pair hγ hs h0 (half_lt_self (by positivity : 0 < ((n : ℝ) + 1)⁻¹)) hd] with h hh _ using hh
    · exact Eventually.of_forall fun h hd' => absurd hd' hd
  filter_upwards [area_class hγ ⊤ freeLaw freeLaw_loc, (MoT.S03A5.diffuse_support hγ).1 ⊤ freeLaw freeLaw_loc,
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 (h1 i j)] with h hG hA hP
  refine ⟨hG.self, fun c => ?_⟩
  by_contra hc
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, n, hd, h2, h3⟩ := two_cells hA.1 hc (TopologicalSpace.denseRange_denseSeq ℂ)
  exact (hP i j n hd c).elim h2 h3

/-! ## The class -/

theorem null_zb (hγ : γ ∈ Ioo 0 2) (hs : Continuous s) (h0 : ∀ c, volume (s ⁻¹' {c}) = 0) {z : ℂ} {r : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fld (ballW z r)} (hZ : LQGMetric.IsZeroBoundaryGFF (ballW z r) Z P) : ∀ᵐ ω ∂P, Null γ s (Z ω) := by
  have := freeLaw_gauss.1
  obtain ⟨Y, hY, -, hu⟩ := cell_split freeLaw_free (ι := Unit) (fun _ => z) (fun _ => r) fun i j hij => absurd (Subsingleton.elim i j) hij
  have h1 : ∀ᵐ h ∂freeLaw, Null γ s (Y () h) := by
    filter_upwards [hu (), null_plane hγ hs h0] with h ⟨w, hw, he⟩ hN
    rw [fld_cancel hw he]
    exact (hN.loc (V := ballW z r) le_top).add hw.neg
  have h2 := S03F2.ae_law (hY ()).measurable h1
  rw [LQGMetric.IsZeroBoundaryGFF.map_eq (hY ()) hZ] at h2
  exact ae_of_ae_map hZ.measurable.aemeasurable h2

/-- **Sections of every law of the class.** -/
theorem null_class (hγ : γ ∈ Ioo 0 2) (hs : Continuous s) (h0 : ∀ c, volume (s ⁻¹' {c}) = 0) {μ : Measure (Fld U)} (hμ : LocGFF U μ) :
    ∀ᵐ h ∂μ, Null γ s h := by
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ h ∂μ, Null γ s (restrictField (ballW (z i) (r i)) h) := fun i => by
    have : LocallyCompactSpace (points (ballW (z i) (r i))) := (ballW (z i) (r i)).isOpen.locallyCompactSpace
    refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable ?_
    exact dom_event (A := points (ballW (z i) (r i))) (E := id) (Good := fun h => Null γ s h) (ballW (z i) (r i)).isOpen.measurableSet
      subset_rfl subset_closure measurable_id (fun h u hu hh => hh.add hu)
      (fun Ω _ P Z hZ => null_zb hγ hs h0 (S03S2.gff_iff_zb.1 hZ).2) (S03S2.domGFF_iff.1 (hd i))
  filter_upwards [ae_all_iff.2 h1] with h hh
  exact null_glue hs hW hc hh

end MoT.S03A8
