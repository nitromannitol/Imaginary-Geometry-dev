import IGBlueprint.Lib.JointDiskSpec
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N40_2CorDict
import IGBlueprint.Lib.N30_4FinRel
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.S35Fusion

/-!
# Node 33.1: the assembly from the steps

`n33_1_of_steps`: the frozen statement of 33.1 from the steps of `N33_1FinDefs` and the frozen 19.2 and 19.3.
`interior_of_version` is proved for every version `F` of the radial graph, so that it does not depend on the choice
of the version in `radialTarget`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word}

theorem ord (hw : w.filling K) : w.ordered := hw.1.1

/-! ### The targets -/

/-- **The interior target for any version of the radial graph.** -/
theorem interior_of_version (hK : 8 ≤ K) (hw : w.filling K) {u : ℂ} (hu : u ∈ H) (hc : (w.circular K u).legal)
    (ht : (w.circular K u).total = K - 6) (hS : SeenFrom K w u) {F : DiskField → Radial}
    (hF : DiskVersion K 0 (w.diskConstant K u) (w.circular K u) F) :
    HasLawOn (w.field K) (fun h => (F (diskTargetField K u h), diskTargetField K u h))
        (diskK K 0 (w.diskConstant K u) (w.circular K u)) ∧
      (∀ᵐ h ∂w.field K, (F (diskTargetField K u h)).life = ⊤ ∧ (F (diskTargetField K u h)).valid ∧
        Tendsto (F (diskTargetField K u h)).tip atTop (𝓝 0)) ∧
      ∀ᵐ x ∂paired K w, x.1.through {pt u} = (F (diskTargetField K u x.2)).path.map (diskToHalf u) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨R, ⟨hRm, hRl⟩, hRp⟩ := hS
  obtain ⟨hFm, hFe⟩ := hF
  have h1 : ∀ᵐ x ∂paired K w, F (diskTargetField K u x.2) = R x := by
    rw [← hRl] at hFe
    exact ae_of_ae_map hRm hFe
  have hsnd := N4_1.paired_snd' hK0 (ord hw)
  have hXm := measurable_diskTargetField K hu
  have hl : HasLawOn (w.field K) (fun h => (F (diskTargetField K u h), diskTargetField K u h))
      (diskK K 0 (w.diskConstant K u) (w.circular K u)) := by
    have hm : Measurable (fun h => (F (diskTargetField K u h), diskTargetField K u h)) :=
      (hFm.comp hXm).prodMk hXm
    refine ⟨hm.aemeasurable, ?_⟩
    rw [← hRl, ← hsnd, Measure.map_map hm measurable_snd]
    exact Measure.map_congr (h1.mono fun x hx => Prod.ext hx rfl)
  refine ⟨hl, ?_, ?_⟩
  · have h2 := (IGBlueprint.n35_2 K 0 (w.diskConstant K u) (w.circular K u) hK0 hc (by rw [ht]; linarith)).1
    have hco : (diskK K 0 (w.diskConstant K u) (w.circular K u)).map Prod.fst =
        radial K (0 / Real.sqrt K) (w.circular K u) :=
      ((RepDisk.diskKernels_diskK (b := 0) (C := w.diskConstant K u) hK0).2 _ hc.1).1.1
    rw [← hco, ← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1] at h2
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hl.1) h2
  · filter_upwards [h1, hRp] with x h2 h3
    rw [h3, h2]

/-- A version of the radial graph exists at a legal word, so the frozen choice is one. -/
theorem diskVersion_spec {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal) :
    DiskVersion q b C a (diskVersion q b C a) :=
  Classical.epsilon_spec (N40_2Cor.exists_version hq ha)

/-- The interior clause of `filledTargets`. -/
theorem interior_clause (h3 : CircularStep) (h4 : InteriorStep) (h19 : Fills19_2) (hK : 8 ≤ K) (hw : w.filling K)
    {u : ℂ} (hu : u ∈ H) :
    interiorGraph K w u ∧ ∀ᵐ x ∂paired K w, x.1.through {pt u} = interiorTarget K w u x.2 := by
  obtain ⟨c1, c2, c3⟩ := h3 hK hw u hu
  have hK0 : 0 < K := by linarith
  have hv := diskVersion_spec (b := 0) (C := w.diskConstant K u) hK0 c1
  obtain ⟨v1, v2, v3⟩ := interior_of_version hK hw hu c1 c2 (h4 h19 hK hw u hu)
    ((jointDisk_spec hK0).2 (w.diskConstant K u) (w.circular K u) c1)
  exact ⟨⟨c1, c2, c3, hv, v1, v2⟩, v3⟩

/-- The boundary clause of `filledTargets`. -/
theorem boundary_clause (h2 : BoundaryStep) (hK : 8 ≤ K) (hw : w.filling K) {e : ℝ} (he : e ≠ 0) :
    (w.retarget K e).legal ∧
    HasLawOn (paired K w) (fun x => ((x.1.through {realPt e}).map (targetMap (-e)), targetField K e x.2))
      (paired K (w.retarget K e)) ∧
    ∀ᵐ x ∂paired K w, x.1.through {realPt e} = boundaryTarget K w e x.2 := by
  obtain ⟨b1, b2, b3⟩ := h2 hK hw e he
  refine ⟨b1, ⟨b2, b3⟩, ?_⟩
  have hG := (N15_6.fieldGraph_graphPath (by linarith : 0 < K) b1.1).2
  rw [← b3] at hG
  filter_upwards [ae_of_ae_map b2 hG] with x hx
  show _ = (graphPath K (w.retarget K e) (targetField K e x.2)).map (targetMap e)
  rw [hx]
  exact (map_targetMap_inv he _).symm

theorem chordIn_id : chordIn id K w = chordal K w := by
  show (chordal K w).map (fun c => c.map id) = _
  have : (fun c : Curve => c.map id) = id := funext map_id_curve
  rw [this, Measure.map_id]

/-- The chord fills the closed half-plane. -/
theorem ae_trace (h19 : Fills19_2) (hK : 8 ≤ K) (hw : w.filling K) :
    ∀ᵐ c ∂chordal K w, c.trace = closure half := by
  have h := h19 K hK w hw half (pt 0) pole id N17_2Close.stripChart_id
  rwa [chordIn_id] at h

theorem ae_fst (hK : 8 ≤ K) (hw : w.filling K) {p : Curve → Prop} (h : ∀ᵐ c ∂chordal K w, p c) :
    ∀ᵐ x ∂paired K w, p x.1 := by
  rw [← N15_6.paired_fst (by linarith : 0 < K) (ord hw)] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem filled_of_steps (h1 : HoleStep) (h2 : BoundaryStep) (h3 : CircularStep) (h4 : InteriorStep) (h19 : Fills19_2)
    (hK : 8 ≤ K) (hw : w.filling K) : filledTargets K w :=
  ⟨N15_6.fieldGraph_graphPath (by linarith) (ord hw), ae_fst hK hw (h1 h19 hK hw), fun _ he => boundary_clause h2 hK hw he,
    fun _ hu => interior_clause h3 h4 h19 hK hw hu⟩

/-! ### The mutual determination -/

theorem mutual_of_steps (h5 : FieldStep) (h6 : ChartStep) (h19 : Fills19_2) (hK : 8 ≤ K) (hw : w.filling K)
    {U : Window} {x y : Sph} {f : SphereMap} (hf : StripChart f (onSphere U) x y) : mutualChord (paired K w) K f U := by
  have hK0 : 0 < K := by linarith
  obtain ⟨⟨g, hgm, hg⟩, h7⟩ := h6 K U x y f hf
  have htr := ae_fst hK hw (p := fun c => c.trace ⊆ closure half) ((ae_trace h19 hK hw).mono fun c hc => hc.subset)
  have hG := N15_6.fieldGraph_graphPath hK0 (ord hw)
  have hsf : Recovers (paired K w) Prod.snd Prod.fst := ⟨measurable_snd.aemeasurable, _, hG.1, hG.2⟩
  have hfs := h5 h19 hK hw
  have hYm : AEMeasurable (fun x : Curve × HField => x.1.map f) (paired K w) := by
    have h8 := N17_2Chart.aemeasurable_map (P := chordal K w) (g := f) (K := closure half) isClosed_closure.isCompact
      hf.1.1.2 ((ae_trace h19 hK hw).mono fun c hc => hc.subset)
    rw [← N15_6.paired_fst hK0 (ord hw)] at h8
    exact h8.comp_measurable measurable_fst
  have hYf : Recovers (paired K w) (fun x : Curve × HField => x.1.map f) Prod.fst :=
    ⟨hYm, g, hgm, htr.mono fun x hx => hg _ hx⟩
  have hfY : Recovers (paired K w) Prod.fst fun x : Curve × HField => x.1.map f := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    have h8 := N17_2Chart.aemeasurable_map (P := chordal K w) (g := f) (K := closure half) isClosed_closure.isCompact
      hf.1.1.2 ((ae_trace h19 hK hw).mono fun c hc => hc.subset)
    obtain ⟨F, hF, hFe⟩ := h8
    rw [← N15_6.paired_fst hK0 (ord hw)] at hFe
    exact ⟨F, hF, (ae_of_ae_map measurable_fst.aemeasurable hFe).mono fun x hx => hx.symm⟩
  refine ⟨N30_4Fin.Recovers.trans hsf hfY, N30_4Fin.Recovers.trans hYf hfs, fun a ha => ?_⟩
  obtain ⟨hAm, B, hBm, hB⟩ := h7 a ha
  have h9 : Recovers (paired K w) Prod.snd fun x : Curve × HField => fieldIn U f a K x.2 :=
    ⟨measurable_snd.aemeasurable, _, hAm, ae_of_all _ fun _ => rfl⟩
  have h10 : Recovers (paired K w) (fun x : Curve × HField => fieldIn U f a K x.2) Prod.snd :=
    ⟨(hAm.comp measurable_snd).aemeasurable, B, hBm, ae_of_all _ fun x => hB x.2⟩
  exact ⟨N30_4Fin.Recovers.trans (N30_4Fin.Recovers.trans hYf hfs) h9,
    N30_4Fin.Recovers.trans (N30_4Fin.Recovers.trans h10 hsf) hfY⟩

/-! ### The area clock -/

theorem nonempty_of_chart {U : Window} {x y : Sph} {f : SphereMap} (hf : StripChart f (onSphere U) x y) :
    (points U).Nonempty := by
  obtain ⟨z, z', hz', -⟩ := hf.1.1.1.2.1.2.nonempty
  exact ⟨z', hz'⟩

theorem ae_grows (h7 : AreaStep) (h8 : TransportStep) (h19 : Fills19_2) (hK : 8 ≤ K) (hw : w.filling K)
    {U : Window} {x y : Sph} {f : SphereMap} (hf : StripChart f (onSphere U) x y) :
    ∀ᵐ c ∂chordal K w, Grows U (c.map f) := by
  filter_upwards [h7 h19 hK hw, ae_trace h19 hK hw] with c h1 h2
  exact h8 U x y f hf c h2.subset h1

/-- An almost sure property of the images under a map with a measurable left inverse. -/
theorem ae_map_of_leftInv {μ : Measure Curve} {F g : Curve → Curve} (hF : AEMeasurable F μ) (hg : Measurable g)
    (hgF : ∀ᵐ c ∂μ, g (F c) = c) {p : Curve → Prop} (h : ∀ᵐ c ∂μ, p (F c)) : ∀ᵐ c ∂μ.map F, p c := by
  obtain ⟨F', hF', hFe⟩ := hF
  have h1 := hgF.and (h.and hFe)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hS : MeasurableSet {c | g c ∉ N ∧ F' (g c) = c} :=
    (hg hNm.compl).inter (measurableSet_eq_fun (hF'.comp hg) measurable_id)
  have h2 : ∀ᵐ c ∂μ.map F, c ∈ {c | g c ∉ N ∧ F' (g c) = c} := by
    refine (ae_map_iff ⟨F', hF', hFe⟩ hS).2 ?_
    have h3 : ∀ᵐ c ∂μ, c ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [h1, h3] with c h4 h5
    show g (F c) ∉ N ∧ F' (g (F c)) = F c
    rw [h4.1]
    exact ⟨h5, h4.2.2.symm⟩
  filter_upwards [h2] with c hc
  have h6 : g c ∈ {c | g (F c) = c ∧ p (F c) ∧ F c = F' c} := by
    by_contra h7; exact hc.1 (hN h7)
  have h7 : F (g c) = c := h6.2.2.trans hc.2
  rw [← h7]; exact h6.2.1

/-- The reversal of curves, an involution. -/
def revE : Curve ≃ᵐ Curve where
  toFun := Curve.rev
  invFun := Curve.rev
  left_inv := N14_1.rev_rev_curve
  right_inv := N14_1.rev_rev_curve
  measurable_toFun := N12_1Fin.measurable_rev
  measurable_invFun := N12_1Fin.measurable_rev

/-- **The frozen statement of 33.1 from the steps.** -/
theorem n33_1_of_steps (h1 : HoleStep) (h2 : BoundaryStep) (h3 : CircularStep) (h4 : InteriorStep) (h5 : FieldStep)
    (h6 : ChartStep) (h7 : AreaStep) (h8 : TransportStep) (h9 : ClockStep) (h10 : ReadStep) (h11 : RevStep)
    (h19 : Fills19_2) (h193 : Reverses19_3)
    (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K)
    (U : Window) (x y : Sph) (f : SphereMap) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) x y) :
    filledTargets K w ∧ mutualChord (paired K w) K f U ∧
    AEMeasurable (areaPath U) (chordIn f K w) ∧
    (∀ᵐ c ∂chordIn f K w, c.fillsByArea U ∧
      (w.nonneg → ∀ t, areaPath U c.rev t = areaPath U c (areaLength U-t))) ∧
    (w.nonneg → HasLawOn (chordIn f K w)
      (fun c t => areaPath U c (areaLength U-t))
      ((chordIn (f ∘ exchange) K (w.complement K)).map (areaPath U))) := by
  have hne := nonempty_of_chart hf
  have hfill := h19 K hK w hw _ x y f hf
  have hmf := N17_2Chart.aemeasurable_map (P := chordal K w) (g := f) (K := closure half) isClosed_closure.isCompact
    hf.1.1.2 ((ae_trace h19 hK hw).mono fun c hc => hc.subset)
  -- the growth in the chart, read on the image law
  have hgr : ∀ᵐ c ∂chordIn f K w, Grows U c := by
    obtain ⟨⟨g, hgm, hg⟩, -⟩ := h6 K U x y f hf
    exact ae_map_of_leftInv hmf hgm ((ae_trace h19 hK hw).mono fun c hc => hg c hc.subset) (ae_grows h7 h8 h19 hK hw hf)
  have hAm : AEMeasurable (areaPath U) (chordIn f K w) := by
    refine h10 U hb hne _ ?_
    filter_upwards [hfill, hgr] with c h12 h13
    exact ⟨h12.symm ▸ subset_closure, h13⟩
  have hclock : ∀ᵐ c ∂chordIn f K w, ∃! a, areaClock U c a := by
    filter_upwards [hfill, hgr] with c h12 h13
    exact h9 U hb hne c (h12.symm ▸ subset_closure) h13
  refine ⟨filled_of_steps h1 h2 h3 h4 h19 hK hw, mutual_of_steps h5 h6 h19 hK hw hf, hAm, ?_, fun hn => ?_⟩
  · filter_upwards [hfill, hgr, hclock] with c h12 h13 h14
    exact ⟨⟨h12, h14, h13.1⟩, fun _ => h11 U c h14⟩
  · have hr : (fun c t => areaPath U c (areaLength U - t)) =ᵐ[chordIn f K w] fun c => areaPath U c.rev := by
      filter_upwards [hclock] with c h14
      exact funext fun t => (h11 U c h14 t).symm
    have hs : Measurable fun p : ℝ → Sph => fun t => p (areaLength U - t) :=
      measurable_pi_iff.2 fun t => measurable_pi_apply _
    have hm : AEMeasurable (fun c t => areaPath U c (areaLength U - t)) (chordIn f K w) := hs.comp_aemeasurable hAm
    refine ⟨hm, ?_⟩
    have hrev := N12_1Fin.measurable_rev
    have h193' := h193 K hK w hw hn _ x y f hf
    have hrm : AEMeasurable (fun c : Curve => areaPath U c.rev) (chordIn f K w) := hm.congr hr
    have h15 : AEMeasurable (areaPath U) ((chordIn f K w).map Curve.rev) :=
      (revE.measurableEmbedding.aemeasurable_map_iff (g := areaPath U)).2 hrm
    rw [← h193', Measure.map_congr hr]
    exact (AEMeasurable.map_map_of_aemeasurable h15 hrev.aemeasurable).symm

end IGBlueprint.Lib.N33_1Fin
