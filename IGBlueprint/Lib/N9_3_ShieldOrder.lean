import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_FullPocket
import IGBlueprint.Lib.N9_3_StripEdges

set_option autoImplicit false

/-! 9.3/51. The two shields are ordered. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem middle_disjoint_ray {M : Curve} (hm : Middle M) (s : Side) :
    Disjoint M.trace s.physicalRay := by
  rw [Set.disjoint_left]
  rintro z hz ⟨y, hyr, rfl⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hyr
  obtain ⟨t, ht, htz⟩ := hz
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have h1 : pt 0 = realPt y := hm.1.1.symm.trans htz
    exact hy0 (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have h1 : pole = realPt y := hm.1.2.1.symm.trans htz
      exact OnePoint.coe_ne_infty _ h1.symm
    · have hhalf : realPt y ∈ half := htz ▸ hm.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h1 := N6_6.mem_of_pt_mem_half hhalf
      simp [QuantumZipper.H] at h1

theorem openTrace_ne_ends {c : Curve} (hc : halfChord c) (hs : c.Simple) {q : Sph}
    (hq : q ∈ c.openTrace) : q ≠ pt 0 ∧ q ≠ pole := by
  obtain ⟨t, ht, rfl⟩ := hq
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  constructor
  · intro h
    have h1 : c.run t = c.run 0 := h.trans hc.1.symm
    have h2 := hs htI ⟨le_rfl, zero_le_one⟩ h1
    linarith [ht.1]
  · intro h
    have h1 : c.run t = c.run 1 := h.trans hc.2.1.symm
    have h2 := hs htI ⟨zero_le_one, le_rfl⟩ h1
    linarith [ht.2]

theorem halfChord_rev_simple {c : Curve} (hc : c.Simple) : c.rev.Simple := by
  rw [N17_2Rev.rev_eq]
  refine N4_5B.simple_ofRaw fun u v h => ?_
  rw [N17_2Rev.revRaw_apply,N17_2Rev.revRaw_apply] at h
  have he := hc (unitInterval.symm u).2 (unitInterval.symm v).2
    (by rwa [N1_2.run_eq_rep,N1_2.run_eq_rep])
  have he' : unitInterval.symm u = unitInterval.symm v := Subtype.ext he
  exact by simpa only [unitInterval.symm_symm] using congrArg unitInterval.symm he'

theorem ShieldOrder {M : Curve} {W : Walks} (hm : Middle M)
    (hl : SafeWalks .left M W.1) (hr : SafeWalks .right M W.2) :
    let L := shield W.1
    let R := shield W.2
    let U := onSphere (incident L Side.right.sign).dom
    halfChord L ∧ L.Simple ∧ Disjoint L.trace Side.right.physicalRay ∧
      halfChord R ∧ R.Simple ∧ R.trace ⊆ closure U ∧ Disjoint R.trace L.openTrace := by
  intro L R U
  have hLh : halfChord L := hl.2.1
  have hRh : halfChord R := hr.2.1
  have hLs : L.Simple := halfChord_rev_simple hl.2.2.2.1
  have hRs : R.Simple := halfChord_rev_simple hr.2.2.2.1
  have hLtr : L.trace = W.1.2.trace := N7_3Base.curve_trace_rev _
  have hRtr : R.trace = W.2.2.trace := N7_3Base.curve_trace_rev _
  have hLM : Disjoint L.trace M.openTrace := by
    rw [hLtr]; exact hl.2.2.2.2.1.mono_left subset_union_right
  have hRM : Disjoint R.trace M.openTrace := by
    rw [hRtr]; exact hr.2.2.2.2.1.mono_left subset_union_right
  set V := onSphere (incident M Side.left.sign).dom with hV
  set T := onSphere (incident M Side.right.sign).dom with hT
  have hLV : L.trace ⊆ closure V := by rw [hLtr]; exact hl.2.2.2.2.2.2
  have hRT : R.trace ⊆ closure T := by rw [hRtr]; exact hr.2.2.2.2.2.2
  have hMl := FullPocket (s := .left) hm.1 hm.2.1 (middle_disjoint_ray hm _)
  have hMr := FullPocket (s := .right) hm.1 hm.2.1 (middle_disjoint_ray hm _)
  have eV := N7_3ActiveStep.full_ray_pocket_ext (s := .left) hm.2.1 hm.1 (middle_disjoint_ray hm _)
  have eT := N7_3ActiveStep.full_ray_pocket_ext (s := .right) hm.2.1 hm.1 (middle_disjoint_ray hm _)
  dsimp only at eV eT hMl hMr
  have hVT : Disjoint V T :=
    (Set.disjoint_image_iff OnePoint.coe_injective).2 (N9_8.disjoint_dom eV.1 eT.1)
  have hVreg : IsRegion V := hMl.1.1.1.1.2.1
  have hTreg : IsRegion T := hMr.1.1.1.1.2.1
  have hVfr : frontier V = Side.left.physicalRay ∪ M.openTrace ∪ {pt 0,pole} := by
    have h := (StripEdges hMl.1).2.1
    rw [hMl.2.2.1] at h
    have h2 : bank (incident M Side.left.sign).chart .right = M.openTrace := hMl.2.2.2
    rwa [h2] at h
  have hTfr : frontier T = M.openTrace ∪ Side.right.physicalRay ∪ {pt 0,pole} := by
    have h := (StripEdges hMr.1).2.1
    rw [hMr.2.2.1] at h
    have h2 : bank (incident M Side.right.sign).chart .left = M.openTrace := hMr.2.2.2
    rwa [h2] at h
  have hMhalf : M.openTrace ⊆ half := hm.2.2
  have hreal : ∀ t : Side, ∀ q ∈ t.physicalRay, q ∉ half := by
    intro t q hq h
    obtain ⟨x, _, rfl⟩ := hq
    have h1 := N6_6.mem_of_pt_mem_half h
    simp [QuantumZipper.H] at h1
  have hrays : ∀ q, q ∈ Side.left.physicalRay → q ∈ Side.right.physicalRay → False := by
    rintro q ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have h1 : y = x := Complex.ofReal_injective (OnePoint.coe_injective h)
    rw [h1] at hy
    have hx' : 0 < (-1:ℝ) * x := hx
    have hy' : 0 < (1:ℝ) * x := hy
    linarith
  have hray0 : ∀ t : Side, ∀ q ∈ t.physicalRay, q ≠ pt 0 ∧ q ≠ pole := by
    rintro t q ⟨x, hx, rfl⟩
    refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h⟩
    have h1 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective h)
    rw [h1] at hx
    simp [Side.ray] at hx
  have hVhalf : V ⊆ half := hMl.2.1
  have hThalf : T ⊆ half := hMr.2.1
  have hLr : Disjoint L.trace Side.right.physicalRay := by
    rw [Set.disjoint_left]
    intro q hq hqr
    have hcl := hLV hq
    have hnV : q ∉ V := fun h => hreal _ q hqr (hVhalf h)
    have hfr : q ∈ frontier V := by rw [hVreg.1.frontier_eq]; exact ⟨hcl, hnV⟩
    rw [hVfr] at hfr
    rcases hfr with (h | h) | h
    · exact hrays q h hqr
    · exact hreal _ q hqr (hMhalf h)
    · rcases h with h | h
      · exact (hray0 _ q hqr).1 h
      · exact (hray0 _ q hqr).2 (mem_singleton_iff.1 h)
  have hLp := FullPocket (s := .right) hLh hLs hLr
  dsimp only at hLp
  have hUreg : IsRegion U := hLp.1.1.1.1.2.1
  have hUfr : frontier U = L.openTrace ∪ Side.right.physicalRay ∪ {pt 0,pole} := by
    have h := (StripEdges hLp.1).2.1
    rw [hLp.2.2.1] at h
    have h2 : bank (incident L Side.right.sign).chart .left = L.openTrace := hLp.2.2.2
    rwa [h2] at h
  have hUhalf : U ⊆ half := hLp.2.1
  have hopen : ∀ c : Curve, c.openTrace ⊆ c.trace := fun c => image_mono Ioo_subset_Icc_self
  have hLT : Disjoint L.trace T :=
    ((hVT.closure_left hTreg.1).mono_left hLV)
  have hTU_fr : Disjoint T (frontier U) := by
    rw [hUfr, Set.disjoint_left]
    rintro q hq ((h | h) | h | h)
    · exact Set.disjoint_left.1 hLT (hopen L h) hq
    · exact hreal _ q h (hThalf hq)
    · have h1 := N6_6.mem_of_pt_mem_half (h ▸ hThalf hq : pt (0:ℂ) ∈ half)
      simp [QuantumZipper.H] at h1
    · obtain ⟨z, _, hz⟩ := hThalf hq
      exact OnePoint.coe_ne_infty z (hz.trans (mem_singleton_iff.1 h))
  -- a small upper half ball about one lies in both regions
  have h1r : realPt 1 ∈ Side.right.physicalRay :=
    ⟨1, show 0 < (1:ℝ) * 1 by norm_num, rfl⟩
  have h1M : realPt 1 ∉ M.trace := fun h =>
    Set.disjoint_left.1 (middle_disjoint_ray hm .right) h h1r
  have h1L : realPt 1 ∉ L.trace := fun h => Set.disjoint_left.1 hLr h h1r
  have hMc : IsClosed M.trace := (isCompact_Icc.image_of_continuousOn
    (N1_2.continuousOn_run M)).isClosed
  have hLc : IsClosed L.trace := (isCompact_Icc.image_of_continuousOn
    (N1_2.continuousOn_run L)).isClosed
  have hO : IsOpen (pt ⁻¹' (M.trace ∪ L.trace)ᶜ) :=
    (hMc.union hLc).isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 1 (by
    show pt ((1:ℝ):ℂ) ∈ (M.trace ∪ L.trace)ᶜ
    exact fun h => h.elim h1M h1L)
  set B := pt '' (Metric.ball (1:ℂ) ε ∩ QuantumZipper.H) with hB
  have hBc : IsPreconnected B := by
    refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    exact ((convex_ball (1:ℂ) ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hBhalf : B ⊆ half := image_mono inter_subset_right
  have hBM : ∀ q ∈ B, q ∉ M.trace ∧ q ∉ L.trace := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hball hz.1
    exact ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
  have hmeet : ∀ Z : Region, IsOpen Z → Z ⊆ half → realPt 1 ∈ closure Z → (B ∩ Z).Nonempty := by
    intro Z _ hZh hcl
    have hn : IsOpen (pt '' Metric.ball (1:ℂ) ε) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hcl _ hn
      ⟨1, Metric.mem_ball_self hε, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hq1
    exact ⟨pt z, ⟨z, ⟨hz, N6_6.mem_of_pt_mem_half (hZh hq2)⟩, rfl⟩, hq2⟩
  have hsub : ∀ Z : Region, IsOpen Z → Disjoint B (frontier Z) → (B ∩ Z).Nonempty → B ⊆ Z := by
    intro Z hZ hd hne
    refine hBc.subset_left_of_subset_union hZ isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun q hq => ?_) hne
    by_cases h : q ∈ closure Z
    · left
      by_contra hn
      exact Set.disjoint_left.1 hd hq (by rw [hZ.frontier_eq]; exact ⟨h, hn⟩)
    · exact Or.inr h
  have h1T : realPt 1 ∈ closure T := by
    refine frontier_subset_closure (s := T) ?_
    rw [hTfr]; exact Or.inl (Or.inr h1r)
  have h1U : realPt 1 ∈ closure U := by
    refine frontier_subset_closure (s := U) ?_
    rw [hUfr]; exact Or.inl (Or.inr h1r)
  have hBfr : ∀ X : Set Sph, X ⊆ M.trace ∨ X ⊆ L.trace → Disjoint B X := by
    intro X hX
    rw [Set.disjoint_left]
    intro q hq h
    rcases hX with hX | hX
    · exact (hBM q hq).1 (hX h)
    · exact (hBM q hq).2 (hX h)
  have hBr : Disjoint B (Side.right.physicalRay ∪ {pt 0,pole}) := by
    rw [Set.disjoint_left]
    rintro q hq (h | h | h)
    · exact hreal _ q h (hBhalf hq)
    · have h1 := N6_6.mem_of_pt_mem_half (h ▸ hBhalf hq : pt (0:ℂ) ∈ half)
      simp [QuantumZipper.H] at h1
    · obtain ⟨z, _, hz⟩ := hBhalf hq
      exact OnePoint.coe_ne_infty z (hz.trans (mem_singleton_iff.1 h))
  have hBT : B ⊆ T := hsub T hTreg.1 (by
    rw [hTfr, union_assoc]
    exact (hBfr _ (Or.inl (hopen M))).union_right hBr) (hmeet T hTreg.1 hThalf h1T)
  have hBU : B ⊆ U := hsub U hUreg.1 (by
    rw [hUfr, union_assoc]
    exact (hBfr _ (Or.inr (hopen L))).union_right hBr) (hmeet U hUreg.1 hUhalf h1U)
  have hTU : T ⊆ U := by
    refine hTreg.2.isPreconnected.subset_left_of_subset_union hUreg.1
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun q hq => ?_) ?_
    · by_cases h : q ∈ closure U
      · left
        by_contra hn
        exact Set.disjoint_left.1 hTU_fr hq (by rw [hUreg.1.frontier_eq]; exact ⟨h, hn⟩)
      · exact Or.inr h
    · obtain ⟨q, hq, _⟩ := hmeet T hTreg.1 hThalf h1T
      exact ⟨q, hBT hq, hBU hq⟩
  refine ⟨hLh, hLs, hLr, hRh, hRs, hRT.trans (closure_mono hTU), ?_⟩
  rw [Set.disjoint_left]
  intro q hqR hqL
  have hqV : q ∈ closure V := hLV (hopen L hqL)
  have hqT : q ∈ closure T := hRT hqR
  have hnV : q ∉ V := fun h => Set.disjoint_left.1 (hVT.closure_right hVreg.1) h hqT
  have hnT : q ∉ T := fun h => Set.disjoint_left.1 (hVT.closure_left hTreg.1) hqV h
  have hf1 : q ∈ frontier V := by rw [hVreg.1.frontier_eq]; exact ⟨hqV, hnV⟩
  have hf2 : q ∈ frontier T := by rw [hTreg.1.frontier_eq]; exact ⟨hqT, hnT⟩
  rw [hVfr] at hf1
  rw [hTfr] at hf2
  have hne := openTrace_ne_ends hLh hLs hqL
  have hnM : q ∉ M.openTrace := fun h => Set.disjoint_left.1 hRM hqR h
  have hE : q ∉ ({pt 0,pole} : Set Sph) := by
    rintro (h | h)
    · exact hne.1 h
    · exact hne.2 (mem_singleton_iff.1 h)
  have a1 : q ∈ Side.left.physicalRay := (hf1.resolve_right hE).resolve_right hnM
  have a2 : q ∈ Side.right.physicalRay := (hf2.resolve_right hE).resolve_left hnM
  exact hrays q a1 a2

end IGBlueprint.Lib.N9_3
