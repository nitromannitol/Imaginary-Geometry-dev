import IGBlueprint.Lib.N46_1WallPos
import IGBlueprint.Lib.N46_1LensSame
import IGBlueprint.Lib.N46_1DiskWire
import IGBlueprint.Lib.N46_1Fibre
import IGBlueprint.Lib.N46_1Walls
import IGBlueprint.Lib.N46_1GapLaw
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N19_2
import IGBlueprint.S19
import IGBlueprint.S40Gaps
import IGBlueprint.S42OccupiedData

/-! # Node 46.1: the chord of the log strip fills the packed sector

`ae_strip_trace`: almost surely the trace of `highStrip K p x.rep` is the packed closed sector between
the walls of `x.rep`.  `strip_inside` and `grounded_trace` are read from it. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- A property of the pairs which holds for almost every walls and almost every field of the
disintegration holds for almost every sample. -/
theorem given_transfer {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y}
    (h : Given P F G κ) {S : Set (X × Y)} (hS : MeasurableSet S)
    (h1 : ∀ᵐ d ∂P.map F, ∀ᵐ y ∂κ d, (d, y) ∈ S) : ∀ᵐ x ∂P, (F x, G x) ∈ S := by
  obtain ⟨hF, hG, hκ, hprob, hdis⟩ := h
  haveI : IsProbabilityMeasure (P.map F) := inferInstance
  set k := hκ.mk κ with hk
  have hkm : Measurable k := hκ.measurable_mk
  have hek : ∀ᵐ d ∂P.map F, κ d = k d := hκ.ae_eq_mk
  set s : Set X := {d | k d univ = 1} with hsdef
  have hs : MeasurableSet s :=
    (Measure.measurable_coe MeasurableSet.univ).comp hkm (measurableSet_singleton 1)
  set y0 : Y := Classical.arbitrary Y
  set η : Kernel X Y :=
    Kernel.piecewise hs ⟨k, hkm⟩ (Kernel.const X (Measure.dirac y0)) with hη
  haveI : IsMarkovKernel η := by
    refine ⟨fun d => ?_⟩
    rw [hη, Kernel.piecewise_apply]
    split_ifs with hd
    · exact ⟨hd⟩
    · rw [Kernel.const_apply]
      infer_instance
  have hηκ : ∀ᵐ d ∂P.map F, η d = κ d := by
    filter_upwards [hek, hprob] with d hd hp
    have hds : d ∈ s := by
      show k d univ = 1
      rw [← hd]
      exact measure_univ
    rw [hη, Kernel.piecewise_apply, if_pos hds]
    exact hd.symm
  have hpair : AEMeasurable (fun x => (F x, G x)) P := hF.prodMk hG
  haveI : IsProbabilityMeasure (P.map fun x => (F x, G x)) := inferInstance
  have heq : P.map (fun x => (F x, G x)) = (P.map F) ⊗ₘ η := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply_of_aemeasurable hpair (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have e : (fun x => (F x, G x)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
    rw [e, hdis A B hA hB]
    have e2 : ∫⁻ d in A, η d B ∂P.map F = ∫⁻ d in A, k d B ∂P.map F := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hηκ, hek] with d h1 h2
      rw [h1, h2]
    rw [e2, Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' (f := fun d => k d B)
        (((Measure.measurable_coe hB).comp hkm).aemeasurable) hF.restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF hek] with x hx
    rw [hx]
  have h2 : ∀ᵐ z ∂(P.map F) ⊗ₘ η, z ∈ S := by
    refine (Measure.ae_compProd_iff hS).2 ?_
    filter_upwards [h1, hηκ] with d hd he
    rw [he]
    exact hd
  rw [← heq] at h2
  exact ae_of_ae_map hpair h2

/-- The lens of an occupied strip over walls of sector shape. -/
theorem scaled_lens_of_shape {K : ℝ} {p : Seed} (hK : 8 ≤ K) {d : Walls} (hs : sectorShape K p d) :
    (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled ∧
      points (occupiedStrip p d).dom = sectorInterior p d := by
  obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
  have hconn := (h8 hK).2
  have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
  have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
    obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
    exact ⟨l, h1, h2⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled :=
    Classical.epsilon_spec (p := fun l : Lens => l.occupied p d ∧ l.scaled) hex
  refine ⟨hsp.1, hsp.2, ?_⟩
  obtain ⟨a, ha, he⟩ := (show IsComp (sectorInterior p d) (points (occupiedStrip p d).dom) from
    hsp.1.1.2.1)
  rw [he]
  exact hconn.isPreconnected.connectedComponentIn ha

private theorem exchange_twice' (y : Sph) : exchange (exchange y) = y := by
  induction y using OnePoint.rec with
  | infty =>
    show exchange (exchange pole) = pole
    simp [exchange, invert, dilation, atInfinity, pole, pt]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp [exchange, invert, dilation, atInfinity, pole, pt]
    · have h := N17_2Raw.exchange_pt hz
      show exchange (exchange (pt z)) = pt z
      rw [h, N17_2Raw.exchange_pt (by simpa using inv_ne_zero hz)]
      congr 1
      push_cast
      rw [mul_inv, inv_inv, inv_neg_one]
      ring

/-- The gap chord of a valid lens fills the closed room when the chord fills the half plane. -/
private theorem trace_chart' (l : Lens) (hl : l.valid) {c : Curve} (hc : c.trace = closure half) :
    (c.map (l.chart ∘ exchange)).trace = closure l.room := by
  have hmt := N17_2Raw.mapsTo_exchange
  have hch : ContinuousOn l.chart (closure half) := hl.2.2.1
  rw [N19_2.trace_map_eq hc.le
    (hch.comp N17_2Rev.continuous_exchange.continuousOn hmt), hc, image_comp]
  have e : exchange '' closure half = closure half := by
    refine Subset.antisymm hmt.image_subset fun y hy => ?_
    exact ⟨exchange y, hmt hy, exchange_twice' y⟩
  rw [e]
  exact hl.2.2.2.1.image_eq

private theorem trace_map_on {f : SphereMap} {c : Curve} (hf : ContinuousOn f c.trace) :
    (c.map f).trace = f '' c.trace := by
  have hk : IsCompact c.trace := by
    rw [N19_2.trace_eq_range]
    exact isCompact_range c.rep.continuous
  rw [N17_2Chart.map_eq hk Subset.rfl hf, N19_2.trace_ofRaw]
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨c.rep u, ?_, rfl⟩
    rw [N19_2.trace_eq_range]
    exact ⟨u, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [N19_2.trace_eq_range] at hy
    obtain ⟨u, rfl⟩ := hy
    exact ⟨u, rfl⟩

private theorem filling_critical' (K : ℝ) (hK : 8 ≤ K) : (criticalPair K).filling K := by
  have hc : (-2 : ℝ) < crit K := by unfold crit; linarith
  have h0 : (0 : ℝ) ≤ crit K := by unfold crit; linarith
  have hcum : ∀ s r, 0 ≤ r → (criticalPair K).cum s r = crit K := by
    intro s r hr
    cases s <;>
      simp [Word.cum, Word.atSide, criticalPair, Word.adjacent, Side.select, hr, Finset.card_univ]
    all_goals
      show ((Finset.univ : Finset (Fin 1)).card : ℝ) * crit K = crit K
      simp
  refine ⟨⟨?_, fun s r hr => by rw [hcum s r hr]; exact hc⟩, fun s r hr => (hcum s r hr).le⟩
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xL, criticalPair, Word.adjacent]
  · fin_cases i; simp [Word.xL, criticalPair, Word.adjacent]
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xR, criticalPair, Word.adjacent]

/-- Almost surely the chord in the half plane of the lens of `x.rep` fills the half plane. -/
theorem ae_chord_fills (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) (h19 : type_of% @IGBlueprint.n19_2) :
    ∀ᵐ x ∂wpField p.r,
      (graphPath K (criticalPair K) (signedIn (dual K)
        (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep)
          (π * chi (dual K))))).trace = closure half := by
  haveI : IsProbabilityMeasure (wpField p.r) := (N21_2.wpField_isWP p hp.2.2.1).1
  haveI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hk0 : 0 < K := by linarith
  have h404 := h40 K p ∅ hp countable_empty (fun u hu => absurd hu (notMem_empty u))
  have hshape' : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p (sectorField p x)) :=
    h404.2.1.mono fun x hx => hx.1
  have hcond : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p)
      (gapGraphs p ∅) := h404.2.2
  obtain ⟨κ, hκ, hR⟩ := hcond
  obtain ⟨G, Λ, hGm, hΛm, hGΛ, -, hmem⟩ := exists_wallReader K p hK hp
  set D := (wpField p.r).map (sectorWalls p ∘ sectorField p) with hD
  haveI : IsProbabilityMeasure D := inferInstance
  have hmemG := ae_walls_mem p G hGm hκ.1
    (hmem.mono fun x hx => hx (sectorField p x) (Or.inr rfl))
  have hshD := shape_walls K p hK hp hκ.1 hshape'
  set good : Walls → Prop := fun d => (d.1 ∈ G ∧ d.2 ∈ G) ∧ sectorShape K p d ∧
    (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled ∧
    points (occupiedStrip p d).dom = sectorInterior p d with hgood
  have hgoodae : ∀ᵐ d ∂D, good d := by
    filter_upwards [hmemG, hshD] with d h1 h2
    exact ⟨h1, h2, scaled_lens_of_shape hK h2⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgoodae)
  set M : Set Walls := Nᶜ with hM
  have hMm : MeasurableSet M := hNm.compl
  have hMgood : ∀ d ∈ M, good d := fun d hd => by
    by_contra h
    exact hd (hN h)
  have hMae : ∀ᵐ d ∂D, d ∈ M := measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨F, hFm, hFeq⟩ := exists_chartReader K hK p G Λ hΛm (fun a ha t => (hGΛ a ha).2 t) M hMm
    hMgood
  -- the chordal law
  have hw := filling_critical' K hK
  have hpath := N15_6.hasLawOn_graphPath (k := K) hk0 hw.1.1
  have h19' := h19 K hK _ hw half (pt 0) pole id N17_2Close.stripChart_id
  have hchord : chordIn id K (criticalPair K) = chordal K (criticalPair K) := by
    have e : (fun c : Curve => c.map id) = id := by
      funext c
      exact N1_1.map_id c
    rw [chordIn, inChart, e, Measure.map_id]
  rw [hchord] at h19'
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h19')
  have hTae : ∀ᵐ c ∂chordal K (criticalPair K), c ∈ Bᶜ := measure_eq_zero_iff_ae_notMem.1 hB0
  set S : Set (Walls × PlaneField) := {z | z.1 ∈ M ∧ F z ∈ Bᶜ} with hS
  have hSm : MeasurableSet S := (measurable_fst hMm).inter (hFm hBm.compl)
  have hS1 : ∀ᵐ d ∂D, ∀ᵐ h ∂κ d, (d, h) ∈ S := by
    filter_upwards [hMae, hR] with d hd hRd
    obtain ⟨-, -, hocc, -, -⟩ := hMgood d hd
    have hlaw := (hRd.2 _ hocc).1
    have hg := gap_law K p hK hp _ (κ d) hlaw
    have hpg := hpath.2
    rw [← hg.2, AEMeasurable.map_map_of_aemeasurable (hg.2 ▸ hpath.1) hg.1] at hpg
    rw [← hpg] at hTae
    have h := ae_of_ae_map ((hg.2 ▸ hpath.1).comp_aemeasurable hg.1) hTae
    refine h.mono fun h hh => ⟨hd, ?_⟩
    rw [hFeq d hd h]
    exact hh
  have hSx := given_transfer hκ hSm hS1
  filter_upwards [hSx, ae_field_sectorField K p hK hp h40] with x hx hfield
  obtain ⟨hxM, hxF⟩ := hx
  change F (sectorWalls p (sectorField p x), sectorField p x) ∈ Bᶜ at hxF
  have hxM' : sectorWalls p (sectorField p x) ∈ M := hxM
  rw [hFeq _ hxM'] at hxF
  unfold sectorDisk at hxF
  rw [hfield] at hxF
  by_contra h
  exact hxF (hB h)

/-- The chord of the log strip fills the packed sector. -/
theorem ae_strip_trace (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) (h19 : type_of% @IGBlueprint.n19_2) :
    ∀ᵐ x ∂wpField p.r, (highStrip K p x.rep).trace = packedSector p (sectorWalls p x.rep) := by
  filter_upwards [ae_chord_fills K p hK hp h40 h19, ae_sectorShape_rep K p hK hp h40] with x hx hs
  obtain ⟨hocc, -, hdom⟩ := scaled_lens_of_shape hK hs
  rw [← closure_gap K p hK hp _ _ hs hocc hdom]
  exact trace_chart' _ hocc.1.1 hx

theorem strip_inside (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) (h19 : type_of% @IGBlueprint.n19_2) :
    ∀ᵐ x ∂wpField p.r, (highStrip K p x.rep).trace ⊆ packedSector p (sectorWalls p x.rep) :=
  (ae_strip_trace K p hK hp h40 h19).mono fun _ h => h.le

theorem grounded_trace (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) (h19 : type_of% @IGBlueprint.n19_2) :
    ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep) := by
  filter_upwards [ae_strip_trace K p hK hp h40 h19, ae_sectorShape_rep K p hK hp h40] with x hx hs
  refine ⟨hs, ?_⟩
  have hc : ContinuousOn expPacked (highStrip K p x.rep).trace := by
    refine (N34_3.continuousOn_expPacked_gap (sectorClosed p (sectorWalls p x.rep))).mono ?_
    rw [hx]
    unfold packedSector
    rw [union_assoc, singleton_union, singleton_union]
  unfold highProjection
  rw [trace_map_on hc, hx]

end IGBlueprint.Lib.N46_1
