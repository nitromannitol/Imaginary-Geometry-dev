import IGBlueprint.Lib.N37_4FinLawDefs
import IGBlueprint.Lib.N37_4FinLawInhC
import IGBlueprint.Lib.N37_4FinLawInhD
import IGBlueprint.Lib.N37_3Finish
import IGBlueprint.Lib.N40_4FinTlt
import IGBlueprint.Lib.N47_2FinPieMea

/-!
# Node 37.4: the boundary graph with inherited data from a chart

`edge_agree`: any version of the graph of the opening in a nest is the edge of the path of the inherited graph, for valid heights.
`inheritStep`: the piece `InheritStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- **The edge of the inherited path is read from any version of the graph of the opening.** -/
theorem edge_agree {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {N : Nest} (hN : N.valid) (hNI : N.outer.flat ⊆ d.I)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N d.k d.word G) :
    ∀ᵐ k ∂gffLaw hWin u, G (restrictField N.middle.inside k) = d.edge (d.version u k) N.inner := by
  obtain ⟨hgr, h1⟩ := N37_3Ed.n37_3_of_core N37_3Cy.inherited_core d u hd
  obtain ⟨G', h2, h3, -⟩ := h1 N d u hN hNI hNI hd rfl rfl rfl
  have hr : Measurable fun k : HField => restrictField N.middle.inside k := N37_3.measurable_restrict_middle hN
  have hE : MeasurableSet {k | G k = G' k} := measurableSet_eq_fun hG.1 h2.1
  have h4 : ∀ᵐ z ∂d.reference N, z.2 ∈ {k | G k = G' k} := by
    unfold RootData.reference
    have hm : AEMeasurable (fun x : Curve × HField => (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2)) (paired d.k d.word) :=
      (N37_3.MC d.k d.word N hN).prodMk (hr.comp measurable_snd).aemeasurable
    refine (ae_map_iff hm (measurable_snd hE)).2 ?_
    filter_upwards [hG.2, h2.2] with x a1 a2
    exact a1.trans a2.symm
  have h5 := (hgr.2.2.2 N hN hNI).1.1.ae_le h4
  have h6 := ae_of_ae_map ((N37_3.ME d u N hN hNI hgr).prodMk hr.aemeasurable) h5
  filter_upwards [h3, h6] with k a1 a2
  exact Eq.trans a2 a1

/-- The law of the field in a smaller window and its Green form. -/
theorem part_facts {B C : Window} (hC : ZBAdmissible C) (hBC : B ≤ C) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld C} (hh : Measurable h) {M : Fld C} (hM : HarmonicDist M (points B)) (hg : GreenGiven P ⊥ h (fun _ => M) (fun _ => points B)) :
    HarmonicDist (restrictField B M) (points B) ∧ GFF P (fun x => restrictField B (h x)) (hvalue (restrictField B M)) ∧
      GreenGiven P ⊥ (fun x => restrictField B (h x)) (fun _ => restrictField B M) (fun _ => points B) := by
  have hB : ZBAdmissible B := InteractingSLE.GFF.zbAdmissible_mono hBC hC
  have hhm : Measurable fun x => restrictField B (h x) := (N2_3R.measurable_restrictField hBC).comp hh
  have hM' : HarmonicDist (restrictField B M) (points B) := by
    obtain ⟨g, h1, h2⟩ := hM
    refine ⟨g, h1, fun ψ hψ => ?_⟩
    rw [part_apply hBC, h2 _ (by rw [coe_testIncl hBC]; exact hψ), coe_testIncl hBC]
  have hc : Gau B P h M := fun φ => by
    have h1 := (N26_1Fin.condExp_bot_ae (P := P) fun x => cis (h x φ)).symm.trans (hg.2.2 φ)
    exact h1.exists.choose_spec
  have hlaw : P.map (fun x => restrictField B (h x)) = gffLaw B (hvalue (restrictField B M)) :=
    law_part hC hBC hh hc le_rfl (by rw [sdiff_self]; exact isOpen_empty) hM'
  obtain ⟨g, hg1, hg2⟩ := id hM'
  have hv : EqOn (hvalue (restrictField B M)) g (points B) := fun z hz => N26_2.hvalue_eq B.isOpen subset_rfl hg1 hg2 hz
  have hcont : ContinuousOn (hvalue (restrictField B M)) (points B) :=
    (show ContinuousOn g (points B) from fun z hz => (hg1 z hz).1.continuousAt.continuousWithinAt).congr hv
  have hloc : LocallyIntegrableOn (hvalue (restrictField B M)) (points B) := hcont.locallyIntegrableOn B.isOpen.measurableSet
  have h1 : GFF P (fun x => restrictField B (h x)) (hvalue (restrictField B M)) :=
    gff_map hloc (N25_2.gff_gffLaw hB hloc) inferInstance hhm (by rw [hlaw, Measure.map_id])
  have h2 : regular B (hvalue (restrictField B M)) = restrictField B M := N25_2Pin.fld_ext fun φ => by
    rw [N25_2.regular_apply hloc, hg2 φ φ.tsupport_subset]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show hvalue _ z * φ z = g z * φ z
    by_cases hz : z ∈ points B
    · rw [hv hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]
  have h3 := N26_1Fin.gff_green hB hloc h1
  rw [h2] at h3
  exact ⟨hM', h1, h3⟩

/-- **InheritStep.** -/
theorem inheritStep : InheritStep := by
  intro C B v p φ l r a M J hJ hC hBC hB hv hfin hM hg ⟨L, α, ⟨hL, hval⟩, hT⟩
  obtain ⟨hM₀, hG₀, hg₀⟩ := part_facts hC hBC measurable_snd hM hg
  set hW : Reply C → Fld B := fun x => restrictField B x.2 with hWdef
  have hWm : Measurable hW := (N2_3R.measurable_restrictField hBC).comp measurable_snd
  obtain ⟨g₀, hg1, hg2⟩ := id hM₀
  have hm₀ : Harmonic (points B) (hvalue (restrictField B M)) := (harm_rep B.isOpen subset_rfl hM₀).1
  obtain ⟨N, Y, hNm, hYm, hYk, hsp, hgr⟩ := exists_code (W := v.W) hB hv.1 hm₀ hG₀
  have hGle : edgeGerm J hW v.W ≤ (inferInstance : MeasurableSpace (Reply C)) := (iInf_le _ 0).trans (N42_1Fin.readSigma_le _)
  set d : RootData := ⟨p.q, l, r, v.I⟩ with hd
  -- the conditional law of the pair
  set κ := condDistrib id Y J with hκ
  have h0 : Given J Y id κ := given_condDistrib hYm aemeasurable_id
  have hVm := measurable_viewField (p := p) (φ := φ) hv hL
  have hf : ∀ k : Fld C, v.field p φ L α k = viewField v p φ L α (restrictField B k) := fun k => viewField_restrict hBC hv hL k
  let T : Reply C → Response × HField := fun x => (x.1, v.field p φ L α x.2)
  have hT' : T = fun x => (x.1, viewField v p φ L α (hW x)) := funext fun x => Prod.ext rfl (hf x.2)
  have hTm : Measurable T := by rw [hT']; exact measurable_fst.prodMk (hVm.comp hWm)
  have h1 : Given J Y T fun y => (κ y).map T := N73_1Fin.given_map_right h0 hTm
  have h2 : Given J Y hW fun y => (κ y).map hW := N73_1Fin.given_map_right h0 hWm
  refine ⟨L, α, hL, hval, Y, hYm, hYk, fun y => (κ y).map T, h1, ?_⟩
  have hsY : ∀ {R : (ℕ → Bool) → Prop}, (∀ᵐ x ∂J, R (Y x)) → ∀ᵐ y ∂J.map Y, R y := fun {R} hR => by
    have h3 := N40_4Fin.trans_ae h0 (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id J) (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id _) (q := fun y _ => R y) hR
    filter_upwards [h3, h0.2.2.2.1] with y a1 a2
    exact a1.exists.choose_spec
  -- the heights
  have c1 : ∀ᵐ y ∂J.map Y, HarmonicDist (N y) (points v.W) := hsY hsp.2.2.2.1
  have c2 := hsY (R := fun y => ∀ x ∈ v.I, ∃ r : ℝ, 0 < r ∧ oddAcross r fun w => hvalue (N y - restrictField B M) (localCoord v.f (w + x)))
    (odd_all _ hGle hWm hM₀ hg₀ hv hsp)
  have c3 := hsY (R := fun y => ∀ ψ : Test B, ∫ k, cis (k ψ) ∂(κ y).map hW = charGaussian (N y ψ) (greenCov (points v.W) ψ ψ))
    (N27_3K1.fib_char hB.2 h2 (ae_of_all _ fun _ => ⟨v.W.isOpen, hv.1⟩) hgr)
  -- the path
  obtain ⟨E⟩ := IGBlueprint.Lib.N37_3Mu.exists_exhaust hv.2.1 hv.2.2.1 hv.2.2.2.1
  have hex : ∀ j, ∃ G, atOpening (E.N j) p.q (Word.adjacent l r) G := fun j => by
    obtain ⟨G, h3, -, -⟩ := (N37_3Ed.n37_3_of_core N37_3Cy.inherited_core d _ hval).2 (E.N j) d _ (E.valid j) (E.flat j) (E.flat j) hval rfl rfl rfl
    exact ⟨G, h3⟩
  choose G hG using hex
  have c4 := N40_4Fin.trans_ae h1 (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id J) (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id _)
    (q := fun _ t => ∀ j, a.join ((G j (restrictField (E.N j).middle.inside t.2)).map v.f) ∈ t.1.initial)
    (ae_all_iff.2 fun j => hT (E.N j) (E.valid j) (E.flat j) (G j) (hG j))
  filter_upwards [c1, c2, c3, c4, h0.2.2.2.1] with y e1 e2 e3 e4 e5
  have hp : IsProbabilityMeasure ((κ y).map hW) := (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance
  have hlaw : ((κ y).map T).map Prod.snd = gffLaw hWin (hvalue (viewField v p φ L α (N y))) := by
    rw [← field_law hv hL e1 e3, Measure.map_map measurable_snd hTm, Measure.map_map hVm hWm, hT']
    rfl
  obtain ⟨f1, -, f2⟩ := field_rep (p := p) (φ := φ) hv hL e1
  obtain ⟨-, -, f3⟩ := field_rep (p := p) (φ := φ) hv hL ⟨g₀, fun z hz => hg1 z (hv.1 hz), fun ψ _ => hg2 ψ ψ.tsupport_subset⟩
  have hdy : d.valid (hvalue (viewField v p φ L α (N y))) := by
    refine valid_of_odd hval f1 fun x hx => ?_
    obtain ⟨ρ, hρ, h3⟩ := e2 x hx
    refine ⟨ρ, hρ, odd_congr h3 fun w hw => ?_⟩
    have hw' : w + (x : ℂ) ∈ H := N43_5Fin.shift_mem hw.1 x
    rw [hf M, f2 _ hw', f3 _ hw']
    obtain ⟨g, b1, b2⟩ := id e1
    have hz := (view_conf hv).2.mapsTo hw'
    rw [N27_3K1.hvalue_sub v.W.isOpen hv.1 b1 (fun z hz => hg1 z (hv.1 hz)) b2 (fun ψ _ => hg2 ψ ψ.tsupport_subset) hz,
      N26_2.hvalue_eq v.W.isOpen hv.1 b1 b2 hz, N26_2.hvalue_eq B.isOpen subset_rfl hg1 hg2 (hv.1 hz)]
    ring
  have hgraph := (N37_3Ed.n37_3_of_core N37_3Cy.inherited_core d _ hdy).1
  refine ⟨_, hdy, hgraph, hlaw, ?_⟩
  have hc1 : ∀ᵐ t ∂(κ y).map T, d.trace (d.version (hvalue (viewField v p φ L α (N y))) t.2) :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hlaw]; exact hgraph.2.1)
  have hc2 : ∀ᵐ t ∂(κ y).map T, ∀ j, G j (restrictField (E.N j).middle.inside t.2) =
      d.edge (d.version (hvalue (viewField v p φ L α (N y))) t.2) (E.N j).inner :=
    ae_all_iff.2 fun j => ae_of_ae_map (p := fun k => G j (restrictField (E.N j).middle.inside k) =
      d.edge (d.version (hvalue (viewField v p φ L α (N y))) k) (E.N j).inner) measurable_snd.aemeasurable
      (by rw [hlaw]; exact edge_agree hdy (E.valid j) (E.flat j) (hG j))
  filter_upwards [hc1, hc2, e4] with t t1 t2 t3 A hA hAI
  exact initial_of_nests t1 hv.2.2.2.2.2.1 hfin E (fun j => t2 j ▸ t3 j) A hA hAI

end IGBlueprint.Lib.N37_4Fin
