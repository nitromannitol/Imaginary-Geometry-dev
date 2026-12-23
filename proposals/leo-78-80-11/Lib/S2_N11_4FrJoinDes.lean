import IGBlueprint.Lib.S2_N11_4FrJoinGen

/-!
# Node 11.4: the design of the walk-free departure, with any clause `Rt` for the room after a rear segment

The proof of `departureDesign_freeW`; the room clause is only passed on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

variable (Rt : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop)

/-- What `DepartureDesign` asks for the junction `J` and the shape `κ`, with `Rt`. -/
def DesignAtR (J : Junction) (κ : Shape) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          -- the alternative chord, the gate and the reverse comparison
          (Partition.validW Q N B δ ∧
            (alt k).launch = (J.box κ).F.point ∧
            (J.box κ).F.changes (alt k) r δ ∧
            (∀ c, (J.box κ).F.front c → (alt k).launch = c.start →
              (J.box κ).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
            (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
              E.before.d = (alt k).reverse ∧ E.alt.d = (J.box κ).F.fixed ∧
              E.shieldsAll (J.box κ).F.rear) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box κ).F.K, ∀ u, (J.box κ).F.rear u → (J.box κ).F.segment u = c →
                Rt (J.box κ).X.longer (alt k).reverse (r ∘ Side.opp) δ u) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          -- the images of the alternative chart
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J κ).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J κ x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
              (alt k).f q ∈ depCut J κ x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
          -- the line
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ depFlank J κ x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J κ).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J κ).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          -- the goal is cut off by the gate, in both charts
          (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
            ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
              (∃ u ∈ S, (x.zoomed J κ).f u = (alt k).f (gate k i (1 + rCenter))) ∧
              Disjoint ((x.zoomed J κ).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
          -- the shields
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box κ).F.front (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box κ).F.front (c.map (x.zoomed J κ).f) →
              (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J κ).f ∧
                (x.zoomed J κ).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
              ∀ u ∈ c.trace, ∀ v ∈ closure half,
                (x.zoomed J κ).f v = (x.zoomed J κ).f u → v = u))

variable {Rt}

theorem design_of_modelR (J : Junction) (hJ : J.OK) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (h : FreeModelR Rt J r) :
    DesignAtR Rt J .free r N₀ B₀ := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, a, core, gate, hA, hIm, hLine, hGoal, hFr1, hFr2, hFr3⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, fun _ => a, fun _ => core, fun _ => gate, measurable_const,
    fun x ok => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hA
  refine ⟨⟨h1, h2, h3, h4, h5, fun _ => h6, h7⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K, hK, hKh, hKc, hKp, ⟨q, hq, hqh⟩, hW, hKq⟩ := hIm
    refine ⟨K, hK, hKh, hKc, hKp, ⟨q, hq, window_subset hJ ok ⟨hqh, hW q hq⟩⟩,
      fun q hq hcl => ?_, fun q hq hqK => ?_⟩
    · obtain ⟨z, hzW, hz, hzK⟩ := mem_closure_iff.1 hcl _ (isOpen_near _ _) (hW q hq)
      have hzh : z ∈ half := by
        by_contra h
        exact hzK (hKh h)
      rw [depCut_eq] at hz
      obtain hz | hz := hz
      · exact hz hzh
      · obtain ⟨t, ht⟩ := mem_iUnion.1 hz
        exact physicalRay_compl_half t (free_window ok t ⟨ht, hzW⟩) hzh
    · exact ⟨halfCompl_subset_depCut J .free x (hKq q hq hqK).1, (hKq q hq hqK).2⟩
  · intro s y hy hfit
    obtain ⟨l1, l2, l3, l4⟩ := hLine s y hy hfit
    have hW : a.f (realPt y) ∈ J.e.near (-(20 * J.L)) := by
      obtain ⟨-, -, -, -, -, -, hW, -⟩ := hIm
      exact hW _ hfit
    refine ⟨hW, fun hf => l1 ?_, ?_, ?_, l4⟩
    · refine free_window ok _ ⟨?_, hW⟩
      exact hf
    · rwa [show (x.zoomed J .free).launch = J.e.turn (pt 0) from ok.launch]
    · rwa [show (x.zoomed J .free).goal = J.e.turn pole from ok.goal]
  · obtain ⟨hp, i, hi, d, hd, hwall, T, hT, hTW, hgT, hTd, y, hy, hyd⟩ := hGoal
    exact ⟨hp, i, hi, joined_far hJ ok hd hwall hT hTW hgT hTd hy hyd⟩
  · intro c hc hc0 hch
    refine ⟨hFr3 c hc hc0 hch, fun hfront => ?_⟩
    have hg := ok.good.2.1
    have hcont : ContinuousOn (x.zoomed J .free).f c.trace := hg.2.mono hch
    have htr : (c.map (x.zoomed J .free).f).trace = (x.zoomed J .free).f '' c.trace :=
      N53_2Fin.trace_map_on hcont
    have hst : (c.map (x.zoomed J .free).f).start = J.e.turn (pt 0) := by
      rw [N53_2Fin.start_map_on hcont, hc0]
      exact ok.launch
    have hcl : (c.map (x.zoomed J .free).f).trace ⊆ closure half := by
      rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      exact free_maps_closure ok (hch hu)
    have hW : (c.map (x.zoomed J .free).f).trace ⊆ J.e.near (-(20 * J.L)) :=
      hFr1 _ hfront hcl hst
    have huniq : ∀ u ∈ c.trace, ∀ v ∈ closure half,
        (x.zoomed J .free).f v = (x.zoomed J .free).f u → v = u := fun u hu v hv e =>
      free_unique hJ ok (hch hu) hv (hW (htr.symm ▸ mem_image_of_mem _ hu)) e
    have htc : IsCompact c.trace :=
      isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)
    have hsim : (c.map (x.zoomed J .free).f).Simple :=
      (N27_4.map_simple_trace htc subset_rfl hcont
        (fun u hu v hv e => huniq v hv u (hch hu) e) hc).1
    obtain ⟨c', hc's, hc'0, hc'h, hc'e⟩ := hFr2 _ hfront (subset_inter hW hcl) hst hsim
    refine ⟨⟨c', hc's, hc'0, hc'h, hc'e, ?_⟩, huniq⟩
    have htr' : (c'.map a.f).trace = a.f '' c'.trace :=
      N53_2Fin.trace_map_on (h1.1.2.1.2.mono hc'h)
    show (x.zoomed J .free).f '' c.trace ⊆ a.f '' c'.trace
    rw [← htr, ← htr', hc'e]

/-- **`DepartureDesign` at the shape `free`**, with `Rt`, from the two room statements. -/
theorem design_freeR (hRt : Shrinks Rt) (P5 : FrontRoomStep) (P6 : RearRoomR Rt) (J : Junction) (hJ : J.OK)
    (hU : ∃ c, Uses (J.box .free).X J.e c) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    DesignAtR Rt J .free r N₀ B₀ :=
  design_of_modelR J hJ r N₀ B₀ (freeModelR hRt N11_4FrD.domainStep N11_4FrC.chartStep N11_4FrG.gateStep
    N11_4FrC.liftStep N11_4FrC.markStep (N11_4FrV.reverseStep N11_4FrG.gateStep) P5 P6 J hJ hU r hr)

end Lib.N11_4Fre
end IGBlueprint
