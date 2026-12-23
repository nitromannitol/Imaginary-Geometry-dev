import IGBlueprint.Lib.S2_N11_4FreDefs
import IGBlueprint.Lib.S2_N11_4StageChart

/-!
# Node 11.4: the weaker model of the walk-free departure is enough

`departureDesign_freeW_of_chord` has the conclusion of `departureDesign_free_of_chord` and asks for `FreeModelW`
only. The one new step is `joined_far`: a connected set in the window, off the gate, is carried back to the chart of
the chord, and joined there to the connected set of `free_far`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

theorem weak_of_model {J : Junction} {r : Side → ℝ} (h : FreeModel J r) : FreeModelW J r := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, a, core, gate, h1, h2, h3, ⟨hp, i, hi, d, hd, hw, hf, hf'⟩, h5⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, a, core, gate, h1, h2, h3, ⟨hp, i, hi, d, hd, hw, _,
    isPreconnected_singleton, singleton_subset_iff.2 hf, mem_singleton _, ?_, _, mem_singleton _, hf'⟩, h5⟩
  exact disjoint_singleton_left.2 fun h => hf' (subset_closure (hw h))

/-- A connected part of the region has a connected preimage. -/
theorem preimage_conn {f : SphereMap} {V T : Region} (hf : Extended f half V) (hV : V ⊆ half) (hT : IsPreconnected T)
    (hTV : T ⊆ V) : IsPreconnected (half ∩ f ⁻¹' T) := by
  have hb : BijOn f half V := hf.1.2.2.1
  have hho : IsOpen half := N17_2Far.isOpen_half
  have h := hT.preimage_of_isOpenMap (f := fun p : half => f p)
    (fun p q e => Subtype.ext (hb.injOn p.2 q.2 e)) (fun U hU => by
      have e : (fun p : half => f p) '' U = f '' (Subtype.val '' U) := by rw [image_image]
      rw [e]
      exact isOpen_image_uniform hf hV (Subtype.coe_image_subset _ _) (hho.isOpenMap_subtype_val _ hU))
    (fun y hy => by
      obtain ⟨p, hp, e⟩ := hb.surjOn (hTV hy)
      exact ⟨⟨p, hp⟩, e⟩)
  have e : half ∩ f ⁻¹' T = Subtype.val '' ((fun p : half => f p) ⁻¹' T) := by
    rw [show (fun p : half => f p) ⁻¹' T = Subtype.val ⁻¹' (f ⁻¹' T) from rfl, Subtype.image_preimage_coe]
  rw [e]
  exact h.image _ continuous_subtype_val.continuousOn

/-- The far side of the gate is joined to the goal of the chord, off the gate. -/
theorem joined_far {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (hJ : J.OK)
    (ok : x.OK J .free r N₀ B₀) {d : ℝ} (hd : d < 20 * J.L) {G T : Set Sph} (hG : G ⊆ J.e.near (-d))
    (hT : IsPreconnected T) (hTW : T ⊆ half ∩ J.e.near (-(20 * J.L))) {g y : Sph} (hg : g ∈ T) (hTG : Disjoint T G)
    (hy : y ∈ T) (hyd : y ∉ closure (J.e.near (-d))) :
    ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
      (∃ u ∈ S, (x.zoomed J .free).f u = g) ∧ Disjoint ((x.zoomed J .free).f '' S) G := by
  obtain ⟨S, hS, hSh, hSp, ⟨u, hu, hue⟩, hSd⟩ := free_far hJ ok hd (hTW hy) hyd
  have hgd := ok.good.2.1
  have hreg : T ⊆ (x.zoomed J .free).region := hTW.trans (window_subset hJ ok)
  have hpre := preimage_conn hgd ok.good.2.2 hT hreg
  have hsur : ∀ q ∈ T, ∃ v ∈ half, (x.zoomed J .free).f v = q := fun q hq => hreg hq
  obtain ⟨v, hv, hve⟩ := hsur y hy
  have huv : u = v := free_uni ok (hSh hu) hv (hue.trans hve.symm)
  obtain ⟨w, hw, hwe⟩ := hsur g hg
  refine ⟨S ∪ (half ∩ (x.zoomed J .free).f ⁻¹' T), ?_, ?_, Or.inl hSp, ⟨w, Or.inr ⟨hw, ?_⟩, hwe⟩, ?_⟩
  · exact IsPreconnected.union u hu ⟨huv ▸ hv, show (x.zoomed J .free).f u ∈ T from hue ▸ hy⟩ hS hpre
  · exact union_subset hSh (inter_subset_left.trans subset_closure)
  · exact show (x.zoomed J .free).f w ∈ T from hwe ▸ hg
  · rw [image_union, disjoint_union_left]
    refine ⟨hSd.mono_right hG, hTG.mono_left ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2

/-- **The walk-free departure from the weaker model.** -/
theorem departureDesign_freeW (J : Junction) (hJ : J.OK) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (h : FreeModelW J r) : ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J .free r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          (Partition.validW Q N B δ ∧
            (alt k).launch = (J.box .free).F.point ∧
            (J.box .free).F.changes (alt k) r δ ∧
            (∀ c, (J.box .free).F.front c → (alt k).launch = c.start →
              (J.box .free).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
            (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
              E.before.d = (alt k).reverse ∧ E.alt.d = (J.box .free).F.fixed ∧
              E.shieldsAll (J.box .free).F.rear) ∧
            (Shape.free = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u →
                (J.box .free).F.segment u = c →
                (J.box .free).X.longer.beyond (alt k).reverse (r ∘ Side.opp) δ u) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J .free).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J .free x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
              (alt k).f q ∈ depCut J .free x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ depFlank J .free x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
            ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
              (∃ u ∈ S, (x.zoomed J .free).f u = (alt k).f (gate k i (1 + rCenter))) ∧
              Disjoint ((x.zoomed J .free).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box .free).F.front (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box .free).F.front (c.map (x.zoomed J .free).f) →
              (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J .free).f ∧
                (x.zoomed J .free).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
              ∀ u ∈ c.trace, ∀ v ∈ closure half,
                (x.zoomed J .free).f v = (x.zoomed J .free).f u → v = u)) := by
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

/-- The same, where the model may use a chord of the walk-free departure. -/
theorem departureDesign_freeW_of_chord (J : Junction) (hJ : J.OK) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (h : (∃ x : DepChord, x.OK J .free r N₀ B₀) → FreeModelW J r) :
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J .free r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          (Partition.validW Q N B δ ∧
            (alt k).launch = (J.box .free).F.point ∧
            (J.box .free).F.changes (alt k) r δ ∧
            (∀ c, (J.box .free).F.front c → (alt k).launch = c.start →
              (J.box .free).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
            (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
              E.before.d = (alt k).reverse ∧ E.alt.d = (J.box .free).F.fixed ∧
              E.shieldsAll (J.box .free).F.rear) ∧
            (Shape.free = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u →
                (J.box .free).F.segment u = c →
                (J.box .free).X.longer.beyond (alt k).reverse (r ∘ Side.opp) δ u) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J .free).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J .free x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
              (alt k).f q ∈ depCut J .free x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ depFlank J .free x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
            ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
              (∃ u ∈ S, (x.zoomed J .free).f u = (alt k).f (gate k i (1 + rCenter))) ∧
              Disjoint ((x.zoomed J .free).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box .free).F.front (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box .free).F.front (c.map (x.zoomed J .free).f) →
              (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J .free).f ∧
                (x.zoomed J .free).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
              ∀ u ∈ c.trace, ∀ v ∈ closure half,
                (x.zoomed J .free).f v = (x.zoomed J .free).f u → v = u)) := by
  by_cases hx : ∃ x : DepChord, x.OK J .free r N₀ B₀
  · exact departureDesign_freeW J hJ r N₀ B₀ (h hx)
  · exact ⟨0, 1, 1, 1, one_pos, one_pos, one_pos, fun _ => default, fun _ => id,
      fun _ _ _ => default, measurable_const, fun x ok => absurd ⟨x, ok⟩ hx⟩

end Lib.N11_4Fre
end IGBlueprint
