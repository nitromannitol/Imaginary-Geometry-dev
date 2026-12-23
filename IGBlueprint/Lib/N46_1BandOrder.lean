import IGBlueprint.Lib.N46_1BandDefs
import IGBlueprint.Lib.N46_1BandTop
import IGBlueprint.Lib.N46_1ArmStart
import IGBlueprint.Lib.N46_1Arms
import IGBlueprint.Lib.N46_1Sticks
import IGBlueprint.Lib.N46_1ArmsLoop
import IGBlueprint.Lib.N6_4IntThrough
import IGBlueprint.Lib.N19_2

/-! # The assembly of the band order of node 46.1 -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The lens of a shaped sector is valid and its domain is the sector. -/
theorem lens_of_shape (K : ℝ) (p : Seed) (hK : 8 ≤ K) (d : Walls) (hs : sectorShape K p d) :
    (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).valid ∧
      points (occupiedStrip p d).dom = sectorInterior p d := by
  obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
  have hconn := (h8 hK).2
  have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
  have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
    obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
    exact ⟨l, h1, h2⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled := Classical.epsilon_spec hex
  refine ⟨hsp.1, hsp.1.1.1, ?_⟩
  obtain ⟨a, ha, he⟩ : IsComp (sectorInterior p d) (points (occupiedStrip p d).dom) := hsp.1.1.2.1
  rw [he]
  exact hconn.isPreconnected.connectedComponentIn ha

/-- One arm lies in the first part of the chart arm and the tail of its wall. -/
theorem arm_split (F : SphereMap) (p : Seed) (d : Walls) (a : OffRay) (w : Passage) (L : Curve) (T : ℝ)
    (hc : Continuous a.u) (hi : a.toInfinity) (hL : ChartSide F p d a w L T) (hW : WallFrom p d a w) :
    ∃ s ∈ w.I, F L.finish = packed (w.pos s) ∧
      a.packedArc.trace ⊆ insert (pt 1) (packed '' (w.pos '' (w.I ∩ Ici s))) ∪ F '' L.trace := by
  obtain ⟨hT, himg, hfin, hbefore, hat⟩ := hL
  obtain ⟨σ, hm, -, hσ⟩ := hW T hT hbefore hat
  refine ⟨σ T, (hσ T le_rfl).1, by rw [hfin, ← (hσ T le_rfl).2], fun q hq => ?_⟩
  rcases arc_trace a hc hi hq with rfl | ⟨v, ⟨t, ht, rfl⟩, rfl⟩
  · exact Or.inl (mem_insert _ _)
  rcases le_total t T with htT | htT
  · exact Or.inr (himg.symm ▸ ⟨a.u t, ⟨t, ⟨ht, htT⟩, rfl⟩, rfl⟩)
  · refine Or.inl (mem_insert_of_mem _ ⟨a.u t, ⟨σ t, ⟨(hσ t htT).1, ?_⟩, (hσ t htT).2.symm⟩, rfl⟩)
    exact hm self_mem_Ici htT htT

/-- The contact of each arm with its wall, read off the chart, makes the arms run forward along the walls and go
to infinity. These are the two hypotheses of `arms_loop`. -/
theorem arms_of_chart (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (htrace : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep))
    (hchart : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧
      ∀ z ∈ H, ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          ((chartChord K p x.rep).through {pt z}).trace = closure A ∧
          (∃! t, t ∈ (chartChord K p x.rep).times (pt z)) ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (Continuous (regularArms p x.rep u).1.u ∧ Continuous (regularArms p x.rep u).2.u) ∧
      ((regularArms p x.rep u).1.toInfinity ∧ (regularArms p x.rep u).2.toInfinity ∧
        (regularArms p x.rep u).1.u 0 = u ∧ (regularArms p x.rep u).2.u 0 = u) ∧
      (WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
        WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) := by
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hg : p.good := hp.2.2.1
  have hco := ae_arms_continuation p hg hq u h29
  have hst := arm_sticks K p hK hp u
  have hline : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (wallLines p (sectorWalls p x.rep)).1.line ∧ (wallLines p (sectorWalls p x.rep)).2.line := by
    filter_upwards [htrace] with x hx _
    exact ⟨hx.1.1, hx.1.2.1⟩
  have hwall : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 := by
    filter_upwards [hco, hst, hline] with x hc hs hl hin
    exact ⟨fun T hT _ hat => forward_of_sticks _ _ (hl hin).1 p u _ x.rep hc.1 (hs hin).1 T hT hat,
      fun T hT _ hat => forward_of_sticks _ _ (hl hin).2 p u _ x.rep hc.2 (hs hin).2 T hT hat⟩
  have hmerge : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (∃ T : ℝ, ∃ σ : ℝ → ℝ, Tendsto σ atTop atTop ∧
        ∀ t ≥ T, (regularArms p x.rep u).1.u t = (wallLines p (sectorWalls p x.rep)).1.pos (σ t)) ∧
      (∃ T : ℝ, ∃ σ : ℝ → ℝ, Tendsto σ atTop atTop ∧
        ∀ t ≥ T, (regularArms p x.rep u).2.u t = (wallLines p (sectorWalls p x.rep)).2.pos (σ t)) := by
    filter_upwards [htrace, hchart, hwall] with x hx hch hw hin
    obtain ⟨-, hval, hdom⟩ := lens_of_shape K p hK _ hx.1
    obtain ⟨-, -, hroom, -⟩ := push_disk (stripLens p x.rep) hval
    have hu : packed u ∈ ((stripLens p x.rep).chart ∘ exchange) '' half := by
      rw [hroom]
      exact ⟨u, by rw [show points (stripLens p x.rep).dom = sectorInterior p (sectorWalls p x.rep) from hdom]
                   exact hin, rfl⟩
    obtain ⟨y, ⟨z, hz, rfl⟩, hyu⟩ := hu
    obtain ⟨-, hdisk⟩ := hch hin
    obtain ⟨L, R, A, T₁, T₂, -, -, -, -, -, -, -, -, -, -, hL, hR⟩ := hdisk z hz hyu
    obtain ⟨hT1, -, -, hb1, hat1⟩ := hL
    obtain ⟨hT2, -, -, hb2, hat2⟩ := hR
    obtain ⟨σ, -, hσ, he⟩ := (hw hin).1 T₁ hT1 hb1 hat1
    obtain ⟨σ', -, hσ', he'⟩ := (hw hin).2 T₂ hT2 hb2 hat2
    exact ⟨⟨T₁, σ, hσ, fun t ht => (he t ht).2⟩, ⟨T₂, σ', hσ', fun t ht => (he' t ht).2⟩⟩
  filter_upwards [arms_of_merger p hg hq u h29 hline hmerge, hco, hwall] with x ha hc hw hin
  exact ⟨⟨hc.1.1.1, hc.2.1.1⟩, ha hin, hw hin⟩

/-- **The assembly of the band order of node 46.1**, from the strip trace, the chart arms and the loop of the
arms. -/
theorem band_order_sub (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (htrace : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep))
    (hchart : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧
      ∀ z ∈ H, ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          ((chartChord K p x.rep).through {pt z}).trace = closure A ∧
          (∃! t, t ∈ (chartChord K p x.rep).times (pt z)) ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hloop : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → IsLoop (armsTrace p x.rep u)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ∃ G : Region, JordanDisk G ∧ (stripPrefix K p u x.rep).trace = closure G ∧
        frontier G = (regularArms p x.rep u).1.packedArc.trace ∪
          (regularArms p x.rep u).2.packedArc.trace := by
  filter_upwards [arms_of_chart K p hK hp u h29 htrace hchart, htrace, hchart, hloop]
    with x hA hs hch hloop hin
  obtain ⟨hco, harm, hwall⟩ := hA hin
  obtain ⟨hocc, hval, hdom⟩ := lens_of_shape K p hK _ hs.1
  set l := stripLens p x.rep with hl
  change l.occupied p (sectorWalls p x.rep) at hocc
  change l.valid at hval
  change points l.dom = sectorInterior p (sectorWalls p x.rep) at hdom
  obtain ⟨hFc, hFi, hroom, hpush⟩ := push_disk l hval
  -- the point of the chart over `u`
  have hu : packed u ∈ (l.chart ∘ exchange) '' half := by
    rw [hroom]
    exact ⟨u, by rw [hdom]; exact hin, rfl⟩
  obtain ⟨y, ⟨z, hz, rfl⟩, hyu⟩ := hu
  obtain ⟨htr, hdisk⟩ := hch hin
  obtain ⟨L, R, A, T₁, T₂, -, -, hLf, hRf, -, hA, hAh, hfr, hAt, -, hL, hR⟩ := hdisk z hz hyu
  obtain ⟨hGj, hGc, hGf⟩ := hpush A hA hAh
  set F : SphereMap := l.chart ∘ exchange with hF
  set G : Region := F '' A with hG
  -- the past is the closure of the image disk
  have hpre : (stripPrefix K p u x.rep).trace = closure G := by
    have e : stripPrefix K p u x.rep = (((chartChord K p x.rep).through {pt z}).map F) := by
      have hsing : F '' {pt z} = {packed u} := by rw [image_singleton, hyu]
      have hzc : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
      have h := IGBlueprint.Lib.N6_4.through_map_injOn (g := F) (K := closure half)
        isClosed_closure.isCompact (c := chartChord K p x.rep) htr.le hFc hFi
        (E := {pt z}) isClosed_singleton (singleton_subset_iff.2 hzc)
      rw [hsing] at h
      exact h
    have hsub : ((chartChord K p x.rep).through {pt z}).trace ⊆ closure half := by
      rw [hAt]; exact closure_mono hAh
    rw [e, IGBlueprint.Lib.N19_2.trace_map_eq hsub hFc, hAt, ← hGc]
  obtain ⟨-, hGl⟩ := disk_rim G hGj
  -- the arms lie on the frontier
  obtain ⟨h1, h2, -, -⟩ := harm
  obtain ⟨c1, c2⟩ := hco
  obtain ⟨w1, w2⟩ := hwall
  obtain ⟨s₁, hs₁, e1, sub1⟩ := arm_split F p _ _ _ L T₁ c1 h1 hL w1
  obtain ⟨s₂, hs₂, e2, sub2⟩ := arm_split F p _ _ _ R T₂ c2 h2 hR w2
  obtain ⟨a, ha0, haL⟩ := hLf
  obtain ⟨b, hb0, hbR⟩ := hRf
  replace ha0 : a < 0 := by
    have h : 0 < Side.left.sign * a := ha0
    simp only [Side.sign, Side.select] at h
    linarith
  replace hb0 : 0 < b := by
    have h : 0 < Side.right.sign * b := hb0
    simp only [Side.sign, Side.select] at h
    linarith
  have va : (value L.finish).re = a := by rw [← haL]; rfl
  have vb : (value R.finish).re = b := by rw [← hbR]; rfl
  rw [va, vb] at hfr
  have htails := bank_tail K p hK _ hs.1 l hocc a b s₁ s₂ ha0 hb0 hs₁ hs₂
    (by rw [haL]; exact e1) (by rw [hbR]; exact e2)
  have hsubf : armsTrace p x.rep u ⊆ frontier G := by
    rw [hGf, hfr, image_union, image_union]
    rintro q (hq | hq)
    · rcases sub1 hq with h | h
      · refine Or.inl (Or.inl (htails ?_))
        rcases h with rfl | h
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (Or.inl h)
      · exact Or.inl (Or.inr h)
    · rcases sub2 hq with h | h
      · refine Or.inl (Or.inl (htails ?_))
        rcases h with rfl | h
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (Or.inr h)
      · exact Or.inr h
  exact ⟨G, hGj, hpre, (loop_sub _ _ (hloop hin) hGl hsubf).symm⟩

/-- **The band order of node 46.1**, from the strip trace and the chart arms. -/
theorem band_order (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (htrace : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep))
    (hchart : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧
      ∀ z ∈ H, ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          ((chartChord K p x.rep).through {pt z}).trace = closure A ∧
          (∃! t, t ∈ (chartChord K p x.rep).times (pt z)) ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ∃ G : Region, JordanDisk G ∧ (stripPrefix K p u x.rep).trace = closure G ∧
        frontier G = (regularArms p x.rep u).1.packedArc.trace ∪
          (regularArms p x.rep u).2.packedArc.trace := by
  have hA := arms_of_chart K p hK hp u h29 htrace hchart
  have hloop := arms_loop K p hK hp u
    (by filter_upwards [hA] with x h hin using (h hin).2.1)
    (htrace.mono fun _ h => h.1)
    (by
      filter_upwards [hchart] with x h hin
      obtain ⟨htr, hdisk⟩ := h hin
      refine ⟨htr, fun z hz hu => ?_⟩
      obtain ⟨L, R, A, T₁, T₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10, h11⟩ := hdisk z hz hu
      exact ⟨L, R, A, T₁, T₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩)
    (by filter_upwards [hA] with x h hin using (h hin).2.2)
  exact band_order_sub K p hK hp u h29 htrace hchart hloop

end IGBlueprint.Lib.N46_1
