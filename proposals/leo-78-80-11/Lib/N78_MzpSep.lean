import IGBlueprint.Lib.N78_MzpTri

/-!
# Node 78.1, `cx_cond`: two curves with the same image in the plane

`wall_line`: the real points of a lens of the gap run on the two walls. **`wall_apart`**: so in the plane a real point of the chart is never a point of the open half plane.
**`same_end`**: two connected closed sets of the chart, each in the open half plane but for one point, with equal images in the plane, have the same exceptional point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_mid pk)

attribute [-instance] IGBlueprint.curveTopology

variable {l : Lens} {a b c : Passage}

/-- The real points of a lens are on its two lines. -/
theorem wall_line (ha : a.line) (hc : c.line) (hl : l.incident a c) {y : ℝ} (hy : y ≠ 0) :
    ∃ w, l.chart (realPt y) = packed w ∧ (w ∈ range a.pos ∨ w ∈ range c.pos) := by
  have key : ∀ b : Passage, b.line → b.packedLine.precedes l.entry l.exit → l.chart (realPt y) ∈ (b.packedLine.between l.entry l.exit).openTrace →
      ∃ w, l.chart (realPt y) = packed w ∧ w ∈ range b.pos := by
    intro b hb hp hm
    obtain ⟨s, t, hS⟩ := N77_5Second.exists_span hl.1 hb hp
    rw [(N77_5Second.between_span hb hS).2] at hm
    obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := hm
    refine ⟨b.pos (N29_5Fin.lt r), ?_, _, rfl⟩
    rw [← he, lineArc_mid ⟨hS.s0.1.trans_lt hr.1, hr.2.trans_le hS.t1.2⟩]; rfl
  obtain ⟨-, -, w1, w2, w3, w4⟩ := hl
  rcases lt_or_gt_of_ne hy with h | h
  · obtain ⟨w, h1, h2⟩ := key c hc w2 (by rw [w4]; exact ⟨realPt y, ⟨y, by show 0 < (-1 : ℝ) * y; linarith, rfl⟩, rfl⟩)
    exact ⟨w, h1, .inr h2⟩
  · obtain ⟨w, h1, h2⟩ := key a ha w1 (by rw [w3]; exact ⟨realPt y, ⟨y, by show 0 < (1 : ℝ) * y; linarith, rfl⟩, rfl⟩)
    exact ⟨w, h1, .inl h2⟩

theorem line_next {x : DirectedPair} (o : orderedLifts a b x) : (a.translate 1).line := by
  have pc := N77_0.proper_deck (N77_0.proper_of_line o.1.1) 1
  exact ⟨o.1.1.1, pc.cont, pc.inj, pc.lo, pc.hi⟩

/-- **The walls and the inside of the lens are apart in the plane.** -/
theorem wall_apart {x : DirectedPair} (o : orderedLifts a b x) (hl : l.incident a (a.translate 1)) {y : ℝ} (hy : y ≠ 0) {q : Sph} (hq : q ∈ half) :
    atInfinity l.project (realPt y) ≠ atInfinity l.project q := by
  obtain ⟨z, hz, rfl⟩ := hq
  obtain ⟨w, h1, h2⟩ := wall_line o.1.1 (line_next o) hl hy
  obtain ⟨-, -, h3, -⟩ := SeedM.liftMap_diff hl.1
  have hsub : points l.dom ⊆ a.gapRegion (a.translate 1) := by
    obtain ⟨q, -, hq⟩ := hl.2.1
    rw [hq]; exact connectedComponentIn_subset _ _
  have h0 := (o.2.2 0).2.2.2.2
  rw [translate_zero, zero_add] at h0
  have h4 : Complex.exp (l.liftMap z) ∈ a.slitRegion := h0.2.2.2.1.mapsTo (hsub (h3 hz))
  intro he
  have h5 : Complex.exp (l.liftMap y) = Complex.exp (l.liftMap z) := OnePoint.coe_injective he
  have h6 : l.liftMap y = w := by
    show unpack (l.chart (realPt y)) = w
    rw [h1]; exact N34_3.unpack_packed' w
  rw [h6] at h5
  refine h4 (.inr ?_)
  rw [← h5]
  rcases h2 with h2 | ⟨s, hs⟩
  · exact mem_image_of_mem _ h2
  · refine ⟨a.pos s, ⟨s, rfl⟩, ?_⟩
    rw [← hs]
    show _ = Complex.exp (deck 1 (a.pos s))
    exact (N29_5Fin.exp_deck 1 _).symm

/-- **Equal images, equal ends.** -/
theorem same_end {f : Sph → Sph} {S C : Set Sph} {u w : Sph} (hS : IsPreconnected S) (hC : IsClosed C) (h0 : (S ∩ half).Nonempty) (hu : u ∈ S)
    (hu' : u ∉ half) (S1 : S ⊆ insert u half) (C1 : C ⊆ insert w half) (hi : InjOn f half) (fw : ∀ q ∈ half, f w ≠ f q)
    (he : f '' C = f '' S) : u = w := by
  -- the parts in the open half plane agree
  have h1 : S ∩ half ⊆ C := fun q ⟨q1, q2⟩ => by
    obtain ⟨r, r1, r2⟩ : f q ∈ f '' C := by rw [he]; exact mem_image_of_mem f q1
    rcases C1 r1 with h | h
    · exact absurd (h ▸ r2) (fw q q2)
    · rw [← hi h q2 r2]; exact r1
  -- `u` is a limit of points of the half plane
  have h2 : u ∈ closure (S ∩ half) := by
    by_contra hn
    obtain ⟨q, q1, q2, q3⟩ := hS half (closure (S ∩ half))ᶜ N17_2Far.isOpen_half isClosed_closure.isOpen_compl
      (fun q hq => (S1 hq).elim (fun h => .inr (by rw [h]; exact hn)) .inl) h0 ⟨u, hu, hn⟩
    exact q3 (subset_closure ⟨q1, q2⟩)
  exact (C1 (hC.closure_subset_iff.2 h1 h2)).resolve_right hu'

end IGBlueprint.Lib.N78_Mzp
