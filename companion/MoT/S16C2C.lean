import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.S16C2B
import MoT.S28K1I

/-!
# Piece 16.C2, proof, part 3: the pieces of the slit plane are crossed by independent chords

`piece_scaled`: a piece of the plane cut along a ray is a lens of its lift, after a dilation of the chart. `crossing_iff`: the crossing of the
piece is the traversal of the lens. `chords_of_components`: the conditional law of the library is `ChordsIn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function

namespace MoT.S16C2

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (dil incident_dil exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin
open MoT.S28K1

variable {a b : Passage} {l : Lens} {p : Piece} {A : Curve} {r : ℝ}

theorem dil_dil (r s : ℝ) (z : Sph) : dilation r (dilation s z) = dilation (r * s) z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((r : ℂ) * ((s : ℂ) * z)) = pt (((r * s : ℝ) : ℂ) * z)
    push_cast; rw [mul_assoc]

theorem dil_one (z : Sph) : dilation 1 z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (((1:ℝ) : ℂ) * z) = pt z; simp

theorem dil_back (hr : 0 < r) (z : Sph) : dilation r (dilation r⁻¹ z) = z := by
  rw [dil_dil, mul_inv_cancel₀ hr.ne', dil_one]

theorem map_back (hr : 0 < r) (c : Curve) : (c.map (dilation r)).map (dilation r⁻¹) = c := by
  rw [N73_1Fin.map_map_univ _ (N61_1.continuous_dilation hr.ne') (N61_1.continuous_dilation (inv_pos.2 hr).ne'), N61_1.dil_inv_comp hr.ne',
    N61_1.map_id_curve]

theorem map_congr' {f g : SphereMap} {c : Curve} (h : ∀ z ∈ c.trace, f z = g z) : c.map f = c.map g :=
  N1_2.ofFun_congr fun t ht => h _ ⟨t, ht, rfl⟩

/-- **A piece of the slit plane is a lens of the lift**, of the chosen size, after a dilation. -/
theorem piece_scaled (hS : Sec a (a.translate 1)) (hA : pj a = A) (hp : IsPiece planeRegion (fun _ => A) p) :
    ∃ l : Lens, (l.incident a (a.translate 1) ∧ l.scaled) ∧ p.U = proj '' points l.dom ∧
      ∃ r > 0, ∀ z ∈ closure half, p.F z = prc l (dilation r z) := by
  obtain ⟨e, i, hc⟩ := exists_clk hS.str.lc
  obtain ⟨e', i', ha⟩ := exists_clk hS.str.la
  have hp' : IsPiece planeRegion (wal a (a.translate 1)) p := by rw [wal_next hS.str.la, hA]; exact hp
  obtain ⟨l, hi, hU⟩ := piece_lens hS hc ha hp'
  obtain ⟨s₀, s₁, t₀, t₁, hC⟩ := hS.str.cof hi
  obtain ⟨⟨r, hr, hF⟩, -, -⟩ := piece_chart hS hc ha hp' hi hU hC
  obtain ⟨r₀, hr₀, hs⟩ := N29_8Prop.exists_scale (exists_walls hS.str.la hS.str.lc hi.1 hi.2.2).1
  refine ⟨dil l r₀, ⟨incident_dil hr₀ hi, hs⟩, hU, r₀⁻¹ * r, mul_pos (inv_pos.2 hr₀) hr, fun z hz => ?_⟩
  rw [hF z hz]
  show expPacked (l.chart _) = expPacked (l.chart (dilation r₀ (dilation (r₀⁻¹ * r) z)))
  rw [dil_dil, mul_inv_cancel_left₀ hr₀.ne']

/-- **The crossing of a piece** is the traversal of its lens. -/
theorem crossing_iff (h : Core a.pos b.pos) (hi : l.incident a (a.translate 1)) (hFc : ContinuousOn p.F (closure half))
    (hU : p.U = proj '' points l.dom) (hr : 0 < r) (hF : ∀ z ∈ closure half, p.F z = prc l (dilation r z)) (x : Curve) :
    IsCrossing p (pj b) x ↔ x = (l.traversal b.packedLine).map (dilation r⁻¹) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := traversal_spec h hi
  have hP : ContinuousOn (prc l) (closure half) := prc_cont (sec_next h).str hi
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hr' := inv_pos.2 hr
  have cr := N61_1.continuous_dilation hr.ne'
  have cr' := N61_1.continuous_dilation hr'.ne'
  constructor
  · rintro ⟨⟨-, -, g3⟩, g4⟩
    have h6 : (x.map (dilation r)).trace ⊆ closure half := by
      rw [N6_3Fin.map_trace_of cr]; rintro _ ⟨z, hz, rfl⟩; exact dil_cl hr (g3 hz)
    rw [← h5 (x.map (dilation r)) h6 ?_, map_back hr]
    rw [N17_2Chart.map_map hcc hcc g3 cr.continuousOn (dil_cl hr) hP, ← hU, ← g4]
    exact map_congr' fun z hz => (hF z (g3 hz)).symm
  · rintro rfl
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := dilation r⁻¹ ∘ (l.traversal b.packedLine).run)
      (cr'.comp (N59_2Fin.continuous_run _)).continuousOn
    refine ⟨⟨hφ.start.trans ?_, hφ.finish.trans ?_, ?_⟩, ?_⟩
    · show dilation r⁻¹ (l.traversal b.packedLine).start = pt 0
      rw [h1]; show pt (((r⁻¹ : ℝ) : ℂ) * 0) = pt 0; rw [mul_zero]
    · show dilation r⁻¹ (l.traversal b.packedLine).finish = pole
      rw [h2]; rfl
    · rw [N6_3Fin.map_trace_of cr']; rintro _ ⟨z, hz, rfl⟩; exact dil_cl hr' (h3 hz)
    · rw [N17_2Chart.map_map hcc hcc h3 cr'.continuousOn (dil_cl hr') hFc, hU, ← h4]
      refine map_congr' fun z hz => ?_
      show p.F (dilation r⁻¹ z) = _
      rw [hF _ (dil_cl hr' (h3 hz)), dil_back hr]

/-- The chordal law does not depend on the scale. -/
theorem law_dil {q x y : ℝ} (hq : 0 < q) (hr : 0 < r) : (adjLaw q x y).map (fun c => c.map (dilation r)) = adjLaw q x y := by
  have h1 := N61_1.chordal_wdil' (w := .adjacent x y) hq (N3_2.ordered_adj x y) hr
  have h2 : N61_1.wdil r (.adjacent x y) = .adjacent x y := by simp [N61_1.wdil, Word.adjacent]
  rw [h2] at h1
  exact h1.symm

/-- **From the conditional law of the library to the crossings of the pieces.** -/
theorem chords_of_components {q : PairParameters} (hq : 0 < q.q) {ν : Measure Curve} [IsProbabilityMeasure ν]
    (h : pairComponents' q A ν) : ChordsIn (fun _ => A) (adjLaw q.q q.left q.right) ν := by
  obtain ⟨-, h2, h3, h4⟩ := h
  obtain ⟨B₀, hB₀, -⟩ := h4.exists
  have hA : pj (heldLift' A) = A := hB₀.1.2
  have hS := sec_next (core_of_ordered hB₀)
  -- the crossings, almost surely for all pieces
  have key : ∀ p, IsPiece planeRegion (fun _ => A) p → ∃ l : Lens, (l.incident (heldLift' A) ((heldLift' A).translate 1) ∧ l.scaled) ∧
      p.U = proj '' points l.dom ∧ ∃ r > 0, ∀ B, orderedLifts (heldLift' A) (relativeLift (heldLift' A) B) (A, B) →
        ∀ x, IsCrossing p B x ↔ x = (l.traversal (relativeLift (heldLift' A) B).packedLine).map (dilation r⁻¹) := fun p hp => by
    obtain ⟨l, hl, hU, r, hr, hF⟩ := piece_scaled hS hA hp
    refine ⟨l, hl, hU, r, hr, fun B hB x => ?_⟩
    have := crossing_iff (core_of_ordered hB) hl.1 (hp.2 .left).1.1.2 hU hr hF x
    rwa [show pj (relativeLift (heldLift' A) B) = B from hB.2.1.2] at this
  have hord : ∀ᵐ B ∂ν, orderedLifts (heldLift' A) (relativeLift (heldLift' A) B) (A, B) := h4.mono fun B hB => hB.1
  have hcr : ∀ (p : Piece) (l : Lens) (r : ℝ), (∀ B, orderedLifts (heldLift' A) (relativeLift (heldLift' A) B) (A, B) →
      ∀ x, IsCrossing p B x ↔ x = (l.traversal (relativeLift (heldLift' A) B).packedLine).map (dilation r⁻¹)) →
      (fun B => (l.traversal (relativeLift (heldLift' A) B).packedLine).map (dilation r⁻¹)) =ᵐ[ν] crossing p := fun p l r hx => by
    filter_upwards [hord] with B hB
    exact ((hx B hB _).1 (Classical.epsilon_spec (p := IsCrossing p B) ⟨_, (hx B hB _).2 rfl⟩)).symm
  have hm : ∀ r : ℝ, 0 < r → Measurable fun c : Curve => c.map (dilation r⁻¹) := fun r hr =>
    N61_1.measurable_cmap (N61_1.continuous_dilation (inv_pos.2 hr).ne')
  refine ⟨?_, fun p hp => ?_, fun n p hp hinj => ?_⟩
  · filter_upwards [hord] with B hB p hp
    obtain ⟨l, -, -, r, -, hx⟩ := key p hp
    exact ⟨_, (hx B hB _).2 rfl, fun y hy => (hx B hB y).1 hy⟩
  · obtain ⟨l, hl, -, r, hr, hx⟩ := key p hp
    obtain ⟨g1, g2⟩ := h2 l hl
    have e := hcr p l r hx
    refine ⟨((hm r hr).comp_aemeasurable g1).congr e, ?_⟩
    rw [← Measure.map_congr e, ← law_dil (x := q.left) (y := q.right) hq (inv_pos.2 hr)]
    have g2' : ν.map (fun B => l.traversal (relativeLift (heldLift' A) B).packedLine) = adjLaw q.q q.left q.right := g2
    rw [← g2', AEMeasurable.map_map_of_aemeasurable (hm r hr).aemeasurable g1]
    rfl
  · choose l hl hU r hr hx using fun i => key (p i) (hp i)
    have h5 := h3 n l hl fun i j hij => hinj (by
      show (p i).U = (p j).U
      rw [hU i, hU j, show (l i).dom = (l j).dom from hij])
    exact (h5.comp (fun i c => c.map (dilation (r i)⁻¹)) fun i => hm (r i) (hr i)).congr fun i => hcr (p i) (l i) (r i) (hx i)

end MoT.S16C2
