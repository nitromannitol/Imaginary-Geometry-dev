import IGBlueprint.Lib.N77_5FinPrdSlwEvt
import IGBlueprint.Lib.N77_5FinPrdPts
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N11_4CupMap

/-!
# 77.5, `SecondLaw`: the map of a lens of the second path to the sphere

`lens_cont`, `lens_inj`, `lens_rim`: the map is continuous on the closed half-plane, injective over the interior, and shows the second path on
the boundary.-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch Cl exists_cl Rd exists_rd outS once Nice ord_lifts Chord trace_inv invert_exp)

/-- The packed plane with its two ends. -/
def Pk : Set Sph := ({pt (-1)} ∪ {pt 1}) ∪ range packed

theorem line_sub {b : Passage} (hb : N34_3.ProperLine b) : b.packedLine.trace ⊆ Pk :=
  (N34_3.packedLine_trace_sub hb).trans (union_subset_union_right _ (image_subset_range _ _))

/-- The boundary of the half-plane is mapped to the two lines. -/
theorem rim_line {a : Passage} (ha : N34_3.ProperLine a) {l : Lens} (hl : l.incident a (a.translate 1)) {z : Sph}
    (hz : z ∈ closure half) (hh : z ∉ half) : l.chart z ∈ a.packedLine.trace ∪ (a.translate 1).packedLine.trace := by
  have h1 := N77_5Tips.translate_line ha 1
  obtain ⟨-, -, w1, w2, w3, w4⟩ := hl
  have sub : ∀ b : Passage, ∀ x y, b.packedLine.precedes x y → (b.packedLine.between x y).openTrace ⊆ b.packedLine.trace :=
    fun b x y hp => (image_mono Ioo_subset_Icc_self).trans (N15_8Fin.between_sub hp)
  rcases N11_4.closure_half_cases hz with rfl | ⟨u, hu, rfl⟩
  · exact .inl w1.2.1
  rcases hu.eq_or_lt with h | h
  · have e : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
    rcases lt_trichotomy u.re 0 with h2 | h2 | h2
    · refine .inr (sub _ _ _ w2 ?_)
      rw [w4]
      exact ⟨pt u, ⟨u.re, by simp [Side.ray, Side.sign, h2], congrArg pt e.symm⟩, rfl⟩
    · have : pt u = pt 0 := by rw [e, h2]; rfl
      rw [this]; exact .inl w1.1
    · refine .inl (sub _ _ _ w1 ?_)
      rw [w3]
      exact ⟨pt u, ⟨u.re, by simp [Side.ray, Side.sign, h2], congrArg pt e.symm⟩, rfl⟩
  · exact absurd ⟨u, h, rfl⟩ hh

theorem lens_cont {a : Passage} (ha : N34_3.ProperLine a) {l : Lens} (hl : l.incident a (a.translate 1)) :
    ContinuousOn (lensMap l) (closure half) := by
  have h := N34_3.continuousOn_expPacked_gap univ
  rw [image_univ] at h
  refine h.comp hl.1.2.2.1 fun z hz => ?_
  by_cases hh : z ∈ half
  · obtain ⟨y, -, hy⟩ := hl.1.2.1 hh
    exact .inr ⟨y, hy⟩
  · exact (rim_line ha hl hz hh).elim (fun h => line_sub ha h) fun h => line_sub (N77_5Tips.translate_line ha 1) h

/-- A point of the line shows a point of its curve. -/
theorem show_trace {a : Passage} {X : Curve} (ha : a.lifts X) {x : Sph} (hx : x ∈ a.packedLine.trace) : expPacked x ∈ X.trace := by
  have h0 := N77_5Tips.properLine_of_line ha.1
  obtain ⟨g, hg, hgv⟩ := N77_5Tips.lift_raw h0 ha.2
  rw [N34_3.packedLine_eq h0, N4_7Dim.trace_ofRaw] at hx
  obtain ⟨u, rfl⟩ := hx
  rw [hg, N4_7Dim.trace_ofRaw]
  exact ⟨u, hgv u⟩

section

variable {Y X : Curve} {ι : Type} {L : ι → Lens} (hF : Fam Y L) (hX : Nice X Y) (i : ι)
include hF hX

theorem lens_cont' : ContinuousOn (lensMap (L i)) (closure half) :=
  lens_cont (N77_5Tips.properLine_of_line (ord_lifts hX.ord).1.1) (hF.inc i).1

/-- The boundary shows the second path. -/
theorem lens_rim {z : Sph} (hz : z ∈ closure half) (hh : z ∉ half) : lensMap (L i) z ∈ Y.trace := by
  have h := (ord_lifts hX.ord).1
  exact (rim_line (N77_5Tips.properLine_of_line h.1) (hF.inc i).1 hz hh).elim (show_trace h) (show_trace (trans_lifts h 1))

omit hX in
/-- The point of the lens over an interior point. -/
theorem lens_pt {z : Sph} (hz : z ∈ half) : ∃ w ∈ points (L i).dom, packed w = (L i).chart z ∧ lensMap (L i) z = pt (Complex.exp w) := by
  obtain ⟨y, hy, e⟩ := (hF.inc i).1.1.2.1 hz
  refine ⟨y, hy, e, ?_⟩
  show expPacked ((L i).chart z) = _
  rw [← e, N34_3.expPacked_packed_gap]

/-- The interior does not show the second path. -/
theorem lens_off {z : Sph} (hz : z ∈ half) : lensMap (L i) z ∉ Y.trace := by
  have h := ord_lifts hX.ord
  have hc := core_of_ordered h
  obtain ⟨y, hy, -, e1⟩ := lens_pt hF i hz
  rw [e1]
  intro hm
  obtain ⟨s, hs⟩ := N77_5Tips.mem_trace_lift (N77_5Tips.properLine_of_line h.1.1) h.1.2 (Complex.exp_ne_zero _) hm
  exact off_line hc (hF.inc i).1 hy s hs.symm

theorem lens_inj {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ half) (e : lensMap (L i) p = lensMap (L i) q) : p = q := by
  have hc := core_of_ordered (ord_lifts hX.ord)
  have hp' : p ∈ half := by
    by_contra h
    exact lens_off hF hX i hq (e ▸ lens_rim hF hX i hp h)
  obtain ⟨w, hw, w1, w2⟩ := lens_pt hF i hp'
  obtain ⟨v, hv, v1, v2⟩ := lens_pt hF i hq
  have h1 : Complex.exp w = Complex.exp v := OnePoint.coe_injective (w2.symm.trans (e.trans v2))
  have h2 := (bijOn_gap hc.lf (Lin.below hc)).injOn (Lin.dom_sub (hF.inc i).1 hw) (Lin.dom_sub (hF.inc i).1 hv) h1
  exact (hF.inc i).1.1.2.2.2.1.injOn hp (subset_closure hq) (by rw [← w1, ← v1, h2])

end

end IGBlueprint.Lib.N77_5FinPrd.Slw
