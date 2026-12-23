import IGBlueprint.Lib.N42_1FinField
import IGBlueprint.Lib.N19_2Geo

/-!
# Node 42.1: the domain off the past

The current chart maps `ℍ` onto a component of the domain off the past: the rest of the domain is open
(`Geo.rest_open`), and a further piece cuts the chart of its complement (`Geo.off_append`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- The domain off a curve. -/
def offC (q : Curve) : Set ℂ := IGBlueprint.H \ q.finiteTrace

theorem offC_open (q : Curve) : IsOpen (offC q) :=
  QuantumZipper.isOpen_H.sdiff ((N19_2.isCompact_trace q).isClosed.preimage OnePoint.continuous_coe)

theorem offC_sub (q : Curve) : offC q ⊆ IGBlueprint.H := sdiff_subset

variable {f : SphereMap} {q c : Curve}

theorem Geo.bdry (h : Geo f q) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) {z : ℂ} (hz : z ∈ offC q) :
    f p ≠ pt z := by
  intro he
  rcases closed_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact hn h1
  · rw [h.inf] at he
    exact OnePoint.infty_ne_coe _ he
  · rcases eq_or_ne x 0 with rfl | h0
    · rw [realPt_zero, h.tip] at he
      refine hz.2 ?_
      show pt z ∈ q.trace
      rw [← he]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · obtain ⟨s, hs⟩ := exists_side h0
      rcases h.bd s x hs with h1 | ⟨y, -, h1⟩
      · rw [he] at h1
        exact hz.2 h1
      · rw [he] at h1
        exact realPt_not_half y (h1 ▸ ⟨z, hz.1, rfl⟩)

theorem Geo.img_iff (h : Geo f q) {z : ℂ} (hz : z ∈ offC q) :
    z ∈ localCoord f '' IGBlueprint.H ↔ pt z ∈ f '' closure half := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨pt y, subset_closure ⟨y, hy, rfl⟩, (h.pt_coord hy).2⟩
  · rintro ⟨p, hp, he⟩
    by_cases hn : p ∈ half
    · obtain ⟨y, hy, rfl⟩ := hn
      exact ⟨y, hy, OnePoint.coe_injective ((h.pt_coord hy).2.symm.trans he)⟩
    · exact absurd he (h.bdry hp hn hz)

theorem Geo.img_sub (h : Geo f q) : localCoord f '' IGBlueprint.H ⊆ offC q := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(h.pt_coord hy).1, fun h1 => ?_⟩
  have h2 : pt (localCoord f y) ∈ q.trace := h1
  rw [← (h.pt_coord hy).2] at h2
  exact (h.up ⟨y, hy, rfl⟩).2 h2

/-- The rest of the domain is open. -/
theorem Geo.rest_open (h : Geo f q) : IsOpen (offC q \ localCoord f '' IGBlueprint.H) := by
  have hK : IsClosed (f '' closure half) :=
    (isClosed_closure.isCompact.image_of_continuousOn h.cont).isClosed
  have h1 : offC q \ localCoord f '' IGBlueprint.H = offC q ∩ pt ⁻¹' (f '' closure half)ᶜ := by
    ext z
    refine and_congr_right fun hz => ?_
    rw [h.img_iff hz]
    rfl
  rw [h1]
  exact (offC_open q).inter (hK.isOpen_compl.preimage OnePoint.continuous_coe)

theorem Geo.off_split (h : Geo f q) :
    offC q = (offC q \ localCoord f '' IGBlueprint.H) ∪ localCoord f '' IGBlueprint.H :=
  (sdiff_union_of_subset h.img_sub).symm

/-- **The domain after one more piece.** -/
theorem Geo.off_append (h : Geo f q) (hc : c.trace ⊆ closure half) {q' : Curve}
    (hq : q'.trace = q.trace ∪ f '' c.trace) :
    offC q' = (offC q \ localCoord f '' IGBlueprint.H) ∪ localCoord f '' offC c := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : pt z ∉ q.trace ∪ f '' c.trace := by
      rw [← hq]
      exact h2
    have hz : z ∈ offC q := ⟨h1, fun h' => h3 (Or.inl h')⟩
    by_cases h4 : z ∈ localCoord f '' IGBlueprint.H
    · obtain ⟨y, hy, rfl⟩ := h4
      exact Or.inr ⟨y, ⟨hy, fun h' => h3 (Or.inr ⟨pt y, h', (h.pt_coord hy).2⟩)⟩, rfl⟩
    · exact Or.inl ⟨hz, h4⟩
  · rintro (⟨hz, h4⟩ | ⟨y, ⟨hy, hy'⟩, rfl⟩)
    · refine ⟨hz.1, fun h1 => ?_⟩
      have h2 : pt z ∈ q'.trace := h1
      rw [hq] at h2
      rcases h2 with h2 | ⟨p, hp, h2⟩
      · exact hz.2 h2
      · exact h4 ((h.img_iff hz).2 ⟨p, hc hp, h2⟩)
    · have hz : localCoord f y ∈ offC q := h.img_sub ⟨y, hy, rfl⟩
      refine ⟨hz.1, fun h1 => ?_⟩
      have h2 : pt (localCoord f y) ∈ q'.trace := h1
      rw [hq] at h2
      rcases h2 with h2 | ⟨p, hp, h2⟩
      · exact hz.2 h2
      · by_cases hn : p ∈ half
        · rw [← (h.pt_coord hy).2] at h2
          have h3 : p = pt y := h.inj hn ⟨y, hy, rfl⟩ h2
          exact hy' (show pt y ∈ c.trace from h3 ▸ hp)
        · exact h.bdry (hc hp) hn hz h2

/-- A piece on the boundary does not change the domain. -/
theorem Geo.off_same (h : Geo f q) (hc : c.trace ⊆ closure half) (hn : Disjoint c.trace half) {q' : Curve}
    (hq : q'.trace = q.trace ∪ f '' c.trace) : offC q' = offC q := by
  rw [h.off_append hc hq]
  have h1 : offC c = IGBlueprint.H := by
    refine subset_antisymm sdiff_subset fun z hz => ⟨hz, fun h' => ?_⟩
    exact disjoint_left.1 hn h' ⟨z, hz, rfl⟩
  rw [h1, ← h.off_split]

variable {w : Word} {a : Stage}

theorem segment_off (h : Reg w a) (t : ℝ≥0) :
    offC (a.segment t) = stageOff (RootData.stopped a t) := by
  unfold offC stageOff
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨r, hr, he⟩ := segment_pt h t (p := pt z) hz
    refine ⟨r, ?_⟩
    show a.η (min t r) = z
    rw [min_eq_right hr]
    exact (OnePoint.coe_injective he).symm
  · rintro ⟨r, rfl⟩
    obtain ⟨R, hR, hRu⟩ := h.segment_eq t
    show pt (a.η (min t r)) ∈ (a.segment t).trace
    rw [hR, N19_2.trace_ofRaw]
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
    · refine ⟨0, ?_⟩
      rw [hRu]
      obtain rfl : (0 : ℝ≥0) = t := h0
      simp
    · have h0' : (0 : ℝ) < t := h0
      refine ⟨⟨(min t r : ℝ≥0) / t, div_nonneg (NNReal.coe_nonneg _) h0'.le,
        (div_le_one h0').2 (by exact_mod_cast min_le_left t r)⟩, ?_⟩
      rw [hRu]
      show pt (a.η ((t : ℝ) * (((min t r : ℝ≥0) : ℝ) / t)).toNNReal) = _
      rw [mul_div_cancel₀ _ h0'.ne', Real.toNNReal_coe]

theorem path_off (hg : a.generated) (hl : a.life = ⊤) : offC a.path = stageOff a := by
  have h1 := finiteTrace_inter hg
  have h2 : cutStage a a.life = a := by
    unfold cutStage
    rw [ite_eq_left hl]
  rw [h2] at h1
  unfold offC stageOff
  rw [← sdiff_inter_self_eq_sdiff (t := a.path.finiteTrace), ← sdiff_inter_self_eq_sdiff (t := range a.η),
    inter_comm a.path.finiteTrace, inter_comm (range a.η), h1]

end IGBlueprint.Lib.N42_1Fin
