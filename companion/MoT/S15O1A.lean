import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N53_2FinTra
import MoT.S15O1Def

/-! # Piece 15.O1: thin sets, and chords in charts -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O1

variable {U : Window} {S T : Set ℂ}

theorem unique_of_thin (hS : IsThin U S) {h h' : Fld U} (hh : NegSobolev (1 / 8) h)
    (hh' : NegSobolev (1 / 8) h') (he : restrictField (win (points U \ S)) h' = restrictField (win (points U \ S)) h) : h' = h := by
  have e : points U \ (points U ∩ S) = points U \ S := sdiff_self_inter
  refine Lib.N4_7.eq_of_restrict_eq (s := 1 / 8) (by norm_num) (by norm_num) (K := points U ∩ S) ?_ hS.2 hh' hh ?_
  · rw [e]; exact hS.1
  · rw [e]; exact he

theorem IsThin.empty (U : Window) : IsThin U ∅ := by
  refine ⟨by rw [sdiff_empty]; exact U.isOpen, ?_⟩
  rw [inter_empty, dimH_empty]; exact ENNReal.ofReal_pos.2 (by norm_num)

theorem iUnion_of_thin {ι : Type*} [Finite ι] {S : ι → Set ℂ} (hS : ∀ i, IsThin U (S i)) : IsThin U (⋃ i, S i) := by
  constructor
  · have e : points U \ ⋃ i, S i = points U ∩ ⋂ i, points U \ S i := by
      ext z; simp only [Set.mem_sdiff, mem_iUnion, mem_inter_iff, mem_iInter, not_exists]
      exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩, fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
    rw [e]
    exact U.isOpen.inter (isOpen_iInter_of_finite fun i => (hS i).1)
  · rw [inter_iUnion, dimH_iUnion]
    rcases isEmpty_or_nonempty ι with h | h
    · rw [iSup_of_empty]; exact ENNReal.ofReal_pos.2 (by norm_num)
    · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (points U ∩ S i))
      rw [← hi]; exact (hS i).2

/-- A bound `1 + k/8` with `k ≤ 4` is below `2 - 2/8`. -/
theorem lt_of_le_dim {k : ℝ} (hk : k ≤ 4) {A : Set ℂ} (h : dimH A ≤ ENNReal.ofReal (1 + k / 8)) :
    dimH A < ENNReal.ofReal (2 - 2 * (1 / 8)) :=
  h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith))

theorem thin_of_dim {k : ℝ} (hk : k ≤ 4) {c : Curve} (h : dimH (points U ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8)) :
    IsThin U c.finiteTrace :=
  ⟨U.isOpen.sdiff (Lib.N4_7Meas.isClosed_finiteTrace c), lt_of_le_dim hk h⟩

theorem ae_dim_chord {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) :=
  Lib.N4_7Meas.conj1 k hk _ (Lib.N37_3.adjacent_ready hl hr)

/-- A component of a set contains its limit points in the set. -/
theorem comp_closed {A V : Region} (hV : IsComp A V) {p : Sph} (hp : p ∈ closure V) (hA : p ∈ A) : p ∈ V := by
  obtain ⟨z, hz, rfl⟩ := hV
  have h1 : IsPreconnected (insert p (connectedComponentIn A z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz))
    (insert_subset hA (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- The part in `U` of a chord drawn in a component of the complement of `S` is the conformal image of its interior part, up to `S`. -/
theorem trace_in_chart {V : Region} {F : SphereMap} (hV : IsComp (pt '' (points U \ S)) V) (hF : Extended F half V) {c : Curve}
    (hc : c.trace ⊆ closure half) :
    points U ∩ (S ∪ (c.map F).finiteTrace) ⊆ (points U ∩ S) ∪ localCoord F '' (H ∩ c.finiteTrace) := by
  rintro z ⟨hzU, hzS | hz⟩
  · exact Or.inl ⟨hzU, hzS⟩
  have hz' : pt z ∈ (c.map F).trace := hz
  rw [Lib.N53_2Fin.trace_map_on (hF.2.mono hc)] at hz'
  obtain ⟨p, hp, hpz⟩ := hz'
  by_cases hph : p ∈ half
  · obtain ⟨w, hw, rfl⟩ := hph
    refine Or.inr ⟨w, ⟨hw, hp⟩, ?_⟩
    show value (F (pt w)) = z
    rw [hpz]; rfl
  · left
    refine ⟨hzU, by_contra fun hzS => Lib.N77_3Fin.Sup.ext_out hF (hc hp) hph ?_⟩
    have h1 : F p ∈ closure V := by
      have h := hF.2.image_closure (mem_image_of_mem F (hc hp))
      rwa [hF.1.2.2.1.image_eq] at h
    exact comp_closed hV h1 (by rw [hpz]; exact mem_image_of_mem pt ⟨hzU, hzS⟩)

theorem next_of_thin {k : ℝ} (hk : k ≤ 4) {V : Region} {F : SphereMap} (hS : IsThin U S) (hV : IsComp (pt '' (points U \ S)) V)
    (hF : Extended F half V) {c : Curve} (hc : c.trace ⊆ closure half)
    (hd : dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8)) : IsThin U (S ∪ (c.map F).finiteTrace) := by
  constructor
  · rw [← sdiff_sdiff]
    exact hS.1.sdiff (Lib.N4_7Meas.isClosed_finiteTrace _)
  · refine (dimH_mono (trace_in_chart hV hF hc)).trans_lt ?_
    rw [dimH_union]
    refine max_lt hS.2 (lt_of_le_of_lt ?_ (lt_of_le_dim hk hd))
    refine DifferentiableOn.dimH_image_le (𝕜 := ℂ) fun w hw => ?_
    have hw' : pt w ∈ half := mem_image_of_mem pt hw.1
    refine (hF.1.2.2.2.2 w hw' fun h => ?_).differentiableWithinAt
    have h1 : F (pt w) ∈ pt '' (points U \ S) := by
      obtain ⟨z, -, rfl⟩ := hV
      exact connectedComponentIn_subset _ _ (hF.1.2.2.1.mapsTo hw')
    obtain ⟨v, -, hv⟩ := h1
    rw [h] at hv
    exact OnePoint.coe_ne_infty v hv

end MoT.S15O1
