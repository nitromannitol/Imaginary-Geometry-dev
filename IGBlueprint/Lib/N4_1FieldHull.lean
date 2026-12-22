import IGBlueprint.Lib.N4_1PartsDefs
import InteractingSLE.Spec.Supplement.BW1PropFrozen
import QuantumZipper.Proofs.Thm14.FromThm13

/-! # Node 4.1, fact 7: the hull and the trace at the last time

At a time `S ≤ life` (the lifetime included) the hull contains the trace and the rest of the hull
is open (`track_subset_hull`, `isOpen_sealed`), and `half_split` splits the complement of the trace
into the complement of the hull and the sealed part. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1Parts InteractingSLE

theorem isCompact_track {a : Stage} (hg : a.generated) {S : ℝ≥0} (hS : (S : ℝ≥0∞) ≤ a.life) :
    IsCompact (a.track S) :=
  isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono fun _ hs =>
    (ENNReal.coe_le_coe.2 hs.2).trans hS)

/-- **The hull is the filling of the trace**, at every time up to the lifetime included. -/
theorem hull_eq_fill {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated)
    {S : ℝ≥0} (hS : (S : ℝ≥0∞) ≤ a.life) (hS0 : 0 < S) :
    a.toDrive.hull S = fillH (a.track S) := by
  have hα : IsGeneratingTrace a.W S a.η :=
    ⟨hg.1.1, hg.1.2.1.mono fun t ht => le_trans ht hS, fun t ht => hg.1.2.2 t (ht.trans_le hS)⟩
  obtain ⟨α, hα1, hα2⟩ := Theorem14.BW1Prop.exists_frozen_trace_close hα hW.continuousOn h0 hS0
  have hcU : Continuous fun r : ℝ => a.W (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) S).toNNReal := by
    have : (fun r : ℝ => a.W (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) S).toNNReal) =
        fun r : ℝ => a.W (min r.toNNReal S) := by
      funext r
      rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]
    rw [this]
    fun_prop
  have h1 : a.toDrive.hull S = QuantumZipper.fwdHull
      (fun r : ℝ => a.W (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) S).toNNReal) S := by
    refine QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn (hW.comp continuous_real_toNNReal) hcU S.2
      fun r hr => ?_
    have : r.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only
    rw [← ENNReal.coe_min, ENNReal.toNNReal_coe, min_eq_left this]
    rfl
  rw [h1, hα1.2.2 S S.2]
  congr 1
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩, (hα2 r hr).symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, ⟨r.2, NNReal.coe_le_coe.2 hr.2⟩, by rw [hα2 r ⟨r.2, NNReal.coe_le_coe.2 hr.2⟩,
      Real.toNNReal_coe]⟩

theorem isOpen_fill_diff {A : Set ℂ} (hA : IsClosed A) : IsOpen (fillH A \ A) := by
  have hO : IsOpen (QuantumZipper.H \ A) := QuantumZipper.isOpen_H.sdiff hA
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hzO : z ∈ QuantumZipper.H \ A := ⟨hz.1.1, hz.2⟩
  have hb : Bornology.IsBounded (connectedComponentIn (QuantumZipper.H \ A) z) := by
    have := hz.1.2
    rw [hA.closure_eq] at this
    exact this.resolve_left hz.2
  refine Filter.mem_of_superset (hO.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hzO)) fun w hw => ?_
  have hwO := connectedComponentIn_subset _ _ hw
  refine ⟨⟨hwO.1, Or.inr ?_⟩, hwO.2⟩
  rw [hA.closure_eq, ← connectedComponentIn_eq hw]
  exact hb

variable {a : Stage} {S : ℝ≥0}

theorem hull_zero (hW : Continuous a.W) : a.toDrive.hull 0 = ∅ :=
  QuantumZipper.RS.fwdHull_zero_eq_empty (hW.comp continuous_real_toNNReal)

theorem track_subset_hull (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated)
    (hS : (S : ℝ≥0∞) ≤ a.life) : IGBlueprint.H ∩ a.track S ⊆ a.toDrive.hull S := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ S) with rfl | hS0
  · rintro z ⟨hz, t, ht, rfl⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hg.1.1] at hz
    exact absurd hz (lt_irrefl (0 : ℝ))
  · rw [hull_eq_fill hW h0 hg hS hS0]
    exact fun z hz => ⟨hz.1, Or.inl (subset_closure hz.2)⟩

theorem isOpen_sealed (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated)
    (hS : (S : ℝ≥0∞) ≤ a.life) : IsOpen (a.toDrive.hull S \ a.track S) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ S) with rfl | hS0
  · rw [hull_zero hW]; simp
  · rw [hull_eq_fill hW h0 hg hS hS0]
    exact isOpen_fill_diff (isCompact_track hg hS).isClosed

theorem half_split (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated)
    (hS : (S : ℝ≥0∞) ≤ a.life) :
    IGBlueprint.H \ (IGBlueprint.H ∩ a.track S) =
      (IGBlueprint.H \ a.toDrive.hull S) ∪ (a.toDrive.hull S \ a.track S) := by
  have h := track_subset_hull hW h0 hg hS
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    by_cases hh : z ∈ a.toDrive.hull S
    · exact Or.inr ⟨hh, fun ht => hn ⟨hz, ht⟩⟩
    · exact Or.inl ⟨hz, hh⟩
  · rintro (⟨hz, hn⟩ | ⟨hz, hn⟩)
    · exact ⟨hz, fun ht => hn (h ht)⟩
    · exact ⟨hz.1, fun ht => hn ht.2⟩

end IGBlueprint.Lib.N4_1Field
