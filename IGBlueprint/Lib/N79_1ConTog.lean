import IGBlueprint.Boundary
import IGBlueprint.Lib.N42_2FinSeg
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N35_3FinZerCurve
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N15_1Simple
import InteractingSLE.Spec.Sec4.ZeroMarksAvoid

/-! Two curves begin together, and the word of a boundary datum with one jump. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.StartFree

open IGBlueprint IGBlueprint.Curve

/-! ### curves begin together -/

/-- `c` and `d` have a common initial piece which is not a point. -/
def Together (c d : Curve) : Prop := ∃ e : Curve, e.trace.Nontrivial ∧ e.Prefix c ∧ e.Prefix d

theorem prefix_refl (c : Curve) : c.Prefix c :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, IGBlueprint.Lib.N1_1.part_zero_one c⟩

theorem prefix_le (c : Curve) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (c.part 0 s).Prefix (c.part 0 t) := by
  rcases eq_or_lt_of_le (hs.trans hst) with h | h
  · obtain rfl : s = t := le_antisymm hst (h ▸ hs)
    exact prefix_refl _
  · refine ⟨s / t, ⟨div_nonneg hs h.le, (div_le_one h).2 hst⟩, ?_⟩
    rw [IGBlueprint.Lib.N35_3Zer.part_part c ⟨h.le, ht⟩ ⟨div_nonneg hs h.le, (div_le_one h).2 hst⟩,
      mul_div_cancel₀ _ h.ne']

theorem prefix_trans {a b c : Curve} (hab : a.Prefix b) (hbc : b.Prefix c) : a.Prefix c := by
  obtain ⟨t, ht, rfl⟩ := hbc
  obtain ⟨s, hs, rfl⟩ := hab
  refine ⟨t * s, ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩, ?_⟩
  rw [IGBlueprint.Lib.N35_3Zer.part_part c ht hs]

theorem common {a b c : Curve} (ha : a.Prefix c) (hb : b.Prefix c) : a.Prefix b ∨ b.Prefix a := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  rcases le_total s t with h | h
  · exact .inl (prefix_le c hs.1 h ht.2)
  · exact .inr (prefix_le c ht.1 h hs.2)

/-- two nontrivial initial pieces of one curve begin together -/
theorem of_prefixes {a b c : Curve} (ha : a.Prefix c) (hb : b.Prefix c) (na : a.trace.Nontrivial)
    (nb : b.trace.Nontrivial) : Together a b := by
  rcases common ha hb with h | h
  · exact ⟨a, na, prefix_refl a, h⟩
  · exact ⟨b, nb, h, prefix_refl b⟩

theorem of_prefix {a c : Curve} (h : a.Prefix c) (na : a.trace.Nontrivial) : Together a c :=
  ⟨a, na, prefix_refl a, h⟩

theorem Together.symm {c d : Curve} (h : Together c d) : Together d c := by
  obtain ⟨e, ne, h1, h2⟩ := h
  exact ⟨e, ne, h2, h1⟩

theorem Together.trans {c d f : Curve} (h : Together c d) (h' : Together d f) : Together c f := by
  obtain ⟨e, ne, h1, h2⟩ := h
  obtain ⟨e', ne', h3, h4⟩ := h'
  rcases common h2 h3 with k | k
  · exact ⟨e, ne, h1, prefix_trans k h4⟩
  · exact ⟨e', ne', prefix_trans k h1, h4⟩

theorem prefix_trace {a c : Curve} (h : a.Prefix c) : a.trace ⊆ c.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [IGBlueprint.Lib.N15_1.trace_part c le_rfl ht.1 ht.2]
  rintro x ⟨u, hu, rfl⟩
  exact ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, rfl⟩

theorem Together.map {c d : Curve} (h : Together c d) {F : Sph → Sph} (hc : ContinuousOn F c.trace)
    (hd : ContinuousOn F d.trace) (hi : InjOn F c.trace) : Together (c.map F) (d.map F) := by
  obtain ⟨e, ne, h1, h2⟩ := h
  refine ⟨e.map F, ?_, IGBlueprint.Lib.N42_2.map_prefix hc h1, IGBlueprint.Lib.N42_2.map_prefix hd h2⟩
  rw [IGBlueprint.Lib.N67_1Fin.trace_map' (hc.mono (prefix_trace h1))]
  obtain ⟨x, hx, y, hy, hxy⟩ := ne
  exact ⟨F x, mem_image_of_mem F hx, F y, mem_image_of_mem F hy,
    fun k => hxy (hi (prefix_trace h1 hx) (prefix_trace h1 hy) k)⟩

theorem run_cont (c : Curve) : ContinuousOn c.run unitInterval := IGBlueprint.Lib.N1_2.continuousOn_run c

theorem start_mem (c : Curve) : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- the cut at the first visit of a closed set away from the start is still a curve -/
theorem through_nontrivial {c : Curve} (hc : c.trace.Nontrivial) {A : Set Sph} (hA : IsClosed A)
    (h0 : c.start ∉ A) : (c.through A).Prefix c ∧ (c.through A).trace.Nontrivial := by
  set S := insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A} with hS
  have hSc : IsClosed S := by
    refine IsClosed.union isClosed_singleton ?_
    exact (run_cont c).preimage_isClosed_of_isClosed isClosed_Icc hA
  have hSb : BddBelow S := ⟨0, fun t ht => by
    rcases ht with rfl | ht
    exacts [zero_le_one, ht.1.1]⟩
  have hm : sInf S ∈ S := hSc.csInf_mem ⟨1, mem_insert _ _⟩ hSb
  have hI : sInf S ∈ unitInterval := by
    rcases hm with h | h
    · rw [h]; exact ⟨zero_le_one, le_rfl⟩
    · exact h.1
  have he : c.through A = c.part 0 (sInf S) := rfl
  refine ⟨⟨sInf S, hI, he.symm⟩, ?_⟩
  rcases hm with h | h
  · rw [he, h, IGBlueprint.Lib.N1_1.part_zero_one]; exact hc
  · rw [he, IGBlueprint.Lib.N15_1.trace_part c le_rfl hI.1 hI.2]
    refine ⟨c.run 0, mem_image_of_mem _ ⟨le_rfl, hI.1⟩, c.run (sInf S), mem_image_of_mem _ ⟨hI.1, le_rfl⟩,
      fun k => h0 ?_⟩
    show c.run 0 ∈ A
    rw [k]; exact h.2

/-- a simple curve has initial pieces in every neighbourhood of its start -/
theorem Together.shrink {c d : Curve} (h : Together c d) (hs : c.Simple) {U : Set Sph} (hU : IsOpen U)
    (h0 : c.start ∈ U) : ∃ e : Curve, e.trace.Nontrivial ∧ e.trace ⊆ U ∧ e.Prefix c ∧ e.Prefix d := by
  obtain ⟨e, ne, ⟨t, ht, rfl⟩, h2⟩ := h
  have t0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun k => ?_
    rw [← k, IGBlueprint.Lib.N15_1.trace_part c le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at ne
    exact ne.not_subsingleton subsingleton_singleton
  have h1 : c.run ⁻¹' U ∈ 𝓝[unitInterval] (0 : ℝ) :=
    (run_cont c 0 ⟨le_rfl, zero_le_one⟩) (hU.mem_nhds h0)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set s := min t (δ/2) with hsd
  have s0 : 0 < s := lt_min t0 (by linarith)
  have st : s ≤ t := min_le_left _ _
  have s1 : s ≤ 1 := st.trans ht.2
  have htr : (c.part 0 s).trace = c.run '' Icc 0 s := IGBlueprint.Lib.N15_1.trace_part c le_rfl s0.le s1
  refine ⟨c.part 0 s, ?_, ?_, ⟨s, ⟨s0.le, s1⟩, rfl⟩, prefix_trans (prefix_le c s0.le st ht.2) h2⟩
  · rw [htr]
    refine ⟨c.run 0, mem_image_of_mem _ ⟨le_rfl, s0.le⟩, c.run s, mem_image_of_mem _ ⟨s0.le, le_rfl⟩, fun k => ?_⟩
    exact s0.ne (hs ⟨le_rfl, zero_le_one⟩ ⟨s0.le, s1⟩ k)
  · rw [htr]
    rintro x ⟨u, hu, rfl⟩
    refine hδ ⟨?_, hu.1, hu.2.trans s1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact lt_of_le_of_lt (hu.2.trans (min_le_right _ _)) (by linarith)

theorem simple_nontrivial {c : Curve} (hs : c.Simple) : c.trace.Nontrivial :=
  ⟨c.run 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, c.run 1, mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩,
    fun k => zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ k)⟩

/-! ### boundary data with one jump -/

/-- height `cL` left of `x0`, height `cR` right of it -/
def jumpSteps (x0 cL cR : ℝ) : Steps := ⟨fun t => if x0 < t then cR else cL, {x0}⟩

theorem jumpSteps_valid (x0 cL cR : ℝ) : (jumpSteps x0 cL cR).valid := by
  intro y hy
  have h : y ≠ x0 := by simpa [jumpSteps] using hy
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [Iio_mem_nhds h] with z (hz : z < x0)
    show (if x0 < z then cR else cL) = if x0 < y then cR else cL
    rw [if_neg (not_lt.2 hz.le), if_neg (not_lt.2 h.le)]
  · filter_upwards [Ioi_mem_nhds h] with z (hz : x0 < z)
    show (if x0 < z then cR else cL) = if x0 < y then cR else cL
    rw [if_pos hz, if_pos h]

/-- the word of one jump seen from the jump itself -/
def jumpWord (k cL cR θ : ℝ) : Word :=
  ⟨[(0, -(cL + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)],
    [(0, (cR + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)]⟩

theorem word_jump {b : Steps} {k x0 cL cR θ : ℝ}
    (hv : ∀ t, t ∉ b.changes → b.value t = if x0 < t then cR else cL) :
    b.word k x0 θ = jumpWord k cL cR θ := by
  have hL : ∀ z a : ℝ, a < z → z ≤ x0 → InteractingSLE.PiecewiseConstantBoundaryData.leftLim b.value z = cL := by
    intro z a haz hz
    refine InteractingSLE.Sec4.leftLim_eq_of_forall_notMem b.changes haz fun t ht htJ => ?_
    rw [hv t htJ, if_neg (not_lt.2 (ht.2.le.trans hz))]
  have hR : ∀ z a : ℝ, z < a → x0 ≤ z → InteractingSLE.PiecewiseConstantBoundaryData.rightLim b.value z = cR := by
    intro z a haz hz
    refine InteractingSLE.Sec4.rightLim_eq_of_forall_notMem b.changes haz fun t ht htJ => ?_
    rw [hv t htJ, if_pos (hz.trans_lt ht.1)]
  have hJ : ∀ y ∈ InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes, y = x0 := by
    intro y hy
    have hne := (Finset.mem_filter.1 hy).2
    by_contra hc
    apply hne
    rcases lt_or_gt_of_ne hc with h | h
    · have h1 := hL y (y-1) (by linarith) h.le
      have h2 : InteractingSLE.PiecewiseConstantBoundaryData.rightLim b.value y = cL := by
        refine InteractingSLE.Sec4.rightLim_eq_of_forall_notMem b.changes h fun t ht htJ => ?_
        rw [hv t htJ, if_neg (not_lt.2 ht.2.le)]
      rw [h1, h2]
    · have h1 := hR y (y+1) (by linarith) h.le
      have h2 : InteractingSLE.PiecewiseConstantBoundaryData.leftLim b.value y = cR := by
        refine InteractingSLE.Sec4.leftLim_eq_of_forall_notMem b.changes h fun t ht htJ => ?_
        rw [hv t htJ, if_pos ht.1]
      rw [h1, h2]
  have h0L : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (· < x0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    rw [hJ y hy]; exact lt_irrefl _
  have h0R : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (x0 < ·)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    rw [hJ y hy]; exact lt_irrefl _
  have nil : ∀ {n : ℕ}, n = 0 → ∀ f : Fin n → ℝ × ℝ, List.ofFn f = [] := by
    intro n hn f
    exact List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hn])
  unfold Steps.word jumpWord
  congr 1
  · unfold InteractingSLE.flowLineNL InteractingSLE.flowLineXL InteractingSLE.flowLineRhoL
    rw [List.ofFn_succ, nil h0L, hL x0 (x0-1) (by linarith) le_rfl]
    rfl
  · unfold InteractingSLE.flowLineNR InteractingSLE.flowLineXR InteractingSLE.flowLineRhoR
    rw [List.ofFn_succ, nil h0R, hR x0 (x0+1) (by linarith) le_rfl]
    rfl

end IGBlueprint.StartFree
