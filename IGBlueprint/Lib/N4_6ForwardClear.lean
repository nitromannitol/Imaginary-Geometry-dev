import IGBlueprint.Lib.N4_6BankAccess
import IGBlueprint.Lib.N4_6ComponentAccess

/-! The untouched part of a genuine real receiving bank is disjoint from the
whole stopped prefix at its new record, so every interior forward bank point
has a local upper collar in the physical trace complement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ForwardClear

open IGBlueprint IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6ComponentAccess
open IGBlueprint.Lib.N2_8 IGBlueprint.Lib.N4_1

/-- Strict real records exclude a forward real point from the stopped prefix. -/
theorem not_mem_prefix_ahead {a : Stage} (hg : a.generated) {t : ℝ≥0} {s : Side}
    (hrec : NewRecord a s t) {y : ℝ} (hy : s.sign * (a.η t).re < s.sign*y) :
    realPt y ∉ (a.segment t).trace := by
  rw [IGBlueprint.Lib.N4_6PrefixGeom.trace_segment_generated hg]
  rintro ⟨_,⟨u,hu,rfl⟩,he⟩
  have he' : a.η u = (y : ℂ) := OnePoint.coe_injective he
  rcases hu.2.eq_or_lt with hut | hut
  · subst u
    rw [he',Complex.ofReal_re] at hy
    exact (lt_irrefl _) hy
  · have hh := hrec.2.2 u hut (by rw [he']; simp)
    rw [he',Complex.ofReal_re] at hh
    exact (lt_asymm hy hh)

/-- The physical forward bank lies on the as-yet untouched real ray in the
original chart and thus misses the compact prefix. -/
theorem forward_bank_off {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {a : Stage} (hg : a.generated)
    {t : ℝ≥0} (hrec : NewRecord a s t) (hcontact : pt (a.η t) = A.f (realPt x))
    {y : ℝ} (hy : y ∈ forward C s x) : A.f (realPt y) ∉ (a.segment t).trace := by
  let wall (z : ℝ) := (value (A.f (realPt z))).re
  have hwmono : StrictMonoOn wall C.flat := hA.2.2.2.2.2.2.2.1
  have hwallx : wall x = (a.η t).re := by change (value (A.f (realPt x))).re = _; rw [← hcontact]; rfl
  obtain ⟨y',hy',hye,-⟩ := hA.2.2.2.2.2.2.2.2 y hy.1
  have hwally : wall y = y' := by change (value (A.f (realPt y))).re = _; rw [hye]; rfl
  have hsign : s.sign*wall x < s.sign*wall y := by
    have hyI : y ∈ C.flat := Ioo_subset_Icc_self hy.1
    have hxI : x ∈ C.flat := Ioo_subset_Icc_self hx
    cases s
    · have hh : y < x := by simpa [Side.sign] using hy.2
      simpa [Side.sign] using hwmono hyI hxI hh
    · have hh : x < y := by simpa [Side.sign] using hy.2
      simpa [Side.sign] using hwmono hxI hyI hh
  rw [hwallx,hwally] at hsign
  rw [hye]
  exact not_mem_prefix_ahead hg hrec hsign

/-- Every forward-bank point inside an open physical neighborhood admits an
upper collar in the physical complement of the stopped prefix. -/
theorem forward_bank_collar {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {a : Stage} (hg : a.generated)
    {t : ℝ≥0} (hrec : NewRecord a s t) (hcontact : pt (a.η t) = A.f (realPt x))
    {O : Set Sph} (hO : IsOpen O) {y : ℝ} (hy : y ∈ forward C s x) (hyO : realPt y ∈ O) :
    ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆
      IGBlueprint.Lib.N4_6Component.localOff (points C.inside ∩ pt ⁻¹' O) A (a.segment t) := by
  apply localOff_collar hC hA inter_subset_left hy.1 (forward_bank_off hA hx hg hrec hcontact hy)
  obtain ⟨δ,hδ,hup,-⟩ := nhd_inside hC (Ioo_subset_Icc_self hy.1)
    (IGBlueprint.Lib.N4_6BankNhd.base_not_mem_edge hC hy.1)
  have hOo : IsOpen (pt ⁻¹' O) := hO.preimage OnePoint.continuous_coe
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.1 hOo (y : ℂ) hyO
  refine ⟨min δ ε,lt_min hδ hε,fun z hz => ?_⟩
  obtain ⟨w,hw,he⟩ := hup z (ball_subset_ball (min_le_left _ _) hz.1) hz.2
  exact ⟨OnePoint.coe_injective he ▸ hw,hεO (ball_subset_ball (min_le_right _ _) hz.1)⟩

end IGBlueprint.Lib.N4_6ForwardClear
