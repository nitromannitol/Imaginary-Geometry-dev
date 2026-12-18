import IGBlueprint.Lib.N4_6PrefixRead
import IGBlueprint.Lib.StrongMarkovLive

/-! Prefixes of a generated stage before its lifetime, including finite lifetimes.
The positive Loewner capacity of an alive positive time excludes constant paths and
identifies the capacity time of a given oriented prefix. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6PrefixGeom

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N4_5ZF (par raw_par)

/-- The raw curve has positive clock length whenever the stage has a positive lifetime. -/
theorem clock_raw_pos_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) (hl : 0 < a.life) : 0 < Curve.clock (raw a) 1 := by
  obtain ⟨t,ht,htL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
  have ht0 : 0 < t := by exact_mod_cast ht
  have hne : ∃ s : ℝ≥0, a.η s ≠ 0 := by
    by_contra hn
    push Not at hn
    have h := Sec5.Aux22Strip.two_mul_le_sq_of_isGeneratingTrace hW.continuousOn hw0 hg.1 htL
      (B := 0) (fun s _ => by rw [hn s,norm_zero])
    have hp : 0 < (t : ℝ) := ht0
    linarith
  obtain ⟨s,hs⟩ := hne
  have hp0 : par 0 = 0 := Subtype.ext (by simp [par])
  refine N6_3.clock_pos_of_ne (u := par s) ?_
  rw [raw_par hg,← hp0,raw_par hg,hg.1.1]
  exact fun he => hs (OnePoint.coe_injective he)

/-- The prefix at finite time is given by the curve's canonical clock, regardless of the
stage's lifetime. -/
theorem segment_eq_part_alive {a : Stage} (hg : a.generated)
    (hL : 0 < Curve.clock (raw a) 1) (t : ℝ≥0) : a.segment t = a.path.part 0 (cl a t) := by
  have hσ : (t : ℝ) / (1 + t) ∈ unitInterval := ⟨by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  have h := part_ofRaw hL (α := 0) (β := t / (1 + t)) ⟨le_rfl, zero_le_one⟩ hσ hσ.1
  rw [phr_zero hL] at h
  rw [segment_eq_raw hg, path_eq_raw (good_of_generated hg), cl, h]
  refine N6_3.ofFun_congr fun s _ => ?_
  simp only [zero_add, sub_zero]

/-- Every finite segment is a prefix of the actual path. -/
theorem segment_prefix_path_alive {a : Stage} (hg : a.generated)
    (hL : 0 < Curve.clock (raw a) 1) (t : ℝ≥0) : (a.segment t).Prefix a.path := by
  rw [segment_eq_part_alive hg hL]
  exact prefix_self_part (cl_mem a t)

/-- Finite segments increase in the directed prefix order. -/
theorem segment_prefix_mono {a : Stage} (hg : a.generated)
    (hL : 0 < Curve.clock (raw a) 1) {s t : ℝ≥0} (hst : s ≤ t) :
    (a.segment s).Prefix (a.segment t) := by
  rw [segment_eq_part_alive hg hL,segment_eq_part_alive hg hL]
  exact prefix_part (cl_mem a s) (cl_mem a t) (cl_mono a hst)

/-- The prefix hits are increasing on a generated stage. -/
theorem hit_up_alive {S : PrefixStop} (hS : S.Valid) {a : Stage} (hg : a.generated)
    (hL : 0 < Curve.clock (raw a) 1) {s t : ℝ≥0} (hst : s ≤ t) (hs : a.segment s ∈ S.hits) :
    a.segment t ∈ S.hits :=
  ((hS.2.2 _ hs).2 _ (prefix_trans (hS.2.2 _ hs).1 (segment_prefix_mono hg hL hst))).1

/-- The trace of a finite segment of any generated stage. -/
theorem trace_segment_generated {a : Stage} (hg : a.generated) (t : ℝ≥0) :
    (a.segment t).trace = pt '' a.track t := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with h | ht
  · subst t
    rw [segment_zero hg,trace_c0,Stage.track,Icc_self,image_singleton,hg.1.1,image_singleton]
  · have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
    have htt : (0 : ℝ) ≤ t := t.2
    have htp : (0 : ℝ) < t := ht
    let R : RawCurve := ⟨fun u => pt (a.η ((t : ℝ) * (u : ℝ)).toNNReal),
      OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
        (continuous_const.mul continuous_subtype_val)))⟩
    have hseg : a.segment t = Curve.ofRaw R := N1_2.ofFun_eq_ofRaw (q := R) fun _ => rfl
    have hrange : range R = pt '' (a.η '' Icc 0 t) := by
      ext p
      constructor
      · rintro ⟨u,rfl⟩
        refine ⟨a.η ((t : ℝ) * u).toNNReal,⟨_,⟨bot_le,?_⟩,rfl⟩,rfl⟩
        rw [Real.toNNReal_le_iff_le_coe]
        exact mul_le_of_le_one_right htt u.2.2
      · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
        refine ⟨⟨(s : ℝ)/t,div_nonneg s.2 htt,(div_le_one htp).2 (NNReal.coe_le_coe.2 hs.2)⟩,?_⟩
        show pt (a.η ((t : ℝ)*((s : ℝ)/t)).toNNReal) = pt (a.η s)
        rw [mul_div_cancel₀ _ htp.ne',Real.toNNReal_coe]
    rw [hseg,N19_2.trace_ofRaw,hrange]
    rfl

/-- Equal traces of two strictly pre-lifetime segments determine equal capacity times. -/
theorem time_eq_of_track_eq {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) (ht : (t : ℝ≥0∞) < a.life)
    (he : a.track s = a.track t) : s = t := by
  let W := fun u : ℝ => a.W u.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa only [W,Real.toNNReal_zero] using hw0
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 hs
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 ht
  have he' : (⟨QuantumZipper.fwdHull W s,isHPHull_fwdHull hWc s.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull W t,isHPHull_fwdHull hWc t.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W s = QuantumZipper.fwdHull W t
    rw [hA,hB]
    exact congrArg fillH he
  have hcap := congrArg HPHull.hcap he'
  rw [hcap_fwdHull hWc hW0' s.coe_nonneg,hcap_fwdHull hWc hW0' t.coe_nonneg] at hcap
  exact Subtype.ext (show (s : ℝ) = t by linarith only [hcap])

/-- If the segment at an alive time is the prescribed cut, no earlier alive segment
can hit that prefix stop. -/
theorem no_earlier_hit {S : PrefixStop} (hS : S.Valid) {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (hw0 : a.W 0 = 0) {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hst : s < t) (hcut : a.segment t = S.cut a.path) : a.segment s ∉ S.hits := by
  intro hs
  have hL := clock_raw_pos_alive hg hW hw0 (zero_le.trans_lt ht)
  have hpre := (hS.2.2 _ hs).1
  have hhit := (hS.2.2 _ hs).2 _ (prefix_trans hpre (segment_prefix_path_alive hg hL s))
  have hsub : (a.segment t).trace ⊆ (a.segment s).trace := by
    rw [hcut,hhit.2]
    exact N2_3.trace_prefix hpre
  rw [trace_segment_generated hg,trace_segment_generated hg] at hsub
  have hst' : a.track s ⊆ a.track t := image_mono (Icc_subset_Icc_right hst.le)
  have he : a.track s = a.track t := Subset.antisymm hst' (fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hsub ⟨z,hz,rfl⟩
    exact (OnePoint.coe_injective hyz ▸ hy))
  exact hst.ne (time_eq_of_track_eq hg hW hw0 ((ENNReal.coe_le_coe.2 hst.le).trans_lt ht) ht he)

end IGBlueprint.Lib.N4_6PrefixGeom
