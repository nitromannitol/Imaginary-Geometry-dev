import IGBlueprint.Lib.N4_6PrefixStop
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.S10LastData

/-!
# Node 10.6, part B: cuts of a stage with any lifetime

* `seg_det`: a segment before the lifetime determines its time and the driver up to it;
* `attained`: an alive hit of a valid prefix stop is attained at an alive time whose segment is the
  cut of the path;
* `time_eq`, `live_of_attained`, `attained_of_live`: `S.time` is that time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixGeom
  IGBlueprint.Lib.N4_6PrefixStop

local notation "I" => unitInterval

/-- Generated stages with a continuous driver started at zero. -/
def GSt : Set Stage := {a | a.generated ∧ Continuous a.W ∧ a.W 0 = 0}

theorem contRD {a : Stage} (ha : a ∈ GSt) : Continuous a.toDrive.realDriver :=
  ha.2.1.comp continuous_real_toNNReal

theorem zeroRD {a : Stage} (ha : a ∈ GSt) : a.toDrive.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]; exact ha.2.2

theorem Lpos {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) :
    0 < Curve.clock (PathMeasurable.raw a) 1 := clock_raw_pos_alive ha.1 ha.2.1 ha.2.2 hl

theorem Lc_pos {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) : 0 < N1_1.Lc a.path := by
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)]
  exact Lc_ofRaw_pos (Lpos ha hl)

theorem hull_eq {a : Stage} (ha : a ∈ GSt) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    QuantumZipper.fwdHull a.toDrive.realDriver t = pieceHull (a.segment t) 1 := by
  have h := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace ha.1.1 ht
  have e : (a.segment t).finiteTrace = a.track t := by
    show pt ⁻¹' (a.segment t).trace = _
    rw [trace_segment_generated ha.1]
    exact preimage_image_eq _ fun x y hxy => OnePoint.coe_injective hxy
  unfold pieceHull
  rw [part_zero_one', e]
  exact h

theorem hull_piece {a : Stage} (ha : a ∈ GSt) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < a.life) :
    ∃ u ∈ I, QuantumZipper.fwdHull a.toDrive.realDriver s = pieceHull (a.segment t) u := by
  have hL := Lpos ha (zero_le.trans_lt ht)
  obtain ⟨u, hu, e⟩ : (a.segment s).Prefix (a.segment t) := segment_prefix_mono ha.1 hL hst
  refine ⟨u, hu, ?_⟩
  rw [hull_eq ha ((ENNReal.coe_le_coe.2 hst).trans_lt ht)]
  unfold pieceHull
  rw [part_zero_one', e]

/-- **A segment before the lifetime determines its time and the driver up to it.** -/
theorem seg_det {a a' : Stage} (ha : a ∈ GSt) (ha' : a' ∈ GSt) {t t' : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (ht' : (t' : ℝ≥0∞) < a'.life) (h : a.segment t = a'.segment t') :
    t = t' ∧ EqOn a.toDrive.realDriver a'.toDrive.realDriver (Icc 0 t) := by
  have hW := contRD ha
  have hW' := contRD ha'
  have hKK : QuantumZipper.fwdHull a.toDrive.realDriver t =
      QuantumZipper.fwdHull a'.toDrive.realDriver t' := by
    rw [hull_eq ha ht, hull_eq ha' ht', h]
  have htt : t = t' := by
    have e := InteractingSLE.HPHull.hcap_congr
      (A := ⟨_, InteractingSLE.isHPHull_fwdHull hW t.2⟩)
      (B := ⟨_, InteractingSLE.isHPHull_fwdHull hW' t'.2⟩) hKK
    rw [InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hW t.2,
      InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hW' t'.2] at e
    exact NNReal.eq (mul_left_cancel₀ (two_ne_zero (α := ℝ)) e)
  subst htt
  refine ⟨rfl, InteractingSLE.Sec6.eqOn_of_fwdHull_eq hW hW' (zeroRD ha)
    (zeroRD ha') t.2 fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    rw [QuantumZipper.RS.fwdHull_zero_eq_empty hW, QuantumZipper.RS.fwdHull_zero_eq_empty hW']
  · have hs' : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    have hle : s.toNNReal ≤ t := by rw [← NNReal.coe_le_coe, hs']; exact hs.2
    obtain ⟨u₁, hu₁, e₁⟩ := hull_piece ha hle ht
    obtain ⟨u₂, hu₂, e₂⟩ := hull_piece ha' hle ht'
    rw [← h] at e₂
    rw [← hs']
    rcases le_total u₁ u₂ with h12 | h12
    · refine InteractingSLE.Theorem14.GW4Ident.fwdHull_eq_of_subset hW hW' (s.toNNReal).2 ?_
      exact (e₁.le.trans (pieceHull_mono _ hu₁ hu₂ h12)).trans e₂.ge
    · refine (InteractingSLE.Theorem14.GW4Ident.fwdHull_eq_of_subset hW' hW (s.toNNReal).2 ?_).symm
      exact (e₂.le.trans (pieceHull_mono _ hu₂ hu₁ h12)).trans e₁.ge

/-! ### Attained cuts -/

theorem seg_part {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) (t : ℝ≥0) :
    a.segment t = a.path.part 0 (cl a t) := segment_eq_part_alive ha.1 (Lpos ha hl) t

theorem cl_zero {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) : cl a 0 = 0 := by
  have := phr_zero (Lpos ha hl)
  simpa [cl] using this

/-- Clock times below the clock time of a segment are clock times of segments. -/
theorem exists_cl {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) {t : ℝ≥0} {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ cl a t) : ∃ s ≤ t, cl a s = u := by
  have hc : ContinuousOn (fun s : ℝ => cl a s.toNNReal) (Icc 0 t) :=
    ((continuous_cl a).comp continuous_real_toNNReal).continuousOn
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc t.coe_nonneg hc
    (show u ∈ _ by simp only [Real.toNNReal_zero, cl_zero ha hl, Real.toNNReal_coe]; exact ⟨hu0, hu⟩)
  exact ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.2 hs.2, he⟩

variable {S : PrefixStop}

/-- **An alive hit is attained.** -/
theorem attained (hS : S.Valid) {a : Stage} (ha : a ∈ GSt) (h : aliveHitE S a < a.life) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.path ∈ S.hits ∧ a.segment t = S.cut a.path ∧
      aliveHitE S a = t := by
  have hl : 0 < a.life := zero_le.trans_lt h
  obtain ⟨q, hq⟩ := iInf_lt_iff.1 h
  split_ifs at hq with hqa
  swap
  · exact absurd hq not_top_lt
  set r : ℝ≥0 := (q : ℝ).toNNReal
  obtain ⟨hrl, hrh⟩ := (mem_aliveHit ha.1 ha.2.1 ha.2.2 r).1 hqa
  obtain ⟨hpre, hext⟩ := hS.2.2 _ hrh
  obtain ⟨hp, hcut⟩ := hext _ (prefix_trans hpre (segment_prefix_path_alive ha.1 (Lpos ha hl) r))
  obtain ⟨u, hu, hue⟩ := hpre
  rw [seg_part ha hl, N1_1.part_part _ (cl_mem a r) hu, ← seg_part ha hl] at hue
  obtain ⟨s, hs, hse⟩ := exists_cl ha hl (mul_nonneg (cl_mem a r).1 hu.1)
    (mul_le_of_le_one_right (cl_mem a r).1 hu.2)
  have hsl : (s : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hs).trans_lt hrl
  have hseg : a.segment s = S.cut a.path := by rw [seg_part ha hl, hse, hue, hcut]
  exact ⟨s, hsl, hp, hseg, aliveHitE_eq_of_cut hS ha.1 ha.2.1 ha.2.2 hsl hp hseg⟩

/-- `S.time` is the attained alive time. -/
theorem time_eq {a : Stage} (ha : a ∈ GSt) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hseg : a.segment t = S.cut a.path) : S.time a = t := by
  refine le_antisymm (csInf_le ⟨0, fun _ _ => zero_le⟩ hseg) (le_csInf ⟨t, hseg⟩ fun s hs => ?_)
  by_contra hlt
  have hsl : (s : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 (not_le.1 hlt)).trans ht
  exact hlt (seg_det ha ha ht hsl (hseg.trans hs.symm)).1.le

/-- An alive segment is not the whole path. -/
theorem seg_ne_path {a : Stage} (ha : a ∈ GSt) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    a.segment t ≠ a.path := by
  intro he
  have hl : 0 < a.life := zero_le.trans_lt ht
  obtain ⟨t', ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have hL := Lc_pos ha hl
  have h1 : cl a t = 1 := by
    have e := congrArg N1_1.Lc he
    rw [seg_part ha hl, N1_1.Lc_part _ (cl_mem a t)] at e
    exact mul_right_cancel₀ hL.ne' (e.trans (one_mul _).symm)
  have h2 : cl a t' = 1 := le_antisymm (cl_mem a t').2
    (h1.symm.le.trans (cl_mono a (ENNReal.coe_lt_coe.1 ht1).le))
  have h3 : a.segment t = a.segment t' := by rw [seg_part ha hl, seg_part ha hl, h1, h2]
  exact (ENNReal.coe_lt_coe.1 ht1).ne (seg_det ha ha ht ht2 h3).1

theorem live_of_attained {a : Stage} (ha : a ∈ GSt) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hp : a.path ∈ S.hits) (hseg : a.segment t = S.cut a.path) : a.path ∈ S.live :=
  ⟨hp, by rw [← hseg]; exact seg_ne_path ha ht⟩

/-- The clock time of a segment reaches every value below `1`. -/
theorem exists_cl_eq {a : Stage} (ha : a ∈ GSt) (hl : 0 < a.life) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < 1) : ∃ s : ℝ≥0, cl a s = u := by
  have hL := Lpos ha hl
  have hc : ContinuousOn (fun s : ℝ => phr (PathMeasurable.raw a) s) (Icc 0 1) :=
    (continuous_phr _).continuousOn
  have h1 : phr (PathMeasurable.raw a) 1 = 1 := by
    have h2 := part_ofRaw hL (α := 0) (β := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one
    unfold phr N4_3Rep.Phi
    simp [hL.ne']
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc zero_le_one hc
    (show u ∈ _ by simp only [phr_zero hL, h1]; exact ⟨hu0, hu.le⟩)
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => by
    simp only [h, h1] at he
    exact hu.ne he.symm
  have h3 : 0 ≤ s / (1 - s) := div_nonneg hs.1 (sub_pos.2 hs1).le
  refine ⟨⟨s / (1 - s), h3⟩, ?_⟩
  show phr _ (s / (1 - s) / (1 + s / (1 - s))) = u
  have h4 : s / (1 - s) / (1 + s / (1 - s)) = s := by
    have : 1 - s ≠ 0 := (sub_pos.2 hs1).ne'
    field_simp
    ring
  rw [h4]
  exact he

/-- **A live cut before the lifetime is an attained alive hit.** -/
theorem attained_of_live (hS : S.Valid) {a : Stage} (ha : a ∈ GSt) (hp : a.path ∈ S.live)
    (ht : (S.time a : ℝ≥0∞) < a.life) :
    a.segment (S.time a) = S.cut a.path ∧ aliveHitE S a = S.time a := by
  have hl : 0 < a.life := zero_le.trans_lt ht
  obtain ⟨u, hu, hue⟩ := (hS.2.2 _ hp.1).1
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => hp.2 (by rw [← hue, h1, part_zero_one'])
  obtain ⟨s, hs⟩ := exists_cl_eq ha hl hu.1 hu1
  have hseg : a.segment s = S.cut a.path := by rw [seg_part ha hl, hs, hue]
  have hset : {t | a.segment t = S.cut a.path} = {t | cl a t = u} := by
    ext t
    simp only [mem_ofPred_eq]
    rw [seg_part ha hl, ← hue]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have e := congrArg N1_1.Lc h
    rw [N1_1.Lc_part _ (cl_mem a t), N1_1.Lc_part _ hu] at e
    exact mul_right_cancel₀ (Lc_pos ha hl).ne' e
  have hcl : IsClosed {t | a.segment t = S.cut a.path} := by
    rw [hset]; exact isClosed_eq (continuous_cl a) continuous_const
  have hmem : S.time a ∈ {t | a.segment t = S.cut a.path} :=
    hcl.csInf_mem ⟨s, hseg⟩ ⟨0, fun _ _ => zero_le⟩
  exact ⟨hmem, aliveHitE_eq_of_cut hS ha.1 ha.2.1 ha.2.2 ht hp.1 hmem⟩

end IGBlueprint.Lib.N10_6Fin
