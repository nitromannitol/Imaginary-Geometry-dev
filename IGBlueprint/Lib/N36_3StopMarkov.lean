import IGBlueprint.Lib.N36_3CutRead
import IGBlueprint.Lib.N36_3CutOther
import IGBlueprint.Lib.N36_3CutValid
import IGBlueprint.Lib.N36_3CutSeeds
import IGBlueprint.Lib.N36_3BranchMeas

/-!
# Node 36.3: the bare tree restarted at a stopping time

At a stopping time at which the gap of the force mark is interior, the rest of the bare branch,
read from the target given by that gap, is the bare branch of a new field which is independent of
the record. The stopping time `r`, or a later fixed time if the gap at `r` is at an end, has this
property.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N33_1Fin IGBlueprint.Lib.N35_3

/-- A fixed time after `r` at which the gap of the mark is almost surely interior. -/
theorem ae_gap_time {K : ℝ} (hK : 0 < K) {a : CircleWord} (ha : a.legal) (j : a.Idx)
    (ht : a.turns j = 0) (hlr : ∀ᵐ x ∂radial K 0 a, x.life = ⊤) (r : ℝ≥0) :
    ∃ s0, r < s0 ∧ ∀ᵐ x ∂radial K 0 a, gapAt x j.val s0 ∈ Ioo 0 (2 * π) := by
  have hL : DiskKernels K 0 0 (diskK K 0 0) :=
    Classical.epsilon_spec (exists_diskKernels_all K 0 0 hK)
  have hfin : IsProbabilityMeasure (radial K 0 a) := by
    have : IsProbabilityMeasure (diskK K 0 0 a) := hL.1.2 a ha.1
    obtain ⟨hcoup, -⟩ := hL.2 a ha.1
    rw [zero_div] at hcoup
    rw [← hcoup.1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hoff : a.offset j = 0 := by simp [CircleWord.offset, ht]
  set μ := radial K 0 a with hμ
  set ν := volume.restrict (Ioo (r : ℝ) (r + 1)) with hν
  set F : Radial → ℝ → ℝ := fun x u =>
    decodeAngle (enc x.W) u.toNNReal + fullTurn - decodeAngle (enc (x.V j.val)) u.toNNReal with hF
  have hFm : Measurable fun p : Radial × ℝ => F p.1 p.2 := by
    have h1 : Measurable fun x : Radial => enc x.W :=
      measurable_enc.comp (Measurable.of_eval RadTransfer.measurable_W)
    have h2 : Measurable fun x : Radial => enc (x.V j.val) :=
      measurable_enc.comp (Measurable.of_eval (RadTransfer.measurable_V _))
    have hu : Measurable fun p : Radial × ℝ => p.2.toNNReal :=
      measurable_real_toNNReal.comp measurable_snd
    exact ((measurable_decodeAngle_eval.comp ((h1.comp measurable_fst).prodMk hu)).add
      measurable_const).sub
      (measurable_decodeAngle_eval.comp ((h2.comp measurable_fst).prodMk hu))
  have hae : ∀ᵐ x ∂μ, ∀ᵐ u ∂ν, F x u ∈ Ioo 0 (2 * π) := by
    filter_upwards [N24_1.ae_radial_solves_all (μ := 0) hK ha, hlr] with x hx hl
    obtain ⟨-, hW, hV, -, -, hgap⟩ := hx
    have h1 := (hgap j (r + 1) (by rw [hl]; exact le_top)).ae
    refine (ae_restrict_iff' measurableSet_Ioo).2 (h1.mono fun u hu hI => ?_)
    have h2 := hu ⟨le_trans r.coe_nonneg hI.1.le, by push_cast; exact hI.2.le⟩
    have h3 : F x u = 2 * π - x.gap a j u.toNNReal := by
      rw [hF]
      dsimp only
      rw [decodeAngle_enc hW, decodeAngle_enc (hV _)]
      unfold Radial.gap fullTurn
      rw [hoff]
      ring
    rw [h3]
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have hsm : MeasurableSet {p : Radial × ℝ | F p.1 p.2 ∈ Ioo 0 (2 * π)} :=
    hFm measurableSet_Ioo
  have hswap : ∀ᵐ u ∂ν, ∀ᵐ x ∂μ, F x u ∈ Ioo 0 (2 * π) :=
    (Measure.ae_ae_comm (p := fun x u => F x u ∈ Ioo 0 (2 * π)) hsm).1 hae
  have : NeZero ν := by
    refine ⟨?_⟩
    rw [hν, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨u, hu, huI⟩ := (hswap.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hu0 : 0 ≤ u := le_trans r.coe_nonneg huI.1.le
  refine ⟨u.toNNReal, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0]
    exact huI.1
  filter_upwards [hu, N24_1.ae_radial_solves_all (μ := 0) hK ha] with x hx hs
  obtain ⟨-, hW, hV, -⟩ := hs
  rw [hF] at hx
  dsimp only at hx
  rw [decodeAngle_enc hW, decodeAngle_enc (hV _)] at hx
  exact hx

/-- The time `r` if the gap there is interior, and `s0` otherwise. -/
def stopAt (j : ℕ) (r s0 : ℝ≥0) (x : Radial) : ℝ≥0 :=
  if gapAt x j r ∈ Ioo 0 (2 * π) then r else s0

theorem measurable_gapAt_time (j : ℕ) (r : ℝ≥0) : Measurable fun x : Radial => gapAt x j r :=
  ((RadTransfer.measurable_W r).add measurable_const).sub (RadTransfer.measurable_V j r)

theorem measurable_stopAt (j : ℕ) (r s0 : ℝ≥0) : Measurable (stopAt j r s0) :=
  Measurable.ite (measurable_gapAt_time j r measurableSet_Ioo) measurable_const measurable_const

theorem recordStop_stopAt {P : Measure Radial} (j : ℕ) {r s0 : ℝ≥0} (hr : r < s0) :
    RecordStop P Radial.past (stopAt j r s0) := by
  refine ⟨(measurable_stopAt j r s0).aemeasurable, fun t => ?_⟩
  by_cases h0 : s0 ≤ t
  · refine ⟨univ, MeasurableSet.univ, Eventually.of_forall fun x => ?_⟩
    simp only [mem_setOf_eq, mem_univ, iff_true, stopAt]
    split_ifs
    exacts [hr.le.trans h0, h0]
  by_cases h1 : r ≤ t
  · set S : Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) :=
      {y | y.1 r + fullTurn - y.2.1 j r ∈ Ioo 0 (2 * π)} with hS
    have hSm : MeasurableSet S := by
      have h2 : Measurable fun y : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ =>
          y.1 r + fullTurn - y.2.1 j r :=
        (((measurable_pi_apply r).comp measurable_fst).add measurable_const).sub
          ((measurable_pi_apply r).comp ((measurable_pi_apply j).comp
            (measurable_fst.comp measurable_snd)))
      exact h2 measurableSet_Ioo
    refine ⟨(fun x : Radial => x.past t) ⁻¹' S, ⟨S, hSm, rfl⟩,
      Eventually.of_forall fun x => ?_⟩
    have e : (x ∈ (fun x : Radial => x.past t) ⁻¹' S) ↔ gapAt x j r ∈ Ioo 0 (2 * π) := by
      show x.W (min t r) + fullTurn - x.V j (min t r) ∈ Ioo 0 (2 * π) ↔ _
      rw [min_eq_right h1]
      rfl
    refine Iff.trans ?_ e.symm
    simp only [mem_setOf_eq, stopAt]
    split_ifs with hg
    · exact iff_of_true h1 hg
    · exact iff_of_false h0 hg
  · refine ⟨∅, @MeasurableSet.empty _ (observed fun x : Radial => x.past t),
      Eventually.of_forall fun x => ?_⟩
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, stopAt]
    split_ifs
    exacts [h1, h0]

theorem stopAt_gap {P : Measure Radial} {j : ℕ} {r s0 : ℝ≥0}
    (h : ∀ᵐ x ∂P, gapAt x j s0 ∈ Ioo 0 (2 * π)) :
    ∀ᵐ x ∂P, gapAt x j (stopAt j r s0 x) ∈ Ioo 0 (2 * π) := by
  filter_upwards [h] with x hx
  unfold stopAt
  split_ifs with hg
  exacts [hg, hx]

/-! ### The field after the stop -/

/-- The target of the new branch when the gap is `β`. -/
def gapTarget (β : ℝ) : H :=
  if h : β ∈ Ioo 0 (2 * π) then ⟨cis (β / 2), cis_half_mem h.1 h.2⟩
  else ⟨Complex.I, show (0 : ℝ) < Complex.I.im by norm_num⟩

theorem gapTarget_of {β : ℝ} (h : β ∈ Ioo 0 (2 * π)) : (gapTarget β).1 = cis (β / 2) := by
  unfold gapTarget
  rw [dif_pos h]

theorem measurable_gapTarget : Measurable gapTarget := by
  have e : (fun β => (gapTarget β).1) =
      fun β => if β ∈ Ioo 0 (2 * π) then cis (β / 2) else Complex.I := by
    funext β
    unfold gapTarget
    split_ifs <;> rfl
  refine Measurable.subtype_mk (p := fun z => z ∈ H) (h := fun β => (gapTarget β).2) ?_
  rw [e]
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  unfold cis
  fun_prop

theorem measurable_fromDisk_joint (K : ℝ) :
    Measurable fun p : H × DiskField => fromDisk K p.1.1 p.2 := by
  have hd1 (u : H) : DifferentiableOn ℂ (N33_1Fin.hd u.1) (points hWin) := by
    intro y hy
    have hne : y - star u.1 ≠ 0 := sub_star_ne' u.2 (subset_closure hy)
    show DifferentiableWithinAt ℂ (fun z => (z - u.1) / (z - star u.1)) (points hWin) y
    exact ((differentiableAt_id.sub_const u.1).div
      (differentiableAt_id.sub_const (star u.1)) hne).differentiableWithinAt
  have key := N4_6FieldRandom.measurable_pullAdd_family (Ω := H) (U := dWin) (V := hWin)
    (F := fun u => N33_1Fin.hd u.1) (G := fun u y => localCoord (diskToHalf u.1) y)
    (b := fun u y => -(chi K) * -(π / 2 - 2 * (1 - N33_1Fin.hd u.1 y).arg)) hd1
    (fun u x hx y hy h => by
      have h2 := congrArg (dh u.1) h
      rwa [dh_hd u.2 (sub_star_ne' u.2 (subset_closure hx)),
        dh_hd u.2 (sub_star_ne' u.2 (subset_closure hy))] at h2)
    (fun u y hy => by
      rw [points_dWin]
      exact hd_mem_D u.2 hy)
    (fun u => by
      have h := continuousOn_turn.comp (hd1 u).continuousOn (fun y hy => hd_mem_D u.2 hy)
      exact continuousOn_const.mul h.neg)
    (fun u z hz => by
      show localCoord (diskToHalf u.1) (N33_1Fin.hd u.1 z) = z
      rw [localCoord_diskToHalf (hd_mem_D u.2 hz), dh_hd u.2 (sub_star_ne' u.2 (subset_closure hz))])
    (fun z => by
      have e : {u : H | z ∈ N33_1Fin.hd u.1 '' points hWin} = {_u | z ∈ D} := by
        ext u
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hd_mem_D u.2 hy
        · intro (hz : z ∈ D)
          exact ⟨dh u.1 z, dh_mem u.2 hz, hd_dh u.2 (N33_1Fin.one_sub_ne hz)⟩
      rw [e]
      exact MeasurableSet.const _)
    (fun z => by
      have e : (fun u : H => localCoord (diskToHalf u.1) z) =
          fun u : H => if z = 1 then 0 else (u.1 - z * star u.1) / (1 - z) := by
        funext u
        show value (diskToHalf u.1 (pt z)) = _
        unfold diskToHalf pt
        simp only [OnePoint.elim_some]
        split_ifs <;> rfl
      rw [e]
      split_ifs
      · exact measurable_const
      exact (measurable_subtype_coe.sub (measurable_const.mul
        (Complex.continuous_conj.measurable.comp measurable_subtype_coe))).div measurable_const)
    (by
      unfold N33_1Fin.hd
      have hm : Measurable fun p : H × ℂ => (p.2 - p.1.1) / (p.2 - star p.1.1) :=
        (measurable_snd.sub (measurable_subtype_coe.comp measurable_fst)).div
          (measurable_snd.sub (Complex.continuous_conj.measurable.comp
            (measurable_subtype_coe.comp measurable_fst)))
      exact measurable_const.mul (measurable_const.sub (measurable_const.mul
        (Complex.measurable_arg.comp (measurable_const.sub hm)))).neg)
  exact key

/-- The gap of the mark `j` read off the record at a stop. -/
def recGap (j : ℕ) (e : CutRec) : ℝ :=
  decodeAngle (enc e.2.1.1) e.1 + fullTurn - decodeAngle (enc (e.2.1.2.1 j)) e.1

theorem measurable_recGap (j : ℕ) : Measurable (recGap j) := by
  have h1 : Measurable fun e : CutRec => enc e.2.1.1 :=
    measurable_enc.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun e : CutRec => enc (e.2.1.2.1 j) :=
    measurable_enc.comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  exact ((measurable_decodeAngle_eval.comp (h1.prodMk measurable_fst)).add measurable_const).sub
    (measurable_decodeAngle_eval.comp (h2.prodMk measurable_fst))

theorem recGap_record {r : Radial} {a : CircleWord} {j : ℕ} {t : ℝ≥0} (hW : Continuous r.W)
    (hV : Continuous (r.V j)) : recGap j (r.record a t) = gapAt r j t := by
  have h1 : Continuous fun s => r.W (min t s) := hW.comp (continuous_const.min continuous_id)
  have h2 : Continuous fun s => r.V j (min t s) := hV.comp (continuous_const.min continuous_id)
  show decodeAngle (enc fun s => r.W (min t s)) t + fullTurn -
    decodeAngle (enc fun s => r.V j (min t s)) t = r.W t + fullTurn - r.V j t
  rw [decodeAngle_enc h1, decodeAngle_enc h2]
  simp only [min_self]

/-- The new field: the rest of the field, turned so that the driver is at the gap, and read in
the half plane from the target given by the gap. -/
def newField (K C0 : ℝ) (j : ℕ) (p : CutRec × DiskPair) : HField :=
  let β := recGap j p.1
  let u := gapTarget β
  let w := p.1.2.2.w
  let C := Word.bare.diskConstant K u.1
  fromDisk K u.1 (rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
    (rotField (-w) (C - C0 + w * (K - 4) / (2 * Real.sqrt K)) p.2.2))

private theorem measurable_rot {α : Type*} [MeasurableSpace α] (f : α → DiskField)
    (β c : α → ℝ) (hf : Measurable f) (hβ : Measurable β) (hc : Measurable c) :
    Measurable fun x => rotField (β x) (c x) (f x) :=
  by
  have key := measurable_rotField_joint.comp (hf.prodMk (hβ.prodMk hc))
  exact key

private theorem measurable_fromDisk_of {α : Type*} [MeasurableSpace α] (K : ℝ) (u : α → H)
    (f : α → DiskField) (hu : Measurable u) (hf : Measurable f) :
    Measurable fun x => fromDisk K (u x).1 (f x) :=
  by
  have key := (measurable_fromDisk_joint K).comp (hu.prodMk hf)
  exact key

private theorem measurable_constant_of {α : Type*} [MeasurableSpace α] (K : ℝ) (u : α → H)
    (hu : Measurable u) : Measurable fun x => Word.bare.diskConstant K (u x).1 :=
  by
  have key := (measurable_constant_bare K).comp hu
  exact key

private theorem measurable_field_of {α : Type*} [MeasurableSpace α] (K C0 : ℝ)
    (u : α → H) (β w : α → ℝ) (g : α → DiskField) (hu : Measurable u) (hβ : Measurable β)
    (hw : Measurable w) (hg : Measurable g) :
    Measurable fun x => fromDisk K (u x).1 (rotField (β x) (-(β x * (K - 4) / (2 * Real.sqrt K)))
      (rotField (-(w x)) (Word.bare.diskConstant K (u x).1 - C0 +
        w x * (K - 4) / (2 * Real.sqrt K)) (g x))) := by
  have hc : Measurable fun x => -(β x * (K - 4) / (2 * Real.sqrt K)) :=
    ((hβ.mul_const (K - 4)).div_const _).neg
  have hs : Measurable fun x => Word.bare.diskConstant K (u x).1 - C0 +
      w x * (K - 4) / (2 * Real.sqrt K) :=
    ((measurable_constant_of K u hu).sub_const C0).add ((hw.mul_const (K - 4)).div_const _)
  exact measurable_fromDisk_of K u _ hu
    (measurable_rot _ β _ (measurable_rot g _ _ hg hw.neg hs) hβ hc)

theorem measurable_newField (K C0 : ℝ) (j : ℕ) : Measurable (newField K C0 j) := by
  have hβ : Measurable fun p : CutRec × DiskPair => recGap j p.1 :=
    (measurable_recGap j).comp measurable_fst
  have hu : Measurable fun p : CutRec × DiskPair => gapTarget (recGap j p.1) :=
    measurable_gapTarget.comp hβ
  have hwa : Measurable fun a : CircleWord => a.w :=
    measurable_fst.comp (Measurable.of_comap_le le_rfl :
      Measurable fun a : CircleWord => (a.w, a.data))
  have hw : Measurable fun p : CutRec × DiskPair => p.1.2.2.w :=
    hwa.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact measurable_field_of K C0 (fun p : CutRec × DiskPair => gapTarget (recGap j p.1))
    (fun p => recGap j p.1) (fun p => p.1.2.2.w) (fun p => p.2.2) hu hβ hw
    (measurable_snd.comp measurable_snd)

/-- The record at the stop and the new field. -/
def stopRead (K C0 : ℝ) (a : CircleWord) (j : ℕ) (τ : Radial → ℝ≥0) (x : DiskPair) :
    CutRec × HField :=
  (x.1.record a (τ x.1), newField K C0 j (x.1.record a (τ x.1),
    (x.1.rest (τ x.1), x.1.rechart (a.strength K) (chi K) 0 (τ x.1) x.2)))

/-- At a stopping time with interior gap, the new field has the bare law and is independent of
the record. -/
theorem stop_markov {K C0 : ℝ} (hK : 4 < K) {a : CircleWord} (ha : a.legal) (j : a.Idx)
    (ht : a.turns j = 0) (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0)
    (hlife : ∀ᵐ x ∂diskK K 0 C0 a, x.1.life = ⊤) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial K 0 a) Radial.past τ)
    (hgapτ : ∀ᵐ x ∂radial K 0 a, gapAt x j.val (τ x) ∈ Ioo 0 (2 * π)) :
    AEMeasurable (stopRead K C0 a j.val τ) (diskK K 0 C0 a) ∧
      (diskK K 0 C0 a).map (stopRead K C0 a j.val τ) =
        ((diskK K 0 C0 a).map fun x => x.1.record a (τ x.1)).prod (Word.bare.field K) := by
  have hK0 : 0 < K := by linarith
  have hL : DiskKernels K 0 C0 (diskK K 0 C0) :=
    Classical.epsilon_spec (exists_diskKernels_all K 0 C0 hK0)
  obtain ⟨hcoup, -, M, -, hstop⟩ := hL.2 a ha.1
  rw [zero_div] at hcoup hstop
  set P := diskK K 0 C0 a with hP
  have hG := (hstop _ hτ).2.2
  have hν : P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life} = P :=
    Measure.restrict_eq_self_of_ae_mem (hlife.mono fun x hx => by
      show (τ x.1 : ℝ≥0∞) < x.1.life
      rw [hx]
      exact ENNReal.coe_lt_top)
  rw [hν] at hG
  have hfin : IsProbabilityMeasure P := hL.1.2 a ha.1
  have hfinb : IsProbabilityMeasure (Word.bare.field K) := by
    have hu : cis (π / 2) ∈ H := by
      have h := cis_half_mem (b := π) Real.pi_pos (by linarith [Real.pi_pos])
      exact h
    obtain ⟨hab, -, -, -, hlawb, -⟩ :=
      N35_3.interiorGraph_of_branching hK (bare_branching K hK) hu
    have h1 : IsProbabilityMeasure ((Word.bare.field K).map fun h =>
        (radialTarget K .bare (cis (π / 2)) h, diskTargetField K (cis (π / 2)) h)) := by
      rw [hlawb.2]
      exact (Classical.epsilon_spec (exists_diskKernels_all K 0 _ hK0)).1.2 _ hab.1
    exact Measure.isProbabilityMeasure_of_map hlawb.1
  have hrad : ∀ᵐ x ∂P, Continuous x.1.W ∧ Continuous (x.1.V j.val) ∧
      gapAt x.1 j.val (τ x.1) ∈ Ioo 0 (2 * π) ∧ ∀ t, (x.1.atCut a t).ordered := by
    have hLm : MeasurableSet {r : Radial | r.life = ⊤} :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp RadTransfer.measurable_obs)))
        (measurableSet_singleton ⊤)
    have hlr : ∀ᵐ r ∂radial K 0 a, r.life = ⊤ := by
      rw [← hcoup.1, ae_map_iff measurable_fst.aemeasurable hLm]
      exact hlife
    have h : ∀ᵐ r ∂radial K 0 a, Continuous r.W ∧ Continuous (r.V j.val) ∧
        gapAt r j.val (τ r) ∈ Ioo 0 (2 * π) ∧ ∀ t, (r.atCut a t).ordered := by
      filter_upwards [N24_1.ae_radial_solves_all (μ := 0) hK0 ha, hgapτ,
        ae_atCut_ordered hK0 ha, hlr] with r h1 h2 h3 hl
      exact ⟨h1.2.1, h1.2.2.1 _, h2, h3 hl⟩
    rw [← hcoup.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hpair := hG.1.prodMk hG.2.1
  have hΞ := measurable_newField K C0 j.val
  refine ⟨hG.1.prodMk (hΞ.comp_aemeasurable hpair), map_prod_of_given hG _ hΞ _ ?_⟩
  filter_upwards [hrad] with x hx
  obtain ⟨hW, hV, hβ, hord⟩ := hx
  set t := τ x.1 with htdef
  set β := gapAt x.1 j.val t with hβdef
  set a' := x.1.atCut a t with ha'
  have hlen : a'.data.length = a.data.length := atCut_length _ _ _
  set j' : a'.Idx := j.cast hlen.symm with hj'
  have hρ' (i : a'.Idx) : a'.ρ i = if i = j' then K - 6 else 0 := by
    have h1 : a'.ρ i = a.ρ (i.cast hlen) :=
      congrArg (fun y => y.2.1) (atCut_get x.1 a t i)
    have h2 : (i.cast hlen = j) = (i = j') := by
      rw [hj', Fin.ext_iff, Fin.ext_iff]
      rfl
    rw [h1, hρ]
    simp only [h2]
  have ht' : a'.turns j' = 0 := by
    have h1 : a'.turns j' = a.turns (j'.cast hlen) :=
      congrArg (fun y => y.2.2) (atCut_get x.1 a t j')
    rw [h1]
    exact ht
  have hgap' : a'.gap j' = 2 * π - β := by
    have h1 : a'.gap j' = x.1.gap a j t := atCut_gap x.1 a t j'
    have h3 : a.offset j = 0 := by simp [CircleWord.offset, ht]
    rw [h1, hβdef]
    unfold gapAt fullTurn
    unfold Radial.gap
    rw [h3]
    ring
  have hleg : a'.legal := legal_of_force hK (hord t) j' hρ'
  have hd : 2 * π - β ∈ Icc (0 : ℝ) (2 * π) := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  set u' := cis (β / 2) with hu'def
  have hu' : u' ∈ H := cis_half_mem hβ.1 hβ.2
  set ab := Word.bare.circular K u' with habdef
  set Cb := Word.bare.diskConstant K u' with hCb
  obtain ⟨hab, -, -, -, hlawb, -⟩ :=
    N35_3.interiorGraph_of_branching hK (bare_branching K hK) hu'
  set Xb := fun h => (radialTarget K .bare u' h, diskTargetField K u' h) with hXbdef
  have hXbm : AEMeasurable Xb (Word.bare.field K) := hlawb.1
  have hPb : (Word.bare.field K).map Xb = diskK K 0 Cb ab := hlawb.2
  have habw : ab.w = β := bare_start K hβ.1 hβ.2
  have habgap : ab.gap (jbare K u') = 2 * π - β := by
    have h1 : ab.gap (jbare K u') = fullTurn + 2 * π * (((0 : ℤ)) : ℝ) - ab.w := rfl
    rw [h1, habw]
    unfold fullTurn
    push_cast
    ring
  obtain ⟨hbt, hbρ⟩ := bare_marks K u'
  have hk1 := kernel_force (C := Cb) (C' := C0) hK hd hleg j' hgap' ht' hρ'
  have hk2 := kernel_force (C := Cb) (C' := Cb) hK hd hab (jbare K u') habgap hbt hbρ
  set s1 := forceShift K K (2 * π - β) Cb C0 a'.w with hs1
  set s2 := forceShift K K (2 * π - β) Cb Cb ab.w with hs2
  set Ψ1 : DiskPair → DiskPair := fun g =>
    (turnRadial (forceWord K (2 * π - β)) a' (-a'.w) (fun _ => j') g.1,
      rotField (-a'.w) s1 g.2) with hΨ1def
  set Ψ2 : DiskPair → DiskPair := fun g =>
    (turnRadial (forceWord K (2 * π - β)) ab (-ab.w) (fun _ => jbare K u') g.1,
      rotField (-ab.w) s2 g.2) with hΨ2def
  have hΨ1 : Measurable Ψ1 := ((measurable_turnRadial _ _ _ _).comp measurable_fst).prodMk
    ((measurable_rotField _ _).comp measurable_snd)
  have hΨ2 : Measurable Ψ2 := ((measurable_turnRadial _ _ _ _).comp measurable_fst).prodMk
    ((measurable_rotField _ _).comp measurable_snd)
  set Φ : DiskPair → HField := fun y => fromDisk K u' (rotField ab.w (-s2) y.2) with hΦdef
  have hΦ : Measurable Φ := (measurable_fromDisk K hu').comp
    ((measurable_rotField _ _).comp measurable_snd)
  have hB : recGap j.val (x.1.record a t) = β := recGap_record hW hV
  have hs2' : -s2 = -(β * (K - 4) / (2 * Real.sqrt K)) := by
    rw [hs2, habw]
    unfold forceShift
    ring
  have hs1' : s1 = Cb - C0 + a'.w * (K - 4) / (2 * Real.sqrt K) := by
    rw [hs1]
    unfold forceShift
    ring
  have e : (fun g : DiskPair => newField K C0 j.val (x.1.record a t, g)) = Φ ∘ Ψ1 := by
    funext g
    show fromDisk K (gapTarget (recGap j.val (x.1.record a t))).1
      (rotField (recGap j.val (x.1.record a t))
        (-(recGap j.val (x.1.record a t) * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-a'.w)
          (Word.bare.diskConstant K (gapTarget (recGap j.val (x.1.record a t))).1 - C0 +
            a'.w * (K - 4) / (2 * Real.sqrt K)) g.2)) =
      fromDisk K u' (rotField ab.w (-s2) (rotField (-a'.w) s1 g.2))
    rw [hB, gapTarget_of hβ, ← hu'def, ← hCb, habw, hs2', ← hs1']
  have e2 : (fun g : DiskPair => Φ (Ψ2 g)) ∘ Xb = id := by
    funext h
    show fromDisk K u' (rotField ab.w (-s2) (rotField (-ab.w) s2 (diskTargetField K u' h))) = h
    have e := rotField_back (-ab.w) s2 (diskTargetField K u' h)
    rw [neg_neg] at e
    rw [e]
    exact fromDisk_diskTargetField K hu' h
  change (diskK K 0 C0 a').map (fun g => newField K C0 j.val (x.1.record a t, g)) = _
  rw [e, ← Measure.map_map hΦ hΨ1, ← hk1, hk2, Measure.map_map hΦ hΨ2, ← hPb,
    AEMeasurable.map_map_of_aemeasurable (hΦ.comp hΨ2).aemeasurable hXbm]
  change (Word.bare.field K).map ((fun g => Φ (Ψ2 g)) ∘ Xb) = _
  rw [e2, Measure.map_id]

end IGBlueprint.Lib.N36_3
