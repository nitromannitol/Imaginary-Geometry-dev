import IGBlueprint.Lib.N4_1ImageTilt

/-!
# Node 4.1, the law of the image: the filtration of the image clock

`C` is an adapted continuous strictly increasing clock from `0` with speed at least `c > 0`, and `𝓗`
is right-continuous. The time-changed filtration `𝓖`:

* `mem_tc`: its sets; `rc_tc`: it is right-continuous; `aug_tc`: it is its own augmentation;
* `stop_tc`: a finite time `T` is a stop of `𝓗` if and only if `C (T)` is a stop of `𝓖`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- An adapted clock of positive speed. -/
structure Clock (𝓗 : Filtration ℝ≥0 mΩ) (C : Ω → ℝ≥0 → ℝ) (c : ℝ) : Prop where
  rc : 𝓗.IsRightContinuous
  cont : ∀ ω, Continuous (C ω)
  mono : ∀ ω, StrictMono (C ω)
  zero : ∀ ω, C ω 0 = 0
  pos : 0 < c
  speed : ∀ ω r, c * r ≤ C ω r
  meas : ∀ r, Measurable[𝓗 r] fun ω => C ω r

variable {𝓗 : Filtration ℝ≥0 mΩ} {C : Ω → ℝ≥0 → ℝ} {c : ℝ}

/-- A finite time changed on a null set is still a stop. -/
theorem stop_congr {𝓖 : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    (h0 : ∀ D, MeasurableSet D → Q D = 0 → MeasurableSet[𝓖 0] D) {T T' : Ω → ℝ≥0}
    (hT' : Measurable T') (he : ∀ᵐ ω ∂Q, T ω = T' ω)
    (h : IsStoppingTime 𝓖 fun ω => (T ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (T' ω : WithTop ℝ≥0) := by
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 he)
  intro t
  have hMt : MeasurableSet[𝓖 t] M := 𝓖.mono (zero_le (a := t)) _ (h0 _ hMm hM0)
  have hA : MeasurableSet {ω | T' ω ≤ t} := measurableSet_le hT' measurable_const
  have hAM : MeasurableSet[𝓖 t] ({ω | T' ω ≤ t} ∩ M) := 𝓖.mono (zero_le (a := t)) _
    (h0 _ (hA.inter hMm) (measure_mono_null inter_subset_right hM0))
  have e : {ω | (T' ω : WithTop ℝ≥0) ≤ t} =
      ({ω | (T ω : WithTop ℝ≥0) ≤ t} ∩ Mᶜ) ∪ ({ω | T' ω ≤ t} ∩ M) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, WithTop.coe_le_coe]
    by_cases hω : ω ∈ M
    · simp [hω]
    · have h1 : T ω = T' ω := by by_contra hn; exact hω (hM hn)
      simp [hω, h1]
  show MeasurableSet[𝓖 t] {ω | (T' ω : WithTop ℝ≥0) ≤ t}
  rw [e]
  exact ((h t).inter hMt.compl).union hAM

variable (H : Clock 𝓗 C c)
include H

theorem Clock.nonneg (ω : Ω) (t : ℝ≥0) : 0 ≤ C ω t := by
  rw [← H.zero ω]; exact (H.mono ω).monotone (zero_le (a := t))

variable (hτ : ∀ u, IsStoppingTime 𝓗 (invClock C u))
  (hmono : ∀ u v, u ≤ v → ∀ ω, invClock C u ω ≤ invClock C v ω)

theorem Clock.mem_tc (u : ℝ≥0) (A : Set Ω) : MeasurableSet[timeChangeFilt 𝓗 hτ hmono u] A ↔
    ∀ i, MeasurableSet[𝓗 i] (A ∩ {ω | (u : ℝ) ≤ C ω i}) := by
  have e : ∀ i : ℝ≥0, {ω | invClock C u ω ≤ i} = {ω | (u : ℝ) ≤ C ω i} := fun i => by
    ext ω; exact invClock_le_iff H.cont (fun ω => (H.mono ω).monotone) u i ω
  rw [timeChangeFilt_apply, (hτ u).measurableSet]
  simp only [e]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hA : A = ⋃ n : ℕ, A ∩ {ω | (u : ℝ) ≤ C ω (n : ℝ≥0)} := by
    rw [← inter_iUnion]
    refine (inter_eq_left.2 fun ω _ => mem_iUnion.2 ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge ((u : ℝ) / c)
    refine ⟨n, le_trans ?_ (H.speed ω n)⟩
    rw [div_le_iff₀ H.pos] at hn
    rw [NNReal.coe_natCast]; linarith
  rw [hA]
  exact MeasurableSet.iUnion fun n => (le_iSup (fun t => 𝓗 t) (n : ℝ≥0) : _) _ (h _)

theorem Clock.rc_tc : (timeChangeFilt 𝓗 hτ hmono).IsRightContinuous := by
  have := H.rc
  refine ⟨fun u A hA => ?_⟩
  rw [Filtration.rightCont_eq] at hA
  have hA' : ∀ v > u, MeasurableSet[timeChangeFilt 𝓗 hτ hmono v] A := fun v hv =>
    (iInf₂_le (κ := fun v => v > u) (f := fun v _ => timeChangeFilt 𝓗 hτ hmono v) v hv : _) A hA
  rw [H.mem_tc hτ hmono]
  intro i
  refine Filtration.IsRightContinuous.measurableSet (𝓕 := 𝓗) (i := i) ?_
  rw [Filtration.rightCont_eq]
  have : ∀ j > i, MeasurableSet[𝓗 j] (A ∩ {ω | (u : ℝ) ≤ C ω i}) := fun j hj => by
    have e : A ∩ {ω | (u : ℝ) ≤ C ω i} = (⋃ n : ℕ,
        A ∩ {ω | ((u + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ C ω j}) ∩ {ω | (u : ℝ) ≤ C ω i} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (lt_of_le_of_lt h2 (H.mono ω hj)))
        refine ⟨n, h1, ?_⟩
        push_cast
        linarith
      · rintro ⟨⟨n, h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [e]
    refine (MeasurableSet.iUnion fun n => ?_).inter (𝓗.mono hj.le _
      (measurableSet_le measurable_const (H.meas i)))
    exact (H.mem_tc hτ hmono _ _).1 (hA' _ (lt_add_of_pos_right u (by positivity))) j
  simp only [MeasurableSpace.measurableSet_iInf]
  exact this

theorem Clock.null_tc {D : Set Ω} (h : MeasurableSet[𝓗 0] D) (u : ℝ≥0) :
    MeasurableSet[timeChangeFilt 𝓗 hτ hmono u] D := by
  rw [H.mem_tc hτ hmono]
  exact fun i => (𝓗.mono (zero_le (a := i)) _ h).inter (measurableSet_le measurable_const (H.meas i))

/-- **The filtration of the image clock is its own augmentation.** -/
theorem Clock.aug_tc {Q : Measure Ω} (h0 : ∀ D, MeasurableSet D → Q D = 0 → MeasurableSet[𝓗 0] D) :
    usualAugmentation (timeChangeFilt 𝓗 hτ hmono) Q = timeChangeFilt 𝓗 hτ hmono := by
  have hrc := H.rc_tc hτ hmono
  refine le_antisymm ?_ (Ito.le_usualAugmentation _ Q)
  intro t A hA
  refine Filtration.IsRightContinuous.measurableSet (𝓕 := timeChangeFilt 𝓗 hτ hmono) (i := t) ?_
  rw [Filtration.rightCont_eq]
  rw [Ito.usualAugmentation_apply] at hA
  have hle : ∀ u, Ito.nullAugmented (timeChangeFilt 𝓗 hτ hmono) Q u ≤ timeChangeFilt 𝓗 hτ hmono u :=
    fun u => sup_le le_rfl (MeasurableSpace.generateFrom_le fun D hD =>
      H.null_tc hτ hmono (h0 D hD.1 hD.2) u)
  simp only [MeasurableSpace.measurableSet_iInf] at hA ⊢
  exact fun u hu => hle u A (hA u hu)

/-- **The stops on the two sides.** -/
theorem Clock.stop_tc {T : Ω → ℝ≥0} : IsStoppingTime 𝓗 (fun ω => (T ω : WithTop ℝ≥0)) ↔
    IsStoppingTime (timeChangeFilt 𝓗 hτ hmono)
      fun ω => ((C ω (T ω)).toNNReal : WithTop ℝ≥0) := by
  have := H.rc
  have hle : ∀ (ω : Ω) (u : ℝ≥0), (((C ω (T ω)).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ u ↔ C ω (T ω) ≤ u :=
    fun ω u => by rw [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
  constructor
  · intro hT u
    show MeasurableSet[timeChangeFilt 𝓗 hτ hmono u]
      {ω | (((C ω (T ω)).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ u}
    rw [H.mem_tc hτ hmono]
    intro i
    have hTi : Measurable[𝓗 i] fun ω => min (T ω) i := N4_1Diff.measurable_min_stop hT i
    have hCT : Measurable[𝓗 i] fun ω => C ω (min (T ω) i) :=
      measurable_eval_le (Y := fun t ω => C ω t) H.cont
        (fun u hu => (H.meas u).mono (𝓗.mono hu) le_rfl) hTi fun ω => min_le_right _ _
    have e : {ω | (((C ω (T ω)).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ u} ∩ {ω | (u : ℝ) ≤ C ω i} =
        {ω | (T ω : WithTop ℝ≥0) ≤ i} ∩ ({ω | C ω (min (T ω) i) ≤ u} ∩ {ω | (u : ℝ) ≤ C ω i}) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, hle, WithTop.coe_le_coe]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : T ω ≤ i := (H.mono ω).le_iff_le.1 (h1.trans h2)
        exact ⟨h3, by rwa [min_eq_left h3], h2⟩
      · rintro ⟨h3, h1, h2⟩
        rw [min_eq_left h3] at h1
        exact ⟨h1, h2⟩
    rw [e]
    exact (hT i).inter ((measurableSet_le hCT measurable_const).inter
      (measurableSet_le measurable_const (H.meas i)))
  · intro hT
    refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun i => ?_
    have e : {ω | (T ω : WithTop ℝ≥0) < i} = ⋃ n : ℕ,
        ({ω | (((C ω (T ω)).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ TopologicalSpace.denseSeq ℝ≥0 n} ∩
          {ω | ((TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0) : ℝ) ≤ C ω i}) ∩
          {ω | ((TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0) : ℝ) < C ω i} := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, hle, WithTop.coe_lt_coe]
      constructor
      · intro h
        have h1 : (C ω (T ω)).toNNReal < (C ω i).toNNReal := by
          rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (H.nonneg ω _)]; exact H.mono ω h
        obtain ⟨_, ⟨n, rfl⟩, h2, h3⟩ :=
          (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h1
        have h3' := (Real.lt_toNNReal_iff_coe_lt).1 h3
        exact ⟨n, ⟨Real.toNNReal_le_iff_le_coe.1 h2.le, h3'.le⟩, h3'⟩
      · rintro ⟨n, ⟨h1, -⟩, h2⟩
        exact (H.mono ω).lt_iff_lt.1 (lt_of_le_of_lt h1 h2)
    rw [e]
    exact MeasurableSet.iUnion fun n => ((H.mem_tc hτ hmono _ _).1 (hT _) i).inter
      (measurableSet_lt measurable_const (H.meas i))

end IGBlueprint.Lib.N4_1Image
