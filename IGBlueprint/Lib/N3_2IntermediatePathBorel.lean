import IGBlueprint.Lib.N3_2IntermediateSeedUnique
import IGBlueprint.Lib.N3_2ZhanMeasurable
import IGBlueprint.Lib.N21_1PairCodeIntegrals
import IGBlueprint.Lib.BesselHit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N21_1Pair

abbrev GapPath := C(ℝ≥0,ℝ)
abbrev GapRecord := GapPath×(GapPath×GapPath)

/-- Strict positivity on all positive times is a Borel property of
continuous paths. On each compact interval avoiding zero it is
equivalent to a uniform positive rational lower bound. -/
theorem measurableSet_positive_gap_paths :
    MeasurableSet {f : GapPath | ∀ t : ℝ≥0,0<t→0<f t} := by
  let S (n m : ℕ) : Set GapPath :=
    {f | ∀ t∈Icc (1/((n:ℝ≥0)+1)) ((n:ℝ≥0)+1),1/((m:ℝ)+1)≤f t}
  have hS (n m : ℕ) : IsClosed (S n m) := by
    have he : S n m=⋂ t : ℝ≥0,⋂ (_ : t∈Icc (1/((n:ℝ≥0)+1)) ((n:ℝ≥0)+1)),
        {f : GapPath | 1/((m:ℝ)+1)≤f t} := by ext f;simp [S]
    rw [he]
    exact isClosed_iInter fun t=>isClosed_iInter fun _=>isClosed_le continuous_const (ContinuousMap.continuous_eval_const t)
  have he : {f : GapPath | ∀ t : ℝ≥0,0<t→0<f t}=⋂ n : ℕ,⋃ m : ℕ,S n m := by
    ext f
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
    constructor
    · intro hf n
      have hlow : 0<(1/((n:ℝ≥0)+1)) := by positivity
      have hn : 1/((n:ℝ≥0)+1)≤(n:ℝ≥0)+1 := by
        apply (div_le_iff₀ (show 0<(n:ℝ≥0)+1 by positivity)).2
        nlinarith [show 0≤(n:ℝ≥0) from bot_le]
      obtain ⟨a,ha,ham⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hn) f.continuous.continuousOn
      have hfa := hf a (hlow.trans_le ha.1)
      obtain ⟨m,hm⟩ := exists_nat_gt (1/(f a))
      refine ⟨m,fun t ht=>?_⟩
      have hm' : 1/((m:ℝ)+1)≤f a := by
        apply (div_le_iff₀ (show 0<(m:ℝ)+1 by positivity)).2
        have hh := (div_lt_iff₀ hfa).1 hm
        nlinarith only [hh,hfa]
      exact hm'.trans (ham ht)
    · intro hf t ht
      obtain ⟨n,hn⟩ := exists_nat_gt (max (t:ℝ) (1/(t:ℝ)))
      have ht' : 0<(t:ℝ) := by exact_mod_cast ht
      have hnt : (1/(t:ℝ))<(n:ℝ)+1 := (le_max_right _ _).trans_lt (hn.trans (lt_add_one _))
      have htn : t≤(n:ℝ≥0)+1 := by exact_mod_cast (le_max_left (t:ℝ) (1/(t:ℝ))).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))
      have hnt' : 1/((n:ℝ≥0)+1)≤t := by
        apply (div_le_iff₀ (show 0<(n:ℝ≥0)+1 by positivity)).2
        exact_mod_cast (by nlinarith only [(div_lt_iff₀ ht').1 hnt] : (1:ℝ)≤(t:ℝ)*((n:ℝ)+1))
      obtain ⟨m,hm⟩ := hf n
      exact (show 0<1/((m:ℝ)+1) by positivity).trans_le (hm t ⟨hnt',htn⟩)
  rw [he]
  exact MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun m=>(hS n m).measurableSet

/-- Measurable real-time read of a continuous nonnegative-time path. -/
theorem measurable_gap_eval : Measurable (fun p : GapPath×ℝ=>p.1 p.2.toNNReal) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u:=fun (t : ℝ) (f : GapPath)=>f t.toNNReal)
    (fun f=>f.continuous.comp Real.continuous_toNNReal)
    (fun t=>ContinuousMap.measurable_eval t.toNNReal)
  exact h.comp measurable_swap

def gapXDrift (k ρ : ℝ) (z : GapRecord) (t : ℝ) : ℝ :=
  2/z.2.1 t.toNNReal-intermediateJ k ρ (z.2.1 t.toNNReal) (z.2.1 t.toNNReal+z.2.2 t.toNNReal)

def gapDDrift (z : GapRecord) (t : ℝ) : ℝ :=
  -2*z.2.2 t.toNNReal/(z.2.1 t.toNNReal*(z.2.1 t.toNNReal+z.2.2 t.toNNReal))

theorem measurable_gap_drifts (k ρ : ℝ) :
    Measurable (fun p : GapRecord×ℝ=>gapXDrift k ρ p.1 p.2) ∧
    Measurable (fun p : GapRecord×ℝ=>gapDDrift p.1 p.2) := by
  have hx := measurable_gap_eval.comp ((measurable_fst.comp measurable_snd |>.comp measurable_fst).prodMk measurable_snd)
  have hd := measurable_gap_eval.comp ((measurable_snd.comp measurable_snd |>.comp measurable_fst).prodMk measurable_snd)
  exact ⟨(measurable_const.div hx).sub ((measurable_intermediateJ k ρ).comp (hx.prodMk (hx.add hd))),
    (measurable_const.mul hd).div (hx.mul (hx.add hd))⟩

/-- Countable test of the global integrated intermediate equation
on actual continuous paths. Both positivity and singular integrability
are enforced, with no approximation to the entrance equation. -/
def GapGlobalRelation (k ρ d : ℝ) (z : GapRecord) : Prop :=
  z.1 0=0 ∧ z.2.1 0=0 ∧ z.2.2 0=d ∧
  ∀ T : ℝ≥0,IntermediateGapOn k ρ T (fun t=>z.1 t.toNNReal)
    (fun t=>z.2.1 t.toNNReal) (fun t=>z.2.2 t.toNNReal)

theorem gapGlobalRelation_countable {k ρ d : ℝ} (hd : 0<d) (z : GapRecord) :
    GapGlobalRelation k ρ d z ↔
      z.1 0=0 ∧ z.2.1 0=0 ∧ z.2.2 0=d ∧
      (∀ t : ℝ≥0,0<t→0<z.2.1 t) ∧ (∀ t : ℝ≥0,0<t→0<z.2.2 t) ∧
      (∀ n : ℕ,IntervalIntegrable (gapXDrift k ρ z) volume 0 n ∧
        IntervalIntegrable (gapDDrift z) volume 0 n) ∧
      (∀ r : ℚ,z.2.1 (max 0 (r:ℝ)).toNNReal=z.2.1 0-Real.sqrt k*z.1 (max 0 (r:ℝ)).toNNReal+
        ∫ t in (0:ℝ)..max 0 (r:ℝ),gapXDrift k ρ z t) ∧
      (∀ r : ℚ,z.2.2 (max 0 (r:ℝ)).toNNReal=z.2.2 0+
        ∫ t in (0:ℝ)..max 0 (r:ℝ),gapDDrift z t) := by
  constructor
  · rintro ⟨hB0,hX0,hD0,h⟩
    refine ⟨hB0,hX0,hD0,fun t ht=>?_,fun t ht=>?_,fun n=>?_,fun r=>?_,fun r=>?_⟩
    · simpa using (h t).strictX t ⟨by exact_mod_cast ht,le_rfl⟩
    · simpa using (h t).posD t ⟨t.coe_nonneg,le_rfl⟩
    · exact ⟨(h n).intX,(h n).intD⟩
    · have he := (h (max 0 (r:ℝ)).toNNReal).eqX (max 0 (r:ℝ))
        ⟨le_max_left _ _,by rw [Real.coe_toNNReal _ (le_max_left _ _)]⟩
      simpa [gapXDrift] using he
    · have he := (h (max 0 (r:ℝ)).toNNReal).eqD (max 0 (r:ℝ))
        ⟨le_max_left _ _,by rw [Real.coe_toNNReal _ (le_max_left _ _)]⟩
      simpa [gapDDrift] using he
  · rintro ⟨hB0,hX0,hD0,hXp,hDp,hi,hXe,hDe⟩
    refine ⟨hB0,hX0,hD0,fun T=>?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (T:ℝ)
    have hsub : uIcc (0:ℝ) T⊆uIcc 0 (n:ℝ) := by
      rw [uIcc_of_le T.coe_nonneg,uIcc_of_le (Nat.cast_nonneg n)]
      exact Icc_subset_Icc_right hn.le
    have hXi := (hi n).1.mono_set hsub
    have hDi := (hi n).2.mono_set hsub
    have hIntX (t : ℝ) (ht : 0≤t) : IntervalIntegrable (gapXDrift k ρ z) volume 0 t := by
      obtain ⟨m,hm⟩ := exists_nat_gt t
      apply (hi m).1.mono_set
      rw [uIcc_of_le ht,uIcc_of_le (Nat.cast_nonneg m)]
      exact Icc_subset_Icc_right hm.le
    have hIntD (t : ℝ) (ht : 0≤t) : IntervalIntegrable (gapDDrift z) volume 0 t := by
      obtain ⟨m,hm⟩ := exists_nat_gt t
      apply (hi m).2.mono_set
      rw [uIcc_of_le ht,uIcc_of_le (Nat.cast_nonneg m)]
      exact Icc_subset_Icc_right hm.le
    have hCpX : Continuous (fun t : ℝ=>∫ s in (0:ℝ)..max 0 t,gapXDrift k ρ z s) := by
      apply continuous_iff_continuousAt.2
      intro t
      obtain ⟨m,hm⟩ := exists_nat_gt (max 0 t)
      have hprim := intervalIntegral.continuousOn_primitive_interval' (hi m).1 left_mem_uIcc
      rw [uIcc_of_le (Nat.cast_nonneg m)] at hprim
      exact (hprim.comp_continuousWithinAt (continuous_const.max continuous_id).continuousWithinAt
        (fun r hr=>⟨le_max_left _ _,hr.le⟩) (⟨le_max_left _ _,hm.le⟩ : max 0 t∈Icc 0 (m:ℝ))).continuousAt
          ((isOpen_lt (continuous_const.max continuous_id) continuous_const).mem_nhds hm)
    have hCpD : Continuous (fun t : ℝ=>∫ s in (0:ℝ)..max 0 t,gapDDrift z s) := by
      apply continuous_iff_continuousAt.2
      intro t
      obtain ⟨m,hm⟩ := exists_nat_gt (max 0 t)
      have hprim := intervalIntegral.continuousOn_primitive_interval' (hi m).2 left_mem_uIcc
      rw [uIcc_of_le (Nat.cast_nonneg m)] at hprim
      exact (hprim.comp_continuousWithinAt (continuous_const.max continuous_id).continuousWithinAt
        (fun r hr=>⟨le_max_left _ _,hr.le⟩) (⟨le_max_left _ _,hm.le⟩ : max 0 t∈Icc 0 (m:ℝ))).continuousAt
          ((isOpen_lt (continuous_const.max continuous_id) continuous_const).mem_nhds hm)
    have hread (f : GapPath) : Continuous (fun t : ℝ=>f (max 0 t).toNNReal) :=
      f.continuous.comp (Real.continuous_toNNReal.comp (continuous_const.max continuous_id))
    refine ⟨(z.2.1.continuous.comp Real.continuous_toNNReal).continuousOn,
      (z.2.2.continuous.comp Real.continuous_toNNReal).continuousOn,?_,?_,?_,hXi,hDi,?_,?_⟩
    · intro t ht;rcases ht.1.eq_or_lt with he|he
      · simp [←he,hX0]
      · exact (hXp _ (Real.toNNReal_pos.2 he)).le
    · intro t ht;rcases ht.1.eq_or_lt with he|he
      · simpa [←he,hD0] using hd
      · exact hDp _ (Real.toNNReal_pos.2 he)
    · exact fun t ht=>hXp _ (Real.toNNReal_pos.2 ht.1)
    · intro t ht
      have he := Rat.denseRange_cast.induction_on (p:=fun r : ℝ=>
        z.2.1 (max 0 r).toNNReal=z.2.1 0-Real.sqrt k*z.1 (max 0 r).toNNReal+
          ∫ s in (0:ℝ)..max 0 r,gapXDrift k ρ z s) t
        (isClosed_eq (hread z.2.1) ((continuous_const.sub (continuous_const.mul (hread z.1))).add hCpX)) hXe
      simpa only [max_eq_right ht.1,gapXDrift] using he
    · intro t ht
      have he := Rat.denseRange_cast.induction_on (p:=fun r : ℝ=>
        z.2.2 (max 0 r).toNNReal=z.2.2 0+∫ s in (0:ℝ)..max 0 r,gapDDrift z s) t
        (isClosed_eq (hread z.2.2) (continuous_const.add hCpD)) hDe
      simpa only [max_eq_right ht.1,gapDDrift] using he

end IGBlueprint.Lib.N3_2
