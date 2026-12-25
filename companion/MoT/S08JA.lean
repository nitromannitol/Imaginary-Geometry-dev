import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# Piece 8j, part A: first zeros of a continuous process, and "in one gap"

`firstAt f u`: the first zero of `f` at or after `u`. For a continuous adapted process which has zeros after each time:
* `isStoppingTime_firstAt`: the first zero after a stopping time is a stopping time;
* `measurable_pos`: positivity on the closed interval between two times is jointly measurable in the two times and in `ω`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MoT.S08J

/-- The first zero of `f` at or after `u`. -/
def firstAt (f : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0 := sInf {t | u ≤ t ∧ f t = 0}

section Path
variable {f : ℝ≥0 → ℝ} (hc : Continuous f) (hz : ∀ u, ∃ t, u ≤ t ∧ f t = 0)
include hc hz

theorem firstAt_mem (u : ℝ≥0) : u ≤ firstAt f u ∧ f (firstAt f u) = 0 :=
  (isClosed_Ici.inter (isClosed_eq hc continuous_const)).csInf_mem (hz u) (OrderBot.bddBelow _)

omit hc hz in
theorem firstAt_le {u t : ℝ≥0} (h : u ≤ t) (h0 : f t = 0) : firstAt f u ≤ t := csInf_le (OrderBot.bddBelow _) ⟨h, h0⟩

theorem firstAt_mono {u v : ℝ≥0} (h : u ≤ v) : firstAt f u ≤ firstAt f v :=
  firstAt_le (h.trans (firstAt_mem hc hz v).1) (firstAt_mem hc hz v).2

theorem firstAt_zero : firstAt f (firstAt f 0) = firstAt f 0 :=
  le_antisymm (firstAt_le le_rfl (firstAt_mem hc hz 0).2) (firstAt_mem hc hz _).1

theorem firstAt_le_iff {u t : ℝ≥0} : firstAt f u ≤ t ↔ u ≤ t ∧ ¬ ∀ r ∈ Icc u t, f r ≠ 0 := by
  constructor
  · intro h
    have h1 := firstAt_mem hc hz u
    exact ⟨h1.1.trans h, fun h2 => h2 _ ⟨h1.1, h⟩ h1.2⟩
  · rintro ⟨-, h⟩
    push Not at h
    obtain ⟨r, hr, h0⟩ := h
    exact (firstAt_le hr.1 h0).trans hr.2

end Path

/-- A countable dense set of times. -/
def dt : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

theorem exists_dt {a b : ℝ≥0} (h : a < b) : ∃ n, dt n ∈ Ioo a b :=
  (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)

/-- Positivity on a closed interval, by countably many conditions. -/
theorem pos_iff {f : ℝ≥0 → ℝ} (hc : Continuous f) {a b : ℝ≥0} (hab : a ≤ b) :
    (∀ r ∈ Icc a b, 0 < f r) ↔ ∃ n : ℕ, 1 / ((n : ℝ) + 1) < f a ∧ ∀ m, a ≤ dt m → dt m ≤ b → 1 / ((n : ℝ) + 1) < f (dt m) := by
  constructor
  · intro h
    obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hc.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h r hr)
    exact ⟨n, hn.trans_le (hm (left_mem_Icc.2 hab)), fun m h1 h2 => hn.trans_le (hm ⟨h1, h2⟩)⟩
  · rintro ⟨n, h0, h⟩ r hr
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rcases hr.1.eq_or_lt with rfl | har
    · exact hn.trans h0
    by_contra hr0
    have hU : f ⁻¹' Iio (1 / ((n : ℝ) + 1)) ∈ 𝓝 r := hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ((not_lt.1 hr0).trans_lt hn))
    obtain ⟨l, hl, hs⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨a, har⟩
    obtain ⟨m, hm⟩ := exists_dt (max_lt hl har)
    have h1 := hs ⟨(le_max_left _ _).trans_lt hm.1, hm.2.le⟩
    exact lt_asymm h1 (h m ((le_max_right _ _).trans hm.1.le) (hm.2.le.trans hr.2))

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Positivity between two times is jointly measurable.** `X` is any space of parameters. -/
theorem measurable_pos {X : Type*} [MeasurableSpace X] {T : ℝ≥0} {f : X → ℝ≥0 → ℝ} (hc : ∀ x, Continuous (f x))
    (hm : ∀ t ≤ T, Measurable fun x => f x t) {a b : X → ℝ≥0} (ha : Measurable a) (hb : Measurable b) (hab : ∀ x, a x ≤ b x)
    (hT : ∀ x, b x ≤ T) : MeasurableSet {x | ∀ r ∈ Icc (a x) (b x), 0 < f x r} := by
  have e : {x | ∀ r ∈ Icc (a x) (b x), 0 < f x r} = ⋃ n : ℕ, ({x | 1 / ((n : ℝ) + 1) < f x (min (a x) T)} ∩
      ⋂ m, {x | a x ≤ dt m → dt m ≤ b x → 1 / ((n : ℝ) + 1) < f x (min (dt m) T)}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    rw [pos_iff (hc x) (hab x), min_eq_left ((hab x).trans (hT x))]
    refine exists_congr fun n => and_congr_right fun _ => forall_congr' fun m => ?_
    refine imp_congr_right fun _ => forall_congr' fun h => ?_
    rw [min_eq_left (h.trans (hT x))]
  have hj : Measurable fun x => f x (min (a x) T) := by
    have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (x : X) => f x (min t T)) :=
      measurable_uncurry_of_continuous_of_measurable (fun x => (hc x).comp (continuous_id.min continuous_const))
        fun t => hm _ (min_le_right _ _)
    exact h1.comp (ha.prodMk measurable_id)
  rw [e]
  refine MeasurableSet.iUnion fun n => (measurableSet_lt measurable_const hj).inter (MeasurableSet.iInter fun m => ?_)
  have h1 : MeasurableSet {x | a x ≤ dt m} := measurableSet_le ha measurable_const
  have h2 : MeasurableSet {x | dt m ≤ b x} := measurableSet_le measurable_const hb
  have h3 : MeasurableSet {x | 1 / ((n : ℝ) + 1) < f x (min (dt m) T)} := measurableSet_lt measurable_const (hm _ (min_le_right _ _))
  have e2 : {x | a x ≤ dt m → dt m ≤ b x → 1 / ((n : ℝ) + 1) < f x (min (dt m) T)} =
      {x | a x ≤ dt m}ᶜ ∪ ({x | dt m ≤ b x}ᶜ ∪ {x | 1 / ((n : ℝ) + 1) < f x (min (dt m) T)}) := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
  rw [e2]; exact h1.compl.union (h2.compl.union h3)

/-- A stopping time cut at `T` is known at `T`. -/
theorem measurable_min_of_le {T : ℝ≥0} {τ : Ω → ℝ≥0} (h : ∀ t ≤ T, MeasurableSet {ω | τ ω ≤ t}) : Measurable fun ω => min (τ ω) T := by
  refine measurable_of_Iic fun t => ?_
  rcases le_total T t with ht | ht
  · rw [show (fun ω => min (τ ω) T) ⁻¹' Iic t = univ from eq_univ_of_forall fun ω => (min_le_right _ _).trans ht]
    exact MeasurableSet.univ
  · rcases ht.eq_or_lt with rfl | hlt
    · rw [show (fun ω => min (τ ω) t) ⁻¹' Iic t = univ from eq_univ_of_forall fun ω => show min (τ ω) t ≤ t from min_le_right _ _]
      exact MeasurableSet.univ
    · convert h t ht using 1
      ext ω
      exact ⟨fun h1 => (min_le_iff.1 (show min (τ ω) T ≤ t from h1)).resolve_right hlt.not_ge, fun h1 => show min (τ ω) T ≤ t from (min_le_left _ _).trans h1⟩

/-- `{firstAt f τ ≤ T}`, for a continuous nonnegative process. -/
theorem measurableSet_firstAt {T : ℝ≥0} {f : Ω → ℝ≥0 → ℝ} (hc : ∀ ω, Continuous (f ω)) (h0 : ∀ ω t, 0 ≤ f ω t)
    (hz : ∀ ω u, ∃ t, u ≤ t ∧ f ω t = 0) (hm : ∀ t ≤ T, Measurable fun ω => f ω t) {τ : Ω → ℝ≥0}
    (h : ∀ t ≤ T, MeasurableSet {ω | τ ω ≤ t}) : MeasurableSet {ω | firstAt (f ω) (τ ω) ≤ T} := by
  have h1 := measurable_pos hc hm (measurable_min_of_le h) (measurable_const (a := T)) (fun ω => min_le_right _ _) fun _ => le_rfl
  have e : {ω | firstAt (f ω) (τ ω) ≤ T} = {ω | τ ω ≤ T} ∩ {ω | ∀ r ∈ Icc (min (τ ω) T) T, 0 < f ω r}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    rw [firstAt_le_iff (hc ω) (hz ω)]
    refine and_congr_right fun h2 => not_congr ?_
    rw [min_eq_left h2]
    exact forall₂_congr fun r _ => ⟨fun h3 => (h0 ω r).lt_of_ne' h3, fun h3 => h3.ne'⟩
  rw [e]; exact (h T le_rfl).inter h1.compl

/-- **The first zero after a stopping time is a stopping time.** -/
theorem isStoppingTime_firstAt {𝓕 : Filtration ℝ≥0 mΩ} {f : Ω → ℝ≥0 → ℝ} (hc : ∀ ω, Continuous (f ω)) (h0 : ∀ ω t, 0 ≤ f ω t)
    (hz : ∀ ω u, ∃ t, u ≤ t ∧ f ω t = 0) (hm : ∀ t, Measurable[𝓕 t] fun ω => f ω t) {τ : Ω → ℝ≥0}
    (h : ∀ t, MeasurableSet[𝓕 t] {ω | τ ω ≤ t}) (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | firstAt (f ω) (τ ω) ≤ t} :=
  @measurableSet_firstAt Ω (𝓕 t) t f hc h0 hz (fun s hs => (hm s).mono (𝓕.mono hs) le_rfl) τ fun s hs => 𝓕.mono hs _ (h s)

/-- A constant added to a stopping time. -/
theorem stop_add {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} (h : ∀ t, MeasurableSet[𝓕 t] {ω | τ ω ≤ t}) (c t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | τ ω + c ≤ t} := by
  by_cases hc : c ≤ t
  · have e : {ω | τ ω + c ≤ t} = {ω | τ ω ≤ t - c} := by ext ω; exact (le_tsub_iff_right hc).symm
    rw [e]; exact 𝓕.mono tsub_le_self _ (h _)
  · have e : {ω | τ ω + c ≤ t} = ∅ := eq_empty_of_forall_notMem fun ω h => hc ((le_add_of_nonneg_left (zero_le)).trans h)
    rw [e]; exact @MeasurableSet.empty _ (𝓕 t)

end MoT.S08J
