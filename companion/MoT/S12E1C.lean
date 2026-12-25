import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# 12-E1, part C: length along one simple curve (measure theory on an interval)

`K` is a measure on the sphere, `C` a simple curve. `len K C t` is the mass of the open arc up to time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace MoT.S12E1

/-- A diffuse measure with full support on the simple curve `C`, finite on proper initial arcs. -/
structure Arc (K : Measure Sph) (C : Curve) : Prop where
  simple : C.Simple
  atom : ∀ z, K {z} = 0
  pos : ∀ t u : ℝ, 0 ≤ t → t < u → u ≤ 1 → 0 < K (C.run '' Ioo t u)
  fin : ∀ u < (1 : ℝ), K (C.run '' Ioo 0 u) < ⊤

/-- Mass of the arc from `0` to `t`. -/
def len (K : Measure Sph) (C : Curve) (t : ℝ) : ℝ≥0∞ := K (C.run '' Ioo 0 t)

variable {K K' : Measure Sph} {C C' : Curve}

theorem cont_run (C : Curve) : Continuous C.run := Lib.N17_2Window.continuous_run C

instance : BorelSpace Sph := ⟨rfl⟩

theorem embed (hC : C.Simple) : MeasurableEmbedding fun t : Ioo (0 : ℝ) 1 => C.run t :=
  have : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  Continuous.measurableEmbedding ((cont_run C).comp continuous_subtype_val) fun a b h =>
    Subtype.ext (hC (Ioo_subset_Icc_self a.2) (Ioo_subset_Icc_self b.2) h)

/-- The measure on the times. -/
def timeMeas (K : Measure Sph) (C : Curve) : Measure ℝ :=
  (K.comap fun t : Ioo (0 : ℝ) 1 => C.run t).map Subtype.val

theorem timeMeas_apply (hC : C.Simple) {A : Set ℝ} (hA : MeasurableSet A) :
    timeMeas K C A = K (C.run '' (A ∩ Ioo 0 1)) := by
  rw [timeMeas, Measure.map_apply measurable_subtype_coe hA, (embed hC).comap_apply]
  congr 1
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht, t.2⟩, rfl⟩
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩; exact ⟨⟨t, h⟩, ht, rfl⟩

theorem time_Ioo (hC : C.Simple) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    timeMeas K C (Ioo a b) = K (C.run '' Ioo a b) := by
  rw [timeMeas_apply hC measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo ha hb)]

theorem time_atom (h : Arc K C) (t : ℝ) : timeMeas K C {t} = 0 := by
  rw [timeMeas_apply h.simple (measurableSet_singleton t)]
  refine measure_mono_null ?_ (h.atom (C.run t))
  rintro _ ⟨u, ⟨hu, -⟩, rfl⟩; rw [mem_singleton_iff.1 hu]; rfl

theorem time_Ioc (h : Arc K C) (a b : ℝ) : timeMeas K C (Ioc a b) = timeMeas K C (Ioo a b) := by
  have : NullSingletonClass (timeMeas K C) := ⟨time_atom h⟩
  exact measure_congr Ioo_ae_eq_Ioc.symm

theorem len_eq (h : Arc K C) {t : ℝ} (ht : t ≤ 1) : len K C t = timeMeas K C (Iic t) := by
  rw [timeMeas_apply h.simple measurableSet_Iic]
  refine le_antisymm (measure_mono (image_mono fun u hu => ⟨hu.2.le, hu.1, hu.2.trans_le ht⟩)) ?_
  refine (measure_mono (t := C.run '' Ioo 0 t ∪ {C.run t}) ?_).trans
    ((measure_union_le _ _).trans (by rw [h.atom, add_zero]; rfl))
  rintro _ ⟨u, ⟨hu, h0, -⟩, rfl⟩
  rcases (show u ≤ t from hu).eq_or_lt with rfl | hu
  · exact Or.inr rfl
  · exact Or.inl ⟨u, ⟨h0, hu⟩, rfl⟩

theorem len_zero : len K C 0 = 0 := by simp [len]

/-- Length is additive. -/
theorem len_add (h : Arc K C) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    len K C b = len K C a + K (C.run '' Ioo a b) := by
  rw [len_eq h hb, len_eq h (hab.trans hb), ← time_Ioo h.simple ha hb, ← time_Ioc h, ← Iic_union_Ioc_eq_Iic hab,
    measure_union (disjoint_left.2 fun t (h1 : t ∈ Iic a) (h2 : t ∈ Ioc a b) => not_lt.2 h1 h2.1) measurableSet_Ioc]

theorem len_fin (h : Arc K C) {t : ℝ} (ht : t < 1) : len K C t < ⊤ := h.fin t ht

theorem len_mono (h : Arc K C) : StrictMonoOn (len K C) (Icc 0 1) := fun a ha b hb hab => by
  rw [len_add h ha.1 hab.le hb.2]
  exact ENNReal.lt_add_right (len_fin h (hab.trans_le hb.2)).ne (h.pos a b ha.1 hab hb.2).ne'

/-- The length takes all values up to the total length. -/
theorem len_surj (h : Arc K C) {l : ℝ≥0∞} (hl : l ≤ len K C 1) : ∃ t ∈ Icc (0 : ℝ) 1, len K C t = l := by
  have : NullSingletonClass (timeMeas K C) := ⟨time_atom h⟩
  let S := {t ∈ Icc (0 : ℝ) 1 | len K C t ≤ l}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by rw [len_zero]; exact zero_le⟩
  have hb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hm := (len_mono h).monotoneOn
  set T := sSup S
  have hT : T ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hb h0S, csSup_le ⟨0, h0S⟩ fun t ht => ht.1.2⟩
  refine ⟨T, hT, le_antisymm ?_ ?_⟩
  · -- from below
    rcases hT.1.eq_or_lt with h0 | h0
    · rw [← h0, len_zero]; exact zero_le
    have hU : Ioo 0 T = ⋃ n : ℕ, Ioo 0 (T - 1 / (n + 1)) := by
      ext u; simp only [mem_iUnion]
      constructor
      · intro hu
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hu.2)
        exact ⟨n, hu.1, by linarith⟩
      · rintro ⟨n, hu⟩
        exact ⟨hu.1, hu.2.trans (sub_lt_self _ (by positivity))⟩
    have hdir : Monotone fun n : ℕ => Ioo 0 (T - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
      Ioo_subset_Ioo_right (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
            linarith)) _)
    show K _ ≤ l
    rw [← time_Ioo h.simple le_rfl hT.2, hU, hdir.measure_iUnion]
    refine iSup_le fun n => ?_
    rw [time_Ioo h.simple le_rfl ((sub_le_self _ (by positivity)).trans hT.2)]
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
      (sub_lt_self T (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact (measure_mono (image_mono (Ioo_subset_Ioo_right hlt.le))).trans ht.2
  · -- from above
    rcases hT.2.eq_or_lt with h1 | h1
    · rw [h1]; exact hl
    obtain ⟨b, hTb, hb1⟩ := exists_between h1
    have hlim := tendsto_measure_biInter_gt (μ := timeMeas K C) (s := fun t : ℝ => Iic t) (a := T)
      (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun i j _ hij => Iic_subset_Iic.2 hij)
      ⟨b, hTb, by rw [← len_eq h hb1.le]; exact (len_fin h hb1).ne⟩
    have hI : ⋂ t > T, Iic t = Iic T := by
      ext u; simp only [mem_iInter, mem_Iic]
      exact ⟨fun hu => le_of_forall_gt_imp_ge_of_dense hu, fun hu t ht => hu.trans (le_of_lt ht)⟩
    rw [hI, ← len_eq h hT.2] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    show l ≤ timeMeas K C (Iic t)
    rw [← len_eq h ht.2.le]
    by_contra! hlt
    exact absurd (le_csSup hb (show t ∈ S from ⟨⟨hT.1.trans ht.1.le, ht.2.le⟩, hlt.le⟩)) (not_le.2 ht.1)

/-- **Sum over the gaps.** If disjoint intervals `(a i, b i)` cover `(0, t)` up to mass zero, and `t` is in none of
them, the length up to `t` is the sum of the masses of the intervals before `t`. -/
theorem len_sum {ι : Type} [Countable ι] (hC : C.Simple) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1)
    (hd : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hn : ∀ i, t ∉ Ioo (a i) (b i))
    (h0 : K (C.run '' {u ∈ Ioo 0 t | ∀ i, u ∉ Ioo (a i) (b i)}) = 0) :
    len K C t = ∑' i : {i // a i < t}, K (C.run '' Ioo (a i) (b i)) := by
  have hbt : ∀ i : {i // a i < t}, b i ≤ t := fun i => not_lt.1 fun h => hn i ⟨i.2, h⟩
  have e : (⋃ i : {i // a i < t}, Ioo (a i) (b i)) ⊆ Ioo 0 t := iUnion_subset fun i =>
    Ioo_subset_Ioo (ha i) (hbt i)
  have h1 : len K C t = timeMeas K C (⋃ i : {i // a i < t}, Ioo (a i) (b i)) := by
    rw [timeMeas_apply hC (MeasurableSet.iUnion fun _ => measurableSet_Ioo),
      inter_eq_left.2 (e.trans (Ioo_subset_Ioo_right ht.2))]
    refine le_antisymm ?_ (measure_mono (image_mono e))
    refine (measure_mono (t := C.run '' {u ∈ Ioo 0 t | ∀ i, u ∉ Ioo (a i) (b i)} ∪
      C.run '' ⋃ i : {i // a i < t}, Ioo (a i) (b i)) ?_).trans
      ((measure_union_le _ _).trans (by rw [h0, zero_add]))
    rw [← image_union]
    refine image_mono fun u hu => ?_
    by_cases h : ∃ i, u ∈ Ioo (a i) (b i)
    · obtain ⟨i, hi⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨⟨i, hi.1.trans hu.2⟩, hi⟩)
    · exact Or.inl ⟨hu, not_exists.1 h⟩
  rw [h1, measure_iUnion (fun i j hij => hd (fun h => hij (Subtype.ext h))) fun _ => measurableSet_Ioo]
  exact tsum_congr fun i => time_Ioo hC (ha i) (hb i)

end MoT.S12E1
