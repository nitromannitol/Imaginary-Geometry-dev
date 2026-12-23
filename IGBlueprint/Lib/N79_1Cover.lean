import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N79_1DiskMap

/-! The condition that every time at which a curve is in a given part of the strip lies in one of countably many
windows, each admitted by a Borel condition, is Borel. So is the condition that a piece of one curve, with ends in two
closed intervals, is a subarc of another curve. -/

set_option autoImplicit false

open MeasureTheory Set Filter TopologicalSpace Metric
open scoped Topology unitInterval
open IGBlueprint IGBlueprint.Lib.CurveMeas

noncomputable section

namespace IGBlueprint.Lib.N79_1Cover

attribute [-instance] IGBlueprint.curveTopology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Z : Type*} [MeasurableSpace Z]

/-- Some piece of `A z` which starts in `[r0, r1]` and ends in `[r2, r3]` is a subarc of `B z`. -/
theorem measurableSet_subarc {A B : Z → Curve} (hA : Measurable A) (hB : Measurable B) (r0 r1 r2 r3 : ℝ) :
    MeasurableSet {z | ∃ a ∈ Icc r0 r1, ∃ b ∈ Icc r2 r3, ((A z).part a b).subarc (B z)} := by
  set K : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Icc r0 r1 ×ˢ Icc r2 r3) ×ˢ
    {p : ℝ × ℝ | p.1 ∈ unitInterval ∧ p.2 ∈ Icc p.1 1} with hKdef
  have hT : IsCompact {p : ℝ × ℝ | p.1 ∈ unitInterval ∧ p.2 ∈ Icc p.1 1} := by
    have e : {p : ℝ × ℝ | p.1 ∈ unitInterval ∧ p.2 ∈ Icc p.1 1} =
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p
      simp only [mem_setOf_eq, mem_inter_iff, mem_prod, mem_Icc]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2, h3⟩
        exact ⟨⟨⟨h0, h1⟩, h0.trans h2, h3⟩, h2⟩
      · rintro ⟨⟨⟨h0, h1⟩, -, h3⟩, h2⟩
        exact ⟨⟨h0, h1⟩, h2, h3⟩
    rw [e]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod hT
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hpart : ∀ c : Curve, Continuous fun p : ℝ × ℝ => c.part p.1 p.2 := by
    intro c
    have h : Continuous fun p : ℝ × ℝ => Curve.ofRaw (partOf c.rep p.1 p.2) :=
      IGBlueprint.Lib.CurveBorel.continuous_ofRaw.comp (continuous_partOf.comp (continuous_const.prodMk continuous_id))
    exact h.congr fun p => (part_eq_partOf c p.1 p.2).symm
  have h := N79_1Disk.measurableSet_exists_zero (X := Z) (K := K)
    (g := fun z k => dist ((B z).part k.1.2.1 k.1.2.2) ((A z).part k.1.1.1 k.1.1.2))
    (fun z => ((hpart (B z)).comp (continuous_snd.comp continuous_subtype_val)).dist
      ((hpart (A z)).comp (continuous_fst.comp continuous_subtype_val)))
    (fun k => (measurable_part.comp (hB.prodMk measurable_const)).dist
      (measurable_part.comp (hA.prodMk measurable_const))) (fun _ _ => dist_nonneg)
  refine (congrArg MeasurableSet ?_).mp h
  ext z
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, ⟨p, q⟩⟩, ⟨ha, hb⟩, hp, hq⟩, hk⟩
    exact ⟨a, ha, b, hb, p, hp, q, hq, dist_eq_zero.1 hk⟩
  · rintro ⟨a, ha, b, hb, p, hp, q, hq, e⟩
    exact ⟨⟨((a, b), (p, q)), ⟨ha, hb⟩, hp, hq⟩, dist_eq_zero.2 e⟩

/-- The general covering condition, for targets which are compact families of points. -/
theorem measurableSet_cover {Q : Type*} [MetricSpace Q] [CompactSpace Q] {ι : Type*} [Countable ι]
    (run : Z → ℝ → Sph) (hrc : ∀ z, Continuous (run z)) (hrm : ∀ t, Measurable fun z => run z t)
    (box : ℕ → Z → Q → Sph) (hbc : ∀ n z, Continuous (box n z)) (hbm : ∀ n q, Measurable fun z => box n z q)
    (use : ℕ → Set Z) (hu : ∀ n, MeasurableSet (use n)) (δ : ℕ → ℝ) (P : ι → Set Z)
    (hP : ∀ i, MeasurableSet (P i)) (a b : ι → ℝ) :
    MeasurableSet {z | ∀ n, z ∈ use n → ∀ t ∈ Icc (δ n) (1 - δ n), (∃ q, run z t = box n z q) →
      ∃ i, z ∈ P i ∧ t ∈ Ioo (a i) (b i)} := by
  set M : ℕ → List ι → Set ℝ := fun n L => Icc (δ n) (1 - δ n) \ ⋃ i ∈ {i | i ∈ L}, Ioo (a i) (b i) with hM
  have hMc : ∀ n L, IsCompact (M n L) := fun n L =>
    isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
  have hE : ∀ n L, MeasurableSet {z | ∃ k : M n L × Q, dist (run z k.1) (box n z k.2) = 0} := by
    intro n L
    have : CompactSpace (M n L) := isCompact_iff_compactSpace.1 (hMc n L)
    exact N79_1Disk.measurableSet_exists_zero (g := fun z (k : M n L × Q) => dist (run z k.1) (box n z k.2))
      (fun z => ((hrc z).comp (continuous_subtype_val.comp continuous_fst)).dist
        ((hbc n z).comp continuous_snd))
      (fun k => (hrm _).dist (hbm n _)) (fun _ _ => dist_nonneg)
  have e : {z | ∀ n, z ∈ use n → ∀ t ∈ Icc (δ n) (1 - δ n), (∃ q, run z t = box n z q) →
      ∃ i, z ∈ P i ∧ t ∈ Ioo (a i) (b i)} = ⋂ n, ((use n)ᶜ ∪
        ⋃ L : List ι, ((⋂ i ∈ {i | i ∈ L}, P i) ∩ {z | ∃ k : M n L × Q, dist (run z k.1) (box n z k.2) = 0}ᶜ)) := by
    ext z
    rw [mem_iInter]
    refine forall_congr' fun n => ?_
    rw [mem_union, mem_compl_iff, ← imp_iff_not_or]
    refine imp_congr_right fun _ => ?_
    rw [mem_iUnion]
    constructor
    · intro h
      set S : Set ℝ := Icc (δ n) (1 - δ n) ∩ {t | ∃ q, run z t = box n z q} with hS
      have hSc : IsCompact S := by
        refine isCompact_Icc.inter_right ?_
        have e2 : {t | ∃ q, run z t = box n z q} =
            Prod.fst '' {p : ℝ × Q | run z p.1 = box n z p.2} := by
          ext t
          simp
        rw [e2]
        exact isClosedMap_fst_of_compactSpace _
          (isClosed_eq ((hrc z).comp continuous_fst) ((hbc n z).comp continuous_snd))
      obtain ⟨T, hT⟩ := hSc.elim_finite_subcover
        (fun i : {i : ι // z ∈ P i} => Ioo (a i.1) (b i.1)) (fun _ => isOpen_Ioo) (fun t ht => by
          obtain ⟨i, hi, hti⟩ := h t ht.1 ht.2
          exact mem_iUnion.2 ⟨⟨i, hi⟩, hti⟩)
      refine ⟨T.toList.map Subtype.val, mem_iInter₂.2 fun i hi => ?_, ?_⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
        exact j.2
      · rintro ⟨⟨⟨t, ht⟩, q⟩, hk⟩
        have htS : t ∈ S := ⟨ht.1, q, dist_eq_zero.1 hk⟩
        obtain ⟨j, hj, htj⟩ := mem_iUnion₂.1 (hT htS)
        exact ht.2 (mem_iUnion₂.2 ⟨j.1, List.mem_map_of_mem (Finset.mem_toList.2 hj), htj⟩)
    · rintro ⟨L, hL, hE'⟩ t ht ⟨q, hq⟩
      by_contra hcon
      refine hE' ⟨⟨⟨t, ht, fun hU => hcon ?_⟩, q⟩, dist_eq_zero.2 hq⟩
      obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 hU
      exact ⟨i, mem_iInter₂.1 hL i hi, hti⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (hu n).compl.union (MeasurableSet.iUnion fun L =>
    (MeasurableSet.biInter (L.finite_toSet.countable) fun i _ => hP i).inter (hE n L).compl)

theorem continuous_pt' : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

variable {ι : Type*} [Countable ι] (run : Z → ℝ → Sph) (hrc : ∀ z, Continuous (run z))
  (hrm : ∀ t, Measurable fun z => run z t) (P : ι → Set Z) (hP : ∀ i, MeasurableSet (P i)) (a b : ι → ℝ)

include hrc hrm hP

/-- Covering of the times in the open strip of width `m z`. -/
theorem measurableSet_cover_strip (m : Z → ℝ) (hm : Measurable m) :
    MeasurableSet {z | ∀ t ∈ Ioo (0 : ℝ) 1, run z t ∈ pt '' {w : ℂ | w.re ∈ Ioo 0 (m z)} →
      ∃ i, z ∈ P i ∧ t ∈ Ioo (a i) (b i)} := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  set box : ℕ → Z → unitInterval × unitInterval → Sph := fun n z q =>
    pt (((δ n + (q.1 : ℝ) * (m z - 2 * δ n) : ℝ) : ℂ) +
      (((n : ℝ) + 3) * (2 * (q.2 : ℝ) - 1) : ℝ) * Complex.I) with hbox
  have h := measurableSet_cover run hrc hrm box
    (fun n z => continuous_pt'.comp (by fun_prop))
    (fun n q => continuous_pt'.measurable.comp ((Complex.measurable_ofReal.comp
      (measurable_const.add (measurable_const.mul (hm.sub measurable_const)))).add measurable_const))
    (fun n => {z | 2 * δ n ≤ m z}) (fun n => measurableSet_le measurable_const hm) δ P hP a b
  refine (congrArg MeasurableSet ?_).mp h
  ext z
  constructor
  · intro h t ht hrun
    obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := hrun
    have hmin : 0 < min (min t (1 - t)) (min w.re (m z - w.re)) :=
      lt_min (lt_min ht.1 (by linarith [ht.2])) (lt_min hw0 (by linarith))
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hmin
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge |w.im|
    set n := max n₁ n₂ with hn
    have hle : δ n ≤ 1 / ((n₁ : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
      linarith
    have hd := hle.trans hn₁.le
    have h1 : δ n ≤ t := hd.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : δ n ≤ 1 - t := hd.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : δ n ≤ w.re := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : δ n ≤ m z - w.re := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
    have him : |w.im| ≤ (n : ℝ) + 3 := by
      have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
      linarith
    have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hu : (w.re - δ n) / (m z - 2 * δ n) ∈ unitInterval :=
      ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
    have hv : (w.im / ((n : ℝ) + 3) + 1) / 2 ∈ unitInterval := by
      have h5 : w.im / ((n : ℝ) + 3) ≤ 1 := (div_le_one hn3).2 (abs_le.1 him).2
      have h6 : -1 ≤ w.im / ((n : ℝ) + 3) := (le_div_iff₀ hn3).2 (by linarith [(abs_le.1 him).1])
      exact ⟨by linarith, by linarith⟩
    refine h n (show 2 * δ n ≤ m z by linarith) t ⟨h1, by linarith⟩ ⟨(⟨_, hu⟩, ⟨_, hv⟩), ?_⟩
    rw [← hw]
    refine congrArg pt ?_
    have e1 : δ n + (w.re - δ n) / (m z - 2 * δ n) * (m z - 2 * δ n) = w.re := by
      by_cases h0 : m z - 2 * δ n = 0
      · rw [h0, mul_zero, add_zero]
        linarith
      · rw [div_mul_cancel₀ _ h0]
        ring
    have e2 : ((n : ℝ) + 3) * (2 * ((w.im / ((n : ℝ) + 3) + 1) / 2) - 1) = w.im := by
      field_simp
      ring
    show w = _
    simp only
    rw [e1, e2, Complex.re_add_im]
  · intro h n hn t ht ⟨q, hq⟩
    have hn' : 2 * δ n ≤ m z := hn
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hδ0 n).trans_le ht.1, by linarith [ht.2, hδ0 n]⟩
    refine h t ht' ?_
    rw [hq]
    refine ⟨_, ?_, rfl⟩
    have h1 : 0 ≤ (q.1 : ℝ) * (m z - 2 * δ n) := mul_nonneg q.1.2.1 (by linarith)
    have h2 : (q.1 : ℝ) * (m z - 2 * δ n) ≤ m z - 2 * δ n := mul_le_of_le_one_left (by linarith) q.1.2.2
    refine ⟨?_, ?_⟩ <;> simp <;> linarith [hδ0 n]

/-- Covering of the times on the left edge of the strip. -/
theorem measurableSet_cover_base :
    MeasurableSet {z | ∀ t ∈ Ioo (0 : ℝ) 1, run z t ∈ pt '' {w : ℂ | w.re = 0} →
      ∃ i, z ∈ P i ∧ t ∈ Ioo (a i) (b i)} := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  set box : ℕ → Z → unitInterval → Sph := fun n _ q =>
    pt ((((n : ℝ) + 3) * (2 * (q : ℝ) - 1) : ℝ) * Complex.I) with hbox
  have h := measurableSet_cover run hrc hrm box
    (fun n z => continuous_pt'.comp (by fun_prop)) (fun n q => measurable_const)
    (fun _ => univ) (fun _ => MeasurableSet.univ) δ P hP a b
  refine (congrArg MeasurableSet ?_).mp h
  ext z
  constructor
  · intro h t ht hrun
    obtain ⟨w, hw0, hw⟩ := hrun
    have hmin : 0 < min t (1 - t) := lt_min ht.1 (by linarith [ht.2])
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hmin
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge |w.im|
    set n := max n₁ n₂ with hn
    have hle : δ n ≤ 1 / ((n₁ : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
      linarith
    have hd := hle.trans hn₁.le
    have h1 : δ n ≤ t := hd.trans (min_le_left _ _)
    have h2 : δ n ≤ 1 - t := hd.trans (min_le_right _ _)
    have him : |w.im| ≤ (n : ℝ) + 3 := by
      have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
      linarith
    have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hv : (w.im / ((n : ℝ) + 3) + 1) / 2 ∈ unitInterval := by
      have h5 : w.im / ((n : ℝ) + 3) ≤ 1 := (div_le_one hn3).2 (abs_le.1 him).2
      have h6 : -1 ≤ w.im / ((n : ℝ) + 3) := (le_div_iff₀ hn3).2 (by linarith [(abs_le.1 him).1])
      exact ⟨by linarith, by linarith⟩
    refine h n (mem_univ _) t ⟨h1, by linarith⟩ ⟨⟨_, hv⟩, ?_⟩
    rw [← hw]
    refine congrArg pt ?_
    have e2 : ((n : ℝ) + 3) * (2 * ((w.im / ((n : ℝ) + 3) + 1) / 2) - 1) = w.im := by
      field_simp
      ring
    simp only
    rw [e2]
    conv_lhs => rw [← Complex.re_add_im w, hw0]
    simp
  · intro h n _ t ht ⟨q, hq⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hδ0 n).trans_le ht.1, by linarith [ht.2, hδ0 n]⟩
    refine h t ht' ?_
    rw [hq]
    refine ⟨_, ?_, rfl⟩
    simp

end IGBlueprint.Lib.N79_1Cover

end
