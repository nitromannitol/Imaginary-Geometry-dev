import IGBlueprint.Lib.N33_1FinDetClock
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-!
# Node 71.2: the singular clock, deterministic part

`clk_null`: the area clock of a curve is in a set of area zero for a time set of Lebesgue measure zero.
`singular_of`: a continuous increasing function which sends the complement of a null set of times to a null set of values has a
Stieltjes measure which is singular to Lebesgue measure.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1FinDet

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

section Area

variable {ν : Measure Sph} [IsFiniteMeasure ν] [NullSingletonClass ν] {c : Curve}

/-- The area clock as a finite measure: the image of Lebesgue measure on `[0,T]` is at most `ν` on open sets. -/
theorem clk_interval (h : Fair ν c) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ν.real univ) :
    ν (h.clk '' Icc s t) = ENNReal.ofReal (t - s) := by
  rw [← h.clk_area hs hst ht, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Two intervals of time which meet in at most one point have images which meet in a null set. -/
theorem clk_overlap (h : Fair ν c) {a b s t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbs : b ≤ s) (hst : s ≤ t) (ht : t ≤ ν.real univ) :
    ν (h.clk '' Icc a b ∩ h.clk '' Icc s t) = 0 := by
  refine measure_mono_null (t := c.multiple ∪ {h.clk b}) ?_ (measure_union_null h.null (measure_singleton _))
  rintro x ⟨⟨p, hp, h1⟩, q, hq, h2⟩
  rcases eq_or_ne p q with rfl | hpq
  · right
    have e : p = b := le_antisymm hp.2 (hbs.trans hq.1)
    rw [← h1, e]; rfl
  · left
    refine mem_multiple.2 ⟨h.iso.symm p, h.iso_mem ⟨ha.trans hp.1, hp.2.trans (hbs.trans (hst.trans ht))⟩,
      h.iso.symm q, h.iso_mem ⟨ha.trans (hab.trans (hbs.trans hq.1)), hq.2.trans ht⟩, fun e => hpq (h.iso.symm.injective e), h1, h2⟩

end Area

/-- The image measure of the area clock. -/
def push (ν : Measure Sph) (b : ℝ → Sph) : Measure Sph := (volume.restrict (Icc 0 (ν.real univ))).map b

section Area2

variable {ν : Measure Sph} [IsFiniteMeasure ν] [NullSingletonClass ν] {c : Curve}

/-- The length of the set of times in a closed set is at most the area of the closed set. -/
theorem clk_closed (h : Fair ν c) {S : Set Sph} (hS : IsClosed S) :
    volume (Icc 0 (ν.real univ) ∩ h.clk ⁻¹' S) ≤ ν S := by
  -- cut `[0,T]` in `n` equal parts; the parts which meet `S` have images near `S`
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨V, hV, hVo, hlt⟩ := S.exists_isOpen_lt_of_lt _ hr
  obtain ⟨δ, hδ, hsub⟩ := hS.isCompact.exists_thickening_subset_open hVo hV
  set T := ν.real univ with hT
  have hT0 : 0 ≤ T := measureReal_nonneg
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous h.clk_cont.continuousOn) δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (T / η)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hT0 hη.le) hn
  let p : ℕ → ℝ := fun k => k * (T / n)
  have hstep : T / n < η := by rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hη] at hn; linarith
  have hd0 : 0 ≤ T / n := div_nonneg hT0 hn0.le
  have hp0 : ∀ k, 0 ≤ p k := fun k => mul_nonneg k.cast_nonneg hd0
  have hpn : p n = T := by show (n : ℝ) * (T / n) = T; field_simp
  have hpm : Monotone p := fun a b hab => mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) hd0
  have hps : ∀ k, p (k + 1) - p k = T / n := fun k => by show ((k + 1 : ℕ) : ℝ) * (T / n) - k * (T / n) = _; push_cast; ring
  have hpT : ∀ k < n, p (k + 1) ≤ T := fun k hk => hpn ▸ hpm hk
  classical
  let J := (Finset.range n).filter fun k => (Icc (p k) (p (k + 1)) ∩ h.clk ⁻¹' S).Nonempty
  have hJ : ∀ k ∈ J, k < n := fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  have hcov : Icc 0 T ∩ h.clk ⁻¹' S ⊆ ⋃ k ∈ J, Icc (p k) (p (k + 1)) := by
    rintro t ⟨ht, htS⟩
    have h1 : ∃ k < n, t ∈ Icc (p k) (p (k + 1)) := by
      rcases ht.2.eq_or_lt with e | hlt'
      · rcases hn0 with hn0
        have hnpos : 0 < n := by exact_mod_cast hn0
        refine ⟨n - 1, by omega, ?_⟩
        rw [Nat.sub_add_cancel hnpos, hpn]
        exact ⟨(hpm (Nat.sub_le n 1)).trans (hpn.trans e.symm).le, e.le⟩
      · have hTp : 0 < T / n := div_pos (ht.1.trans_lt hlt') hn0
        refine ⟨⌊t / (T / n)⌋₊, ?_, ?_, ?_⟩
        · rw [Nat.floor_lt (div_nonneg ht.1 hTp.le), div_lt_iff₀ hTp]
          exact hlt'.trans_eq hpn.symm
        · exact (le_div_iff₀ hTp).1 (Nat.floor_le (div_nonneg ht.1 hTp.le))
        · have := (Nat.lt_floor_add_one (t / (T / n))).le
          rw [div_le_iff₀ hTp] at this
          show t ≤ ((⌊t / (T / n)⌋₊ + 1 : ℕ) : ℝ) * (T / n)
          push_cast; exact this
    obtain ⟨k, hk, hkt⟩ := h1
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, t, hkt, htS⟩)) hkt
  have himg : ⋃ k ∈ J, h.clk '' Icc (p k) (p (k + 1)) ⊆ V := by
    refine iUnion₂_subset fun k hk => ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hsS⟩ := (Finset.mem_filter.1 hk).2
    have hkn := hpT k (hJ k hk)
    refine hsub (Metric.mem_thickening_iff.2 ⟨h.clk s, hsS, huc t ⟨(hp0 k).trans ht.1, ht.2.trans hkn⟩ s
      ⟨(hp0 k).trans hs.1, hs.2.trans hkn⟩ ?_⟩)
    refine lt_of_le_of_lt (Real.dist_le_of_mem_Icc ht hs) ?_
    rw [hps]; exact hstep
  calc volume (Icc 0 T ∩ h.clk ⁻¹' S) ≤ volume (⋃ k ∈ J, Icc (p k) (p (k + 1))) := measure_mono hcov
    _ ≤ ∑ k ∈ J, volume (Icc (p k) (p (k + 1))) := measure_biUnion_finset_le _ _
    _ = ∑ k ∈ J, ν (h.clk '' Icc (p k) (p (k + 1))) := Finset.sum_congr rfl fun k hk => by
        rw [Real.volume_Icc, clk_interval h (hp0 k) (hpm k.le_succ) (hpT k (hJ k hk))]
    _ = ν (⋃ k ∈ J, h.clk '' Icc (p k) (p (k + 1))) := by
        refine (measure_biUnion_finset₀ (fun a ha b hb hab => ?_) fun k hk => ?_).symm
        · rcases lt_or_gt_of_ne hab with hlt' | hlt'
          · exact clk_overlap h (hp0 a) (hpm a.le_succ) (hpm hlt') (hpm b.le_succ) (hpT b (hJ b hb))
          · show ν (_ ∩ _) = 0
            rw [inter_comm]
            exact clk_overlap h (hp0 b) (hpm b.le_succ) (hpm hlt') (hpm a.le_succ) (hpT a (hJ a ha))
        · exact ((isCompact_Icc.image h.clk_cont).isClosed.measurableSet).nullMeasurableSet
    _ ≤ ν V := measure_mono himg
    _ < r := hlt

/-- **The area clock spends no time in a set of area zero.** -/
theorem clk_null (h : Fair ν c) {S : Set Sph} (hS : ν S = 0) : volume (Icc 0 (ν.real univ) ∩ h.clk ⁻¹' S) = 0 := by
  have hm : Measurable h.clk := h.clk_cont.measurable
  have hfin : IsFiniteMeasure (push ν h.clk) := by
    unfold push
    have : IsFiniteMeasure (volume.restrict (Icc 0 (ν.real univ))) := ⟨by simp⟩
    infer_instance
  have ev : ∀ A : Set Sph, MeasurableSet A → push ν h.clk A = volume (Icc 0 (ν.real univ) ∩ h.clk ⁻¹' A) := fun A hA => by
    unfold push; rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), inter_comm]
  obtain ⟨A, hSA, hA, hA0⟩ := exists_measurable_superset_of_null hS
  have key : push ν h.clk A = 0 := by
    rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
    refine le_antisymm (iSup₂_le fun F hF => iSup_le fun hFc => ?_) zero_le
    rw [ev F hFc.measurableSet]
    exact (clk_closed h hFc).trans ((measure_mono hF).trans hA0.le)
  rw [ev A hA] at key
  exact measure_mono_null (inter_subset_inter_right _ (preimage_mono hSA)) key

end Area2

/-! ### The Stieltjes measure -/

/-- The level sets of a continuous increasing function on an interval. -/
theorem exists_level {F : ℝ → ℝ} (hF : Continuous F) (hm : Monotone F) {a b : ℝ} (hab : a ≤ b) (p : ℝ) :
    ∃ s ∈ Icc a b, (∀ x ∈ Ioc a b, F x ≤ p ↔ x ≤ s) ∧ F s = max (F a) (min p (F b)) := by
  rcases lt_or_ge p (F a) with h1 | h1
  · refine ⟨a, left_mem_Icc.2 hab, fun x hx => iff_of_false ?_ (not_le.2 hx.1), ?_⟩
    · exact not_le.2 (h1.trans_le (hm hx.1.le))
    · rw [min_eq_left (h1.le.trans (hm hab)), max_eq_left h1.le]
  rcases le_or_gt (F b) p with h2 | h2
  · refine ⟨b, right_mem_Icc.2 hab, fun x hx => iff_of_true ((hm hx.2).trans h2) hx.2, ?_⟩
    rw [min_eq_right h2, max_eq_right (hm hab)]
  obtain ⟨y, hy, hyp⟩ := intermediate_value_Icc hab hF.continuousOn ⟨h1, h2.le⟩
  have hK : IsCompact (Icc a b ∩ F ⁻¹' Iic p) := isCompact_Icc.inter_right (isClosed_Iic.preimage hF)
  obtain ⟨s, hs, hsm⟩ := hK.exists_isGreatest ⟨y, hy, hyp.le⟩
  refine ⟨s, hs.1, fun x hx => ⟨fun h => hsm ⟨⟨hx.1.le, hx.2⟩, h⟩, fun h => (hm h).trans hs.2⟩, ?_⟩
  rw [min_eq_left h2.le, max_eq_right h1]
  exact le_antisymm hs.2 (hyp ▸ hm (hsm ⟨hy, hyp.le⟩))

/-- The Stieltjes measure of a continuous function is Lebesgue measure on the values. -/
theorem stieltjes_map (F : StieltjesFunction ℝ) (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) :
    (F.measure.restrict (Ioc a b)).map F = volume.restrict (Ioc (F a) (F b)) := by
  have hfin : IsFiniteMeasure (F.measure.restrict (Ioc a b)) := ⟨by
    rw [Measure.restrict_apply_univ, F.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Ioc _ _ fun p q hpq => ?_
  obtain ⟨s, hs, hs1, hs2⟩ := exists_level hF F.mono hab p
  obtain ⟨t, ht, ht1, ht2⟩ := exists_level hF F.mono hab q
  have e1 : F ⁻¹' Ioc p q ∩ Ioc a b = Ioc s t := by
    ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨not_le.1 fun h' => not_le.2 h.1 ((hs1 x hx).2 h'), (ht1 x hx).1 h.2⟩
    · rintro ⟨h1, h2⟩
      have hx : x ∈ Ioc a b := ⟨hs.1.trans_lt h1, h2.trans ht.2⟩
      exact ⟨⟨not_le.1 fun h' => not_le.2 h1 ((hs1 x hx).1 h'), (ht1 x hx).2 h2⟩, hx⟩
  rw [Measure.map_apply hF.measurable measurableSet_Ioc, Measure.restrict_apply (hF.measurable measurableSet_Ioc), e1,
    F.measure_Ioc, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, Real.volume_Ioc, hs2, ht2]
  have h := F.mono hab
  rcases le_total q (F a) with h1 | h1
  · rw [ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos]
    · exact sub_nonpos.2 ((min_le_left _ _).trans (h1.trans (le_max_right _ _)))
    · rw [min_eq_left (h1.trans h), max_eq_left h1]; exact sub_nonpos.2 (le_max_left _ _)
  rcases le_total (F b) p with h2 | h2
  · rw [ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos]
    · exact sub_nonpos.2 ((min_le_right _ _).trans (h2.trans (le_max_left _ _)))
    · rw [min_eq_right h2, min_eq_right (h2.trans hpq.le), sub_self]
  · rw [min_eq_left h2, max_eq_right (le_min h1 h), max_comm p]

theorem stieltjes_le {F : StieltjesFunction ℝ} (hF : Continuous F) {N : Set ℝ} (hN : MeasurableSet N) (h0 : volume N = 0)
    {a b : ℝ} (hab : a ≤ b) : F.measure (F ⁻¹' N ∩ Ioc a b) = 0 := by
  have h1 := congrArg (fun μ : Measure ℝ => μ N) (stieltjes_map F hF hab)
  rw [Measure.map_apply hF.measurable hN, Measure.restrict_apply (hF.measurable hN)] at h1
  rw [h1]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) zero_le

/-- **The singular clock.** -/
theorem singular_of {C : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hc : ContinuousOn C (Icc 0 t)) (hm : MonotoneOn C (Icc 0 t)) {E : Set ℝ}
    (hE : volume (Ioo 0 t ∩ E) = 0) (hC : volume (C '' (Ioo 0 t \ E)) = 0) :
    ∃ F : StieltjesFunction ℝ, EqOn F C (Icc 0 t) ∧ (F.measure.restrict (Ioo 0 t)).MutuallySingular volume := by
  have hcon : Continuous (IccExtend ht.le ((Icc 0 t).domRestrict C)) := hc.domRestrict.Icc_extend'
  let F : StieltjesFunction ℝ := ⟨IccExtend ht.le ((Icc 0 t).domRestrict C),
    fun x y hxy => hm (projIcc 0 t ht.le x).2 (projIcc 0 t ht.le y).2 (monotone_projIcc _ hxy), fun x => hcon.continuousWithinAt⟩
  have hF : Continuous F := hcon
  have he : EqOn F C (Icc 0 t) := fun x hx => by
    show C (projIcc 0 t ht.le x) = C x
    rw [projIcc_of_mem _ hx]
  refine ⟨F, he, ?_⟩
  obtain ⟨N, hCN, hN, hN0⟩ := exists_measurable_superset_of_null hC
  refine ⟨F ⁻¹' N ∪ (Ioo 0 t)ᶜ, (hF.measurable hN).union measurableSet_Ioo.compl, ?_, ?_⟩
  · rw [Measure.restrict_apply' measurableSet_Ioo]
    refine measure_mono_null ?_ (stieltjes_le hF hN hN0 ht.le)
    rintro x ⟨h1 | h1, h2⟩
    · exact ⟨h1, h2.1, h2.2.le⟩
    · exact absurd h2 h1
  · refine measure_mono_null ?_ hE
    intro x hx
    rw [mem_compl_iff, mem_union, not_or, notMem_compl_iff] at hx
    refine ⟨hx.2, by_contra fun hxE => hx.1 ?_⟩
    show F x ∈ N
    rw [he (Ioo_subset_Icc_self hx.2)]
    exact hCN ⟨x, ⟨hx.2, hxE⟩, rfl⟩

end IGBlueprint.Lib.N71_2Fin
