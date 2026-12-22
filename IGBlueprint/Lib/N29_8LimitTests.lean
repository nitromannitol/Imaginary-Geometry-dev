import IGBlueprint.Lib.N29_8Read
import IGBlueprint.Lib.N4_1Proj

/-! The limiting step of node 29.8: tests on a mesh of times approaching a
stopping time give the tests at the stopping time. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_8
open IGBlueprint InteractingSLE QuantumZipper IGBlueprint.Lib.N29_4

/-- A surviving exterior as an open set. -/
def extOpen {a : HalfPath} (ha : a.valid) (s : ℝ≥0) : TopologicalSpace.Opens ℂ :=
  ⟨a.exterior s, exterior_open ha s⟩

/-- A test surviving at a time, seen on the exterior. -/
def extTest {a : HalfPath} (ha : a.valid) (s : ℝ≥0) (φ : HTest)
    (h : tsupport (φ : ℂ → ℝ) ⊆ a.exterior s) : LQGMetric.TestOn (extOpen ha s) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem green_nonneg {a : HalfPath} (ha : a.valid) (s : ℝ≥0) (φ : HTest)
    (h : tsupport (φ : ℂ → ℝ) ⊆ a.exterior s) : 0 ≤ greenCov (a.exterior s) φ φ :=
  LQGMetric.zeroGFFTestCov_self_nonneg (U := extOpen ha s)
    (LQGMetric.zbAdmissible_of_subset_H sdiff_subset) (extTest ha s φ h)

theorem green_mono {a : HalfPath} (ha : a.valid) {t u : ℝ≥0} (htu : t ≤ u) (φ : HTest)
    (h : tsupport (φ : ℂ → ℝ) ⊆ a.exterior u) :
    greenCov (a.exterior u) φ φ ≤ greenCov (a.exterior t) φ φ :=
  LQGMetric.zeroGFFTestCov_self_mono (U := extOpen ha u) (U' := extOpen ha t)
    (exterior_antitone ha htu) (LQGMetric.zbAdmissible_of_subset_H sdiff_subset)
    (LQGMetric.zbAdmissible_of_subset_H sdiff_subset) (extTest ha u φ h)
    (extTest ha t φ (h.trans (exterior_antitone ha htu))) rfl

/-- The surviving variance is right continuous. -/
theorem green_limit {a : HalfPath} (ha : a.valid) (φ : HTest) {τ : ℝ≥0}
    (h : tsupport (φ : ℂ → ℝ) ⊆ a.exterior τ) {s : ℕ → ℝ≥0} (hs : ∀ᶠ n in atTop, τ ≤ s n)
    (hlim : Tendsto s atTop (𝓝 τ)) :
    Tendsto (fun n => greenCov (a.exterior (s n)) φ φ) atTop
      (𝓝 (greenCov (a.exterior τ) φ φ)) := by
  let t : ℕ → ℝ≥0 := fun k => τ + ((k : ℝ≥0)+1)⁻¹
  have ht : Tendsto t atTop (𝓝 τ) := by
    have h0 : Tendsto (fun k : ℕ => ((k : ℝ≥0)+1)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (((k+1 : ℕ) : ℝ≥0))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h1
    simpa using (tendsto_const_nhds (x := τ)).add h0
  have hτt : ∀ k, τ < t k := fun k => lt_add_of_pos_right _ (by positivity)
  have hanti : Antitone t := by
    intro i j hij
    exact add_le_add_right (inv_anti₀ (by positivity) (by gcongr)) _
  have hVm : Monotone fun k => a.exterior (t k) := fun i j hij => exterior_antitone ha (hanti hij)
  have hun : (⋃ k, a.exterior (t k)) = a.exterior τ := by
    refine Subset.antisymm (iUnion_subset fun k => exterior_antitone ha (hτt k).le) fun z hz => ?_
    obtain ⟨u, hu, hzu⟩ := compact_survives_later ha (isCompact_singleton (x := z))
      (singleton_subset_iff.2 hz)
    obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hu)).exists
    exact mem_iUnion.2 ⟨k, exterior_antitone ha hk.le (singleton_subset_iff.1 hzu)⟩
  have hg := green_tendsto (V := fun k => a.exterior (t k)) (fun k => exterior_open ha _) hVm
    (iUnion_subset fun k => sdiff_subset) φ
  rw [hun] at hg
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨u, hu, hφu⟩ := compact_survives_later ha φ.hasCompactSupport h
    obtain ⟨k, hk1, hk2⟩ := ((hg.eventually (lt_mem_nhds hb)).and
      (ht.eventually (Iio_mem_nhds hu))).exists
    have hφk : tsupport (φ : ℂ → ℝ) ⊆ a.exterior (t k) :=
      hφu.trans (exterior_antitone ha hk2.le)
    filter_upwards [hlim.eventually (Iio_mem_nhds (hτt k))] with n hn
    exact hk1.trans_le (green_mono ha hn.le φ hφk)
  · obtain ⟨u, hu, hφu⟩ := compact_survives_later ha φ.hasCompactSupport h
    filter_upwards [hs, hlim.eventually (Iio_mem_nhds hu)] with n hn hnu
    exact lt_of_le_of_lt (green_mono ha hn φ (hφu.trans (exterior_antitone ha hnu.le))) hb

/-- The surviving character is bounded by one. -/
theorem norm_value_le {a : HalfPath} (ha : a.valid) (V : ℝ≥0 → ℝ) (q : ℝ) (w : Word) (b : ℝ)
    (φ : HTest) (s : ℝ≥0) : ‖value a V q w b φ s‖ ≤ 1 := by
  unfold value
  split_ifs with h
  · have h0 := green_nonneg ha s φ h
    unfold charGaussian
    rw [norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    simp only [sub_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      div_ofNat_re, zero_sub, Left.neg_nonpos_iff]
    linarith
  · simp

/-- Along times approaching from above, survival stabilizes and the character converges. -/
theorem value_limit {a : HalfPath} (ha : a.valid) {V : ℝ≥0 → ℝ} (hd : a.driven V) (q : ℝ)
    (w : Word) (hm : ∀ s : Side, ∀ i : Fin (w.atSide s).length, 0 ≤ s.sign*((w.atSide s).get i).1)
    (b : ℝ) (φ : HTest) {τ : ℝ≥0} {s : ℕ → ℝ≥0} (hs : ∀ᶠ n in atTop, τ ≤ s n)
    (hlim : Tendsto s atTop (𝓝 τ)) :
    (∀ᶠ n in atTop, (tsupport (φ : ℂ → ℝ) ⊆ a.exterior (s n) ↔
      tsupport (φ : ℂ → ℝ) ⊆ a.exterior τ)) ∧
    Tendsto (fun n => value a V q w b φ (s n)) atTop (𝓝 (value a V q w b φ τ)) := by
  have hiff : ∀ᶠ n in atTop, (tsupport (φ : ℂ → ℝ) ⊆ a.exterior (s n) ↔
      tsupport (φ : ℂ → ℝ) ⊆ a.exterior τ) := by
    by_cases h : tsupport (φ : ℂ → ℝ) ⊆ a.exterior τ
    · obtain ⟨u, hu, hφu⟩ := compact_survives_later ha φ.hasCompactSupport h
      filter_upwards [hlim.eventually (Iio_mem_nhds hu)] with n hn
      exact iff_of_true (hφu.trans (exterior_antitone ha hn.le)) h
    · filter_upwards [hs] with n hn
      exact iff_of_false (fun hc => h (hc.trans (exterior_antitone ha hn))) h
  refine ⟨hiff, ?_⟩
  by_cases h : tsupport (φ : ℂ → ℝ) ⊆ a.exterior τ
  swap
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hiff] with n hn
    unfold value
    rw [if_neg h, if_neg (mt hn.1 h)]
  obtain ⟨u, hu, hφu⟩ := compact_survives_later ha φ.hasCompactSupport h
  have hmean : Tendsto (fun n => ∫ z, a.forceMean q w b (s n) (V (s n)) 0 z * φ z) atTop
      (𝓝 (∫ z, a.forceMean q w b τ (V τ) 0 z * φ z)) := by
    have hc := test_continuous ha hd q w hm b u φ hφu
    refine (hc τ hu.le).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    filter_upwards [hlim.eventually (Iio_mem_nhds hu)] with n hn
    exact le_of_lt hn
  have hvar := green_limit ha φ h hs hlim
  have hcont : Continuous (fun p : ℝ × ℝ => charGaussian p.1 p.2) := by
    unfold charGaussian
    exact Complex.continuous_exp.comp ((continuous_const.mul
      (continuous_ofReal.comp continuous_fst)).sub
      ((continuous_ofReal.comp continuous_snd).div_const 2))
  have h2 := (hcont.tendsto _).comp (hmean.prodMk_nhds hvar)
  have hv : value a V q w b φ τ = charGaussian
      (∫ z, a.forceMean q w b τ (V τ) 0 z * φ z) (greenCov (a.exterior τ) φ φ) := if_pos h
  rw [hv]
  refine h2.congr' ?_
  filter_upwards [hiff] with n hn
  exact (if_pos (hn.2 h)).symm

/-- A quantity known at each fixed time and right continuous along paths is known
at a stopping time. -/
theorem stopped_version {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (hrc : F.IsRightContinuous) {T : Ω → ℝ≥0∞}
    (hT : IsStoppingTime F T) (hfin : ∀ᵐ x ∂Q, T x < ⊤) (H : ℝ≥0 → Ω → ℂ)
    (hZ : ∀ s, ∃ Z : Ω → ℂ, Measurable[F s] Z ∧ ∀ᵐ x ∂Q, Z x = H s x)
    (hlim : ∀ᵐ x ∂Q, ∀ s : ℕ → ℝ≥0, (∀ᶠ n in atTop, (T x).toNNReal ≤ s n) →
      Tendsto s atTop (𝓝 (T x).toNNReal) →
      Tendsto (fun n => H (s n) x) atTop (𝓝 (H (T x).toNNReal x))) :
    ∃ g : Ω → ℂ, Measurable[hT.measurableSpace] g ∧ ∀ᵐ x ∂Q, g x = H (T x).toNNReal x := by
  choose Z hZm hZe using hZ
  let d : ℕ → ℕ → ℝ≥0 := fun k j => ((j : ℝ≥0)+1)/2^k
  let idx : ℕ → Ω → ℕ := fun k x => ⌊(T x).toNNReal * 2^k⌋₊
  let Hk : ℕ → Ω → ℂ := fun k x => if T x < ⊤ then Z (d k (idx k x)) x else 0
  have h2 : ∀ k : ℕ, (0 : ℝ≥0) < 2^k := fun k => by positivity
  have hidx (k j : ℕ) (x : Ω) : idx k x = j ↔
      (j : ℝ≥0)/2^k ≤ (T x).toNNReal ∧ (T x).toNNReal < d k j := by
    simp only [idx, d]
    rw [Nat.floor_eq_iff zero_le, div_le_iff₀ (h2 k), lt_div_iff₀ (h2 k)]
  have hmeas : ∀ (t t' : ℝ≥0) (k : ℕ), t + (2^k)⁻¹ ≤ t' →
      Measurable[F t'] fun x => if T x ≤ (t : ℝ≥0∞) then Hk k x else 0 := by
    intro t t' k hk B hB
    have htt' : t ≤ t' := le_self_add.trans hk
    have hset : MeasurableSet[F t'] {x | T x ≤ (t : ℝ≥0∞)} :=
      F.mono htt' _ (hT.measurableSet_le t)
    have heq : (fun x => if T x ≤ (t : ℝ≥0∞) then Hk k x else 0) ⁻¹' B =
        (⋃ j : ℕ, ({x | T x ≤ (t : ℝ≥0∞)} ∩ {x | idx k x = j}) ∩ Z (d k j) ⁻¹' B) ∪
          ({x | T x ≤ (t : ℝ≥0∞)}ᶜ ∩ {_x | (0 : ℂ) ∈ B}) := by
      ext x
      by_cases h : T x ≤ (t : ℝ≥0∞)
      · have hx : T x < ⊤ := h.trans_lt ENNReal.coe_lt_top
        simp [Hk, h, hx]
      · simp [h]
    rw [heq]
    refine MeasurableSet.union (MeasurableSet.iUnion fun j => ?_)
      (hset.compl.inter (MeasurableSet.const _))
    by_cases hj : (j : ℝ≥0) ≤ t * 2^k
    swap
    · have he : {x | T x ≤ (t : ℝ≥0∞)} ∩ {x | idx k x = j} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hj ?_
        have h1 := ((hidx k j x).1 hx.2).1
        have h3 : (T x).toNNReal ≤ t :=
          (ENNReal.toNNReal_mono ENNReal.coe_ne_top hx.1).trans_eq (ENNReal.toNNReal_coe t)
        rw [div_le_iff₀ (h2 k)] at h1
        exact h1.trans (mul_le_mul_left h3 _)
      rw [he, empty_inter]
      exact @MeasurableSet.empty _ (F t')
    have hdj : d k j ≤ t' := by
      refine le_trans ?_ hk
      simp only [d]
      rw [div_le_iff₀ (h2 k), add_mul, inv_mul_cancel₀ (h2 k).ne']
      exact add_le_add_left hj 1
    have hlt (c : ℝ≥0) (hc : c ≤ t') : MeasurableSet[F t'] {x | T x < (c : ℝ≥0∞)} :=
      F.mono hc _ (hT.measurableSet_lt c)
    have he : {x | T x ≤ (t : ℝ≥0∞)} ∩ {x | idx k x = j} =
        {x | T x ≤ (t : ℝ≥0∞)} ∩ ({x | T x < (d k j : ℝ≥0∞)} \
          {x | T x < (((j : ℝ≥0)/2^k : ℝ≥0) : ℝ≥0∞)}) := by
      ext x
      refine and_congr_right fun h => ?_
      have hx : T x ≠ ⊤ := (h.trans_lt ENNReal.coe_lt_top).ne
      have hc : (((T x).toNNReal : ℝ≥0) : ℝ≥0∞) = T x := ENNReal.coe_toNNReal hx
      change idx k x = j ↔ T x < (d k j : ℝ≥0∞) ∧ ¬T x < (((j : ℝ≥0)/2^k : ℝ≥0) : ℝ≥0∞)
      rw [hidx, ←hc, ENNReal.coe_lt_coe, ENNReal.coe_lt_coe, not_lt, and_comm, ENNReal.toNNReal_coe]
    rw [he]
    have hle : (j : ℝ≥0)/2^k ≤ t' := by
      refine le_trans ?_ hdj
      simp only [d]
      gcongr
      exact le_self_add
    exact (hset.inter ((hlt _ hdj).diff (hlt _ hle))).inter (F.mono hdj _ (hZm _ hB))
  refine ⟨fun x => limUnder atTop fun k => Hk k x, ?_, ?_⟩
  · have hstop : ∀ t : ℝ≥0,
        Measurable[F t] fun x => if T x ≤ (t : ℝ≥0∞) then limUnder atTop (fun k => Hk k x) else 0 := by
      intro t
      have hlater : ∀ t' > t,
          Measurable[F t'] fun x => if T x ≤ (t : ℝ≥0∞) then limUnder atTop (fun k => Hk k x) else 0 := by
        intro t' ht'
        obtain ⟨K, hK⟩ : ∃ K : ℕ, ((2 : ℝ≥0)^K)⁻¹ < t' - t := by
          have h0 : Tendsto (fun K : ℕ => ((2 : ℝ≥0)⁻¹)^K) atTop (𝓝 0) :=
            NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_two)
          obtain ⟨K, hK⟩ := (h0.eventually (Iio_mem_nhds (tsub_pos_of_lt ht'))).exists
          exact ⟨K, by rwa [←inv_pow]⟩
        have hk : ∀ k, t + ((2 : ℝ≥0)^(k+K))⁻¹ ≤ t' := by
          intro k
          have h1 : ((2 : ℝ≥0)^(k+K))⁻¹ ≤ ((2 : ℝ≥0)^K)⁻¹ :=
            inv_anti₀ (h2 K) (pow_le_pow_right₀ one_le_two (Nat.le_add_left K k))
          have h3 := (lt_tsub_iff_left.1 hK).le
          exact (add_le_add_right h1 t).trans h3
        have heq : (fun x => if T x ≤ (t : ℝ≥0∞) then limUnder atTop (fun k => Hk k x) else 0) =
            fun x => limUnder atTop fun k => if T x ≤ (t : ℝ≥0∞) then Hk (k+K) x else 0 := by
          funext x
          have hshift (f : ℕ → ℂ) : limUnder atTop (fun k => f (k+K)) = limUnder atTop f := by
            unfold limUnder
            rw [show (fun k => f (k+K)) = f ∘ (fun k => k+K) from rfl, ←Filter.map_map,
              map_add_atTop_eq_nat]
          split_ifs with h
          · exact (hshift fun k => Hk k x).symm
          · exact (tendsto_const_nhds.limUnder_eq).symm
        rw [heq]
        letI : MeasurableSpace Ω := F t'
        exact (StronglyMeasurable.limUnder (l := atTop) fun k =>
          (hmeas t t' (k+K) (hk k)).stronglyMeasurable).measurable
      intro B hB
      have hplus : MeasurableSet[F.rightCont t]
          ((fun x => if T x ≤ (t : ℝ≥0∞) then limUnder atTop (fun k => Hk k x) else 0) ⁻¹' B) := by
        rw [Filtration.rightCont_eq]
        simp only [MeasurableSpace.measurableSet_iInf]
        intro t' ht'
        exact hlater t' ht' hB
      haveI := hrc
      exact Filtration.IsRightContinuous.measurableSet hplus
    intro B hB
    have hall : ∀ t : ℝ≥0, MeasurableSet[F t]
        ((fun x => limUnder atTop fun k => Hk k x) ⁻¹' B ∩ {x | T x ≤ (t : ℝ≥0∞)}) := by
      intro t
      have heq : (fun x => limUnder atTop fun k => Hk k x) ⁻¹' B ∩ {x | T x ≤ (t : ℝ≥0∞)} =
          (fun x => if T x ≤ (t : ℝ≥0∞) then limUnder atTop (fun k => Hk k x) else 0) ⁻¹' B ∩
            {x | T x ≤ (t : ℝ≥0∞)} := by
        ext x
        refine and_congr_left fun h => ?_
        change T x ≤ (t : ℝ≥0∞) at h
        simp only [mem_preimage, if_pos h]
      rw [heq]
      exact (hstop t hB).inter (hT.measurableSet_le t)
    refine (hT.measurableSet _).2 ⟨?_, hall⟩
    have hun : (fun x => limUnder atTop fun k => Hk k x) ⁻¹' B =
        (⋃ n : ℕ, (fun x => limUnder atTop fun k => Hk k x) ⁻¹' B ∩
            {x | T x ≤ ((n : ℝ≥0) : ℝ≥0∞)}) ∪
          ({x | T x = ⊤} ∩ {_x | limUnder atTop (fun _ : ℕ => (0 : ℂ)) ∈ B}) := by
      ext x
      by_cases hx : T x = ⊤
      · have h1 : (fun k => Hk k x) = fun _ => (0 : ℂ) := by
          funext k
          simp [Hk, hx]
        simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq, h1, hx, true_and]
        constructor
        · exact Or.inr
        · rintro (⟨i, hb, _⟩ | hb) <;> exact hb
      · obtain ⟨n, hn⟩ := exists_nat_ge (T x).toNNReal
        have h : T x ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
          rw [←ENNReal.coe_toNNReal hx]
          exact ENNReal.coe_le_coe.2 hn
        constructor
        · intro hb
          exact Or.inl (mem_iUnion.2 ⟨n, hb, h⟩)
        · rintro (hb | hb)
          · obtain ⟨m, hm⟩ := mem_iUnion.1 hb
            exact hm.1
          · exact absurd hb.1 hx
    rw [hun]
    have hle : ∀ t : ℝ≥0, F t ≤ ⨆ t, F t := fun t => le_iSup (fun t => F t) t
    refine MeasurableSet.union (MeasurableSet.iUnion fun n => hle _ _ (hall _))
      (MeasurableSet.inter ?_ (MeasurableSet.const _))
    have htop : {x | T x = ⊤} = (⋃ n : ℕ, {x | T x ≤ ((n : ℝ≥0) : ℝ≥0∞)})ᶜ := by
      ext x
      simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro hx n h
        rw [hx, top_le_iff] at h
        exact ENNReal.coe_ne_top h
      · intro h
        by_contra hx
        obtain ⟨n, hn⟩ := exists_nat_ge (T x).toNNReal
        refine h n ?_
        rw [←ENNReal.coe_toNNReal hx]
        exact ENNReal.coe_le_coe.2 hn
    rw [htop]
    exact (MeasurableSet.iUnion fun n => hle _ _ (hT.measurableSet_le _)).compl
  · have hall : ∀ᵐ x ∂Q, ∀ k j : ℕ, Z (d k j) x = H (d k j) x :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun j => hZe (d k j)
    filter_upwards [hfin, hlim, hall] with x hx hl ha
    have heq : (fun k => Hk k x) = fun k => H (d k (idx k x)) x := by
      funext k
      simp only [Hk, if_pos hx, ha]
    have hge : ∀ k, (T x).toNNReal ≤ d k (idx k x) := fun k => ((hidx k _ x).1 rfl).2.le
    have hup : ∀ k, d k (idx k x) ≤ (T x).toNNReal + ((2 : ℝ≥0)⁻¹)^k := by
      intro k
      have h1 := ((hidx k _ x).1 rfl).1
      have h3 : d k (idx k x) = (idx k x : ℝ≥0)/2^k + ((2 : ℝ≥0)⁻¹)^k := by
        simp only [d]
        rw [add_div, one_div, inv_pow]
      rw [h3]
      exact add_le_add_left h1 _
    have ht : Tendsto (fun k => d k (idx k x)) atTop (𝓝 (T x).toNNReal) := by
      have h0 : Tendsto (fun K : ℕ => ((2 : ℝ≥0)⁻¹)^K) atTop (𝓝 0) :=
        NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_two)
      have h1 := (tendsto_const_nhds (x := (T x).toNNReal)).add h0
      rw [add_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 hge hup
    rw [heq]
    exact (hl _ (Eventually.of_forall hge) ht).limUnder_eq

theorem known_inter {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    {A B : Set Ω} (hA : Known Q G A) (hB : Known Q G B) : Known Q G (A ∩ B) := by
  obtain ⟨A', hA', ha⟩ := hA
  obtain ⟨B', hB', hb⟩ := hB
  refine ⟨A' ∩ B', @MeasurableSet.inter _ G _ _ hA' hB', ?_⟩
  filter_upwards [ha, hb] with x h1 h2
  exact and_congr h1 h2

theorem known_iInter {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    {ι : Type} [Countable ι] {A : ι → Set Ω} (hA : ∀ i, Known Q G (A i)) :
    Known Q G (⋂ i, A i) := by
  choose B hB hb using hA
  refine ⟨⋂ i, B i, @MeasurableSet.iInter _ _ G _ _ hB, ?_⟩
  filter_upwards [ae_all_iff.2 hb] with x hx
  simp only [mem_iInter]
  exact forall_congr' hx

/-- Integrals over sets whose membership eventually stabilizes converge. -/
theorem tendsto_setIntegral_of_eventually {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    {D : ℕ → Set Ω} {E : Set Ω} (hD : ∀ n, MeasurableSet (D n)) (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂Q, ∀ᶠ n in atTop, (x ∈ D n ↔ x ∈ E)) {f : Ω → ℂ} (hf : Integrable f Q) :
    Tendsto (fun n => ∫ x in D n, f x ∂Q) atTop (𝓝 (∫ x in E, f x ∂Q)) := by
  simp only [←integral_indicator (hD _), ←integral_indicator hE]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => hf.aestronglyMeasurable.indicator (hD n)) hf.norm
    (fun n => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) ?_
  filter_upwards [h] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx] with n hn
  by_cases hxE : x ∈ E
  · rw [indicator_of_mem hxE, indicator_of_mem (hn.2 hxE)]
  · rw [indicator_of_notMem hxE, indicator_of_notMem (mt hn.1 hxE)]

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem limitTests {p : Seed} {Q : Measure Ω} {d : ℝ} {c : Ω → Curve} {Y : Ω → HField}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {W : Ω → ℝ≥0 → ℝ}
    (hc : Clock Q p d c Y F X W) (hm : Mesh Q p d Y F X W) :
    Optional Q p d Y F X W := by
  obtain ⟨hGFF, hrc, hA, hae⟩ := hc
  haveI : IsProbabilityMeasure Q := hGFF.1
  have hY : Measurable Y := hGFF.2.1
  intro T hT hfin
  obtain ⟨R, E, G, hpath, hlevel⟩ := hm T hT hfin
  have hle : hT.measurableSpace ≤ mΩ := hT.measurableSpace_le
  have hgood : ∀ᵐ x ∂Q, (X x).valid ∧ Function.Injective (X x).η ∧ (X x).driven (W x) :=
    hae.mono fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hmarks : ∀ s : Side, ∀ i : Fin ((coneWord p d).atSide s).length,
      0 ≤ s.sign*(((coneWord p d).atSide s).get i).1 := by
    intro s i
    have h : ∀ e ∈ (coneWord p d).atSide s, e.1 = 0 := by
      cases s <;> simp [coneWord, Word.adjacent, Word.atSide, Side.select]
    rw [h _ (List.get_mem _ _), mul_zero]
  have hmesh : ∀ᵐ x ∂Q, (∀ᶠ n in atTop, x ∈ E n) ∧ (∀ᶠ n in atTop, (T x).toNNReal ≤ R n x) ∧
      Tendsto (fun n => R n x) atTop (𝓝 (T x).toNNReal) :=
    hpath.mono fun x h => ⟨h.1.mono fun n hn => hn.1, h.1.mono fun n hn => hn.2.le, h.2⟩
  -- survival at the stopping time is known
  have hsurv : ∀ φ : HTest, Known Q hT.measurableSpace
      {x | tsupport (φ : ℂ → ℝ) ⊆ (X x).exterior (T x).toNNReal} := by
    intro φ
    let H : ℝ≥0 → Ω → ℂ := fun s x =>
      if tsupport (φ : ℂ → ℝ) ⊆ (X x).exterior s then 1 else 0
    have hZ : ∀ s, ∃ Z : Ω → ℂ, Measurable[F s] Z ∧ ∀ᵐ x ∂Q, Z x = H s x := by
      intro s
      obtain ⟨B, hB, hBe⟩ := known_compact_survival (hgood.mono fun x h => h.1) hA s
        φ.hasCompactSupport
      refine ⟨B.indicator fun _ => 1, ?_, hBe.mono fun x hx => ?_⟩
      · letI : MeasurableSpace Ω := F s
        exact measurable_const.indicator hB
      · by_cases h : tsupport (φ : ℂ → ℝ) ⊆ (X x).exterior s
        · simp only [H, if_pos h]
          rw [indicator_of_mem (show x ∈ B from hx.1 h)]
        · simp only [H, if_neg h]
          rw [indicator_of_notMem (show x ∉ B from fun hb => h (hx.2 hb))]
    obtain ⟨g, hg, hge⟩ := stopped_version hrc hT hfin H hZ (by
      filter_upwards [hgood] with x hx s hs hl
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(value_limit hx.1 hx.2.2 p.q (coneWord p d) hmarks (-lam p.q+d) φ hs hl).1]
        with n hn
      simp only [H, hn])
    refine ⟨g ⁻¹' {1}, hg (measurableSet_singleton _), ?_⟩
    filter_upwards [hge] with x hx
    change _ ↔ g x = 1
    rw [hx]
    simp only [H, mem_setOf_eq]
    split_ifs with h
    · exact iff_of_true h rfl
    · exact iff_of_false h zero_ne_one
  unfold Tests
  intro A
  have hAx : ∀ x, A x = (X x).exterior (T x).toNNReal := fun x => if_pos (mem_univ x)
  refine ⟨hle, ?_, fun φ => ?_⟩
  · -- the whole projected field
    intro n v hv u J Z
    letI : MeasurableSpace Ω := mΩ
    have hZm : Measurable Z := by
      have h1 : Measurable fun x => ∑ i, u i * coefficients v (coneHeights p d).mean (Y x) i :=
        Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp
          ((N4_1.measurable_coefficients v _).comp hY)).const_mul _
      exact Complex.measurable_exp.comp ((measurable_ofReal.comp h1).mul_const _)
    have hZn : ∀ x, ‖Z x‖ ≤ 1 := fun x => by
      simp only [Z, cis, norm_exp_ofReal_mul_I, le_refl]
    have hZi : Integrable Z Q :=
      Integrable.of_bound hZm.aestronglyMeasurable 1 (ae_of_all _ hZn)
    set c₀ := charGaussian 0 (∑ i, (u i)^2)
    have hR : observed (remainder v (coneHeights p d).mean ∘ Y) ≤ mΩ :=
      ((N4_1.measurable_remainder v _).comp hY).comap_le
    have hJ : J ≤ mΩ := sup_le hle hR
    have hS := known_iInter (fun i => hsurv (v i))
    obtain ⟨S, hSm, hSe⟩ := hS
    let g := S.indicator fun x => Z x - c₀
    have hdiff : Integrable (fun x => Z x - c₀) Q := hZi.sub (integrable_const _)
    have hgi : Integrable g Q := hdiff.indicator (hle _ hSm)
    have hpi : ∀ (B M : Set Ω), MeasurableSet[hT.measurableSpace] B →
        MeasurableSet[observed (remainder v (coneHeights p d).mean ∘ Y)] M →
        ∫ x in B ∩ M, g x ∂Q = 0 := by
      intro B M hB hM
      have hlev : ∀ k, ∃ D : Set Ω, MeasurableSet[G k] D ∧
          (∀ᵐ x ∂Q, x ∈ D ↔ (x ∈ E k ∩ B ∧ ∀ i, tsupport (v i : ℂ → ℝ) ⊆
            if x ∈ E k then (X x).exterior (R k x) else ∅)) ∧
          ∫ x in D ∩ M, (Z x - c₀) ∂Q = 0 := by
        intro k
        obtain ⟨hK, hTk⟩ := hlevel k
        obtain ⟨hGk, hPk, hφk⟩ := hTk
        have h1 := known_inter (hK B hB) (known_iInter fun i => (hφk (v i)).1)
        obtain ⟨D, hD, hDe⟩ := h1
        have hDe' : ∀ᵐ x ∂Q, x ∈ D ↔ (x ∈ E k ∩ B ∧ ∀ i, tsupport (v i : ℂ → ℝ) ⊆
            if x ∈ E k then (X x).exterior (R k x) else ∅) := by
          filter_upwards [hDe] with x hx
          rw [←hx]
          simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
        refine ⟨D, hD, hDe', ?_⟩
        have hJk : G k ⊔ observed (remainder v (coneHeights p d).mean ∘ Y) ≤ mΩ :=
          sup_le hGk hR
        have hDM : MeasurableSet[G k ⊔ observed (remainder v (coneHeights p d).mean ∘ Y)]
            (D ∩ M) :=
          @MeasurableSet.inter _ (G k ⊔ observed (remainder v (coneHeights p d).mean ∘ Y)) _ _
            (le_sup_left (a := G k) _ hD)
            (le_sup_right (b := observed (remainder v (coneHeights p d).mean ∘ Y)) _ hM)
        have hPT := hPk n v hv u
        have hrest : ∫ x in D ∩ M, Z x ∂Q = ∫ x in D ∩ M, c₀ ∂Q := by
          rw [←setIntegral_condExp hJk hZi hDM]
          refine setIntegral_congr_ae (hJk _ hDM) ?_
          filter_upwards [hPT, hDe'] with x hx hx' hxD
          exact hx (hx'.1 hxD.1).2
        rw [integral_sub hZi.integrableOn (integrable_const _).integrableOn, hrest, sub_self]
      choose D hDm hDe hD0 using hlev
      have hDm' : ∀ k, MeasurableSet (D k) := fun k => (hlevel k).2.1 _ (hDm k)
      have hBm : MeasurableSet B := hle _ hB
      have hMm : MeasurableSet M := hR _ hM
      have hlim : Tendsto (fun k => ∫ x in D k ∩ M, (Z x - c₀) ∂Q) atTop
          (𝓝 (∫ x in (S ∩ B) ∩ M, (Z x - c₀) ∂Q)) := by
        refine tendsto_setIntegral_of_eventually (fun k => (hDm' k).inter hMm)
          (((hle _ hSm).inter hBm).inter hMm) ?_ hdiff
        have hiff : ∀ᵐ x ∂Q, ∀ᶠ k in atTop, ∀ i,
            (tsupport (v i : ℂ → ℝ) ⊆ (X x).exterior (R k x) ↔
              tsupport (v i : ℂ → ℝ) ⊆ (X x).exterior (T x).toNNReal) := by
          filter_upwards [hgood, hmesh] with x hx hx'
          exact eventually_all.2 fun i => (value_limit hx.1 hx.2.2 p.q (coneWord p d) hmarks
            (-lam p.q+d) (v i) hx'.2.1 hx'.2.2).1
        filter_upwards [ae_all_iff.2 hDe, hmesh, hiff, hSe] with x hx hx' hxi hxS
        filter_upwards [hx'.1, hxi] with k hk hki
        have hS' : x ∈ S ↔ ∀ i, tsupport (v i : ℂ → ℝ) ⊆ (X x).exterior (T x).toNNReal := by
          rw [←hxS]
          simp only [mem_iInter, mem_setOf_eq]
        refine and_congr_left fun _ => ?_
        rw [hx k, mem_inter_iff x S, hS', if_pos hk, and_comm (a := x ∈ E k ∩ B)]
        exact and_congr (forall_congr' hki) (and_iff_right hk)
      have h0 := tendsto_nhds_unique hlim (by simp only [hD0]; exact tendsto_const_nhds)
      rw [show g = S.indicator fun x => Z x - c₀ from rfl, setIntegral_indicator (hle _ hSm)]
      rw [show B ∩ M ∩ S = (S ∩ B) ∩ M by
        ext x
        simp only [mem_inter_iff]
        tauto]
      exact h0
    have hzero : ∀ B, MeasurableSet[J] B → ∫ x in B, g x ∂Q = 0 := by
      let C : Set (Set Ω) := {s | ∃ B M, MeasurableSet[hT.measurableSpace] B ∧
        MeasurableSet[observed (remainder v (coneHeights p d).mean ∘ Y)] M ∧ s = B ∩ M}
      have hgen : J = MeasurableSpace.generateFrom C := by
        refine le_antisymm (sup_le (fun s hs => ?_) (fun s hs => ?_))
          (MeasurableSpace.generateFrom_le ?_)
        · exact MeasurableSpace.measurableSet_generateFrom
            ⟨s, univ, hs, @MeasurableSet.univ _ (observed (remainder v (coneHeights p d).mean ∘ Y)),
              (inter_univ s).symm⟩
        · exact MeasurableSpace.measurableSet_generateFrom
            ⟨univ, s, @MeasurableSet.univ _ hT.measurableSpace, hs, (univ_inter s).symm⟩
        · rintro s ⟨B, M, hB, hM, rfl⟩
          exact @MeasurableSet.inter _ J _ _ (le_sup_left (a := hT.measurableSpace) _ hB)
            (le_sup_right (b := observed (remainder v (coneHeights p d).mean ∘ Y)) _ hM)
      have hC : IsPiSystem C := by
        rintro s ⟨B, M, hB, hM, rfl⟩ t ⟨B', M', hB', hM', rfl⟩ _
        exact ⟨B ∩ B', M ∩ M', @MeasurableSet.inter _ hT.measurableSpace _ _ hB hB',
          @MeasurableSet.inter _ (observed (remainder v (coneHeights p d).mean ∘ Y)) _ _ hM hM',
          inter_inter_inter_comm _ _ _ _⟩
      have huniv : ∫ x, g x ∂Q = 0 := by
        have h := hpi univ univ (@MeasurableSet.univ _ hT.measurableSpace)
          (@MeasurableSet.univ _ (observed (remainder v (coneHeights p d).mean ∘ Y)))
        rwa [univ_inter, setIntegral_univ] at h
      intro B hB
      induction B, hB using MeasurableSpace.induction_on_inter (m := J) hgen hC with
      | empty => exact setIntegral_empty
      | basic t ht =>
        obtain ⟨B, M, hB, hM, rfl⟩ := ht
        exact hpi B M hB hM
      | compl t ht ih =>
        rw [setIntegral_compl (hJ _ ht) hgi, huniv, ih, sub_zero]
      | iUnion f hd hf ih =>
        rw [integral_iUnion (fun i => hJ _ (hf i)) hd hgi.integrableOn]
        simp only [ih, tsum_zero]
    have h0 : (fun _ => (0 : ℂ)) =ᵐ[Q] Q[g|J] :=
      ae_eq_condExp_of_forall_setIntegral_eq hJ hgi (fun s _ _ => integrableOn_zero)
        (fun s hs _ => by rw [integral_zero, hzero s hs])
        aestronglyMeasurable_const
    have hSJ : MeasurableSet[J] S := le_sup_left (a := hT.measurableSpace) _ hSm
    have h1 : Q[g|J] =ᵐ[Q] S.indicator (Q[fun x => Z x - c₀|J]) := condExp_indicator hdiff hSJ
    have h2 : Q[fun x => Z x - c₀|J] =ᵐ[Q] Q[Z|J] - Q[fun _ => c₀|J] :=
      condExp_sub hZi (integrable_const _) J
    rw [condExp_const hJ] at h2
    filter_upwards [h0, h1, h2, hSe] with x hx0 hx1 hx2 hxS hsupp
    have hxm : x ∈ S := by
      refine hxS.1 (mem_iInter.2 fun i => ?_)
      have h := hsupp i
      rwa [hAx] at h
    rw [hx1, indicator_of_mem hxm, hx2, Pi.sub_apply] at hx0
    exact sub_eq_zero.1 hx0.symm
  · -- one test
    have hset : {x | tsupport (φ : ℂ → ℝ) ⊆ A x} =
        {x | tsupport (φ : ℂ → ℝ) ⊆ (X x).exterior (T x).toNNReal} := by
      ext x
      rw [mem_setOf_eq, hAx]
      rfl
    refine ⟨hset ▸ hsurv φ, ?_⟩
    let f : Ω → ℂ := fun x => cis (Y x φ)
    have hfm : Measurable f := Complex.measurable_exp.comp
      ((measurable_ofReal.comp ((N25_2.measurable_eval φ).comp hY)).mul_const _)
    have hfn : ∀ x, ‖f x‖ ≤ 1 := fun x => by
      simp only [f, cis, norm_exp_ofReal_mul_I, le_refl]
    have hfi : Integrable f Q :=
      Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hfn)
    let V : ℝ≥0 → Ω → ℂ := fun s x =>
      value (X x) (W x) p.q (coneWord p d) (-lam p.q+d) φ s
    obtain ⟨h, hh, hhe⟩ := stopped_version hrc hT hfin V
      (fun s => known_value (Q := Q) hgood hA p.q (coneWord p d) hmarks (-lam p.q+d) φ s) (by
      filter_upwards [hgood, hmesh] with x hx _ s hs hl
      exact (value_limit hx.1 hx.2.2 p.q (coneWord p d) hmarks (-lam p.q+d) φ hs hl).2)
    obtain ⟨S, hSm, hSe⟩ := hsurv φ
    have hVn : ∀ᵐ x ∂Q, ∀ s, ‖V s x‖ ≤ 1 := hgood.mono fun x hx s =>
      norm_value_le hx.1 _ _ _ _ _ _
    have hhm : Measurable h := hh.mono hle le_rfl
    have hhn : ∀ᵐ x ∂Q, ‖h x‖ ≤ 1 := by
      filter_upwards [hhe, hVn] with x hx hx'
      rw [hx]
      exact hx' _
    have hhi : Integrable h Q := Integrable.of_bound hhm.aestronglyMeasurable 1 hhn
    have hint : ∀ B : Set Ω, MeasurableSet[hT.measurableSpace] B →
        ∫ x in S ∩ B, h x ∂Q = ∫ x in S ∩ B, f x ∂Q := by
      intro B hB
      have hlev : ∀ k, ∃ D : Set Ω, MeasurableSet[G k] D ∧
          (∀ᵐ x ∂Q, x ∈ D ↔ (x ∈ E k ∩ B ∧ tsupport (φ : ℂ → ℝ) ⊆
            if x ∈ E k then (X x).exterior (R k x) else ∅)) ∧
          ∫ x in D, f x ∂Q = ∫ x in D, V (R k x) x ∂Q ∧
          (∀ᵐ x ∂Q, x ∈ D → V (R k x) x = (Q[f|G k]) x) := by
        intro k
        obtain ⟨hK, hTk⟩ := hlevel k
        obtain ⟨hGk, _, hφk⟩ := hTk
        obtain ⟨D, hD, hDe⟩ := known_inter (hK B hB) (hφk φ).1
        have hDe' : ∀ᵐ x ∂Q, x ∈ D ↔ (x ∈ E k ∩ B ∧ tsupport (φ : ℂ → ℝ) ⊆
            if x ∈ E k then (X x).exterior (R k x) else ∅) := by
          filter_upwards [hDe] with x hx
          rw [←hx]
          rfl
        have hval : ∀ᵐ x ∂Q, x ∈ D → V (R k x) x = (Q[f|G k]) x := by
          filter_upwards [hDe', (hφk φ).2] with x hx hx' hxD
          obtain ⟨⟨hxE, _⟩, hsupp⟩ := hx.1 hxD
          have h1 := hx' hsupp
          simp only [if_pos hxE] at h1 hsupp
          simp only [V, value, if_pos hsupp]
          exact h1.symm
        refine ⟨D, hD, hDe', ?_, hval⟩
        rw [←setIntegral_condExp hGk hfi hD]
        refine setIntegral_congr_ae (hGk _ hD) ?_
        filter_upwards [hval] with x hx hxD
        exact (hx hxD).symm
      choose D hDm hDe hDi hDv using hlev
      have hDm' : ∀ k, MeasurableSet (D k) := fun k => (hlevel k).2.1 _ (hDm k)
      have hSB : MeasurableSet (S ∩ B) := (hle _ hSm).inter (hle _ hB)
      have hev : ∀ᵐ x ∂Q, ∀ᶠ k in atTop, (x ∈ D k ↔ x ∈ S ∩ B) := by
        filter_upwards [ae_all_iff.2 hDe, hmesh, hgood, hSe] with x hx hx' hxg hxS
        have hiff := (value_limit hxg.1 hxg.2.2 p.q (coneWord p d) hmarks (-lam p.q+d) φ
          hx'.2.1 hx'.2.2).1
        filter_upwards [hx'.1, hiff] with k hk hki
        rw [hx k, mem_inter_iff x S, ←hxS, if_pos hk, mem_inter_iff x (E k), hki,
          and_iff_right hk, and_comm]
      have h1 := tendsto_setIntegral_of_eventually (Q := Q) hDm' hSB hev hfi
      have h2 : Tendsto (fun k => ∫ x in D k, V (R k x) x ∂Q) atTop
          (𝓝 (∫ x in S ∩ B, h x ∂Q)) := by
        simp only [←integral_indicator (hDm' _), ←integral_indicator hSB]
        refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
          (integrable_const _) (fun k => ?_) ?_
        · refine ((stronglyMeasurable_condExp (μ := Q) (m := G k) (f := f)).mono (hlevel k).2.1).aestronglyMeasurable.indicator
            (hDm' k) |>.congr ?_
          filter_upwards [hDv k] with x hx
          by_cases hxD : x ∈ D k
          · rw [indicator_of_mem hxD, indicator_of_mem hxD, hx hxD]
          · rw [indicator_of_notMem hxD, indicator_of_notMem hxD]
        · filter_upwards [hVn] with x hx
          exact (norm_indicator_le_norm_self _ _).trans (hx _)
        · filter_upwards [hev, hmesh, hgood, hhe] with x hx hx' hxg hxh
          by_cases hxS : x ∈ S ∩ B
          · rw [indicator_of_mem hxS, hxh]
            refine (value_limit hxg.1 hxg.2.2 p.q (coneWord p d) hmarks (-lam p.q+d) φ
              hx'.2.1 hx'.2.2).2.congr' ?_
            filter_upwards [hx] with k hk
            rw [indicator_of_mem (hk.2 hxS)]
          · rw [indicator_of_notMem hxS]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hx] with k hk
            rw [indicator_of_notMem (mt hk.1 hxS)]
      simp only [←hDi] at h2
      exact tendsto_nhds_unique h2 h1
    have h0 : S.indicator h =ᵐ[Q] Q[S.indicator f|hT.measurableSpace] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hle (hfi.indicator (hle _ hSm))
        (fun s _ _ => (hhi.indicator (hle _ hSm)).integrableOn) (fun s hs _ => ?_)
        (hh.stronglyMeasurable.indicator hSm).aestronglyMeasurable
      rw [setIntegral_indicator (hle _ hSm), setIntegral_indicator (hle _ hSm), inter_comm s]
      exact hint s hs
    have h1 := condExp_indicator (μ := Q) hfi hSm
    filter_upwards [h0, h1, hhe, hSe] with x hx0 hx1 hxh hxS hsupp
    have hsupp' : tsupport (φ : ℂ → ℝ) ⊆ (X x).exterior (T x).toNNReal := by
      rwa [hAx] at hsupp
    have hxm : x ∈ S := hxS.1 hsupp'
    rw [hx1, indicator_of_mem hxm, indicator_of_mem hxm] at hx0
    change (Q[f|hT.measurableSpace]) x = _
    rw [←hx0, hxh, hAx]
    exact if_pos hsupp'

end IGBlueprint.Lib.N29_8
end
