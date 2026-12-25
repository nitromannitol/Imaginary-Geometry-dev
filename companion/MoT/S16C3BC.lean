import MoT.S16C3BB
import MoT.Sk16Def

/-!
# 16.C3b, part C: the cumulative length of one shore (no probability)

`Shore d s`: the time intervals of the beads on the shore `s`: disjoint, in the order of the labels, and dense. With the lengths of a `ClockChain`
the measure `shoreLen` has a homeomorphism onto `(0,∞)` as cumulative length (`shore_clock`), which reads `bankPos` (`shore_read`, `shore_pinch`).
Text: 22-zip 390 to 415.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3B

variable {γ : ℝ} {d : CutData} {s : Side}

/-- The time intervals of the beads on one shore. -/
structure Shore (d : CutData) (s : Side) : Prop where
  low : ∀ m, (d.out m).isSome → 0 ≤ (d.piece m).a s
  high : ∀ m, (d.out m).isSome → (d.piece m).b s ≤ 1
  cont : ∀ m, (d.out m).isSome → ContinuousOn ((d.piece m).u s) (Ioi 0)
  mono : ∀ m, (d.out m).isSome → StrictMonoOn ((d.piece m).u s) (Ioi 0)
  img : ∀ m, (d.out m).isSome → (d.piece m).u s '' Ioi 0 = Ioo ((d.piece m).a s) ((d.piece m).b s)
  apart : ∀ m m', (d.out m).isSome → (d.out m').isSome → lab d.out m < lab d.out m' → (d.piece m).b s ≤ (d.piece m').a s
  labels : ∀ m m', (d.out m).isSome → (d.out m').isSome → lab d.out m = lab d.out m' → m = m'
  dense : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → ∃ m, (d.out m).isSome ∧ (Ioo α β ∩ Ioo ((d.piece m).a s) ((d.piece m).b s)).Nonempty

namespace Shore

variable (S : Shore d s)
include S

theorem mem {m : ℕ} (hm : (d.out m).isSome) {x : ℝ} (hx : 0 < x) : (d.piece m).u s x ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) :=
  S.img m hm ▸ mem_image_of_mem _ hx

theorem apply {B : Set ℝ} (hB : MeasurableSet B) :
    shoreLen γ d s B = ∑' m, if (d.out m).isSome then bankLen γ (fieldAt d.out m) s ((d.piece m).u s ⁻¹' B ∩ Ioi 0) else 0 := by
  rw [shoreLen, Measure.sum_apply _ hB]
  refine tsum_congr fun m => ?_
  by_cases hm : (d.out m).isSome
  · rw [ite_eq_left hm, ite_eq_left hm]
    have h1 : AEMeasurable ((d.piece m).u s) (bankLen γ (fieldAt d.out m) s) := (S.cont m hm).aemeasurable measurableSet_Ioi
    rw [Measure.map_apply_of_aemeasurable h1 hB]
    have e : bankLen γ (fieldAt d.out m) s = (bankLen γ (fieldAt d.out m) s).restrict (Ioi 0) := by
      rw [bankLen, Measure.restrict_restrict measurableSet_Ioi, inter_self]
    conv_lhs => rw [e]
    exact Measure.restrict_apply' measurableSet_Ioi
  · rw [ite_eq_right hm, ite_eq_right hm]; rfl

omit S in
theorem total (m : ℕ) : bankLen γ (fieldAt d.out m) s (Ioi 0) = bankTotal γ (fieldAt d.out m) s := by
  rw [bankTotal, bankLen, Measure.restrict_apply_self, Measure.restrict_apply_univ]

/-- The length up to a time on the closed interval of the bead `m`. -/
theorem upto {m : ℕ} (hm : (d.out m).isSome) {t : ℝ} (h1 : (d.piece m).a s ≤ t) (h2 : t ≤ (d.piece m).b s) :
    shoreLen γ d s (Iic t) = prefixLen γ d.out s m + bankLen γ (fieldAt d.out m) s ((d.piece m).u s ⁻¹' Iic t ∩ Ioi 0) := by
  rw [S.apply measurableSet_Iic, prefixLen, ← tsum_ite_eq m (fun _ => bankLen γ (fieldAt d.out m) s ((d.piece m).u s ⁻¹' Iic t ∩ Ioi 0)),
    ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases hj : (d.out j).isSome
  swap
  · rw [ite_eq_right hj, ite_eq_right fun h => hj h.1, ite_eq_right (show ¬ j = m from fun h => hj (by rw [h]; exact hm)), add_zero]
  rw [ite_eq_left hj]
  rcases lt_trichotomy (lab d.out j) (lab d.out m) with h | h | h
  · rw [ite_eq_left ⟨hj, h⟩, ite_eq_right (show ¬ j = m from fun e => (h.ne (by rw [e]))), add_zero, ← total]
    congr 1
    refine inter_eq_right.2 fun x hx => ?_
    exact ((S.mem hj hx).2.le.trans (S.apart j m hj hm h)).trans h1
  · obtain rfl := S.labels _ _ hj hm h
    rw [ite_eq_right fun h => lt_irrefl _ h.2, ite_eq_left rfl, zero_add]
  · rw [ite_eq_right fun h' => lt_asymm h h'.2, ite_eq_right (show ¬ j = m from fun e => (h.ne (by rw [e]))), add_zero]
    refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := bankLen γ (fieldAt d.out j) s))
    exact absurd (hx.1 : (d.piece j).u s x ≤ t) (not_le.2 ((h2.trans (S.apart m j hm hj h)).trans_lt (S.mem hj hx.2).1))

theorem read {m : ℕ} (hm : (d.out m).isSome) {x : ℝ} (hx : 0 < x) : shoreLen γ d s (Iic ((d.piece m).u s x)) = bankPos γ d.out s m x := by
  have h1 := S.mem hm hx
  rw [S.upto hm h1.1.le h1.2.le, bankPos_eq]
  congr 2
  ext y
  exact ⟨fun h => ⟨h.2, ((S.mono m hm).le_iff_le h.2 hx).1 h.1⟩, fun h => ⟨((S.mono m hm).le_iff_le h.1 hx).2 h.2, h.1⟩⟩

theorem pinch {m : ℕ} (hm : (d.out m).isSome) : shoreLen γ d s (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
    shoreLen γ d s (Iic ((d.piece m).b s)) = prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s := by
  have h1 := S.mem hm one_pos
  have h2 := (h1.1.trans h1.2).le
  constructor
  · rw [S.upto hm le_rfl h2]
    have e : (d.piece m).u s ⁻¹' Iic ((d.piece m).a s) ∩ Ioi 0 = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd (hx.1 : (d.piece m).u s x ≤ _) (not_le.2 (S.mem hm hx.2).1)
    rw [e, measure_empty, add_zero]
  · rw [S.upto hm h2 le_rfl, ← total]
    congr 2
    exact inter_eq_right.2 fun x hx => (S.mem hm hx).2.le

variable (H : ClockChain γ d.out)
include H

omit H in
theorem carried : shoreLen γ d s (Ioo 0 1)ᶜ = 0 := by
  rw [S.apply measurableSet_Ioo.compl]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  by_cases hm : (d.out m).isSome
  · rw [ite_eq_left hm]
    refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := bankLen γ (fieldAt d.out m) s))
    have h1 := S.mem hm hx.2
    exact hx.1 ⟨(S.low m hm).trans_lt h1.1, h1.2.trans_le (S.high m hm)⟩
  · rw [ite_eq_right hm]

theorem atom (t : ℝ) : shoreLen γ d s {t} = 0 := by
  rw [S.apply (measurableSet_singleton t)]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  by_cases hm : (d.out m).isSome
  · rw [ite_eq_left hm]
    have h1 : ((d.piece m).u s ⁻¹' {t} ∩ Ioi 0).Subsingleton := fun x hx y hy =>
      (S.mono m hm).injOn hx.2 hy.2 ((show _ = t from hx.1).trans (show _ = t from hy.1).symm)
    rcases h1.eq_empty_or_singleton with e | ⟨x, e⟩
    · rw [e, measure_empty]
    · rw [e]; exact (H.bead m s hm).atom x
  · rw [ite_eq_right hm]

theorem finite {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : shoreLen γ d s (Iic t) < ⊤ := by
  obtain ⟨m, hm, v, hv, hv'⟩ := S.dense t 1 ht.1.le ht.2 le_rfl
  rw [← S.img m hm] at hv'
  obtain ⟨x, hx, rfl⟩ := hv'
  refine (measure_mono (Iic_subset_Iic.2 hv.1.le)).trans_lt ?_
  rw [S.read hm hx, bankPos_eq]
  exact ENNReal.add_lt_top.2 ⟨H.pre m s hm, (H.bead m s hm).fin x⟩

theorem pos {α β : ℝ} (h0 : 0 ≤ α) (h : α < β) (h1 : β ≤ 1) : 0 < shoreLen γ d s (Ioo α β) := by
  obtain ⟨m, hm, v, hv, hv'⟩ := S.dense α β h0 h h1
  rw [S.apply measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum m)
  rw [ite_eq_left hm]
  rw [← S.img m hm] at hv'
  obtain ⟨x, hx, rfl⟩ := hv'
  rw [inter_comm]
  exact (H.bead m s hm).pos _ inter_subset_left ((S.cont m hm).isOpen_inter_preimage isOpen_Ioi isOpen_Ioo) ⟨x, hx, hv⟩

theorem whole : shoreLen γ d s (Iio 1) = ⊤ := by
  refine top_le_iff.1 ?_
  rw [← H.tot s, S.apply measurableSet_Iio]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases hm : (d.out m).isSome
  · rw [ite_eq_left hm, ite_eq_left hm, ← total]
    exact measure_mono fun x hx => ⟨(S.mem hm hx).2.trans_le (S.high m hm), hx⟩
  · rw [ite_eq_right hm]; exact zero_le

/-- Up to a time before the end, the cumulative length is a continuous function which starts from `0`. -/
theorem primitive {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ G : ℝ → ℝ, Continuous G ∧ G 0 = 0 ∧ ∀ t ∈ Ioo 0 T, (shoreLen γ d s (Iic t)).toReal = G t := by
  let μ := (shoreLen γ d s).restrict (Iic T)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact S.finite H hT⟩
  have : NullSingletonClass μ := ⟨fun x => measure_mono_null (fun _ h => h) (le_antisymm ((Measure.restrict_apply_le _ _).trans (S.atom H x).le) zero_le)⟩
  refine ⟨fun b => ∫ _ in (0 : ℝ)..b, (1 : ℝ) ∂μ,
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_const) 0, intervalIntegral.integral_same, fun t ht => ?_⟩
  show _ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) ∂μ
  rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  congr 1
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 fun x hx => hx.2.trans ht.2.le]
  refine (measure_mono fun x hx => hx.2).antisymm' ?_
  refine (measure_mono (t := Ioc 0 t ∪ (Ioo 0 1)ᶜ) fun x hx => ?_).trans ((measure_union_le _ _).trans (by rw [S.carried, add_zero]))
  by_cases h : 0 < x
  · exact Or.inl ⟨h, hx⟩
  · exact Or.inr fun h' => h h'.1

theorem clock : LengthClock (shoreLen γ d s) := by
  have hmono : StrictMonoOn (fun t => (shoreLen γ d s (Iic t)).toReal) (Ioo 0 1) := fun x hx y hy hxy => by
    refine (ENNReal.toReal_lt_toReal (S.finite H hx).ne (S.finite H hy).ne).2 ?_
    have h1 : shoreLen γ d s (Iic x) + shoreLen γ d s (Ioo x y) ≤ shoreLen γ d s (Iic y) := by
      rw [← measure_union (s₁ := Iic x) (s₂ := Ioo x y) (Set.disjoint_left.2 fun z hz hz' => not_lt.2 (show z ≤ x from hz) hz'.1) measurableSet_Ioo]
      exact measure_mono (union_subset (Iic_subset_Iic.2 hxy.le) fun z hz => hz.2.le)
    exact (ENNReal.lt_add_right (S.finite H hx).ne (S.pos H hx.1.le hxy hy.2.le).ne').trans_le h1
  have hcont : ContinuousOn (fun t => (shoreLen γ d s (Iic t)).toReal) (Ioo 0 1) := fun t ht => by
    obtain ⟨T, hT, hT'⟩ := exists_between ht.2
    obtain ⟨G, hG, -, h1⟩ := S.primitive H ⟨ht.1.trans hT, hT'⟩
    exact (hG.continuousAt.congr (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 hT) fun x hx => (h1 x hx).symm)).continuousWithinAt
  refine ⟨S.carried, fun t ht => S.finite H ht, hmono, hcont, ?_⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ENNReal.toReal_pos ?_ (S.finite H ht).ne
    exact ((S.pos H le_rfl ht.1 ht.2.le).trans_le (measure_mono fun z hz => hz.2.le)).ne'
  · have hy' : 0 < y := hy
    -- a time with smaller length
    obtain ⟨t₀, ht₀, h0⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, (shoreLen γ d s (Iic t)).toReal < y := by
      obtain ⟨G, hG, hG0, h1⟩ := S.primitive (γ := γ) H (T := 1 / 2) ⟨by norm_num, by norm_num⟩
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t < y := (hG.tendsto 0).mono_left nhdsWithin_le_nhds (Iio_mem_nhds (by rwa [hG0]))
      obtain ⟨t, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
      exact ⟨t, ⟨h4.1, h4.2.trans (by norm_num)⟩, by rw [h1 t h4]; exact h3⟩
    -- a time with larger length
    obtain ⟨t₁, ht₁, h1⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, y < (shoreLen γ d s (Iic t)).toReal := by
      obtain ⟨v, vm, v1, vt⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 by norm_num)
      have e : ⋃ n, Iic (v n) = Iio 1 := by
        ext x
        rw [mem_iUnion]
        constructor
        · rintro ⟨n, hn⟩; exact lt_of_le_of_lt hn (v1 n).2
        · intro hx
          obtain ⟨n, hn⟩ := (vt.eventually (Ioi_mem_nhds (show x < 1 from hx))).exists
          have hn' : x < v n := hn
          exact ⟨n, hn'.le⟩
      have h2 := tendsto_measure_iUnion_atTop (μ := shoreLen γ d s) (s := fun n => Iic (v n)) fun a b hab => Iic_subset_Iic.2 (vm.monotone hab)
      rw [e, S.whole H] at h2
      obtain ⟨n, hn⟩ := (h2.eventually (Ioi_mem_nhds (show ENNReal.ofReal y < ⊤ from ENNReal.ofReal_lt_top))).exists
      exact ⟨v n, v1 n, (ENNReal.ofReal_lt_iff_lt_toReal hy'.le (S.finite H (v1 n)).ne).1 hn⟩
    exact (isPreconnected_Ioo.image _ hcont).ordConnected.out ⟨t₀, ht₀, rfl⟩ ⟨t₁, ht₁, rfl⟩ ⟨h0.le, h1.le⟩

end Shore

theorem slitLengths (S : ∀ s, Shore d s) (H : ClockChain γ d.out) : Sk16.SlitLengths γ d :=
  ⟨fun s => (S s).clock H, fun _ s hm => (S s).pinch hm, fun s _ _ hm hx => (S s).read hm hx⟩

end MoT.S16C3B
