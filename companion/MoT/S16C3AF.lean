import MoT.S13MB

/-!
# Piece 16.C3a, part F: two banks which match at equal positions have the same length on every common time line (no curves)

`image_len`: the position carries the length of a bank to Lebesgue measure. `sum_image`: the same for a chain, whose entries fill disjoint intervals of
positions; if the total length is infinite they fill `(0,∞)` up to a null set (`full`). `seam_times`: if equal positions on two chains have equal times, the two
lengths are the same measure on the times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace MoT.S16C3A

open MoT.Anc MoT.S13M

/-- A strictly increasing continuous position carries the length to Lebesgue measure. -/
theorem image_len {μ : Measure ℝ} {G : ℝ → ℝ} (hc : ContinuousOn G (Ioi 0)) (hm : StrictMonoOn G (Ioi 0))
    (h : ∀ x y : ℝ, 0 < x → x < y → μ (Ioc x y) = ENNReal.ofReal (G y - G x)) {B : Set ℝ} (hB : B ⊆ Ioi 0) :
    volume (G '' B) = μ B := by
  have he : MeasurableEmbedding Real.exp := Real.continuous_exp.measurableEmbedding Real.exp_injective
  have hfc : Continuous fun u => G (Real.exp u) := hc.comp_continuous Real.continuous_exp Real.exp_pos
  have hfm : StrictMono fun u => G (Real.exp u) := fun u v huv => hm (Real.exp_pos u) (Real.exp_pos v) (Real.exp_lt_exp.2 huv)
  have hf : MeasurableEmbedding fun u => G (Real.exp u) := hfc.measurableEmbedding hfm.injective
  have image_Ioc : ∀ {f : ℝ → ℝ}, Continuous f → StrictMono f → ∀ u v, u < v → f '' Ioc u v = Ioc (f u) (f v) := fun {f} h1 h2 u v huv =>
    Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact ⟨h2 hx.1, h2.monotone hx.2⟩) (intermediate_value_Ioc huv.le h1.continuousOn)
  have key : volume.comap (fun u => G (Real.exp u)) = μ.comap Real.exp := by
    have e : ∀ u v : ℝ, u < v → volume.comap (fun u => G (Real.exp u)) (Ioc u v) = ENNReal.ofReal (G (Real.exp v) - G (Real.exp u)) := fun u v huv => by
      rw [hf.comap_apply, image_Ioc hfc hfm u v huv, Real.volume_Ioc]
    refine Measure.ext_of_Ioc' _ _ (fun u v huv => by rw [e u v huv]; exact ENNReal.ofReal_ne_top) fun u v huv => ?_
    rw [e u v huv, he.comap_apply, image_Ioc Real.continuous_exp Real.exp_strictMono u v huv]
    exact (h _ _ (Real.exp_pos u) (Real.exp_lt_exp.2 huv)).symm
  have hs : Real.exp '' (Real.exp ⁻¹' B) = B := image_preimage_eq_of_subset fun x hx => ⟨Real.log x, Real.exp_log (hB hx)⟩
  have h1 := congrArg (fun ν : Measure ℝ => ν (Real.exp ⁻¹' B)) key
  simp only [hf.comap_apply, he.comap_apply, hs] at h1
  rw [← h1]
  conv_lhs => rw [← hs, ← image_comp]
  rfl

variable {γ : ℝ} {e : RawChain HField} {s : Side} {m m' : ℕ} {T : ℕ → ℝ → ℝ}

/-- The position as a real number. -/
def posR (γ : ℝ) (e : RawChain HField) (s : Side) (m : ℕ) (x : ℝ) : ℝ := (bankPos γ e s m x).toReal

/-- What is used of a chain: diffuse lengths with full support, finite positions, different labels, infinite total length. -/
structure Line (γ : ℝ) (e : RawChain HField) (s : Side) : Prop where
  diff : Full γ e s
  fin : FinPos γ e s
  labels : ∀ m m', (e m).isSome → (e m').isSome → lab e m = lab e m' → m = m'
  total : (∑' m, if (e m).isSome then bankTotal γ (fieldAt e m) s else 0) = ⊤

variable (L : Line γ e s)
include L

theorem Line.mono (hm : (e m).isSome) : StrictMonoOn (posR γ e s m) (Ioi 0) := fun x hx y hy hxy =>
  (ENNReal.toReal_lt_toReal (L.fin m x hm hx).ne (L.fin m y hm hy).ne).2 (pos_lt_same L.diff L.fin hm hx hxy)

theorem Line.cont (hm : (e m).isSome) : ContinuousOn (posR γ e s m) (Ioi 0) := by
  intro x hx
  refine (ENNReal.tendsto_toReal (L.fin m x hm hx).ne).comp (f := bankPos γ e s m) ?_ |>.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨x', -, h1, h2⟩ := pos_left L.diff hm hx hw
    filter_upwards [Ioi_mem_nhds h1] with y hy using h2.trans_le (pos_mono (le_of_lt hy))
  · obtain ⟨x', h1, h2⟩ := pos_right L.fin hm hx hw
    filter_upwards [Iio_mem_nhds h1] with y hy using (pos_mono (le_of_lt hy)).trans_lt h2

theorem Line.len (hm : (e m).isSome) {B : Set ℝ} (hB : B ⊆ Ioi 0) :
    volume (posR γ e s m '' B) = bankLen γ (fieldAt e m) s B := by
  refine image_len (L.cont hm) (L.mono hm) (fun x y hx hxy => ?_) hB
  have h1 : bankPos γ e s m y = bankPos γ e s m x + bankLen γ (fieldAt e m) s (Ioc x y) := by
    rw [pos_eq, pos_eq, add_assoc, ← measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 hz.2 hz'.1) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hx.le hxy.le]
  have h2 := L.fin m y hm (hx.trans hxy)
  have h3 := L.fin m x hm hx
  have h4 : bankLen γ (fieldAt e m) s (Ioc x y) ≠ ⊤ := fun h => by rw [h1, h, add_top] at h2; exact lt_irrefl _ h2
  have h5 : posR γ e s m y - posR γ e s m x = (bankLen γ (fieldAt e m) s (Ioc x y)).toReal := by
    unfold posR; rw [h1, ENNReal.toReal_add h3.ne h4]; ring
  rw [h5, ENNReal.ofReal_toReal h4]

theorem Line.inj (hm : (e m).isSome) (hm' : (e m').isSome) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : posR γ e s m x = posR γ e s m' y) : m = m' := by
  have h1 : bankPos γ e s m x = bankPos γ e s m' y := (ENNReal.toReal_eq_toReal_iff' (L.fin m x hm hx).ne (L.fin m' y hm' hy).ne).1 h
  rcases lt_trichotomy (lab e m) (lab e m') with h2 | h2 | h2
  · exact absurd h1 (pos_lt_of_lab L.diff L.fin hm hm' hx hy h2).ne
  · exact L.labels m m' hm hm' h2
  · exact absurd h1 (pos_lt_of_lab L.diff L.fin hm' hm hy hx h2).ne'

/-- The positions of the points with times in `E`. -/
def at' (γ : ℝ) (e : RawChain HField) (s : Side) (T : ℕ → ℝ → ℝ) (E : Set ℝ) : Set ℝ :=
  ⋃ m : {m // (e m).isSome}, posR γ e s m '' (T m ⁻¹' E ∩ Ioi 0)

omit L in
theorem meas_pre {u : ℝ → ℝ} (hu : ContinuousOn u (Ioi 0)) {E : Set ℝ} (hE : MeasurableSet E) : MeasurableSet (u ⁻¹' E ∩ Ioi 0) := by
  have h1 := (continuousOn_iff_continuous_domRestrict.1 hu).measurable hE
  have h2 := measurableSet_Ioi.subtype_image h1
  convert h2 using 1
  ext x
  constructor
  · exact fun hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩

theorem Line.meas_piece (hT : ∀ m, (e m).isSome → ContinuousOn (T m) (Ioi 0)) {E : Set ℝ} (hE : MeasurableSet E) (m : {m // (e m).isSome}) :
    MeasurableSet (posR γ e s m '' (T m ⁻¹' E ∩ Ioi 0)) :=
  (meas_pre (hT m m.2) hE).image_of_continuousOn_injOn ((L.cont m.2).mono inter_subset_right) ((L.mono m.2).injOn.mono inter_subset_right)

/-- **The length of the points with times in `E` is the size of the set of their positions.** -/
theorem Line.sum_image (hT : ∀ m, (e m).isSome → ContinuousOn (T m) (Ioi 0)) {E : Set ℝ} (hE : MeasurableSet E) :
    volume (at' γ e s T E) = ∑' m, if (e m).isSome then bankLen γ (fieldAt e m) s (T m ⁻¹' E ∩ Ioi 0) else 0 := by
  unfold at'
  rw [measure_iUnion (fun m m' hne => disjoint_left.2 ?_) (L.meas_piece hT hE)]
  · rw [← tsum_subtype_eq_of_support_subset (s := {m | (e m).isSome}) (fun j hj => by by_contra hn; exact hj (ite_eq_right hn))]
    refine tsum_congr fun m => ?_
    rw [ite_eq_left (show (e m).isSome from m.2)]
    exact L.len m.2 inter_subset_right
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact hne (Subtype.ext (L.inj m.2 m'.2 hx.2 hy.2 h.symm))

/-- **The positions fill `(0,∞)` up to a null set.** -/
theorem Line.full (T : ℕ → ℝ → ℝ) : volume (Ioi 0 \ at' γ e s T univ) = 0 := by
  have hsub : ∀ E, at' γ e s (posR γ e s) E ⊆ at' γ e s T univ := fun E => by
    refine iUnion_mono fun m => image_mono fun x hx => ⟨mem_univ _, hx.2⟩
  -- up to a given position
  have h1 : ∀ k, (e k).isSome → ∀ y > 0, volume (Ioc 0 (posR γ e s k y) \ at' γ e s T univ) = 0 := fun k hk y hy => by
    set N := posR γ e s k y with hN
    have h2 := L.sum_image (T := posR γ e s) (fun m hm => L.cont hm) (measurableSet_Iic (a := N))
    have h3 : ENNReal.ofReal N ≤ volume (at' γ e s (posR γ e s) (Iic N)) := by
      have hN' : ENNReal.ofReal N = bankPos γ e s k y := ENNReal.ofReal_toReal (L.fin k y hk hy).ne
      rw [h2, hN', pos_eq, prefixLen, ← tsum_ite_eq k fun _ => bankLen γ (fieldAt e k) s (Ioc 0 y),
        ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun j => ?_
      by_cases hj : j = k
      · subst hj
        rw [ite_eq_right fun h => lt_irrefl _ h.2, zero_add, ite_eq_left rfl, ite_eq_left hk]
        exact measure_mono fun x hx => ⟨(L.mono hk).monotoneOn hx.1 hy hx.2, hx.1⟩
      · rw [ite_eq_right hj, add_zero]
        by_cases h4 : (e j).isSome ∧ lab e j < lab e k
        · rw [ite_eq_left h4, ite_eq_left h4.1, bankTotal, ← measure_inter_conull (s := univ) (t := Ioi 0)]
          · refine measure_mono fun x hx => ⟨?_, hx.2⟩
            exact (ENNReal.toReal_lt_toReal (L.fin j x h4.1 hx.2).ne (L.fin k y hk hy).ne).2 (pos_lt_of_lab L.diff L.fin h4.1 hk hx.2 hy h4.2) |>.le
          · rw [bankLen, Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
        · rw [ite_eq_right h4]; exact zero_le
    have h4 : at' γ e s (posR γ e s) (Iic N) ⊆ Ioc 0 N := by
      rintro _ ⟨_, ⟨m, rfl⟩, x, hx, rfl⟩
      refine ⟨ENNReal.toReal_pos (fun h0 => ?_) (L.fin m x m.2 hx.2).ne, hx.1⟩
      have h5 := pos_lt_same L.diff L.fin m.2 (half_pos hx.2) (half_lt_self hx.2)
      rw [h0] at h5; exact not_lt_zero h5
    have h5 : MeasurableSet (at' γ e s (posR γ e s) (Iic N)) := .iUnion fun m => L.meas_piece (fun m hm => L.cont hm) measurableSet_Iic m
    refine measure_mono_null (sdiff_subset_sdiff_right (hsub (Iic N))) ?_
    rw [measure_sdiff h4 h5.nullMeasurableSet ((measure_mono h4).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne, Real.volume_Ioc,
      sub_zero]
    exact tsub_eq_zero_of_le h3
  -- positions are unbounded
  have h2 : ∀ q : ℝ, ∃ k, (e k).isSome ∧ ∃ n : ℕ, q ≤ posR γ e s k (n + 1) := fun q => by
    have h3 : ENNReal.ofReal q < ∑' m, if (e m).isSome then bankTotal γ (fieldAt e m) s else 0 := by rw [L.total]; exact ENNReal.ofReal_lt_top
    rw [ENNReal.tsum_eq_iSup_sum] at h3
    obtain ⟨F, hF⟩ := lt_iSup_iff.1 h3
    rw [← Finset.sum_filter] at hF
    have hne : (F.filter fun m => (e m).isSome).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty] at hF; exact not_lt_zero hF
    obtain ⟨k, hk, hk'⟩ := Finset.exists_max_image _ (lab e) hne
    have hks := (Finset.mem_filter.1 hk).2
    have h4 : ENNReal.ofReal q < prefixLen γ e s k + bankTotal γ (fieldAt e k) s := by
      refine hF.trans_le ?_
      rw [← Finset.add_sum_erase _ _ hk, add_comm]
      refine add_le_add ?_ le_rfl
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) (ENNReal.sum_le_tsum ((F.filter fun m => (e m).isSome).erase k))
      have hj' := Finset.mem_erase.1 hj
      have hjs := (Finset.mem_filter.1 hj'.2).2
      rw [ite_eq_left ⟨hjs, lt_of_le_of_ne (hk' j hj'.2) fun h => hj'.1 (L.labels _ _ hjs hks h)⟩]
    have h5 : Tendsto (fun n : ℕ => prefixLen γ e s k + bankLen γ (fieldAt e k) s (Ioc 0 ((n : ℝ) + 1))) atTop
        (𝓝 (prefixLen γ e s k + bankTotal γ (fieldAt e k) s)) := by
      refine Tendsto.const_add _ ?_
      have h6 := tendsto_measure_iUnion_atTop (μ := bankLen γ (fieldAt e k) s) (s := fun n : ℕ => Ioc 0 ((n : ℝ) + 1))
        fun a b hab => Ioc_subset_Ioc_right (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                                                linarith)
      have h7 : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi 0 := by
        ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
        refine ⟨fun ⟨n, h⟩ => h.1, fun h => ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt x
        exact ⟨n, h, by linarith⟩
      rw [h7] at h6
      have h8 : bankLen γ (fieldAt e k) s (Ioi 0) = bankTotal γ (fieldAt e k) s := by
        rw [bankTotal, bankLen, Measure.restrict_apply_self, Measure.restrict_apply_univ]
      rwa [h8] at h6
    obtain ⟨n, hn⟩ := (h5.eventually (Ioi_mem_nhds h4)).exists
    refine ⟨k, hks, n, ?_⟩
    have h9 : ENNReal.ofReal q < bankPos γ e s k ((n : ℝ) + 1) := hn
    exact (ENNReal.ofReal_le_iff_le_toReal (L.fin k _ hks (by positivity)).ne).1 h9.le
  refine measure_mono_null (t := ⋃ k : {k // (e k).isSome}, ⋃ n : ℕ, Ioc 0 (posR γ e s k ((n : ℝ) + 1)) \ at' γ e s T univ) (fun q hq => ?_)
    (measure_iUnion_null fun k => measure_iUnion_null fun n => h1 k k.2 _ (by positivity))
  obtain ⟨k, hk, n, hn⟩ := h2 q
  exact mem_iUnion.2 ⟨⟨k, hk⟩, mem_iUnion.2 ⟨n, ⟨hq.1, hn⟩, hq.2⟩⟩

/-- **Equal positions, equal times: equal lengths on the times.** -/
theorem Line.seam_times {e' : RawChain HField} {s' : Side} (L' : Line γ e' s') {T' : ℕ → ℝ → ℝ} (hT : ∀ m, (e m).isSome → ContinuousOn (T m) (Ioi 0))
    (hT' : ∀ m, (e' m).isSome → ContinuousOn (T' m) (Ioi 0))
    (h : ∀ m m' x y, (e m).isSome → (e' m').isSome → 0 < x → 0 < y → bankPos γ e s m x = bankPos γ e' s' m' y → T m x = T' m' y)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (∑' m, if (e m).isSome then bankLen γ (fieldAt e m) s (T m ⁻¹' E ∩ Ioi 0) else 0) =
      ∑' m, if (e' m).isSome then bankLen γ (fieldAt e' m) s' (T' m ⁻¹' E ∩ Ioi 0) else 0 := by
  rw [← L.sum_image hT hE, ← L'.sum_image hT' hE]
  have pos : ∀ {e : RawChain HField} {s : Side} (_ : Line γ e s) {T : ℕ → ℝ → ℝ} {E : Set ℝ}, at' γ e s T E ⊆ Ioi 0 := by
    rintro e s L T E _ ⟨_, ⟨m, rfl⟩, x, hx, rfl⟩
    refine ENNReal.toReal_pos (fun h0 => ?_) (L.fin m x m.2 hx.2).ne
    have h5 := pos_lt_same L.diff L.fin m.2 (half_pos hx.2) (half_lt_self hx.2)
    rw [h0] at h5; exact not_lt_zero h5
  have key : ∀ {e e' : RawChain HField} {s s' : Side} (L : Line γ e s) (L' : Line γ e' s') {T T' : ℕ → ℝ → ℝ},
      (∀ m m' x y, (e m).isSome → (e' m').isSome → 0 < x → 0 < y → bankPos γ e s m x = bankPos γ e' s' m' y → T m x = T' m' y) →
      volume (at' γ e s T E) ≤ volume (at' γ e' s' T' E) := by
    intro e e' s s' L L' T T' h
    have h1 : at' γ e s T E ⊆ at' γ e' s' T' E ∪ (Ioi 0 \ at' γ e' s' T' univ) := by
      intro q hq
      by_cases hq' : q ∈ at' γ e' s' T' univ
      · left
        obtain ⟨_, ⟨m, rfl⟩, x, hx, rfl⟩ := hq
        obtain ⟨_, ⟨m', rfl⟩, y, hy, e1⟩ := hq'
        have e2 : bankPos γ e s m x = bankPos γ e' s' m' y :=
          (ENNReal.toReal_eq_toReal_iff' (L.fin m x m.2 hx.2).ne (L'.fin m' y m'.2 hy.2).ne).1 e1.symm
        refine mem_iUnion.2 ⟨m', y, ⟨?_, hy.2⟩, e1⟩
        show T' m' y ∈ E
        rw [← h m m' x y m.2 m'.2 hx.2 hy.2 e2]; exact hx.1
      · exact Or.inr ⟨pos L hq, hq'⟩
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [L'.full T', add_zero]
  exact le_antisymm (key L L' h) (key L' L fun m m' x y hm hm' hx hy e1 => (h m' m y x hm' hm hy hx e1.symm).symm)

end MoT.S16C3A
