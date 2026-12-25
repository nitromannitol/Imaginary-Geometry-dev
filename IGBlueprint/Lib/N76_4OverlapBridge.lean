import IGBlueprint.Lib.N76_4OverlapWedge

/-! Node 76.4: the overlapping shore intervals under the bridge law. "Some bead of the window has
overlapping shore intervals" is a Borel property of the bead configuration of the window (shrinking
windows keep overlapping by a definite amount), so it passes from the wedge to the bridge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
open IGBlueprint.Lib.N76_4Overlap IGBlueprint.Lib.N76_4

namespace IGBlueprint.Lib.N76_4Poisson

/-- The overlap of the two length intervals of a window `[r, r')`. -/
def width (t a b : ℕ → ℝ) (r r' : ℝ) : ℝ :=
  min (cum t a r') (cum t b r') - max (cum t a r) (cum t b r)

theorem overlap_iff_width {t a b : ℕ → ℝ} (ha : Jumps t a) (hb : Jumps t b) {M : ℝ}
    (hM : 0 < M) (ht0 : ∀ n, 0 < t n) :
    (∃ n, t n < M ∧ Overlap t a b n) ↔
      ∃ k : ℕ, ∀ j : ℕ, ∃ r r' : ℚ, (0 < (r : ℝ) ∧ (r : ℝ) < r' ∧ (r' : ℝ) < M ∧
        (r' : ℝ) - r < 1 / ((j : ℝ) + 1)) ∧ 1 / ((k : ℝ) + 1) < width t a b r r' := by
  constructor
  · rintro ⟨n, hnM, hov⟩
    have hδ : 0 < min (cum t a (t n) + a n) (cum t b (t n) + b n) -
        max (cum t a (t n)) (cum t b (t n)) := sub_pos.2 hov
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun j => ?_⟩
    have hleft : Tendsto (fun x => max (cum t a x) (cum t b x)) (𝓝[<] (t n))
        (𝓝 (max (cum t a (t n)) (cum t b (t n)))) :=
      (ha.tendsto_left _).max (hb.tendsto_left _)
    have hright : Tendsto (fun x => min (cum t a x) (cum t b x)) (𝓝[>] (t n))
        (𝓝 (min (cum t a (t n) + a n) (cum t b (t n) + b n))) := by
      have h1 := ha.tendsto_right (t n)
      have h2 := hb.tendsto_right (t n)
      rw [ha.jump_time] at h1
      rw [hb.jump_time] at h2
      exact h1.min h2
    set L := max (cum t a (t n)) (cum t b (t n)) with hL
    set U := min (cum t a (t n) + a n) (cum t b (t n) + b n) with hU
    set c := 1 / ((k : ℝ) + 1) with hc
    set e := (U - L - c) / 2 with he
    have he0 : 0 < e := by
      rw [he]
      linarith
    set η := 1 / ((j : ℝ) + 1) / 2 with hη
    have hη0 : 0 < η := by positivity
    have h1 : ∀ᶠ x in 𝓝[<] (t n), max (cum t a x) (cum t b x) < L + e ∧ 0 < x ∧ t n - η < x :=
      (hleft.eventually_lt_const (lt_add_of_pos_right _ he0)).and
        (((eventually_gt_nhds (ht0 n)).filter_mono nhdsWithin_le_nhds).and
          ((eventually_gt_nhds (sub_lt_self _ hη0)).filter_mono nhdsWithin_le_nhds))
    have h2 : ∀ᶠ x in 𝓝[>] (t n), U - e < min (cum t a x) (cum t b x) ∧ x < M ∧ x < t n + η :=
      (hright.eventually_const_lt (sub_lt_self _ he0)).and
        (((eventually_lt_nhds hnM).filter_mono nhdsWithin_le_nhds).and
          ((eventually_lt_nhds (lt_add_of_pos_right _ hη0)).filter_mono nhdsWithin_le_nhds))
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt (t n))).1 h1
    obtain ⟨u, hu, hsub'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (t n))).1 h2
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show l < t n from hl)
    obtain ⟨r', hr1', hr2'⟩ := exists_rat_btwn (show t n < u from hu)
    obtain ⟨hx1, hx2, hx3⟩ := hsub ⟨hr1, hr2⟩
    obtain ⟨hy1, hy2, hy3⟩ := hsub' ⟨hr1', hr2'⟩
    refine ⟨r, r', ⟨hx2, hr2.trans hr1', hy2, ?_⟩, ?_⟩
    · have : (r' : ℝ) - r < 2 * η := by linarith
      rw [hη] at this
      linarith
    · unfold width
      linarith
  · rintro ⟨k, h⟩
    choose r r' h using h
    have hrI : ∀ j, (r j : ℝ) ∈ Icc 0 M := fun j =>
      ⟨(h j).1.1.le, ((h j).1.2.1.trans (h j).1.2.2.1).le⟩
    obtain ⟨u, hu, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hrI
    have hlim' : Tendsto (fun j => (r' (φ j) : ℝ)) atTop (𝓝 u) := by
      have hd : Tendsto (fun j => (r' (φ j) : ℝ) - r (φ j)) atTop (𝓝 0) := by
        refine squeeze_zero (fun j => (sub_pos.2 (h (φ j)).1.2.1).le)
          (fun j => (h (φ j)).1.2.2.2.le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      simpa using hd.add hlim
    have hW : ∀ j, 1 / ((k : ℝ) + 1) ≤ width t a b (r (φ j)) (r' (φ j)) := fun j => (h _).2.le
    have hc : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlimit : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ x y x' y' : ℝ,
        Tendsto (fun j => cum t a (r (φ (ψ j)))) atTop (𝓝 x) →
        Tendsto (fun j => cum t b (r (φ (ψ j)))) atTop (𝓝 y) →
        Tendsto (fun j => cum t a (r' (φ (ψ j)))) atTop (𝓝 x') →
        Tendsto (fun j => cum t b (r' (φ (ψ j)))) atTop (𝓝 y') →
        1 / ((k : ℝ) + 1) ≤ min x' y' - max x y := by
      intro ψ _ x y x' y' h1 h2 h3 h4
      exact ge_of_tendsto' ((h3.min h4).sub (h1.max h2)) fun j => hW (ψ j)
    have hle : ∀ (c : ℕ → ℝ), Jumps t c → ∀ (f : ℕ → ℝ), Tendsto f atTop (𝓝 u) →
        (∀ j, f j ≤ u) → Tendsto (fun j => cum t c (f j)) atTop (𝓝 (cum t c u)) := by
      intro c hc f hf hfu
      have h1 : ContinuousWithinAt (cum t c) (Iic u) u :=
        continuousWithinAt_Iio_iff_Iic.1 (hc.tendsto_left u)
      exact Tendsto.comp h1 (tendsto_nhdsWithin_iff.2 ⟨hf, Eventually.of_forall hfu⟩)
    have hgt : ∀ (c : ℕ → ℝ), Jumps t c → ∀ (f : ℕ → ℝ), Tendsto f atTop (𝓝 u) →
        (∀ j, u < f j) → Tendsto (fun j => cum t c (f j)) atTop (𝓝 (cum t c u +
            IGBlueprint.Lib.N76_4Overlap.jump t c u)) := by
      intro c hc f hf hfu
      exact (hc.tendsto_right u).comp
        (tendsto_nhdsWithin_iff.2 ⟨hf, Eventually.of_forall hfu⟩)
    have hfr : (∃ᶠ j in atTop, (r (φ j) : ℝ) ≤ u ∧ u < r' (φ j)) ∨
        (∃ᶠ j in atTop, (r' (φ j) : ℝ) ≤ u) ∨ ∃ᶠ j in atTop, u < (r (φ j) : ℝ) := by
      rw [← frequently_or_distrib, ← frequently_or_distrib]
      refine Frequently.of_forall fun j => ?_
      rcases le_or_gt (r (φ j) : ℝ) u with h1 | h1
      · rcases le_or_gt (r' (φ j) : ℝ) u with h2 | h2
        exacts [Or.inr (Or.inl h2), Or.inl ⟨h1, h2⟩]
      · exact Or.inr (Or.inr h1)
    rcases hfr with hf | hf | hf
    · obtain ⟨ψ, hψ, hp⟩ := extraction_of_frequently_atTop hf
      have h1 := hlim.comp hψ.tendsto_atTop
      have h2 := hlim'.comp hψ.tendsto_atTop
      have hw := hlimit ψ hψ _ _ _ _ (hle a ha _ h1 fun j => (hp j).1)
        (hle b hb _ h1 fun j => (hp j).1) (hgt a ha _ h2 fun j => (hp j).2)
        (hgt b hb _ h2 fun j => (hp j).2)
      by_cases hj : ∀ n, t n ≠ u
      · rw [IGBlueprint.Lib.N76_4Overlap.jump_of_ne hj, IGBlueprint.Lib.N76_4Overlap.jump_of_ne
          hj, add_zero, add_zero] at hw
        have := min_le_max (a := cum t a u) (b := cum t b u)
        linarith
      push Not at hj
      obtain ⟨n, hn⟩ := hj
      refine ⟨n, ?_, ?_⟩
      · rw [hn]
        exact (hp 0).2.trans (h _).1.2.2.1
      · unfold Overlap
        rw [← hn, ha.jump_time, hb.jump_time] at hw
        linarith
    · obtain ⟨ψ, hψ, hp⟩ := extraction_of_frequently_atTop hf
      have h1 := hlim.comp hψ.tendsto_atTop
      have h2 := hlim'.comp hψ.tendsto_atTop
      have h1u : ∀ j, (r (φ (ψ j)) : ℝ) ≤ u := fun j => (h _).1.2.1.le.trans (hp j)
      have hw := hlimit ψ hψ _ _ _ _ (hle a ha _ h1 h1u) (hle b hb _ h1 h1u)
        (hle a ha _ h2 hp) (hle b hb _ h2 hp)
      have := min_le_max (a := cum t a u) (b := cum t b u)
      linarith
    · obtain ⟨ψ, hψ, hp⟩ := extraction_of_frequently_atTop hf
      have h1 := hlim.comp hψ.tendsto_atTop
      have h2 := hlim'.comp hψ.tendsto_atTop
      have h2u : ∀ j, u < (r' (φ (ψ j)) : ℝ) := fun j => (hp j).trans (h _).1.2.1
      have hw := hlimit ψ hψ _ _ _ _ (hgt a ha _ h1 hp) (hgt b hb _ h1 hp)
        (hgt a ha _ h2 h2u) (hgt b hb _ h2 h2u)
      have := min_le_max (a := cum t a u + IGBlueprint.Lib.N76_4Overlap.jump t a u) (b := cum t b
          u + IGBlueprint.Lib.N76_4Overlap.jump t b u)
      linarith

/-- The side length of the beads of a configuration before `u`. -/
def before (γ : ℝ) (s : Side) (m : Measure (ℝ × Fld quantumStrip)) (u : ℝ) : ℝ :=
  (mass γ s (m.restrict (Iio u ×ˢ univ))).toReal

/-- The Borel form of "some bead of the window has overlapping shore intervals". -/
def overlapSet (γ M : ℝ) : Set (Measure (ℝ × Fld quantumStrip)) :=
  ⋃ k : ℕ, ⋂ j : ℕ, ⋃ r : ℚ, ⋃ r' : ℚ, ⋃ (_ : 0 < (r : ℝ) ∧ (r : ℝ) < r' ∧ (r' : ℝ) < M ∧
    (r' : ℝ) - r < 1 / ((j : ℝ) + 1)),
    {m | 1 / ((k : ℝ) + 1) < min (before γ .left m r') (before γ .right m r') -
      max (before γ .left m r) (before γ .right m r)}

theorem measurableSet_overlapSet (γ M : ℝ) : MeasurableSet (overlapSet γ M) := by
  have hb : ∀ s u, Measurable fun m => before γ s m u := fun s u =>
    ((measurable_mass γ s).comp (measurable_restrict
      ((measurableSet_Iio (a := u)).prod MeasurableSet.univ))).ennreal_toReal
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j => MeasurableSet.iUnion fun r =>
    MeasurableSet.iUnion fun r' => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    (((hb .left r').min (hb .right r')).sub ((hb .left r).max (hb .right r)))

/-- What is used of a sample on the window `(0, M)`. -/
structure WindowGood (γ M : ℝ) (D : BeadSequence) : Prop where
  inj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 M}
  len : ∀ n, (D n).1 ∈ Ioo 0 M → ∀ s, 0 < fieldLength γ s (D n).2.field
  fin : ∀ s, mass γ s (part (Ioo 0 M) D) ≠ ⊤

theorem mem_overlapSet (γ : ℝ) {M : ℝ} (hM : 0 < M) {D : BeadSequence} (hD : WindowGood γ M D) :
    part (Ioo 0 M) D ∈ overlapSet γ M ↔ ∃ n, (D n).1 ∈ Ioo 0 M ∧
      max (totals γ (part (Ioo 0 (D n).1) D)).1 (totals γ (part (Ioo 0 (D n).1) D)).2 <
        min ((totals γ (part (Ioo 0 (D n).1) D)).1 + (fieldLength γ .left (D n).2.field).toReal)
          ((totals γ (part (Ioo 0 (D n).1) D)).2 + (fieldLength γ .right (D n).2.field).toReal) :=
              by
  set t : ℕ → ℝ := fun n => if (D n).1 ∈ Ioo 0 M then (D n).1 else M + 1 + n with ht
  set c : Side → ℕ → ℝ := fun s n =>
    if (D n).1 ∈ Ioo 0 M then (fieldLength γ s (D n).2.field).toReal else (1 / 2) ^ n with hc
  have hin : ∀ n, (D n).1 ∈ Ioo 0 M → t n = (D n).1 := fun n h => if_pos h
  have hout : ∀ n, (D n).1 ∉ Ioo 0 M → t n = M + 1 + n := fun n h => if_neg h
  have hfar : ∀ n, (D n).1 ∉ Ioo 0 M → M < t n := fun n h => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [hout n h]
    linarith
  have ht0 : ∀ n, 0 < t n := fun n => by
    by_cases h : (D n).1 ∈ Ioo 0 M
    · rw [hin n h]
      exact h.1
    · exact hM.trans (hfar n h)
  have htM : ∀ n, t n < M ↔ (D n).1 ∈ Ioo 0 M := fun n => by
    by_cases h : (D n).1 ∈ Ioo 0 M
    · rw [hin n h]
      exact ⟨fun _ => h, fun _ => h.2⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 (hfar n h).le), fun h' => absurd h' h⟩
  have htinj : Function.Injective t := by
    intro n k h
    by_cases hn : (D n).1 ∈ Ioo 0 M <;> by_cases hk : (D k).1 ∈ Ioo 0 M
    · rw [hin n hn, hin k hk] at h
      exact hD.inj hn hk h
    · exact absurd (hfar k hk) (not_lt.2 (h ▸ ((htM n).2 hn).le))
    · exact absurd (hfar n hn) (not_lt.2 (h ▸ ((htM k).2 hk).le))
    · rw [hout n hn, hout k hk] at h
      exact_mod_cast add_left_cancel h
  have hlen : ∀ (s : Side) n, (D n).1 ∈ Ioo 0 M → fieldLength γ s (D n).2.field ≠ ⊤ := by
    intro s n hn
    refine ne_top_of_le_ne_top (hD.fin s) ?_
    rw [mass_beads γ s measurableSet_Ioo]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
    rw [indicator_of_mem hn]
  have hsum : ∀ s : Side, Summable fun n =>
      ((Ioo 0 M).indicator (fun _ => fieldLength γ s (D n).2.field) (D n).1).toReal := by
    intro s
    refine ENNReal.summable_toReal ?_
    rw [← mass_beads γ s measurableSet_Ioo]
    exact hD.fin s
  have hJ : ∀ s, Jumps t (c s) := by
    intro s
    have hpos : ∀ n, 0 < c s n := fun n => by
      by_cases h : (D n).1 ∈ Ioo 0 M
      · simp only [hc, if_pos h]
        exact ENNReal.toReal_pos (hD.len n h s).ne' (hlen s n h)
      · simp only [hc, if_neg h]
        positivity
    refine ⟨htinj, hpos, fun K => ?_⟩
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((hsum s).add summable_geometric_two)
    · split_ifs
      exacts [(hpos n).le, le_rfl]
    · have h0 : (0 : ℝ) ≤
          ((Ioo 0 M).indicator (fun _ => fieldLength γ s (D n).2.field) (D n).1).toReal :=
        ENNReal.toReal_nonneg
      have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      refine le_trans (b := c s n) ?_ ?_
      · split_ifs
        exacts [le_rfl, (hpos n).le]
      by_cases h : (D n).1 ∈ Ioo 0 M
      · simp only [hc, if_pos h, indicator_of_mem h]
        linarith
      · simp only [hc, if_neg h]
        linarith
  have hcum : ∀ (s : Side) u, u ≤ M →
      cum t (c s) u = (mass γ s (part (Ioo 0 u) D)).toReal := by
    intro s u hu
    rw [mass_beads γ s measurableSet_Ioo, ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun n => ?_
      by_cases h : (D n).1 ∈ Ioo 0 M
      · rw [hin n h]
        by_cases h' : (D n).1 < u
        · rw [if_pos h', indicator_of_mem (show (D n).1 ∈ Ioo 0 u from ⟨h.1, h'⟩)]
          exact if_pos h
        · rw [if_neg h', indicator_of_notMem (show (D n).1 ∉ Ioo 0 u from fun x => h' x.2),
            ENNReal.toReal_zero]
      · rw [if_neg (not_lt.2 (hu.trans (hfar n h).le)),
          indicator_of_notMem (show (D n).1 ∉ Ioo 0 u from
            fun x => h ⟨x.1, x.2.trans_le hu⟩), ENNReal.toReal_zero]
    · intro n
      by_cases h : (D n).1 ∈ Ioo 0 u
      · rw [indicator_of_mem h]
        exact hlen s n ⟨h.1, h.2.trans_le hu⟩
      · rw [indicator_of_notMem h]
        exact ENNReal.zero_ne_top
  have hbefore : ∀ (s : Side) u, u ≤ M → before γ s (part (Ioo 0 M) D) u = cum t (c s) u := by
    intro s u hu
    have e : Iio u ∩ Ioo 0 M = Ioo 0 u := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hu⟩⟩
    unfold before
    rw [part_restrict _ _ _ measurableSet_Iio, e, hcum s u hu]
  have hleft : (∃ n, t n < M ∧ Overlap t (c .left) (c .right) n) ↔ ∃ n, (D n).1 ∈ Ioo 0 M ∧
      max (totals γ (part (Ioo 0 (D n).1) D)).1 (totals γ (part (Ioo 0 (D n).1) D)).2 <
        min ((totals γ (part (Ioo 0 (D n).1) D)).1 + (fieldLength γ .left (D n).2.field).toReal)
          ((totals γ (part (Ioo 0 (D n).1) D)).2 +
            (fieldLength γ .right (D n).2.field).toReal) := by
    refine exists_congr fun n => ?_
    rw [htM]
    refine and_congr_right fun h => ?_
    have e : ∀ s, c s n = (fieldLength γ s (D n).2.field).toReal := fun s => if_pos h
    unfold Overlap
    rw [hin n h, hcum .left _ h.2.le, hcum .right _ h.2.le, e, e]
    rfl
  rw [← hleft, overlap_iff_width (hJ .left) (hJ .right) hM ht0]
  simp only [overlapSet, mem_iUnion, mem_iInter, mem_setOf_eq, exists_prop]
  refine exists_congr fun k => forall_congr' fun j => exists_congr fun r =>
    exists_congr fun r' => and_congr_right fun h => ?_
  unfold width
  rw [hbefore .left r' h.2.2.1.le, hbefore .right r' h.2.2.1.le,
    hbefore .left r (h.2.1.trans h.2.2.1).le, hbefore .right r (h.2.1.trans h.2.2.1).le]

/-- A Borel property of the window configuration passes from the wedge to the bridge. -/
theorem bridge_transfer {γ T ℓ t : ℝ} {P R : Measure BeadSequence} {q : ℝ → ℝ × ℝ → ℝ}
    (hR : bridgeBeads γ T ℓ P q R) (ht : t ∈ Ioo 0 T)
    {E : Set (Measure (ℝ × Fld quantumStrip))} (hE : MeasurableSet E)
    (h : ∀ᵐ D ∂ P, part (Ioo 0 t) D ∈ E) : ∀ᵐ D ∂ R, part (Ioo 0 t) D ∈ E := by
  have e : bridgeConfiguration t = part (Ioo 0 t) := funext (config_part t)
  have hm : Measurable (part (Ioo (0 : ℝ) t)) := measurable_part measurableSet_Ioo
  have hlaw := hR.2.2 t ht
  rw [e] at hlaw
  rw [← ae_map_iff hm.aemeasurable (show MeasurableSet {m | m ∈ E} from hE), hlaw,
    ae_map_iff hm.aemeasurable (show MeasurableSet {m | m ∈ E} from hE)]
  unfold weight
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- Under the bridge some bead of every initial window has overlapping shore intervals. -/
theorem overlap_bridge (γ W : ℝ) (hdisk : DiskReadings γ W) (P : Measure BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) {T ℓ t : ℝ}
    (ht : t ∈ Ioo 0 T) (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R) :
    ∀ᵐ D ∂ R, ∃ n, (D n).1 ∈ Ioo 0 t ∧
      max (totals γ (part (Ioo 0 (D n).1) D)).1 (totals γ (part (Ioo 0 (D n).1) D)).2 <
        min ((totals γ (part (Ioo 0 (D n).1) D)).1 + (fieldLength γ .left (D n).2.field).toReal)
          ((totals γ (part (Ioo 0 (D n).1) D)).2 + (fieldLength γ .right (D n).2.field).toReal) :=
              by
  obtain ⟨N, hN, hc⟩ := poisson_of_wedge γ W P hP
  obtain ⟨hsig, hread⟩ := hdisk.2.2.2 N hN
  haveI := hsig
  have hprob := hP.1
  have hP' := hP
  have hw : Wedge γ P N q := ⟨hprob, hsig, hc, hq⟩
  obtain ⟨-, -, -, htimes, -⟩ := hP
  set Z : Set (Fld quantumStrip) :=
    fieldLength γ .left ⁻¹' Ioi 0 ∩ fieldLength γ .right ⁻¹' Ioi 0 with hZ
  have hZm : MeasurableSet Z :=
    (measurable_fieldLength γ .left measurableSet_Ioi).inter
      (measurable_fieldLength γ .right measurableSet_Ioi)
  set A : Set (ℝ × Fld quantumStrip) := univ ×ˢ Zᶜ with hA
  have hAm : MeasurableSet A := MeasurableSet.univ.prod hZm.compl
  set E : Set (Measure (ℝ × Fld quantumStrip)) := {m | m A = 0} with hE
  have hEm : MeasurableSet E := (Measure.measurable_coe hAm) (measurableSet_singleton 0)
  have hNZ : N Zᶜ = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hread] with k hk
    exact fun h => h ⟨(hk.2.2.2.2.2 .left).2.2.2.1, (hk.2.2.2.2.2 .right).2.2.2.1⟩
  have hnone : ∀ᵐ D ∂ P, part (Ioo 0 t) D ∈ E := by
    have hJ : Ioo (0 : ℝ) t ⊆ Ioi 0 := fun x hx => hx.1
    have hI : ((volume.restrict (Ioo (0 : ℝ) t)).prod N) A = 0 := by
      rw [hA, Measure.prod_prod, hNZ, mul_zero]
    have h := (hw.part_counts measurableSet_Ioo hJ) Unit (fun _ => A) (fun _ => hAm)
      (fun i k hik => (hik rfl).elim) (fun _ => by rw [hI]; exact ENNReal.zero_lt_top)
    have hm : Measurable fun D => part (Ioo 0 t) D A :=
      (Measure.measurable_coe hAm).comp (measurable_part measurableSet_Ioo)
    have h1 : P.map (fun D => part (Ioo 0 t) D A) = countLaw 0 := by
      have e : P.map (fun D => part (Ioo 0 t) D A) =
          (P.map fun D (_ : Unit) => part (Ioo 0 t) D A).map (fun f => f ()) :=
        (Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.2 fun _ => hm)).symm
      rw [e, h, hI]
      exact (measurePreserving_eval (fun _ : Unit => countLaw 0) ()).map_eq
    have hs : MeasurableSet {x : ℝ≥0∞ | x ≠ 0} := (measurableSet_singleton 0).compl
    have h2 : countLaw 0 {x : ℝ≥0∞ | x ≠ 0} = 0 := by
      unfold countLaw
      rw [ENNReal.toNNReal_zero, Measure.map_apply measurable_from_top hs, poissonMeasure,
        Measure.sum_apply _ (measurable_from_top hs), ENNReal.tsum_eq_zero]
      intro n
      cases n <;> simp
    rw [← h1, Measure.map_apply hm hs] at h2
    exact h2
  have hT : (0 : ℝ) < t := ht.1
  have hgood := good_ae hw htimes (by
    have hall : ∀ᵐ D ∂ P, ∀ k : ℕ, part (Ioo 0 ((k : ℝ) + 1)) D A = 0 := by
      rw [ae_all_iff]
      intro k
      have hI : ((volume.restrict (Ioo (0 : ℝ) ((k : ℝ) + 1))).prod N) A = 0 := by
        rw [hA, Measure.prod_prod, hNZ, mul_zero]
      have h := (hw.part_counts (J := Ioo 0 ((k : ℝ) + 1)) measurableSet_Ioo fun x hx => hx.1)
        Unit (fun _ => A) (fun _ => hAm) (fun i k hik => (hik rfl).elim)
        (fun _ => by rw [hI]; exact ENNReal.zero_lt_top)
      have hm : Measurable fun D => part (Ioo 0 ((k : ℝ) + 1)) D A :=
        (Measure.measurable_coe hAm).comp (measurable_part measurableSet_Ioo)
      have h1 : P.map (fun D => part (Ioo 0 ((k : ℝ) + 1)) D A) = countLaw 0 := by
        have e : P.map (fun D => part (Ioo 0 ((k : ℝ) + 1)) D A) =
            (P.map fun D (_ : Unit) => part (Ioo 0 ((k : ℝ) + 1)) D A).map (fun f => f ()) :=
          (Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.2 fun _ => hm)).symm
        rw [e, h, hI]
        exact (measurePreserving_eval (fun _ : Unit => countLaw 0) ()).map_eq
      have hs : MeasurableSet {x : ℝ≥0∞ | x ≠ 0} := (measurableSet_singleton 0).compl
      have h2 : countLaw 0 {x : ℝ≥0∞ | x ≠ 0} = 0 := by
        unfold countLaw
        rw [ENNReal.toNNReal_zero, Measure.map_apply measurable_from_top hs, poissonMeasure,
          Measure.sum_apply _ (measurable_from_top hs), ENNReal.tsum_eq_zero]
        intro n
        cases n <;> simp
      rw [← h1, Measure.map_apply hm hs] at h2
      exact h2
    filter_upwards [hall, htimes] with D h0 hts n s
    obtain ⟨k, hk⟩ := exists_nat_gt (D n).1
    have hmem : (D n).1 ∈ Ioo 0 ((k : ℝ) + 1) := ⟨hts.2 n, hk.trans (lt_add_one _)⟩
    have hz : (D n).2.field ∈ Z := by
      by_contra h
      have h1 := h0 k
      unfold part at h1
      rw [Measure.restrict_apply hAm, beadMeasure_apply D (hAm.inter
        (measurableSet_Ioo.prod MeasurableSet.univ)), ENNReal.tsum_eq_zero] at h1
      have h2 := h1 n
      rw [indicator_of_mem (show ((D n).1, (D n).2.field) ∈ A ∩ Ioo 0 ((k : ℝ) + 1) ×ˢ univ from
        ⟨⟨trivial, h⟩, hmem, trivial⟩)] at h2
      exact one_ne_zero h2
    cases s
    exacts [hz.1, hz.2])
  have hfinP : ∀ᵐ D ∂ P, part (Ioo 0 t) D ∈ overlapSet γ t := by
    filter_upwards [overlap_wedge γ W hdisk P q hP' hq hT, hgood]
      with D h hD
    refine (mem_overlapSet γ hT ⟨hD.inj.injOn, fun n _ s => hD.len n s, fun s => ?_⟩).2 h
    rw [← part_Iio hD]
    exact mass_Iio_ne_top hD s t
  have h1 := bridge_transfer hR ht (measurableSet_overlapSet γ t) hfinP
  have h2 := bridge_transfer hR ht hEm hnone
  filter_upwards [h1, h2, hR.2.1] with D hov hz hb
  have hsub : Ioo (0 : ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  refine (mem_overlapSet γ hT ⟨hb.2.mono fun n hn => hsub hn, fun n hn s => ?_, fun s => ?_⟩).1 hov
  · have hm : (D n).2.field ∈ Z := by
      by_contra h
      change part (Ioo 0 t) D A = 0 at hz
      unfold part at hz
      rw [Measure.restrict_apply hAm, beadMeasure_apply D (hAm.inter
        (measurableSet_Ioo.prod MeasurableSet.univ)), ENNReal.tsum_eq_zero] at hz
      have h2 := hz n
      rw [indicator_of_mem (show ((D n).1, (D n).2.field) ∈ A ∩ Ioo 0 t ×ˢ univ from
        ⟨⟨trivial, h⟩, hn, trivial⟩)] at h2
      exact one_ne_zero h2
    cases s
    exacts [hm.1, hm.2]
  · have hfin : mass γ s (part (Ioo 0 T) D) ≠ ⊤ := by
      rw [mass_part γ s D measurableSet_Ioo, hb.1 s]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top hfin ?_
    rw [mass_beads γ s measurableSet_Ioo, mass_beads γ s measurableSet_Ioo]
    exact ENNReal.tsum_le_tsum fun n => indicator_le_indicator_of_subset hsub (fun _ => zero_le) _

end IGBlueprint.Lib.N76_4Poisson
