import MoT.S06P2A
import MoT.S06P2B

/-!
# P2, part D: the area to the left of the moving cut on a good path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

/-- The distribution function of a finite measure without atoms is continuous; the form needed here: every value below one which is taken is
taken, and before. -/
theorem exists_level {ν : Measure ℝ} (h0 : ∀ x, ν {x} = 0) {ε : ℝ≥0∞} (hε : 0 < ε) {y : ℝ} (hy : ν (Iio y) < ⊤) (h : ε < ν (Iio y)) :
    ∃ x < y, ν (Iio x) = ε := by
  let ν' := ν.restrict (Iio y)
  have : IsFiniteMeasure ν' := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have e : ∀ x ≤ y, ν' (Iio x) = ν (Iio x) := fun x hx => by
    rw [Measure.restrict_apply measurableSet_Iio, inter_eq_left.2 (Iio_subset_Iio hx)]
  have h1 : ∃ x < y, ν (Iio x) < ε := by
    have h2 : Tendsto (fun x => ν' (Iic x)) atBot (𝓝 0) := by
      have := tendsto_measure_iInter_atBot (μ := ν') (s := fun x : ℝ => Iic x) (fun x => measurableSet_Iic.nullMeasurableSet)
        (fun a b hab => Iic_subset_Iic.2 hab) ⟨0, measure_ne_top _ _⟩
      have e : ⋂ x : ℝ, Iic x = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        have := mem_iInter.1 hz (z - 1); simp only [mem_Iic] at this; linarith
      rwa [e, measure_empty] at this
    obtain ⟨x, hx1, hx2⟩ := ((h2.eventually_lt_const hε).and (eventually_lt_atBot y)).exists
    exact ⟨x, hx2, by rw [← e x hx2.le]; exact (measure_mono Iio_subset_Iic_self).trans_lt hx1⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := h1
  let A := {x | x ≤ y ∧ ν (Iio x) ≤ ε}
  have hA : A.Nonempty := ⟨x₀, hx₀.le, hx₀'.le⟩
  have hb : BddAbove A := ⟨y, fun x hx => hx.1⟩
  have h3 : sSup A ≤ y := csSup_le hA fun x hx => hx.1
  have h4 : ν (Iio (sSup A)) ≤ ε := by
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_tendsto_sSup hA hb
    have e : Iio (sSup A) = ⋃ n, Iio (u n) := by
      refine subset_antisymm (fun z hz => ?_) (iUnion_subset fun n => Iio_subset_Iio (le_csSup hb (hu3 n)))
      obtain ⟨n, hn⟩ := (hu2.eventually_const_lt hz).exists
      exact mem_iUnion.2 ⟨n, hn⟩
    rw [e, Monotone.measure_iUnion fun a b hab => Iio_subset_Iio (hu1 hab)]
    exact iSup_le fun n => (hu3 n).2
  have h5 : sSup A < y := lt_of_le_of_ne h3 fun h' => (h' ▸ h4).not_gt h
  refine ⟨sSup A, h5, h4.antisymm ?_⟩
  have h6 : ν (Iio (sSup A)) = ν (Iic (sSup A)) := by
    refine le_antisymm (measure_mono Iio_subset_Iic_self) ?_
    rw [← Iio_union_right]
    exact (measure_union_le _ _).trans (by rw [h0, add_zero])
  rw [h6]
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictAnti_tendsto' h5
  have h7 : Tendsto (fun n => ν (Iio (u n))) atTop (𝓝 (ν (⋂ n, Iio (u n)))) :=
    tendsto_measure_iInter_atTop (fun n => measurableSet_Iio.nullMeasurableSet) (fun a b hab => Iio_subset_Iio (hu1.antitone hab))
      ⟨0, ((measure_mono (Iio_subset_Iio (hu2 0).2.le)).trans_lt hy).ne⟩
  have e : ⋂ n, Iio (u n) = Iic (sSup A) := by
    refine subset_antisymm (fun z hz => ?_) fun z hz => mem_iInter.2 fun n => lt_of_le_of_lt hz (hu2 n).1
    exact ge_of_tendsto' hu3 fun n => (mem_iInter.1 hz n).le
  rw [e] at h7
  refine ge_of_tendsto' h7 fun n => ?_
  by_contra hn
  exact (le_csSup hb ⟨(hu2 n).2.le, (not_le.1 hn).le⟩).not_gt (hu2 n).1

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

theorem measurableSet_re_lt (x : ℝ) : MeasurableSet {z : ℂ | z.re < x} := measurableSet_lt Complex.measurable_re measurable_const

namespace Path

variable (p : Path γ D S H pos ω)
include p

theorem left_eq {s t : ℝ≥0} (h : Together D S ω s t) : leftArea H γ t ω = qArea γ (H s ω) {z | z.re < pos t ω - pos s ω} := by
  unfold leftArea
  rw [p.chart s t h]
  exact qArea_slide_left _ (p.area s (tg_left h).1 (tg_left h).2).1

theorem area_eq (g : Gap D S ω) {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) : g.area γ H = qArea γ (H t ω) univ := by
  have h := p.together g ht (mid_mem g)
  unfold Gap.area
  rw [p.chart _ _ h, qArea_slide _ (p.area t (tg_left h).1 (tg_left h).2).1,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

theorem area_lt_top (g : Gap D S ω) : g.area γ H < ⊤ := by
  obtain ⟨j, hj⟩ := p.exhaust g.1.2
  refine lt_of_le_of_lt ?_ (p.finite j)
  have := ENNReal.le_tsum (f := fun g : Gap D S ω => if g.1.2 ≤ S j ω then g.area γ H else 0) g
  simpa only [ite_eq_left hj] using this

theorem left_lt (g : Gap D S ω) {s t : ℝ≥0} (hs : s ∈ Ioo g.1.1 g.1.2) (ht : t ∈ Ioo g.1.1 g.1.2) (hst : s < t) :
    leftArea H γ s ω < leftArea H γ t ω := by
  have h := p.together g hs ht
  have hA := p.area s (tg_left h).1 (tg_left h).2
  have hx : 0 < pos t ω - pos s ω := sub_pos.2 ((p.cut g).2.1 hs ht hst)
  rw [p.left_eq h]
  unfold leftArea
  set x := pos t ω - pos s ω
  have hf : qArea γ (H s ω) {z | z.re < 0} ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_lt (p.area_eq g hs ▸ p.area_lt_top g)).ne
  let B : Set ℂ := points quantumStrip ∩ ({z | 0 < z.re} ∩ {z | z.re < x})
  have hB : IsOpen B := quantumStrip.isOpen.inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
  have hB0 : B.Nonempty := ⟨⟨x / 2, π / 2⟩, S06O2.mem_strip.2 ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩,
    by simp only [mem_ofPred_eq]; linarith, by simp only [mem_ofPred_eq]; linarith⟩
  have h1 := hA.2.1.2 B inter_subset_left hB hB0
  calc _ < qArea γ (H s ω) {z | z.re < 0} + qArea γ (H s ω) B := ENNReal.lt_add_right hf h1.ne'
    _ = qArea γ (H s ω) ({z | z.re < 0} ∪ B) :=
        (measure_union (disjoint_left.2 (by intro z hz hz'; exact lt_asymm (show z.re < 0 from hz) hz'.2.1)) hB.measurableSet).symm
    _ ≤ _ := measure_mono (union_subset (fun z (hz : z.re < 0) => hz.trans hx) fun z hz => hz.2.2)

/-- The crossing of `ε` before a time at which the left area is larger than `ε`. -/
theorem exists_cross (g : Gap D S ω) {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) {ε : ℝ≥0∞} (hε : 0 < ε) (h : ε < leftArea H γ t ω) :
    ∃ c ∈ Ioo g.1.1 g.1.2, c < t ∧ leftArea H γ c ω = ε := by
  have hA := p.area t (p.gap_pos g ht).1 (p.gap_pos g ht).2
  have e : ∀ x, ((qArea γ (H t ω)).map Complex.re) (Iio x) = qArea γ (H t ω) {z | z.re < x} := fun x =>
    Measure.map_apply Complex.measurable_re measurableSet_Iio
  obtain ⟨x, hx, hx'⟩ := exists_level (ν := (qArea γ (H t ω)).map Complex.re) (y := 0) (fun x => by
      rw [Measure.map_apply Complex.measurable_re (measurableSet_singleton x)]; exact hA.2.2 x) hε
    (by rw [e]; exact (measure_mono (subset_univ _)).trans_lt (p.area_eq g ht ▸ p.area_lt_top g)) (by rw [e]; exact h)
  obtain ⟨c, hc, hc'⟩ : pos t ω + x ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
  have hc'' : pos c ω - pos t ω = x := by change pos c ω = _ at hc'; linarith
  refine ⟨c, hc, ?_, ?_⟩
  · by_contra hn
    have := (p.cut g).2.1.monotoneOn ht hc (not_lt.1 hn)
    change pos t ω ≤ pos c ω at this; linarith
  · rw [p.left_eq (p.together g ht hc), hc'', ← e, hx']

/-- The left area grows to the whole area. -/
theorem exists_big (g : Gap D S ω) {ε : ℝ≥0∞} (h : ε < g.area γ H) : ∃ t ∈ Ioo g.1.1 g.1.2, ε < leftArea H γ t ω := by
  have hm := mid_mem g
  have e : (univ : Set ℂ) = ⋃ n : ℕ, {z : ℂ | z.re < n} := (eq_univ_of_forall fun z : ℂ => mem_iUnion.2 (exists_nat_gt z.re)).symm
  have hmon : Monotone fun n : ℕ => {z : ℂ | z.re < n} := fun a b hab z (hz : z.re < a) => hz.trans_le (by exact_mod_cast hab)
  unfold Gap.area at h
  rw [e, hmon.measure_iUnion, lt_iSup_iff] at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨c, hc, hc'⟩ : pos g.mid ω + n ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
  have hc'' : pos c ω - pos g.mid ω = n := by change pos c ω = _ at hc'; linarith
  exact ⟨c, hc, by rw [p.left_eq (p.together g hm hc), hc'']; exact hn⟩

theorem left_le (g : Gap D S ω) {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) : leftArea H γ t ω ≤ g.area γ H := by
  rw [p.area_eq g ht]; exact measure_mono (subset_univ _)

end Path

end MoT.S06P2
