import IGBlueprint.Lib.N43_4FinHlp
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 43.4: pieces, with rational times

`PiecesQ d c R` is `Pieces c d R` with rational times and a countable basis; it is a measurable condition on the curves (`measurable_piecesQ`).
For simple curves the two agree (`PiecesQ.pieces`, `Pieces.rat`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

local notation "𝕀" => unitInterval

/-- `x` is a stretch of `R`. -/
def Sub (x R : Curve) : Prop := ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧ x = R.part q q'

/-- The times of a stretch. -/
def Tms : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

theorem compact_tms : IsCompact Tms := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ?_ fun p hp =>
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))

instance : Nonempty Tms := ⟨⟨(0, 1), le_rfl, zero_le_one, le_rfl⟩⟩

theorem sub_iff {x R : Curve} : Sub x R ↔
    ∀ n : ℕ, ∃ m : ℕ, dist x (R.part (denseSeq Tms m).1.1 (denseSeq Tms m).1.2) < 1 / ((n : ℝ) + 1) := by
  let g : Tms → Curve := fun p => R.part p.1.1 p.1.2
  have hg : Continuous g := by
    have e : g = fun p : Tms => Curve.ofRaw (partOf R.rep p.1.1 p.1.2) := funext fun p => part_eq_partOf R _ _
    rw [e]
    exact (CurveBorel.continuous_ofRaw.comp continuous_partOf).comp (continuous_const.prodMk continuous_subtype_val)
  have hc : CompactSpace Tms := isCompact_iff_compactSpace.1 compact_tms
  have h1 : Sub x R ↔ x ∈ range g := by
    constructor
    · rintro ⟨q, q', h1, h2, h3, rfl⟩; exact ⟨⟨(q, q'), h1, h2, h3⟩, rfl⟩
    · rintro ⟨⟨⟨q, q'⟩, h1, h2, h3⟩, rfl⟩; exact ⟨q, q', h1, h2, h3, rfl⟩
  have h2 : range g = closure (range (g ∘ denseSeq Tms)) := by
    refine Subset.antisymm ?_ (closure_minimal (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩) (isCompact_range hg).isClosed)
    exact hg.range_subset_closure_image_dense (denseRange_denseSeq Tms) |>.trans (closure_mono (by rw [range_comp]))
  rw [h1, h2, Metric.mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨_, ⟨m, rfl⟩, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨m, h3⟩
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := h n
    exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩

theorem measurable_partAt (a b : ℝ) : Measurable fun c : Curve => c.part a b :=
  (measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((a, b) : ℝ × ℝ)))))

theorem measurable_sub : MeasurableSet {p : Curve × Curve | Sub p.1 p.2} := by
  have e : {p : Curve × Curve | Sub p.1 p.2} = ⋂ n : ℕ, ⋃ m : ℕ,
      {p : Curve × Curve | dist p.1 (p.2.part (denseSeq Tms m).1.1 (denseSeq Tms m).1.2) < 1 / ((n : ℝ) + 1)} := by
    ext p; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]; exact sub_iff
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    measurableSet_lt (measurable_fst.dist ((measurable_partAt _ _).comp measurable_snd)) measurable_const

/-- Pieces with rational times. -/
def PiecesQ (d : ℕ → ℂ) (c : Curve) (R : ℕ → Curve) : Prop :=
  ∀ r u v : ℚ, (0 : ℝ) < r → (r : ℝ) < u → (u : ℝ) < v → (v : ℝ) < 1 → ∀ B ∈ countableBasis Sph, c.run '' Icc (r : ℝ) v ⊆ half →
    c.run r ∈ B → ∃ i, pt (d i) ∈ B ∧ ∃ t : ℚ, (r : ℝ) < t ∧ (t : ℝ) < u ∧ Sub (c.part t v) (R i)

theorem measurable_in_half (r v : ℝ) (h0 : 0 ≤ r) (h : r ≤ v) (h1 : v ≤ 1) : MeasurableSet {c : Curve | c.run '' Icc r v ⊆ half} := by
  have h2 : MeasurableSet {c : Curve | Disjoint c.trace halfᶜ} :=
    N15_3P.measurableSet_disjoint N17_2Far.isOpen_half.isClosed_compl.isCompact
  have e : {c : Curve | c.run '' Icc r v ⊆ half} = (fun c : Curve => c.part r v) ⁻¹' {c : Curve | Disjoint c.trace halfᶜ} := by
    ext c
    show _ ↔ Disjoint (c.part r v).trace halfᶜ
    rw [N15_1.trace_part c h0 h h1, disjoint_compl_right_iff_subset]; rfl
  rw [e]; exact measurable_partAt r v h2

/-- **The pieces are a measurable condition.** -/
theorem measurable_piecesQ (d : ℕ → ℂ) : MeasurableSet {p : Curve × (ℕ → Curve) | PiecesQ d p.1 p.2} := by
  have hct : Countable (countableBasis Sph) := (countable_countableBasis Sph).to_subtype
  have e : {p : Curve × (ℕ → Curve) | PiecesQ d p.1 p.2} = ⋂ r : ℚ, ⋂ u : ℚ, ⋂ v : ℚ, ⋂ B : countableBasis Sph,
      {p : Curve × (ℕ → Curve) | ((0 : ℝ) < r ∧ (r : ℝ) < u ∧ (u : ℝ) < v ∧ (v : ℝ) < 1) → p.1.run '' Icc (r : ℝ) v ⊆ half →
        p.1.run r ∈ B.1 → ∃ i, pt (d i) ∈ B.1 ∧ ∃ t : ℚ, ((r : ℝ) < t ∧ (t : ℝ) < u) ∧ Sub (p.1.part t v) (p.2 i)} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h r u v B hh h1 h2
      obtain ⟨i, h3, t, h4, h5, h6⟩ := h r u v hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 B.1 B.2 h1 h2
      exact ⟨i, h3, t, ⟨h4, h5⟩, h6⟩
    · intro h r u v h1 h2 h3 h4 B hB h5 h6
      obtain ⟨i, h7, t, ⟨h8, h9⟩, h10⟩ := h r u v ⟨B, hB⟩ ⟨h1, h2, h3, h4⟩ h5 h6
      exact ⟨i, h7, t, h8, h9, h10⟩
  rw [e]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => MeasurableSet.iInter fun B => ?_
  by_cases hh : (0 : ℝ) < r ∧ (r : ℝ) < u ∧ (u : ℝ) < v ∧ (v : ℝ) < 1
  · have hB : MeasurableSet B.1 := (isOpen_of_mem_countableBasis B.2).measurableSet
    have m1 : MeasurableSet {p : Curve × (ℕ → Curve) | p.1.run '' Icc (r : ℝ) v ⊆ half} :=
      measurable_fst (measurable_in_half r v hh.1.le (hh.2.1.trans hh.2.2.1).le hh.2.2.2.le)
    have m2 : MeasurableSet {p : Curve × (ℕ → Curve) | p.1.run r ∈ B.1} :=
      measurable_fst (N10_9Fin.measurable_run r hB)
    have m3 : MeasurableSet {p : Curve × (ℕ → Curve) | ∃ i, pt (d i) ∈ B.1 ∧ ∃ t : ℚ, ((r : ℝ) < t ∧ (t : ℝ) < u) ∧
        Sub (p.1.part t v) (p.2 i)} := by
      have e2 : {p : Curve × (ℕ → Curve) | ∃ i, pt (d i) ∈ B.1 ∧ ∃ t : ℚ, ((r : ℝ) < t ∧ (t : ℝ) < u) ∧ Sub (p.1.part t v) (p.2 i)} =
          ⋃ i : ℕ, ⋃ t : ℚ, {p : Curve × (ℕ → Curve) | (pt (d i) ∈ B.1 ∧ (r : ℝ) < t ∧ (t : ℝ) < u) ∧ Sub (p.1.part t v) (p.2 i)} := by
        ext p
        simp only [mem_setOf_eq, mem_iUnion]
        exact ⟨fun ⟨i, h1, t, h2, h3⟩ => ⟨i, t, ⟨h1, h2⟩, h3⟩, fun ⟨i, t, ⟨h1, h2⟩, h3⟩ => ⟨i, h1, t, h2, h3⟩⟩
      rw [e2]
      refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter ?_
      have m4 : Measurable fun p : Curve × (ℕ → Curve) => (p.1.part t v, p.2 i) :=
        ((measurable_partAt t v).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact m4 measurable_sub
    refine (m1.compl.union (m2.compl.union m3)).congr ?_
    ext p
    simp only [mem_union, mem_compl_iff, mem_setOf_eq]
    exact ⟨fun h _ h1 h2 => h.elim (fun h => absurd h1 h) fun h => h.elim (fun h => absurd h2 h) id, fun h => by
      by_cases h1 : p.1.run '' Icc (r : ℝ) v ⊆ half
      · by_cases h2 : p.1.run r ∈ B.1
        · exact .inr (.inr (h hh h1 h2))
        · exact .inr (.inl h2)
      · exact .inl h1⟩
  · refine MeasurableSet.univ.congr ?_
    ext p; exact ⟨fun _ h => absurd h hh, fun _ => trivial⟩

variable {c R₀ : Curve} {d : ℕ → ℂ} {R : ℕ → Curve}

theorem part_start (c : Curve) (a b : ℝ) : (c.part a b).start = c.run a := by
  rw [part_eq_partOf, N4_3Rep.start_ofRaw]
  show partOf c.rep a b 0 = _
  have h1 := N17_2Glue.partRaw_apply c a b 0
  have h2 : partOf c.rep a b = N17_2Glue.partRaw c a b := by
    ext s; rw [N17_2Glue.partRaw_apply, N17_2Window.run_eq]; rfl
  rw [h2, h1]
  congr 1; simp

theorem Sub.same {t v : ℝ} (ht : 0 ≤ t) (htv : t ≤ v) (hv : v ≤ 1) (h : Sub (c.part t v) R₀) :
    ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧ Same c t v R₀ q q' := by
  obtain ⟨q, q', h1, h2, h3, h4⟩ := h
  refine ⟨q, q', h1, h2, h3, ?_, ?_⟩
  · rw [← part_start c t v, h4, part_start]
  · rw [← N15_1.trace_part c ht htv hv, h4, N15_1.trace_part R₀ h1 h2 h3]

/-- **The same stretch is the same curve.** -/
theorem Same.part_eq {c d : Curve} {t v t' v' : ℝ} (h : Same c t v d t' v') (hc : c.Simple) (hd : d.Simple) (ht : 0 ≤ t) (htv : t ≤ v)
    (hv : v ≤ 1) (ht' : 0 ≤ t') (htv' : t' ≤ v') (hv' : v' ≤ 1) : c.part t v = d.part t' v' := by
  obtain ⟨φ, hφ, hm, h0, h1, hB, hd'⟩ := h.clock hc hd ht htv hv ht' htv' hv'
  have hs : ∀ u : unitInterval, t + (v - t) * (u : ℝ) ∈ Icc t v := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  rcases eq_or_lt_of_le htv' with e | e
  · have e' : t = v := hB.injOn ⟨le_rfl, htv⟩ ⟨htv, le_rfl⟩ (by rw [h0, h1, e])
    subst e' e
    rw [N4_5B.part_eq, N4_5B.part_eq]
    congr 1
    ext u
    show c.run _ = d.run _
    simp only [sub_self, zero_mul, add_zero]
    exact h.1
  · have hpos : 0 < v' - t' := by linarith
    let ψ : unitInterval → unitInterval := fun u => ⟨(φ (t + (v - t) * u) - t') / (v' - t'), by
      have := hB.mapsTo (hs u)
      constructor
      · exact div_nonneg (by linarith [this.1]) hpos.le
      · rw [div_le_one hpos]; linarith [this.2]⟩
    rw [N4_5B.part_eq, N4_5B.part_eq]
    refine N6_3.ofRaw_comp_mono (ψ := ψ) ?_ ?_ ?_ ?_ fun u => ?_
    · refine Continuous.subtype_mk ?_ _
      have h2 : Continuous fun u : unitInterval => φ (t + (v - t) * (u : ℝ)) :=
        hφ.comp_continuous (by fun_prop) hs
      exact (h2.sub continuous_const).div_const _
    · intro u w huw
      refine Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right ?_ hpos.le)
      have : φ (t + (v - t) * u) ≤ φ (t + (v - t) * w) := hm.monotoneOn (hs u) (hs w) (by
        have : (u : ℝ) ≤ w := huw
        nlinarith)
      linarith
    · apply Subtype.ext; simp [ψ, h0]
    · apply Subtype.ext
      show (φ (t + (v - t) * 1) - t') / (v' - t') = 1
      rw [mul_one, add_sub_cancel, h1, div_self hpos.ne']
    · show c.run (t + (v - t) * u) = d.run (t' + (v' - t') * ((φ (t + (v - t) * u) - t') / (v' - t')))
      rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel, hd' _ (hs u)]

theorem Pieces.rat (hc : c.Simple) (hR : ∀ i, (R i).Simple) (h : Pieces c d R) : PiecesQ d c R := by
  intro r u v h0 h1 h2 h3 B hB hin hrB
  obtain ⟨i, t, ht, q, q', hq, hqq, hq', hd, hS⟩ := h r u v h0 h1 h2 h3 hin B ((isOpen_of_mem_countableBasis hB).mem_nhds hrB)
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_rat_btwn ht.2
  have ht0 : 0 ≤ t := (h0.trans ht.1).le
  obtain ⟨m, hm, -, hS'⟩ := hS.init hc (hR i) ht0 (ht.2.trans h2).le h3.le hq hqq hq' (t := t₁) ⟨ht₁.le, (ht₁'.trans h2).le⟩
  exact ⟨i, hd, t₁, ht.1.trans ht₁, ht₁', m, q', hq.trans hm.1, hm.2, hq',
    hS'.part_eq hc (hR i) (ht0.trans ht₁.le) (ht₁'.trans h2).le h3.le (hq.trans hm.1) hm.2 hq'⟩

theorem PiecesQ.pieces (hc : c.Simple) (hR : ∀ i, (R i).Simple) (h : PiecesQ d c R) : Pieces c d R := by
  intro r u v h0 h1 h2 h3 hin O hO
  have hop : IsOpen half := N17_2Far.isOpen_half
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r₁ : ℚ, (r₁ : ℝ) ∈ Ioo r u ∧ c.run r₁ ∈ interior O := by
    have h4 : ∀ᶠ x in 𝓝 r, c.run x ∈ interior O := (cont c).continuousAt.eventually (interior_mem_nhds.2 hO)
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h4
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min h1 (lt_add_of_pos_right r hε))
    refine ⟨q, ⟨hq, hq'.trans_le (min_le_left _ _)⟩, h5 ?_⟩
    have := hq'.trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨u₁, hu₁, hu₁'⟩ := exists_rat_btwn hr₁.2
  obtain ⟨v₁, hv₁, hv₁', hin₁⟩ : ∃ v₁ : ℚ, v < v₁ ∧ (v₁ : ℝ) < 1 ∧ ∀ x ∈ Icc v (v₁ : ℝ), c.run x ∈ half := by
    have h4 : ∀ᶠ x in 𝓝 v, c.run x ∈ half :=
      (cont c).continuousAt.eventually (hop.mem_nhds (hin ⟨v, ⟨(h1.trans h2).le, le_rfl⟩, rfl⟩))
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h4
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min h3 (lt_add_of_pos_right v hε))
    refine ⟨q, hq, hq'.trans_le (min_le_left _ _), fun x hx => h5 ?_⟩
    have := hx.2.trans_lt (hq'.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1]
  obtain ⟨B, hB, hrB, hBO⟩ := (isBasis_countableBasis Sph).exists_subset_of_mem_open hr₁' isOpen_interior
  have hr₁0 : (0 : ℝ) < r₁ := h0.trans hr₁.1
  have hall : c.run '' Icc (r₁ : ℝ) v₁ ⊆ half := by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x v with h4 | h4
    · exact hin ⟨x, ⟨hr₁.1.le.trans hx.1, h4⟩, rfl⟩
    · exact hin₁ x ⟨h4, hx.2⟩
  obtain ⟨i, hi, t, ht, ht', hS⟩ := h r₁ u₁ v₁ hr₁0 hu₁ ((hu₁'.trans h2).trans hv₁) hv₁' B hB hall hrB
  have ht0 : (0 : ℝ) ≤ t := (hr₁0.trans ht).le
  have htv : (t : ℝ) ≤ v := ((ht'.trans hu₁').trans h2).le
  obtain ⟨q, q', h5, h6, h7, h8⟩ := hS.same ht0 (htv.trans hv₁.le) hv₁'.le
  obtain ⟨m, hm, h9, -⟩ := h8.init hc (hR i) ht0 (htv.trans hv₁.le) hv₁'.le h5 h6 h7 (t := v) ⟨htv, hv₁.le⟩
  exact ⟨i, t, ⟨hr₁.1.trans ht, ht'.trans hu₁'⟩, q, m, h5, hm.1, hm.2.trans h7,
    mem_of_superset ((isOpen_of_mem_countableBasis hB).mem_nhds hi) (hBO.trans interior_subset) |> mem_of_mem_nhds, h9⟩

end IGBlueprint.Lib.N43_4Fin
