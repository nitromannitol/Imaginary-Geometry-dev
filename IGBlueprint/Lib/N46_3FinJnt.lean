import IGBlueprint.Lib.N34_5FinMesDom
import IGBlueprint.Lib.N34_5FinReaJ
import IGBlueprint.Lib.N46_3FinShf

/-!
# Node 46.3: paths of a random variable which are measurable in the sample and the time together

`joint_cont`: a path which is continuous in time and measurable at each time. `joint_win`: a decreasing path of windows which is continuous
from the right. `region_right`: the domains of a traversal are such a path. `std_wp`: the space of fields modulo a period is standard.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N22_1Fin (StdAe)

section Joint

variable {Ω Y : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Rational times which decrease to a time. -/
theorem exists_down (s : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun n => (q n : ℝ)) atTop (𝓝 s) := by
  have h : s ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast s
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 h
  choose q hq using hu
  exact ⟨q, by simpa only [hq] using hl⟩

/-- **A continuous path.** -/
theorem joint_cont [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {f : Ω → ℝ → Y} (h1 : ∀ s, AEMeasurable (fun x => f x s) P) (h2 : ∀ᵐ x ∂P, Continuous (f x)) :
    ∃ G : Ω × ℝ → Y, Measurable G ∧ ∀ᵐ x ∂P, ∀ t, f x t = G (x, t) := by
  set N : Set Ω := toMeasurable P {x | ¬ (Continuous (f x) ∧ ∀ q : ℚ, f x q = (h1 q).mk _ x)} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (h2.and (ae_all_iff.2 fun q : ℚ => (h1 q).ae_eq_mk))
  have hN1 : ∀ x ∉ N, Continuous (f x) ∧ ∀ q : ℚ, f x q = (h1 q).mk _ x := fun x hx => by
    by_contra h; exact hx (subset_toMeasurable _ _ h)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  let y₀ : Y := Classical.arbitrary Y
  let g : ℝ → Ω → Y := fun t x => if x ∈ N then y₀ else f x t
  have g1 : ∀ x, Continuous fun t => g t x := fun x => by
    by_cases hx : x ∈ N
    · simp only [g, ite_eq_left hx]; exact continuous_const
    · simp only [g, ite_eq_right hx]; exact (hN1 x hx).1
  have g2 : ∀ t, Measurable (g t) := fun t => by
    obtain ⟨q, hq⟩ := exists_down t
    refine measurable_of_tendsto_metrizable (f := fun n x => if x ∈ N then y₀ else (h1 (q n)).mk _ x)
      (fun n => Measurable.ite hNm measurable_const (h1 _).measurable_mk) (tendsto_pi_nhds.2 fun x => ?_)
    refine (((g1 x).tendsto t).comp hq).congr fun n => ?_
    show g (q n) x = _
    by_cases hx : x ∈ N
    · simp only [g, ite_eq_left hx]
    · simp only [g, ite_eq_right hx]; exact (hN1 x hx).2 _
  refine ⟨fun p => g p.2 p.1, (measurable_uncurry_of_continuous_of_measurable g1 g2).comp measurable_swap, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx t
  show _ = g t x
  simp only [g, ite_eq_right hx]

/-- **A decreasing path of windows**, continuous from the right. -/
theorem joint_win {W : Ω → ℝ → Window} (h1 : ∀ s, AEMeasurable (fun x => W x s) P)
    (h2 : ∀ᵐ x ∂P, Antitone (W x) ∧ ∀ s, ∀ K : Set ℂ, IsCompact K → K ⊆ points (W x s) → ∃ t > s, K ⊆ points (W x t)) :
    ∃ G : Ω × ℝ → Window, Measurable G ∧ ∀ᵐ x ∂P, ∀ t, W x t = G (x, t) := by
  set A : Ω → Prop := fun x => Antitone (W x) ∧ ∀ s, ∀ K : Set ℂ, IsCompact K → K ⊆ points (W x s) → ∃ t > s, K ⊆ points (W x t) with hA
  set N : Set Ω := toMeasurable P {x | ¬ (A x ∧ ∀ q : ℚ, W x q = (h1 q).mk _ x)} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (h2.and (ae_all_iff.2 fun q : ℚ => (h1 q).ae_eq_mk))
  have hN1 : ∀ x ∉ N, A x ∧ ∀ q : ℚ, W x q = (h1 q).mk _ x := fun x hx => by
    by_contra h; exact hx (subset_toMeasurable _ _ h)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  refine ⟨fun p => if p.1 ∈ N then ⊥ else W p.1 p.2, N34_5FinPrj.meas_of_sub fun K hK => ?_, ?_⟩
  · have e : {p : Ω × ℝ | K ⊆ points (if p.1 ∈ N then ⊥ else W p.1 p.2)} = ({p | p.1 ∈ N} ∩ {_p | K ⊆ points (⊥ : Window)}) ∪
        ({p | p.1 ∈ N}ᶜ ∩ ⋃ q : ℚ, {p : Ω × ℝ | p.2 < (q : ℝ)} ∩ {p : Ω × ℝ | K ⊆ points ((h1 q).mk _ p.1)}) := by
      ext p
      by_cases hp : p.1 ∈ N
      · show K ⊆ points (ite _ _ _) ↔ _
        rw [ite_eq_left hp]
        exact ⟨fun h => Or.inl ⟨hp, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hp h.1⟩
      · show K ⊆ points (ite _ _ _) ↔ _
        rw [ite_eq_right hp]
        obtain ⟨⟨a1, a2⟩, a3⟩ := hN1 _ hp
        constructor
        · intro h
          obtain ⟨t, ht, h3⟩ := a2 _ K hK h
          obtain ⟨q, h4, h5⟩ := exists_rat_btwn ht
          refine Or.inr ⟨hp, mem_iUnion.2 ⟨q, h4, ?_⟩⟩
          show K ⊆ points ((h1 q).mk _ p.1)
          rw [← a3 q]; exact h3.trans (a1 h5.le)
        · rintro (h | ⟨-, h⟩)
          · exact absurd h.1 hp
          · obtain ⟨q, h4, h5⟩ := mem_iUnion.1 h
            have h5 : K ⊆ points ((h1 q).mk _ p.1) := h5
            rw [← a3 q] at h5
            exact h5.trans (a1 (le_of_lt h4))
    rw [e]
    have m1 : MeasurableSet {p : Ω × ℝ | p.1 ∈ N} := measurable_fst hNm
    exact (m1.inter (MeasurableSet.const _)).union (m1.compl.inter (MeasurableSet.iUnion fun q =>
      (measurableSet_lt measurable_snd measurable_const).inter
        (((h1 q).measurable_mk.comp measurable_fst) (measurableSet_subset_window hK))))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx t
    simp only [ite_eq_right hx]

end Joint

/-- The domains do not jump down. -/
theorem region_right {d : InwardLift} (hd : d.valid) (hc : d.clock) : Antitone (fun s => win (d.regionAt s)) ∧
    ∀ s, ∀ K : Set ℂ, IsCompact K → K ⊆ points (win (d.regionAt s)) → ∃ t > s, K ⊆ points (win (d.regionAt t)) := by
  have hp := fun s => N45_1Fin.points_region hd s
  refine ⟨fun s t h => ?_, fun s K hK h => ?_⟩
  · show points (win (d.regionAt t)) ⊆ points (win (d.regionAt s))
    rw [hp, hp]; exact N45_1Fin.dom_anti hd ((phys_mono hc).monotone h)
  by_cases hne : K.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; exact ⟨s + 1, by linarith, empty_subset _⟩
  have h0 : (0 : ℂ) ∈ points (win (d.regionAt s)) := by
    rw [hp] at h ⊢
    obtain ⟨z, hz⟩ := hne
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, h hz⟩)
  have hpre : IsPreconnected (points (win (d.regionAt s))) := by rw [hp]; exact isPreconnected_connectedComponentIn
  obtain ⟨n, hn⟩ := N34_5FinMes.exists_code hpre h0 hK h
  set c := sn (win (d.regionAt s)) n with hcd
  have h1 : kSet c ⊆ (d.X '' Iic (d.phys s))ᶜ := by
    refine (kSet_sn_subset _ n).trans ?_
    rw [hp]; exact connectedComponentIn_subset _ _
  have hX := hd.1.comp (phys_cont hc)
  have h2 : d.X (d.phys s) ∈ (kSet c)ᶜ := fun h => h1 h (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  have h3 : ∀ᶠ r in 𝓝 s, d.X (d.phys r) ∈ (kSet c)ᶜ := (hX.tendsto s) ((isCompact_kSet c).isClosed.isOpen_compl.mem_nhds h2)
  obtain ⟨ε, he, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨s + ε / 2, by linarith, ?_⟩
  rw [hp]
  refine hn.trans (connectedComponentIn_mono _ fun z hz => ?_)
  have hz := oSet_subset_kSet c hz
  rintro ⟨r', hr', rfl⟩
  obtain ⟨r, rfl⟩ := phys_surj hc r'
  have hr : r ≤ s + ε / 2 := (phys_mono hc).le_iff_le.1 hr'
  by_cases hrs : r ≤ s
  · exact h1 hz (mem_image_of_mem _ (mem_Iic.2 ((phys_mono hc).monotone hrs)))
  · push Not at hrs
    exact h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hz

/-- The space of fields modulo a period. -/
theorem std_wp {r : ℝ} (hr : 0 < r) (P : Measure (WPField r)) : StdAe P := by
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  exact ⟨PlaneField, inferInstance, this, fun g => g.rep, reduceField r, N21_2.measurable_rep hr, N21_2.measurable_reduce _,
    ae_of_all _ fun g => N21_2.reduce_rep hr g⟩

end IGBlueprint.Lib.N46_3Fin
