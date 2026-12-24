import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N36_2FinWidDck
import IGBlueprint.Lib.N29_1RationalTransfer
import IGBlueprint.Lib.N78_TrlFinLft

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 7048 to 7069, 7071 to 7686, with text and names unchanged,
over the common words `N78_1FinWrd`. The good set of pairs. -/

section
/-! The one declaration of the seed measurability files that is not in the words of 78.1, copied word for word. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (P : Measure DirectedPair)

/-- PART A. The lens of the seed exists on a set which is measurable up to a null set, and there the seed in its chart is a
point of the upper half plane which depends measurably on the paths. (The lens is the component of the seed; its chart is
fixed up to a dilation by its two ends and the dilation by `Lens.scaled`.) -/
def SeedMeasurable (e : Exp) (j : Bool) : Prop :=
  NullMeasurableSet {x : DirectedPair | ∃ l, lensProp e x j l} P ∧
  AEMeasurable (fun x => chartSeed e x j) (P.restrict {x | ∃ l, lensProp e x j l}) ∧
  ∀ᵐ x ∂ P, (∃ l, lensProp e x j l) → chartSeed e x j ∈ H

end IGBlueprint.E3
end

section
/-! The good set of pairs for node 78.1: both chosen lifts are ordered. It is analytic, described
by Borel conditions on witnesses, and it has full measure under the resampling hypothesis. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N74_1Ray

local notation "I" => unitInterval

instance instBorelSph : BorelSpace Sph := ⟨rfl⟩

instance instSecondSph : SecondCountableTopology Sph := CurveBorel.sph_secondCountable

instance instPolishSph : PolishSpace Sph := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact inferInstance

instance instPolishRaw : PolishSpace RawCurve := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact inferInstance

instance instPolishPath : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _

/-! ### Borel conditions on a line -/

/-- The projection of a closed set along a σ-compact space is Borel. -/
theorem meas_ex {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] {S : Set (X × Y)} (hS : IsClosed S) : Measurable fun x => ∃ y, (x, y) ∈ S := by
  refine measurableSet_setOfPred.1 ?_
  have e : {x | ∃ y, (x, y) ∈ S} = ⋃ n, Prod.fst ''
      ((fun q : X × compactCovering Y n => (q.1, (q.2 : Y))) ⁻¹' S) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering y
      exact ⟨n, (x, ⟨y, hn⟩), hy, rfl⟩
    · rintro ⟨n, ⟨x', y⟩, hy, rfl⟩; exact ⟨y, hy⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  have : CompactSpace (compactCovering Y n) := isCompact_iff_compactSpace.1 (isCompact_compactCovering Y n)
  exact isClosedMap_fst_of_compactSpace _ (hS.preimage (by fun_prop))

/-- A dense sequence of points of a proper line is enough for a closed bound. -/
theorem le_of_rat {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ q : ℚ, (q : ℝ) ≤ a → f q ≤ b)
    {s : ℝ} (hs : s ≤ a) : f s ≤ b := by
  have h1 : Iio a ⊆ f ⁻¹' Iic b := by
    have h2 : Iio a ∩ range (Rat.cast : ℚ → ℝ) ⊆ f ⁻¹' Iic b := by
      rintro _ ⟨hq, q, rfl⟩
      exact h q (le_of_lt hq)
    exact (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio).trans
      (closure_minimal h2 (isClosed_Iic.preimage hf))
  have h3 := closure_minimal h1 (isClosed_Iic.preimage hf)
  rw [closure_Iio] at h3
  exact h3 hs

theorem tendsto_bot_iff {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f atBot atBot ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -(m : ℝ) → f q ≤ -(n : ℝ) := by
  constructor
  · intro h n
    obtain ⟨a, ha⟩ := eventually_atBot.1 (tendsto_atBot.1 h (-(n : ℝ)))
    obtain ⟨m, hm⟩ := exists_nat_ge (-a)
    exact ⟨m, fun q hq => ha q (by linarith)⟩
  · intro h
    refine tendsto_atBot.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    obtain ⟨m, hm⟩ := h n
    refine eventually_atBot.2 ⟨-(m : ℝ), fun s hs => ?_⟩
    exact (le_of_rat hf hm hs).trans (by linarith)

theorem tendsto_top_iff {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f atTop atTop ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (m : ℝ) ≤ q → (n : ℝ) ≤ f q := by
  have e : Tendsto f atTop atTop ↔ Tendsto (fun s => -f (-s)) atBot atBot := by
    constructor
    · intro h
      exact tendsto_neg_atTop_atBot.comp (h.comp tendsto_neg_atBot_atTop)
    · intro h
      have := tendsto_neg_atBot_atTop.comp (h.comp tendsto_neg_atTop_atBot)
      simpa [Function.comp_def] using this
  rw [e, tendsto_bot_iff (by fun_prop)]
  refine forall_congr' fun n => exists_congr fun m => ?_
  constructor
  · intro h q hq
    have := h (-q) (by push_cast; linarith)
    simp only [Rat.cast_neg, neg_neg] at this
    linarith
  · intro h q hq
    have := h (-q) (by push_cast; linarith)
    simp only [Rat.cast_neg] at this
    linarith

theorem meas_ev {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) (s : ℝ) :
    Measurable fun ω => F ω s :=
  (continuous_eval_const s).measurable.comp hF

theorem meas_proper : MeasurableSet {f : C(ℝ, ℂ) | ProperLine f} := by
  have e : {f : C(ℝ, ℂ) | ProperLine f} = {f | (¬ ∃ q : {q : ℝ × ℝ // q.1 < q.2}, f q.1.1 = f q.1.2) ∧
      (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -(m : ℝ) → (f q).re ≤ -(n : ℝ)) ∧
      (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (m : ℝ) ≤ q → (n : ℝ) ≤ (f q).re)} := by
    ext f
    have hc : Continuous fun s => (f s).re := Complex.continuous_re.comp f.continuous
    simp only [mem_ofPred_eq]
    rw [← tendsto_bot_iff hc, ← tendsto_top_iff hc]
    constructor
    · intro h
      exact ⟨fun ⟨q, hq⟩ => q.2.ne (h.inj hq), h.lo, h.hi⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨f.continuous, fun s t hst => ?_, h2, h3⟩
      rcases lt_trichotomy s t with h | h | h
      · exact absurd ⟨⟨(s, t), h⟩, hst⟩ h1
      · exact h
      · exact absurd ⟨⟨(t, s), h⟩, hst.symm⟩ h1
  rw [e]
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
  · refine Measurable.not ?_
    have : LocallyCompactSpace {q : ℝ × ℝ // q.1 < q.2} :=
      (isOpen_lt continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace
    have hS : IsClosed {z : C(ℝ, ℂ) × {q : ℝ × ℝ // q.1 < q.2} | z.1 z.2.1.1 = z.1 z.2.1.2} :=
      isClosed_eq (continuous_eval.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
        (continuous_eval.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    exact meas_ex hS
  · refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun q => ?_
    refine Measurable.imp measurable_const (measurableSet_setOfPred.1 ?_)
    exact measurableSet_le (Complex.measurable_re.comp (meas_ev measurable_id q)) measurable_const
  · refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun q => ?_
    refine Measurable.imp measurable_const (measurableSet_setOfPred.1 ?_)
    exact measurableSet_le measurable_const (Complex.measurable_re.comp (meas_ev measurable_id q))

theorem meas_down {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) {z : Ω → ℂ}
    (hz : Measurable z) : MeasurableSet {ω | ProperLine (F ω) ∧ z ω ∈ downSet (F ω)} := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_mem_downSet (f := fun ω => ⇑(F ω)) (fun q => meas_ev hF q) hz
  have e : {ω | ProperLine (F ω) ∧ z ω ∈ downSet (F ω)} = F ⁻¹' {f | ProperLine f} ∩ E := by
    ext ω
    exact and_congr_right fun h => (he ω h).symm
  rw [e]
  exact (hF meas_proper).inter hE

theorem meas_up {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) {z : Ω → ℂ}
    (hz : Measurable z) : MeasurableSet {ω | ProperLine (F ω) ∧ z ω ∈ upSet (F ω)} := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_mem_upSet' (f := fun ω => ⇑(F ω)) (fun q => meas_ev hF q) hz
  have e : {ω | ProperLine (F ω) ∧ z ω ∈ upSet (F ω)} = F ⁻¹' {f | ProperLine f} ∩ E := by
    ext ω
    exact and_congr_right fun h => (he ω h).symm
  rw [e]
  exact (hF meas_proper).inter hE

/-- Inclusion of one side of a line in the same side of another, tested on countably many points. -/
theorem side_sub {S S' T R : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) (hT' : IsOpen S')
    (hd : Disjoint T S') (hcov : T ∪ S' = Rᶜ) (hR : ∀ w ∈ S, w ∉ R)
    (hD : ∀ i, denseSeq ℂ i ∈ S → denseSeq ℂ i ∈ T) : S ⊆ T := by
  intro z hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hS z hz
  obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_mem_open Metric.isOpen_ball ⟨z, Metric.mem_ball_self hε⟩
  have hsub : Metric.ball z ε ⊆ T ∪ S' := fun w hw => hcov ▸ hR w (hb hw)
  exact (convex_ball z ε).isPreconnected.subset_left_of_subset_union hT hT' hd hsub
    ⟨_, hi, hD i (hb hi)⟩ (Metric.mem_ball_self hε)

theorem not_mem_range_of_open {g : ℝ → ℂ} (hg : Continuous g) {S : Set ℂ} (hS : IsOpen S)
    (h : ∀ q : ℚ, g q ∉ S) : ∀ w ∈ S, w ∉ range g := by
  rintro _ hw ⟨t, rfl⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hS.preimage hg) ⟨t, hw⟩
  exact h q hq

theorem below_iff {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) :
    Below f g ↔ (∀ i, denseSeq ℂ i ∈ downSet f → denseSeq ℂ i ∈ downSet g) ∧
      (∀ i, denseSeq ℂ i ∈ upSet g → denseSeq ℂ i ∈ upSet f) ∧
      (∀ q : ℚ, g q ∉ downSet f) ∧ (∀ q : ℚ, f q ∉ upSet g) := by
  obtain ⟨fu, fd, fdis, fcov, -, -, -, -⟩ := hf.sides
  obtain ⟨gu, gd, gdis, gcov, -, -, -, -⟩ := hg.sides
  constructor
  · intro h
    refine ⟨fun i hi => h.1 hi, fun i hi => h.2 hi, fun q hq => ?_, fun q hq => ?_⟩
    · have : g q ∈ (range g)ᶜ := gcov ▸ Or.inr (h.1 hq)
      exact this (mem_range_self _)
    · have : f q ∈ (range f)ᶜ := fcov ▸ Or.inl (h.2 hq)
      exact this (mem_range_self _)
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · exact side_sub fd gd gu gdis.symm (by rw [union_comm]; exact gcov)
        (not_mem_range_of_open hg.cont fd h3) h1
    · exact side_sub gu fu fd fdis fcov (not_mem_range_of_open hf.cont gu h4) h2

theorem meas_below {Ω : Type} [MeasurableSpace Ω] {F G : Ω → C(ℝ, ℂ)} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧ Below (F ω) (G ω)} := by
  have e : {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧ Below (F ω) (G ω)} =
      {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧
        (∀ i, (ProperLine (F ω) ∧ denseSeq ℂ i ∈ downSet (F ω)) →
          (ProperLine (G ω) ∧ denseSeq ℂ i ∈ downSet (G ω))) ∧
        (∀ i, (ProperLine (G ω) ∧ denseSeq ℂ i ∈ upSet (G ω)) →
          (ProperLine (F ω) ∧ denseSeq ℂ i ∈ upSet (F ω))) ∧
        (∀ q : ℚ, ¬ (ProperLine (F ω) ∧ G ω q ∈ downSet (F ω))) ∧
        (∀ q : ℚ, ¬ (ProperLine (G ω) ∧ F ω q ∈ upSet (G ω)))} := by
    ext ω
    refine and_congr_right fun hf => and_congr_right fun hg => ?_
    rw [below_iff hf hg]
    simp only [hf, hg, true_and]
  rw [e]
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ ?_)))))
  · exact measurableSet_setOfPred.1 (hF meas_proper)
  · exact measurableSet_setOfPred.1 (hG meas_proper)
  · exact Measurable.forall fun i => Measurable.imp (measurableSet_setOfPred.1 (meas_down hF measurable_const))
      (measurableSet_setOfPred.1 (meas_down hG measurable_const))
  · exact Measurable.forall fun i => Measurable.imp (measurableSet_setOfPred.1 (meas_up hG measurable_const))
      (measurableSet_setOfPred.1 (meas_up hF measurable_const))
  · exact Measurable.forall fun q => (measurableSet_setOfPred.1 (meas_down hF (meas_ev hG q))).not
  · exact Measurable.forall fun q => (measurableSet_setOfPred.1 (meas_up hG (meas_ev hF q))).not

/-- A line has no arc inside another, tested at rational times. -/
def Cut (f g : ℝ → ℂ) : Prop :=
  ∀ a b : ℚ, a < b → ∃ c : ℚ, a < c ∧ c < b ∧ ¬ ∀ n : ℕ, ∃ s : ℚ, ‖g s - f c‖ < 1 / ((n : ℝ) + 1)

theorem mem_range_iff_rat {g : ℝ → ℂ} (hg : ProperLine g) (w : ℂ) :
    w ∈ range g ↔ ∀ n : ℕ, ∃ s : ℚ, ‖g s - w‖ < 1 / ((n : ℝ) + 1) := by
  have hcl : IsClosed (range g) := by
    have h : range g = (upSet g ∪ downSet g)ᶜ := by
      obtain ⟨-, -, -, hcov, -⟩ := hg.sides
      rw [hcov, compl_compl]
    rw [h]
    exact (hg.sides.1.union hg.sides.2.1).isClosed_compl
  constructor
  · rintro ⟨t, rfl⟩ n
    have ho : IsOpen {s | ‖g s - g t‖ < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt (hg.cont.sub continuous_const).norm continuous_const
    exact Rat.denseRange_cast.exists_mem_open ho ⟨t, show ‖g t - g t‖ < _ by
      rw [sub_self, norm_zero]; positivity⟩
  · intro h
    rw [← hcl.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, hs⟩ := h n
    refine ⟨g s, mem_range_self _, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hs.trans hn

theorem cut_iff {f g : ℝ → ℂ} (hf : Continuous f) (hg : ProperLine g) :
    (∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g) ↔ Cut f g := by
  have hcl : IsOpen (range g)ᶜ := by
    obtain ⟨hu, hd, -, hcov, -⟩ := hg.sides
    rw [← hcov]; exact hu.union hd
  constructor
  · intro h a b hab
    obtain ⟨_, ⟨u, hu, rfl⟩, hn⟩ := not_subset.1 (h a b (Rat.cast_lt.2 hab))
    have ho : IsOpen (f ⁻¹' (range g)ᶜ) := hcl.preimage hf
    have hu' : u ∈ closure (Ioo (a : ℝ) b) := by
      rw [closure_Ioo (Rat.cast_lt.2 hab).ne]; exact hu
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hu' _ ho hn
    obtain ⟨c, hc⟩ := Rat.denseRange_cast.exists_mem_open (ho.inter isOpen_Ioo) ⟨v, hv1, hv2⟩
    exact ⟨c, Rat.cast_lt.1 hc.2.1, Rat.cast_lt.1 hc.2.2, fun h => hc.1 ((mem_range_iff_rat hg _).2 h)⟩
  · intro h s t hst hs
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hst
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    obtain ⟨c, hc1, hc2, hc⟩ := h a b (Rat.cast_lt.1 hb1)
    refine hc ((mem_range_iff_rat hg _).1 (hs (mem_image_of_mem _ ⟨?_, ?_⟩)))
    · exact ha1.le.trans (Rat.cast_le.2 hc1.le)
    · exact (Rat.cast_le.2 hc2.le).trans hb2.le

theorem meas_cut {Ω : Type} [MeasurableSpace Ω] {F G : Ω → C(ℝ, ℂ)} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | Cut (F ω) (G ω)} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun a => Measurable.forall fun b =>
    Measurable.imp measurable_const (Measurable.exists fun c => Measurable.and measurable_const
      (Measurable.and measurable_const (Measurable.not (Measurable.forall fun n => Measurable.exists fun s => ?_)))))
  exact measurableSet_setOfPred.1 (measurableSet_lt ((meas_ev hG s).sub (meas_ev hF c)).norm measurable_const)

/-- `deck 1` of a path. -/
def dk1 (f : C(ℝ, ℂ)) : C(ℝ, ℂ) := ⟨deck 1 ∘ f, by
  have h : Continuous (deck 1) := by unfold deck; fun_prop
  exact h.comp f.continuous⟩

@[simp] theorem coe_dk1 (f : C(ℝ, ℂ)) : (dk1 f : ℝ → ℂ) = deck 1 ∘ f := rfl

theorem meas_dk1 : Measurable dk1 := by
  have h : Continuous (deck 1) := by unfold deck; fun_prop
  have h2 : Continuous fun f : C(ℝ, ℂ) => (⟨deck 1, h⟩ : C(ℂ, ℂ)).comp f := ContinuousMap.continuous_postcomp _
  exact h2.measurable

theorem meas_core {Ω : Type} [MeasurableSpace Ω] {F G : Ω → C(ℝ, ℂ)} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | Core (F ω) (G ω)} := by
  have hF1 : Measurable fun ω => dk1 (F ω) := meas_dk1.comp hF
  have e : {ω | Core (F ω) (G ω)} = {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧ Below (F ω) (G ω)} ∩
      {ω | ProperLine (G ω) ∧ ProperLine (dk1 (F ω)) ∧ Below (G ω) (dk1 (F ω))} ∩
      {ω | Cut (F ω) (G ω)} ∩ {ω | Cut (G ω) (dk1 (F ω))} := by
    ext ω
    constructor
    · intro h
      have h1 : ProperLine (dk1 (F ω)) := proper_deck h.lf 1
      exact ⟨⟨⟨⟨h.lf, h.lg, h.lo⟩, h.lg, h1, h.hi⟩, (cut_iff (F ω).continuous h.lg).1 h.n1⟩,
        (cut_iff (G ω).continuous h1).1 h.n2⟩
    · rintro ⟨⟨⟨⟨lf, lg, lo⟩, -, h1, hi⟩, c1⟩, c2⟩
      exact ⟨lf, lg, lo, hi, (cut_iff (F ω).continuous lg).2 c1, (cut_iff (G ω).continuous h1).2 c2⟩
  rw [e]
  exact (((meas_below hF hG).inter (meas_below hG hF1)).inter (meas_cut hF hG)).inter (meas_cut hG hF1)

/-! ### Lifts from witnesses -/

/-- The packed path of a lift, with its ends. -/
def arcF (f : ℝ → ℂ) (t : ℝ) : Sph := expPacked (pt (lineArc f t))

/-- The passage along a whole line. -/
def pas (f : ℝ → ℂ) : Passage := ⟨univ, f, 0, 0⟩

theorem line_pas {f : ℝ → ℂ} (h : ProperLine f) : (pas f).line := ⟨rfl, h.cont, h.inj, h.lo, h.hi⟩

/-- A lift of `A` with its raw path. -/
structure Lifted (A : Curve) (L : C(ℝ, ℂ)) (r : RawCurve) : Prop where
  proper : ProperLine L
  code : Curve.ofRaw r = A
  vals : ∀ n, r (denseSeq I n) = arcF L (denseSeq I n)

theorem Lifted.all {A : Curve} {L : C(ℝ, ℂ)} {r : RawCurve} (h : Lifted A L r) (u : I) : r u = arcF L u := by
  have hc : Continuous fun u : I => arcF L u := (exp_arc_cont h.proper).domRestrict
  exact congrFun (Continuous.ext_on (denseRange_denseSeq I) r.continuous hc (by
    rintro _ ⟨n, rfl⟩; exact h.vals n)) u

theorem Lifted.lifts {A : Curve} {L : C(ℝ, ℂ)} {r : RawCurve} (h : Lifted A L r) : (pas L).lifts A := by
  refine ⟨line_pas h.proper, ?_⟩
  rw [exp_fun (a := pas L) h.proper, ← h.code]
  exact N1_2.ofFun_eq_ofRaw h.all

theorem lifted_of_lifts {a : Passage} {A : Curve} (h : a.lifts A) :
    ∃ (L : C(ℝ, ℂ)) (r : RawCurve), (L : ℝ → ℂ) = a.pos ∧ Lifted A L r := by
  have pa := (proper_of_line h.1).1
  let r : RawCurve := ⟨fun u => arcF a.pos u, (exp_arc_cont pa).domRestrict⟩
  refine ⟨⟨a.pos, pa.cont⟩, r, rfl, pa, ?_, fun n => rfl⟩
  rw [← h.2, exp_fun pa]
  exact (N1_2.ofFun_eq_ofRaw (q := r) fun _ => rfl).symm

theorem cont_squeeze : Continuous squeeze := by
  unfold squeeze
  exact (continuous_const.mul Real.continuous_arctan).div_const _

theorem cont_packed : Continuous packed := by
  unfold packed
  refine OnePoint.continuous_coe.comp ?_
  have h1 : Continuous fun z : ℂ => squeeze z.re := cont_squeeze.comp Complex.continuous_re
  have h2 : Continuous fun z : ℂ => squeeze z.im := cont_squeeze.comp Complex.continuous_im
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)

theorem meas_unpack : Measurable unpack := by
  have hinj : Function.Injective packed := Function.LeftInverse.injective (g := unpack) IGBlueprint.Lib.N29_5.unpack_packed
  have he : MeasurableEmbedding packed := cont_packed.measurableEmbedding hinj
  have h : unpack = Function.extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hinj.extend_apply, IGBlueprint.Lib.N29_5.unpack_packed]
      rfl
    · rw [Function.extend_apply' _ _ _ hx]
      unfold unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

theorem meas_arc (u : ℝ) : Measurable fun L : C(ℝ, ℂ) => arcF L u := by
  have hp : Measurable expPacked := by
    unfold expPacked
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp meas_unpack)
  refine hp.comp (OnePoint.continuous_coe.measurable.comp ?_)
  unfold lineArc
  by_cases h0 : u ≤ 0
  · simp only [if_pos h0]; exact measurable_const
  by_cases h1 : 1 ≤ u
  · simp only [if_neg h0, if_pos h1]; exact measurable_const
  · simp only [if_neg h0, if_neg h1]
    exact (continuous_pk.comp (continuous_eval_const _)).measurable

theorem meas_lifted {Ω : Type} [MeasurableSpace Ω] {A : Ω → Curve} {L : Ω → C(ℝ, ℂ)} {r : Ω → RawCurve}
    (hA : Measurable A) (hL : Measurable L) (hr : Measurable r) : MeasurableSet {ω | Lifted (A ω) (L ω) (r ω)} := by
  have e : {ω | Lifted (A ω) (L ω) (r ω)} = {ω | ProperLine (L ω) ∧ Curve.ofRaw (r ω) = A ω ∧
      ∀ n, r ω (denseSeq I n) = arcF (L ω) (denseSeq I n)} := by
    ext ω
    exact ⟨fun h => ⟨h.proper, h.code, h.vals⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  have h1 : Measurable fun ω => Curve.ofRaw (r ω) := CurveBorel.continuous_ofRaw.measurable.comp hr
  refine measurableSet_setOfPred.2 (Measurable.and (measurableSet_setOfPred.1 (hL meas_proper))
    (Measurable.and (measurableSet_setOfPred.1 (measurableSet_eq_fun h1 hA)) (Measurable.forall fun n => ?_)))
  exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((continuous_eval_const _).measurable.comp hr)
    ((meas_arc _).comp hL))

/-! ### The normalisation of the held lift -/

/-- `τ` is the first time at which the real part of `L` is not negative, and the height there is normalised. -/
def Norm (L : C(ℝ, ℂ)) (τ : ℝ) : Prop :=
  0 ≤ (L τ).re ∧ (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (q : ℝ) ≤ τ - 1 / ((n : ℝ) + 1) → (L q).re ≤ -(1 / ((m : ℝ) + 1))) ∧
    (L τ).im ∈ Ico 0 fullTurn

theorem Norm.least {L : C(ℝ, ℂ)} {τ : ℝ} (h : Norm L τ) : IsLeast {s | 0 ≤ (L s).re} τ := by
  refine ⟨h.1, fun s hs => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  obtain ⟨m, hm⟩ := h.2.1 n
  have := le_of_rat (f := fun s => (L s).re) (Complex.continuous_re.comp L.continuous) hm
    (s := s) (by linarith)
  have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  change 0 ≤ (L s).re at hs
  linarith

theorem norm_of {L : C(ℝ, ℂ)} (hL : ProperLine L)
    (h : (L (sInf {s | 0 ≤ (L s).re})).im ∈ Ico 0 fullTurn) : Norm L (sInf {s | 0 ≤ (L s).re}) := by
  set τ := sInf {s | 0 ≤ (L s).re} with hτ
  have hc : Continuous fun s => (L s).re := Complex.continuous_re.comp L.continuous
  have hne : {s | 0 ≤ (L s).re}.Nonempty :=
    (tendsto_atTop.1 hL.hi 0).exists
  obtain ⟨b, hb⟩ := eventually_atBot.1 (tendsto_atBot.1 hL.lo (-1))
  have hbd : BddBelow {s | 0 ≤ (L s).re} := by
    refine ⟨b, fun s hs => ?_⟩
    by_contra hlt
    have := hb s (le_of_not_ge hlt)
    change (L s).re ≤ -1 at this
    change 0 ≤ (L s).re at hs
    linarith
  have hmem : τ ∈ {s | 0 ≤ (L s).re} := (isClosed_le continuous_const hc).csInf_mem hne hbd
  have hneg : ∀ s < τ, (L s).re < 0 := fun s hs => by
    by_contra h0
    exact absurd (csInf_le hbd (show s ∈ {s | 0 ≤ (L s).re} from not_lt.1 h0)) (not_le.2 hs)
  refine ⟨hmem, fun n => ?_, h⟩
  set c := τ - 1 / ((n : ℝ) + 1) with hcdef
  have hcτ : c < τ := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨δ, hδ, hbound⟩ : ∃ δ > 0, ∀ s ≤ c, (L s).re ≤ -δ := by
    obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := min b c) (b := c)).exists_isMaxOn
      (nonempty_Icc.2 (min_le_right _ _)) hc.continuousOn
    have hxneg := hneg x (hx.2.trans_lt hcτ)
    refine ⟨min 1 (-(L x).re), lt_min one_pos (neg_pos.2 hxneg), fun s hs => ?_⟩
    rcases le_or_gt (min b c) s with h1 | h1
    · have := hmax ⟨h1, hs⟩
      change (L s).re ≤ (L x).re at this
      have := min_le_right (1 : ℝ) (-(L x).re)
      linarith
    · have h2 : s ≤ b := h1.le.trans (min_le_left _ _)
      have := hb s h2
      change (L s).re ≤ -1 at this
      have := min_le_left (1 : ℝ) (-(L x).re)
      linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, fun q hq => (hbound q hq).trans (neg_le_neg hm.le)⟩

theorem meas_norm {Ω : Type} [MeasurableSpace Ω] {L : Ω → C(ℝ, ℂ)} {τ : Ω → ℝ} (hL : Measurable L)
    (hτ : Measurable τ) : MeasurableSet {ω | Norm (L ω) (τ ω)} := by
  have he : Measurable fun ω => L ω (τ ω) := continuous_eval.measurable.comp (hL.prodMk hτ)
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (Complex.measurable_re.comp he))
  · refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun q =>
      Measurable.imp ?_ ?_
    · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (hτ.sub_const _))
    · exact measurableSet_setOfPred.1 (measurableSet_le (Complex.measurable_re.comp (meas_ev hL q)) measurable_const)
  · exact measurableSet_setOfPred.1 ((Complex.measurable_im.comp he) measurableSet_Ico)

/-- The held lift is normalised. -/
theorem held_norm {a : Passage} {A : Curve} (ha : a.lifts A) :
    (heldLift A).lifts A ∧ ((heldLift A).pos (sInf {s | 0 ≤ ((heldLift A).pos s).re})).im ∈ Ico 0 fullTurn := by
  have pa := (proper_of_line ha.1).1
  refine Classical.epsilon_spec (p := fun a : Passage => a.lifts A ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn) ?_
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hT (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im 0
  have hpn := proper_deck pa n
  refine ⟨pas (deck n ∘ a.pos), ⟨line_pas hpn, ?_⟩, ?_⟩
  · rw [exp_fun (a := pas (deck n ∘ a.pos)) hpn, ← ha.2, exp_fun pa]
    refine N1_2.ofFun_congr fun t _ => ?_
    change expPacked (pt (lineArc (deck n ∘ a.pos) t)) = expPacked (pt (lineArc a.pos t))
    rw [N36_2Fin.arc_deck (j := n) (f := a.pos) (g := deck n ∘ a.pos) rfl, N36_2Fin.expPacked_dk]
  · have e (s : ℝ) : ((pas (deck n ∘ a.pos)).pos s).re = (a.pos s).re := by
      show (deck n (a.pos s)).re = _; simp [deck]
    simp only [e]
    have e2 (s : ℝ) : ((pas (deck n ∘ a.pos)).pos s).im = (a.pos s).im + n • fullTurn := by
      show (deck n (a.pos s)).im = _; simp [deck]; ring
    rw [e2]
    simpa using hn

/-! ### The good set -/

/-- The witnesses: two lines, two raw paths, the first time of the first line. -/
abbrev Wt := (C(ℝ, ℂ) × C(ℝ, ℂ)) × (RawCurve × RawCurve) × ℝ

def Wit (x : DirectedPair) (w : Wt) : Prop :=
  Lifted x.1 w.1.1 w.2.1.1 ∧ Lifted x.2 w.1.2 w.2.1.2 ∧ Norm w.1.1 w.2.2 ∧ Core w.1.1 w.1.2

/-- The two chosen lifts are ordered. -/
def Good (x : DirectedPair) : Prop := orderedLifts (liftA x) (liftB x) x

theorem wit_of_good {x : DirectedPair} (h : Good x) :
    ∃ w : Wt, Wit x w ∧ (liftA x).pos = w.1.1 ∧ (liftB x).pos = w.1.2 := by
  have h' : orderedLifts (liftA x) (liftB x) x := h
  have ha : (liftA x).lifts x.1 := h'.1
  have hb : (liftB x).lifts x.2 := h'.2.1
  obtain ⟨L, r1, hL, l1⟩ := lifted_of_lifts ha
  obtain ⟨M, r2, hM, l2⟩ := lifted_of_lifts hb
  have hn := (held_norm ha).2
  change ((liftA x).pos (sInf {s | 0 ≤ ((liftA x).pos s).re})).im ∈ Ico 0 fullTurn at hn
  rw [← hL] at hn
  have hc := core_of_ordered h'
  rw [← hL, ← hM] at hc
  exact ⟨((L, M), (r1, r2), sInf {s | 0 ≤ (L s).re}), ⟨l1, l2, norm_of l1.proper hn, hc⟩, hL.symm, hM.symm⟩

theorem good_of_wit {x : DirectedPair} {w : Wt} (h : Wit x w) :
    Good x ∧ ∃ o o' : ℝ ≃o ℝ, (liftA x).pos = w.1.1 ∘ o ∧ (liftB x).pos = w.1.2 ∘ o' := by
  obtain ⟨⟨L, M⟩, ⟨r1, r2⟩, τ⟩ := w
  obtain ⟨l1, l2, hN, hc⟩ := h
  dsimp only at l1 l2 hN hc ⊢
  set a := liftA x with hadef
  have hha := held_norm l1.lifts
  have ha : a.lifts x.1 := hha.1
  obtain ⟨n, o, ho⟩ := lift_unique l1.lifts ha
  change a.pos = deck n ∘ L ∘ o at ho
  have hn0 : n = 0 := by
    have hre (s : ℝ) : (a.pos s).re = (L (o s)).re := by
      rw [ho]; simp [deck]
    have hleast : IsLeast {s | 0 ≤ (a.pos s).re} (o.symm τ) := by
      refine ⟨?_, fun s hs => ?_⟩
      · change 0 ≤ (a.pos (o.symm τ)).re
        rw [hre, o.apply_symm_apply]
        exact hN.1
      · have h1 : τ ≤ o s := hN.least.2 (show o s ∈ {s | 0 ≤ (L s).re} by
          change 0 ≤ (L (o s)).re
          rw [← hre]; exact hs)
        simpa using o.symm.monotone h1
    have h2 : (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn := hha.2
    rw [hleast.csInf_eq] at h2
    have h3 : (a.pos (o.symm τ)).im = (L τ).im + n * fullTurn := by
      rw [ho]; simp [deck]; try ring
    rw [h3] at h2
    have hT : 0 < fullTurn := by unfold fullTurn; positivity
    obtain ⟨m, -, huniq⟩ := existsUnique_add_zsmul_mem_Ico hT (L τ).im 0
    have e1 := huniq n (by simpa using h2)
    have e2 := huniq 0 (by simpa using hN.2.2)
    rw [e1, e2]
  rw [hn0, deck_zero_comp] at ho
  -- a lift of the second curve in order with the held lift
  have pM : ProperLine (M ∘ o) := proper_time hc.lg o
  have hb0 : (pas (M ∘ o)).lifts x.2 := by
    refine ⟨line_pas pM, ?_⟩
    rw [packed_time (a := pas M) (b := pas (M ∘ o)) hc.lg o rfl]
    exact l2.lifts.2
  have hc0 : Core a.pos (pas (M ∘ o)).pos := by
    rw [ho]; exact hc.time o o
  have hord : orderedLifts a (pas (M ∘ o)) (x.1, x.2) := ordered_of_core ha hb0 hc0
  have hspec : (relativeLift a x.2).lifts x.2 ∧ orderedLifts a (relativeLift a x.2) (a.packedLine.map expPacked, x.2) :=
    Classical.epsilon_spec (p := fun b : Passage => b.lifts x.2 ∧ orderedLifts a b (a.packedLine.map expPacked, x.2))
      ⟨pas (M ∘ o), hb0, by rw [ha.2]; exact hord⟩
  rw [ha.2] at hspec
  have hgood : Good x := hspec.2
  refine ⟨hgood, o, ?_⟩
  obtain ⟨m, o', ho'⟩ := lift_unique l2.lifts hspec.1
  change (liftB x).pos = deck m ∘ M ∘ o' at ho'
  have hm0 : m = 0 := by
    have c1 : Core a.pos (liftB x).pos := core_of_ordered (show orderedLifts a (liftB x) x from hgood)
    rw [ho, ho'] at c1
    have c2 := c1.time (OrderIso.refl ℝ) (o.trans o'.symm)
    have e : (deck m ∘ M ∘ o') ∘ (o.trans o'.symm) = deck m ∘ (M ∘ o) := by
      funext t; simp
    rw [e] at c2
    have e' : (L ∘ o) ∘ (OrderIso.refl ℝ) = L ∘ o := rfl
    rw [e'] at c2
    exact (hc.time o o).sheet c2
  rw [hm0, deck_zero_comp] at ho'
  exact ⟨o', ho, ho'⟩

theorem meas_wit {Ω : Type} [MeasurableSpace Ω] {x : Ω → DirectedPair} {w : Ω → Wt} (hx : Measurable x)
    (hw : Measurable w) : MeasurableSet {ω | Wit (x ω) (w ω)} := by
  have hL : Measurable fun ω => (w ω).1.1 := hw.fst.fst
  have hM : Measurable fun ω => (w ω).1.2 := hw.fst.snd
  exact (meas_lifted hx.fst hL hw.snd.fst.fst).inter ((meas_lifted hx.snd hM hw.snd.fst.snd).inter
    ((meas_norm hL hw.snd.snd).inter (meas_core hL hM)))

theorem analytic_good : AnalyticSet {x : DirectedPair | Good x} := by
  have e : {x : DirectedPair | Good x} = Prod.fst '' {z : DirectedPair × Wt | Wit z.1 z.2} := by
    ext x
    constructor
    · intro h
      obtain ⟨w, hw, -⟩ := wit_of_good h
      exact ⟨(x, w), hw, rfl⟩
    · rintro ⟨⟨y, w⟩, hw, rfl⟩
      exact (good_of_wit hw).1
  rw [e]
  exact (meas_wit measurable_fst measurable_snd).analyticSet_image measurable_fst

/-- Under resampling almost every pair is good. -/
theorem ae_good (p : PairParameters) (P : Measure DirectedPair) (h : OrderedResampling p P) :
    ∀ᵐ x ∂ P, Good x := by
  have : IsProbabilityMeasure P := h.1
  obtain ⟨K, hG, hR⟩ := h.2.2.1
  have hQ : NullMeasurableSet {x : DirectedPair | Good x} P :=
    InteractingSLE.analyticSet_nullMeasurableSet analytic_good P
  obtain ⟨E, hE, hEm, hEe⟩ := hQ.compl.exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ ω ∂ P, (ω.1, ω.2) ∈ Eᶜ := by
    refine N1_1.ae_of_given hG hEm.compl ?_
    filter_upwards [hR] with A hA
    filter_upwards [hA.2.2.2] with B hB
    exact fun hmem => hE hmem hB.1
  have h2 : P E = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with ω hω using hω
  have h3 : P {x : DirectedPair | Good x}ᶜ = 0 := by rw [← measure_congr hEe]; exact h2
  exact h3

end IGBlueprint.SeedM
end
