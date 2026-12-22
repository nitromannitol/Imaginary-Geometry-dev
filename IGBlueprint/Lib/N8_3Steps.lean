import IGBlueprint.S08Data
import IGBlueprint.Lib.N8_1StageAlign
import IGBlueprint.Lib.N8_2Up
import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N15_1RetD
import IGBlueprint.Lib.N8_3LaterCut

/-!
# Node 8.3: measurability, tail events and the two deterministic steps of the assembly
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3.Root

open IGBlueprint IGBlueprint.Lib.N8_1StageAlign IGBlueprint.Lib.N8_2Up

/-- The trace reaches radius `D` while alive and later returns to radius `B`. -/
def returnSet (B D : ℝ) : Set Stage :=
  {c | ∃ t : ℝ≥0, (t : ℝ≥0∞) < c.life ∧ ‖c.η t‖ = D ∧ (∀ u < t, ‖c.η u‖ < D) ∧
    ∃ u : ℝ≥0, t ≤ u ∧ ‖c.η u‖ ≤ B}

/-! ## Elementary facts -/

theorem prob_stage {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (stageLaw k w) :=
  IGBlueprint.Lib.StageLaw.isProbabilityMeasure_of_isStageLaw
    (IGBlueprint.Lib.N2_6.isStageLaw_stageLaw hk hw)

theorem gen_cont {a : Stage} (ha : a ∈ IGBlueprint.Lib.N4_6Gen.Gen) :
    (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧ a.generated ∧ Continuous a.η :=
  ⟨⟨ha.1.1.1, ha.1.1.2.1⟩, IGBlueprint.Lib.N4_6Gen.generated_of_mem ha, ha.1.1.2.2⟩

theorem meas_eta (t : ℝ≥0) : Measurable fun a : Stage => a.η t := by
  obtain ⟨-, -, -, hη, -, -⟩ := IGBlueprint.Lib.N1_1.stage_meas
  exact (measurable_pi_apply t).comp hη

theorem meas_W (t : ℝ≥0) : Measurable fun a : Stage => a.W t := by
  obtain ⟨hW, -, -, -, -, -⟩ := IGBlueprint.Lib.N1_1.stage_meas
  exact (measurable_pi_apply t).comp hW

theorem meas_life : Measurable fun a : Stage => a.life := by
  obtain ⟨-, -, hlife, -, -, -⟩ := IGBlueprint.Lib.N1_1.stage_meas
  exact hlife

/-- Values at the rational times up to a rational time determine the path up to that time. -/
theorem eq_upto {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℝ≥0 → X}
    (hf : Continuous f) (hg : Continuous g) {t : ℚ} (ht : 0 < (t : ℝ).toNNReal)
    (h : ∀ q : ℚ, (q : ℝ).toNNReal ≤ (t : ℝ).toNNReal → f (q : ℝ).toNNReal = g (q : ℝ).toNNReal) :
    ∀ u ≤ (t : ℝ).toNNReal, f u = g u := by
  have hd : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (show Function.Surjective Real.toNNReal from fun x => ⟨x, Real.toNNReal_coe⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hsub : Iio (t : ℝ).toNNReal ⊆ {u | f u = g u} := by
    refine (hd.open_subset_closure_inter isOpen_Iio).trans ?_
    refine closure_minimal ?_ (isClosed_eq hf hg)
    rintro _ ⟨hu, q, rfl⟩
    exact h q (le_of_lt hu)
  intro u hu
  have := closure_minimal hsub (isClosed_eq hf hg)
  exact this (by rw [closure_Iio' (a := (t : ℝ).toNNReal) ⟨0, ht⟩]; exact hu)

/-- A closed bound at the rational times from a rational time on holds at all later times. -/
theorem le_from {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : ℝ} {t : ℚ}
    (h : ∀ q : ℚ, (t : ℝ).toNNReal ≤ (q : ℝ).toNNReal → C ≤ f (q : ℝ).toNNReal) :
    ∀ u, (t : ℝ).toNNReal ≤ u → C ≤ f u := by
  have hd : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (show Function.Surjective Real.toNNReal from fun x => ⟨x, Real.toNNReal_coe⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hsub : Ioi (t : ℝ).toNNReal ⊆ {u | C ≤ f u} := by
    refine (hd.open_subset_closure_inter isOpen_Ioi).trans ?_
    refine closure_minimal ?_ (isClosed_le continuous_const hf)
    rintro _ ⟨hu, q, rfl⟩
    exact h q (le_of_lt hu)
  intro u hu
  have := closure_minimal hsub (isClosed_le continuous_const hf)
  rw [closure_Ioi] at this
  exact this hu

/-- A rational time in a nonempty open interval of times. -/
theorem rat_between {a b : ℝ≥0} (hab : a < b) :
    ∃ q : ℚ, a < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  have h0 : (0 : ℝ) ≤ q := a.coe_nonneg.trans h1.le
  refine ⟨q, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]; exact h1
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]; exact h2

/-! ## The two tail events of the limit walk -/

/-- The walk stops and its trace leaves radius `N`. -/
def bigStop (N : ℕ) : Set Stage := {a | a.life < ⊤ ∧ ∃ q : ℚ, (N : ℝ) < ‖a.η (q : ℝ).toNNReal‖}

/-- The walk survives and its trace returns to radius `C` after radius `N`. -/
def lateReturn (C : ℝ) (N : ℕ) : Set Stage :=
  {a | a.life = ⊤ ∧ ((N : ℝ) < ‖a.η 0‖ ∨ ∃ s u : ℚ, (s : ℝ).toNNReal ≤ (u : ℝ).toNNReal ∧
    (N : ℝ) < ‖a.η (s : ℝ).toNNReal‖ ∧ ‖a.η (u : ℝ).toNNReal‖ < C)}

theorem meas_bigStop (N : ℕ) : MeasurableSet (bigStop N) := by
  have h : bigStop N = {a : Stage | a.life < ⊤} ∩
      ⋃ q : ℚ, {a : Stage | (N : ℝ) < ‖a.η (q : ℝ).toNNReal‖} := by
    ext a; simp [bigStop]
  rw [h]
  exact (measurableSet_lt meas_life measurable_const).inter
    (MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (meas_eta _).norm)

theorem meas_lateReturn (C : ℝ) (N : ℕ) : MeasurableSet (lateReturn C N) := by
  have h : lateReturn C N = {a : Stage | a.life = ⊤} ∩ ({a : Stage | (N : ℝ) < ‖a.η 0‖} ∪
      ⋃ s : ℚ, ⋃ u : ℚ, ⋃ _ : (s : ℝ).toNNReal ≤ (u : ℝ).toNNReal,
        ({a : Stage | (N : ℝ) < ‖a.η (s : ℝ).toNNReal‖} ∩
          {a : Stage | ‖a.η (u : ℝ).toNNReal‖ < C})) := by
    ext a
    simp only [lateReturn, mem_setOf_eq, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
  rw [h]
  refine (measurableSet_eq_fun meas_life measurable_const).inter
    ((measurableSet_lt measurable_const (meas_eta _).norm).union ?_)
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ => ?_
  exact (measurableSet_lt measurable_const (meas_eta _).norm).inter
    (measurableSet_lt (meas_eta _).norm measurable_const)

theorem tail_small {μ : Measure Stage} [IsFiniteMeasure μ] (hμ : ∀ᵐ a ∂μ, a ∈ IGBlueprint.Lib.N4_6Gen.Gen)
    {S : ℕ → Set Stage} (hm : ∀ N, MeasurableSet (S N)) (ha : Antitone S)
    (he : ∀ a ∈ IGBlueprint.Lib.N4_6Gen.Gen, ∃ N, a ∉ S N) :
    Tendsto (fun N => μ (S N)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun N => (hm N).nullMeasurableSet) ha
    ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ N, S N) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hμ)
    intro a haS hG
    obtain ⟨N, hN⟩ := he a hG
    exact hN (mem_iInter.1 haS N)
  rwa [h0] at h

theorem anti_bigStop : Antitone bigStop := fun N M h a ha => by
  obtain ⟨h1, q, hq⟩ := ha
  exact ⟨h1, q, lt_of_le_of_lt (by exact_mod_cast h) hq⟩

theorem anti_lateReturn (C : ℝ) : Antitone (lateReturn C) := fun N M h a ha => by
  obtain ⟨h1, h2⟩ := ha
  have h' : (N : ℝ) ≤ M := by exact_mod_cast h
  refine ⟨h1, ?_⟩
  rcases h2 with h2 | ⟨s, u, hsu, hs, hu⟩
  · exact Or.inl (lt_of_le_of_lt h' h2)
  · exact Or.inr ⟨s, u, hsu, lt_of_le_of_lt h' hs, hu⟩

theorem exists_not_bigStop (a : Stage) (ha : a ∈ IGBlueprint.Lib.N4_6Gen.Gen) :
    ∃ N, a ∉ bigStop N := by
  obtain ⟨-, hg, hη⟩ := gen_cont ha
  rcases eq_or_ne a.life ⊤ with htop | htop
  · exact ⟨0, fun h => h.1.ne htop⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a.life.toNNReal)).exists_bound_of_continuousOn
    hη.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, fun ⟨_, q, hq⟩ => ?_⟩
  have hb : ‖a.η (q : ℝ).toNNReal‖ ≤ M := by
    rcases le_total (q : ℝ).toNNReal a.life.toNNReal with h | h
    · exact hM _ ⟨zero_le, h⟩
    · have hle : a.life ≤ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal htop]; exact_mod_cast h
      rw [hg.2.2.1 _ hle]
      exact hM _ ⟨zero_le, le_rfl⟩
  linarith

theorem norm_atTop {a : Stage} (hg : a.generated) (htop : a.life = ⊤) :
    Tendsto (fun t => ‖a.η t‖) atTop atTop :=
  IGBlueprint.Lib.N2_8Transfer.tendsto_norm_of_pole (hg.2.2.2 htop)

theorem exists_not_lateReturn (C : ℝ) (a : Stage) (ha : a ∈ IGBlueprint.Lib.N4_6Gen.Gen) :
    ∃ N, a ∉ lateReturn C N := by
  obtain ⟨-, hg, hη⟩ := gen_cont ha
  rcases eq_or_ne a.life ⊤ with htop | htop
  swap
  · exact ⟨0, fun h => htop h.1⟩
  obtain ⟨U, hU⟩ := eventually_atTop.1 ((norm_atTop hg htop).eventually_ge_atTop C)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := U)).exists_bound_of_continuousOn
    hη.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, fun ⟨_, h⟩ => ?_⟩
  rcases h with h | ⟨s, u, hsu, hs, hu⟩
  · exact absurd (hM 0 ⟨le_rfl, zero_le⟩) (not_le.2 (hN.trans h))
  have huU : (u : ℝ).toNNReal ≤ U := by
    by_contra hc
    exact absurd (hU _ (le_of_lt (not_le.1 hc))) (not_le.2 hu)
  exact absurd (hM _ ⟨zero_le, hsu.trans huU⟩) (not_le.2 (hN.trans hs))

/-! ## The measurable good set on completion -/

/-- A rational cut time seen on the rational times. -/
def cutSet (B L : ℝ) : Set (Stage × Stage) :=
  {p | p.1 ∈ IGBlueprint.Lib.N4_6Gen.Gen ∧ p.2 ∈ IGBlueprint.Lib.N4_6Gen.Gen ∧
    ∃ t : ℚ, 0 < (t : ℝ).toNNReal ∧ ((((t : ℝ).toNNReal : ℝ≥0)) : ℝ≥0∞) < p.2.life ∧
      (∀ q : ℚ, (q : ℝ).toNNReal ≤ (t : ℝ).toNNReal →
        p.1.η (q : ℝ).toNNReal = p.2.η (q : ℝ).toNNReal ∧
        p.1.W (q : ℝ).toNNReal = p.2.W (q : ℝ).toNNReal) ∧
      (∀ q : ℚ, (t : ℝ).toNNReal ≤ (q : ℝ).toNNReal →
        B + 1 ≤ ‖p.1.η (q : ℝ).toNNReal‖ ∧ B + 1 ≤ ‖p.2.η (q : ℝ).toNNReal‖) ∧
      (p.2.life < ⊤ → ∀ m : ℕ, p.2.life ≤ (m : ℝ≥0∞) →
        (p.2.η (m : ℝ≥0)).im = 0 ∧ (p.2.η (m : ℝ≥0)).re ≤ -L)}

theorem meas_cutSet (B L : ℝ) : MeasurableSet (cutSet B L) := by
  have h1 : Measurable fun p : Stage × Stage => p.2.life := meas_life.comp measurable_snd
  have e1 : ∀ t, Measurable fun p : Stage × Stage => p.1.η t := fun t => (meas_eta t).comp measurable_fst
  have e2 : ∀ t, Measurable fun p : Stage × Stage => p.2.η t := fun t => (meas_eta t).comp measurable_snd
  have w1 : ∀ t, Measurable fun p : Stage × Stage => p.1.W t := fun t => (meas_W t).comp measurable_fst
  have w2 : ∀ t, Measurable fun p : Stage × Stage => p.2.W t := fun t => (meas_W t).comp measurable_snd
  refine measurableSet_setOf.2 ?_
  refine Measurable.and
    (measurableSet_setOf.1 (measurable_fst IGBlueprint.Lib.N4_6Gen.measurableSet_gen))
    (Measurable.and
      (measurableSet_setOf.1 (measurable_snd IGBlueprint.Lib.N4_6Gen.measurableSet_gen))
      (Measurable.exists fun t => ?_))
  refine Measurable.and measurable_const (Measurable.and
    (measurableSet_setOf.1 (measurableSet_lt measurable_const h1)) (Measurable.and
    (Measurable.forall fun q => Measurable.imp measurable_const (Measurable.and
      (measurableSet_setOf.1 (measurableSet_eq_fun (e1 _) (e2 _)))
      (measurableSet_setOf.1 (measurableSet_eq_fun (w1 _) (w2 _))))) (Measurable.and
    (Measurable.forall fun q => Measurable.imp measurable_const (Measurable.and
      (measurableSet_setOf.1 (measurableSet_le measurable_const (e1 _).norm))
      (measurableSet_setOf.1 (measurableSet_le measurable_const (e2 _).norm))))
    (Measurable.imp (measurableSet_setOf.1 (measurableSet_lt h1 measurable_const))
      (Measurable.forall fun m => Measurable.imp
        (measurableSet_setOf.1 (measurableSet_le h1 measurable_const)) (Measurable.and
        (measurableSet_setOf.1 (measurableSet_eq_fun (Complex.measurable_im.comp (e2 _))
          measurable_const))
        (measurableSet_setOf.1 (measurableSet_le (Complex.measurable_re.comp (e2 _))
          measurable_const))))))))

theorem commonCut_of_mem {B L : ℝ} {a c : Stage} (h : (a, c) ∈ cutSet B L) :
    CommonCut B L a c := by
  obtain ⟨ha, hc, t, ht, htl, heq, hfar, hend⟩ := h
  obtain ⟨⟨haW, -⟩, -, haη⟩ := gen_cont ha
  obtain ⟨⟨hcW, -⟩, hcg, hcη⟩ := gen_cont hc
  refine ⟨(t : ℝ).toNNReal, ht, htl, fun u hu => ⟨?_, ?_⟩, fun u hu => ⟨?_, ?_⟩, fun hl => ?_⟩
  · exact eq_upto haη hcη ht (fun q hq => (heq q hq).1) u hu
  · exact eq_upto haW hcW ht (fun q hq => (heq q hq).2) u hu
  · have := le_from haη.norm (C := B + 1) (fun q hq => (hfar q hq).1) u hu
    linarith
  · have := le_from hcη.norm (C := B + 1) (fun q hq => (hfar q hq).2) u hu
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_gt (c.life.toNNReal)
    have hle : c.life ≤ (m : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hl.ne]; exact_mod_cast hm.le
    obtain ⟨him, hre⟩ := hend hl m hle
    refine ⟨(c.η (m : ℝ≥0)).re, hre, ?_⟩
    have hz : c.η c.life.toNNReal = ((c.η (m : ℝ≥0)).re : ℂ) := by
      rw [← hcg.2.2.1 (m : ℝ≥0) hle]
      exact Complex.ext (by simp) (by simpa using him)
    rw [Stage.endPoint, if_neg hl.ne, hz]
    rfl

/-! ## The two deterministic steps -/

/-- A stopping walk: alignment passes to the walk with the far mark. -/
theorem align_step {w v : Word} {ε R : ℝ} {a b c : Stage} (hε : ε ≤ 1)
    (hab : AlignAt w v ε a b) (hbc : AgreeWithin v (2 * R) b c) (ha : a.life < ⊤)
    (hR : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ ≤ R) : AlignAt w v ε a c := by
  obtain ⟨d, hd, hdε, hdm, hlife, hpath, hpos⟩ := hab
  have hd2 : (d : ℝ) ≤ 2 := by
    have := (abs_le.1 (hdε.trans hε)).2; linarith
  have hbtop : b.life < ⊤ := by
    rw [hlife]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ha
  have hdd : (d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero _ hd.ne'
  have hnorm : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ b.life → ‖b.η t‖ ≤ 2 * R := by
    intro t ht
    have hs : ((t / d ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
      have h1 : d ^ 2 * (t / d ^ 2) ≤ d ^ 2 * a.life.toNNReal := by
        rw [mul_div_cancel₀ _ hdd, ← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_pow,
          ENNReal.coe_toNNReal ha.ne, ← hlife]
        exact ht
      rw [← ENNReal.coe_toNNReal ha.ne, ENNReal.coe_le_coe]
      exact le_of_mul_le_mul_left h1 (pos_iff_ne_zero.2 hdd)
    have h := (hpath _ hs).1
    rw [mul_div_cancel₀ _ hdd] at h
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.coe_nonneg]
    exact mul_le_mul hd2 (hR _ hs) (norm_nonneg _) zero_le_two
  have hag : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ b.life →
      (t : ℝ≥0∞) ≤ c.life ∧ c.η t = b.η t ∧ c.W t = b.W t ∧ ((t : ℝ≥0∞) = b.life → c.life = b.life) := by
    intro t ht
    obtain ⟨h1, h2, h3, -, h5⟩ := hbc t ht (fun u hu => hnorm u (le_trans (by exact_mod_cast hu) ht))
    exact ⟨h1, h2, h3, h5⟩
  have hcl : c.life = b.life := by
    have ht0 : ((b.life.toNNReal : ℝ≥0) : ℝ≥0∞) = b.life := ENNReal.coe_toNNReal hbtop.ne
    exact (hag _ ht0.le).2.2.2 ht0
  refine ⟨d, hd, hdε, hdm, hcl.trans hlife, fun t ht => ?_, hpos⟩
  have htb : (((d ^ 2 * t : ℝ≥0)) : ℝ≥0∞) ≤ b.life := by
    rw [hlife, ENNReal.coe_mul, ENNReal.coe_pow]; gcongr
  obtain ⟨-, h2, h3, -⟩ := hag _ htb
  exact ⟨h2.trans (hpath t ht).1, h3.trans (hpath t ht).2⟩

theorem agree_mono {v : Word} {R R' : ℝ} {a b : Stage} (h : AgreeWithin v R' a b) (hR : R ≤ R') :
    AgreeWithin v R a b := fun t ht hb => h t ht fun u hu => (hb u hu).trans hR

/-- The first time a continuous function reaches a level above its start. -/
theorem first_hit {f : ℝ≥0 → ℝ} (hf : Continuous f) {R : ℝ} (h0 : f 0 < R)
    (hne : ∃ t, R ≤ f t) :
    ∃ τ : ℝ≥0, 0 < τ ∧ f τ = R ∧ (∀ u < τ, f u < R) ∧ ∀ u ≤ τ, f u ≤ R := by
  set S : Set ℝ≥0 := {t | R ≤ f t} with hS
  have hSc : IsClosed S := isClosed_le continuous_const hf
  set τ := sInf S with hτ
  have hτS : R ≤ f τ := hSc.csInf_mem hne (OrderBot.bddBelow _)
  have hbefore : ∀ u < τ, f u < R := fun u hu =>
    not_le.1 fun h => notMem_of_lt_csInf hu (OrderBot.bddBelow _) h
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h] at hτS
    linarith
  have hupto : ∀ u ≤ τ, f u ≤ R := by
    have h : Iio τ ⊆ {u | f u ≤ R} := fun u hu => (hbefore u hu).le
    have h' := closure_minimal h (isClosed_le hf continuous_const)
    exact fun u hu => h' (by rw [closure_Iio' (a := τ) ⟨0, hτ0⟩]; exact hu)
  exact ⟨τ, hτ0, le_antisymm (hupto τ le_rfl) hτS, hbefore, hupto⟩

/-- A surviving walk: the walk with the far mark has a common cut with it. -/
theorem cut_step {v : Word} {B L R D : ℝ} {N : ℕ} {a b c : Stage}
    (ha : a ∈ IGBlueprint.Lib.N4_6Gen.Gen) (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen)
    (htop : a.life = ⊤) (hbl : b.life = ⊤) (hbη : b.η = a.η) (hbW : b.W = a.W)
    (hbc : AgreeWithin v (2 * D) b c) (hB : 0 ≤ B) (hNR : (N : ℝ) + 1 ≤ R) (hBR : B + 3 ≤ R)
    (hRD : R + 1 ≤ D) (hN : a ∉ lateReturn (B + 2) N) (hU : c ∉ returnSet (B + 1) D)
    (hE : c.life < ⊤ → B + 1 < ‖c.η c.life.toNNReal‖ →
      ∃ x : ℝ, c.endPoint = realPt x ∧ x ≤ -L) :
    (a, c) ∈ cutSet B L := by
  obtain ⟨-, hag', haη⟩ := gen_cont ha
  obtain ⟨-, hcg, hcη⟩ := gen_cont hc
  have h0 : ‖a.η 0‖ ≤ N := le_of_not_gt fun h => hN ⟨htop, Or.inl h⟩
  have hhit : ∀ r : ℝ, ∃ t, r ≤ ‖a.η t‖ := fun r =>
    ((norm_atTop hag' htop).eventually_ge_atTop r).exists
  obtain ⟨τ, hτ0, hτn, -, hτle⟩ := first_hit haη.norm (R := R) (by linarith) (hhit R)
  obtain ⟨σ, -, hσn, hσlt, hσle⟩ := first_hit haη.norm (R := D) (by linarith) (hhit D)
  obtain ⟨σ', hσ'0, hσ'n, -, hσ'le⟩ := first_hit haη.norm (R := 2 * D) (by linarith) (hhit (2 * D))
  have hτσ : τ < σ := by
    refine not_le.1 fun h => ?_
    have := hτle σ h
    linarith
  have hσσ' : σ < σ' := by
    refine not_le.1 fun h => ?_
    have := hσle σ' h
    linarith
  have hag : ∀ u ≤ σ', (u : ℝ≥0∞) ≤ c.life ∧ c.η u = a.η u ∧ c.W u = a.W u := by
    intro u hu
    obtain ⟨h1, h2, h3, -, -⟩ := hbc u (by rw [hbl]; exact le_top) (fun r hr => by
      rw [hbη]; exact hσ'le r (hr.trans hu))
    exact ⟨h1, by rw [h2, hbη], by rw [h3, hbW]⟩
  -- a neighbourhood of `τ` stays far
  have hnear : ∃ l < τ, ∀ u ∈ Ioc l τ, B + 2 < ‖a.η u‖ := by
    have hop : IsOpen {u | B + 2 < ‖a.η u‖} := isOpen_lt continuous_const haη.norm
    have hmem : τ ∈ {u | B + 2 < ‖a.η u‖} := by
      show B + 2 < ‖a.η τ‖
      linarith
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hop.mem_nhds hmem) ⟨0, hτ0⟩
    exact ⟨l, hl, fun u hu => hsub hu⟩
  obtain ⟨l, hl, hlfar⟩ := hnear
  obtain ⟨t, htl, htτ⟩ := rat_between hl
  have ht0 : 0 < (t : ℝ).toNNReal := lt_of_le_of_lt (zero_le) htl
  -- after `τ` the limit walk stays far
  have hlate : ∀ u, τ < u → B + 2 ≤ ‖a.η u‖ := by
    intro u hu
    by_contra hcon
    have hop : IsOpen {r | ‖a.η r‖ < B + 2} := isOpen_lt haη.norm continuous_const
    have hop' : IsOpen ({r | ‖a.η r‖ < B + 2} ∩ Ioi τ) := hop.inter isOpen_Ioi
    obtain ⟨x, hx1, hx2⟩ : ({r | ‖a.η r‖ < B + 2} ∩ Ioi τ).Nonempty := ⟨u, not_le.1 hcon, hu⟩
    have hdr : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
      (show Function.Surjective Real.toNNReal from fun x => ⟨x, Real.toNNReal_coe⟩).denseRange.comp
        Rat.denseRange_cast continuous_real_toNNReal
    obtain ⟨q₂, hq₂⟩ := hdr.exists_mem_open hop' ⟨x, hx1, hx2⟩
    have hsop : IsOpen ({r | (N : ℝ) < ‖a.η r‖} ∩ Iio (q₂ : ℝ).toNNReal) :=
      (isOpen_lt continuous_const haη.norm).inter isOpen_Iio
    have hsne : ({r | (N : ℝ) < ‖a.η r‖} ∩ Iio (q₂ : ℝ).toNNReal).Nonempty :=
      ⟨τ, show (N : ℝ) < ‖a.η τ‖ by linarith, hq₂.2⟩
    obtain ⟨q₁, hq₁⟩ := hdr.exists_mem_open hsop hsne
    exact hN ⟨htop, Or.inr ⟨q₁, q₂, le_of_lt hq₁.2, hq₁.1, hq₂.1⟩⟩
  have hfarA : ∀ u, (t : ℝ).toNNReal ≤ u → B + 2 ≤ ‖a.η u‖ := by
    intro u hu
    rcases le_or_gt u τ with h | h
    · exact (hlfar u ⟨lt_of_lt_of_le htl hu, h⟩).le
    · exact hlate u h
  have hσc : ((σ : ℝ≥0) : ℝ≥0∞) < c.life :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hσσ') (hag σ' le_rfl).1
  have hcU : ∀ u, τ ≤ u → B + 1 < ‖c.η u‖ := by
    intro u hu
    rcases le_or_gt u σ with h | h
    · rw [(hag u (h.trans hσσ'.le)).2.1]
      have := hfarA u (htτ.le.trans hu); linarith
    · refine not_le.1 fun hle => hU ⟨σ, hσc, ?_, fun r hr => ?_, u, h.le, hle⟩
      · rw [(hag σ hσσ'.le).2.1]; exact hσn
      · rw [(hag r (hr.le.trans hσσ'.le)).2.1]; exact hσlt r hr
  have hτc : (τ : ℝ≥0∞) < c.life := lt_trans (ENNReal.coe_lt_coe.2 hτσ) hσc
  refine ⟨ha, hc, t, ht0, ?_, fun q hq => ?_, fun q hq => ⟨?_, ?_⟩, fun hcl m hm => ?_⟩
  · exact lt_trans (ENNReal.coe_lt_coe.2 htτ) hτc
  · have h := hag _ (hq.trans (htτ.le.trans (hτσ.le.trans hσσ'.le)))
    exact ⟨h.2.1.symm, h.2.2.symm⟩
  · have := hfarA _ hq; linarith
  · rcases le_or_gt (q : ℝ).toNNReal τ with h | h
    · rw [(hag _ (h.trans (hτσ.le.trans hσσ'.le))).2.1]
      have := hfarA _ hq; linarith
    · exact (hcU _ h.le).le
  · have hτl : τ ≤ c.life.toNNReal := by
      have h := hτc.le
      rw [← ENNReal.coe_toNNReal hcl.ne] at h
      exact_mod_cast h
    obtain ⟨x, hx, hxL⟩ := hE hcl (hcU _ hτl)
    have hz : c.η c.life.toNNReal = (x : ℂ) := by
      rw [Stage.endPoint, if_neg hcl.ne] at hx
      exact OnePoint.coe_injective hx
    rw [hcg.2.2.1 (m : ℝ≥0) hm, hz]
    exact ⟨by simp, by simpa using hxL⟩

end IGBlueprint.Lib.N8_3.Root
