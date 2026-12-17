import Mathlib.Probability.BrownianMotion.Basic

/-!
# Brownian small-ball positivity

For a Brownian motion `B` with continuous paths starting at `0`, every tube about `0` has positive
probability: `0 < P {ω | ∀ t ≤ T, |B t ω| ≤ ε}` (`small_ball`). This is the Brownian support input
of the completion of 20.1 (IG.tex 8741-8776), before the bounded Girsanov change of drift.

Route:
* the path law of a pre-Brownian process is the projective limit of the Brownian finite-dimensional
  laws, so it is the same for every pre-Brownian process (`law_eq`, `prob_eq`);
* events are read at rational times (`Box`), which suffices for continuous paths
  (`box_of_continuous`);
* for a small rational step `h` the event "bounded by `ε/2` on `[0, h]` and ending at or below
  `0`" has positive probability, from continuity at `0` and symmetry (`tendsto_box`,
  `pos_le_half`);
* by the weak Markov property (`IsPreBrownianReal.indepFun_shift`) the probability of staying in
  the tube over `n` steps, ending within `ε/2` of `0`, is at least `q^n` (`step`, `chain`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_1S

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-! ### The path law -/

/-- The path of a process. -/
def path (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0 → ℝ := fun t => X t ω

theorem measurable_path {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) :
    Measurable (path X) :=
  Measurable.of_eval fun t => hXm t

theorem isProjectiveLimit_map {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsPreBrownianReal X P)
    (hXm : ∀ t, Measurable (X t)) :
    IsProjectiveLimit (P.map (path X)) BrownianReal.projectiveFamily := by
  intro I
  have hr : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [Measure.map_map hr (measurable_path hXm)]
  exact (hX.hasLaw I).map_eq

/-- **The path law of a pre-Brownian process does not depend on the process.** -/
theorem law_eq {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'}
    (hX : IsPreBrownianReal X P) (hXm : ∀ t, Measurable (X t)) (hY : IsPreBrownianReal Y P')
    (hYm : ∀ t, Measurable (Y t)) :
    P.map (path X) = P'.map (path Y) :=
  (isProjectiveLimit_map hX hXm).unique (isProjectiveLimit_map hY hYm)

theorem prob_eq {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'}
    (hX : IsPreBrownianReal X P) (hXm : ∀ t, Measurable (X t)) (hY : IsPreBrownianReal Y P')
    (hYm : ∀ t, Measurable (Y t)) {S : Set (ℝ≥0 → ℝ)}
    (hS : MeasurableSet S) : P (path X ⁻¹' S) = P' (path Y ⁻¹' S) := by
  rw [← Measure.map_apply (measurable_path hXm) hS, law_eq hX hXm hY hYm,
    Measure.map_apply (measurable_path hYm) hS]

/-! ### Events at rational times -/

/-- Paths bounded by `c` at the rational times of `[0, L]`. -/
def Box (L c : ℝ) : Set (ℝ≥0 → ℝ) :=
  ⋂ q : ℚ, {f | 0 ≤ (q : ℝ) → (q : ℝ) ≤ L → |f (q : ℝ).toNNReal| ≤ c}

theorem mem_box {L c : ℝ} {f : ℝ≥0 → ℝ} :
    f ∈ Box L c ↔ ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ L → |f (q : ℝ).toNNReal| ≤ c := by
  simp only [Box, mem_iInter, Set.mem_ofPred_eq]

theorem measurableSet_box (L c : ℝ) : MeasurableSet (Box L c) := by
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ L
  · have e : {f : ℝ≥0 → ℝ | 0 ≤ (q : ℝ) → (q : ℝ) ≤ L → |f (q : ℝ).toNNReal| ≤ c} =
        {f | |f (q : ℝ).toNNReal| ≤ c} := by
      ext f; simp only [Set.mem_ofPred_eq, hq.1, hq.2, true_imp_iff]
    rw [e]
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _))
      measurable_const
  · have e : {f : ℝ≥0 → ℝ | 0 ≤ (q : ℝ) → (q : ℝ) ≤ L → |f (q : ℝ).toNNReal| ≤ c} = univ := by
      ext f
      simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hq
    rw [e]; exact MeasurableSet.univ

/-- **For a continuous path, the rational times suffice.** -/
theorem box_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) {L c : ℝ} (h : f ∈ Box L c)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ L) : |f t| ≤ c := by
  rw [mem_box] at h
  by_contra hlt
  rw [not_le] at hlt
  set g : ℝ → ℝ := fun x => |f x.toNNReal| with hg
  have hgc : Continuous g := continuous_abs.comp (hf.comp continuous_real_toNNReal)
  have hgt : g t = |f t| := by simp [hg]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hgc (t : ℝ) (|f t| - c) (by linarith)
  rcases (NNReal.coe_nonneg t).lt_or_eq with ht0 | ht0
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (sub_lt_self (t : ℝ) hδ) ht0)
    have hr0 : 0 ≤ (r : ℝ) := le_trans (le_max_right _ _) hr1.le
    have hd : dist (r : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_left ((t : ℝ) - δ) 0]
    have h1 := hball (r : ℝ) hd
    have h2 := h r hr0 (by linarith)
    rw [Real.dist_eq, hgt] at h1
    have h3 : g r = |f (r : ℝ).toNNReal| := rfl
    rw [h3] at h1
    have := abs_sub_lt_iff.1 h1
    linarith [this.2]
  · have h0 := h 0 (by simp) (by simpa [← ht0] using ht)
    have ht' : t = 0 := by exact_mod_cast ht0.symm
    simp only [Rat.cast_zero, Real.toNNReal_zero] at h0
    rw [ht'] at hlt
    linarith

/-! ### The one-step event -/

section Step

variable {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- At small rational steps the path stays within `c` with probability tending to `1`. -/
theorem tendsto_box (hBc : ∀ ω, Continuous fun t => B t ω) (hB0 : ∀ ω, B 0 ω = 0)
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => P (path B ⁻¹' Box (1 / ((n : ℝ) + 1)) c)) atTop (𝓝 1) := by
  have hmono : Monotone fun n : ℕ => path B ⁻¹' Box (1 / ((n : ℝ) + 1)) c := by
    intro n m hnm ω hω
    simp only [mem_preimage, mem_box] at hω ⊢
    intro q h0 hq
    refine hω q h0 (le_trans hq ?_)
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hU : (⋃ n : ℕ, path B ⁻¹' Box (1 / ((n : ℝ) + 1)) c) = univ := by
    refine eq_univ_of_forall fun ω => mem_iUnion.2 ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 ((hBc ω).continuousAt (x := 0)) c hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, mem_box.2 fun q h0 hq => ?_⟩
    have hd : dist (q : ℝ).toNNReal (0 : ℝ≥0) < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ h0, abs_of_nonneg h0]
      linarith
    have := hball hd
    rw [Real.dist_eq, hB0 ω, sub_zero] at this
    exact this.le
  have := tendsto_measure_iUnion_atTop (μ := P) hmono
  rwa [hU, measure_univ] at this

theorem pos_le_half (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    [IsProbabilityMeasure P] (t : ℝ≥0) : P {ω | 0 < B t ω} ≤ 1 / 2 := by
  have hS : MeasurableSet {f : ℝ≥0 → ℝ | 0 < f t} :=
    measurableSet_lt measurable_const (measurable_pi_apply t)
  have e : P {ω | 0 < B t ω} = P {ω | B t ω < 0} := by
    have := prob_eq hB hBm hB.neg (fun t => (hBm t).neg) hS
    have e2 : {ω | B t ω < 0} = path (-B) ⁻¹' {f | 0 < f t} := by
      ext ω; simp [path]
    rw [e2]
    exact this
  have hdisj : Disjoint {ω | 0 < B t ω} {ω | B t ω < 0} :=
    Set.disjoint_left.2 fun ω (h1 : 0 < B t ω) (h2 : B t ω < 0) => lt_asymm h1 h2
  have hsum : P {ω | 0 < B t ω} + P {ω | B t ω < 0} ≤ 1 := by
    rw [← measure_union hdisj (measurableSet_lt (hBm t) measurable_const)]
    exact prob_le_one
  rw [← e] at hsum
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_two]
  exact hsum

/-- The one-step event: within `c` at rational times of `[0, h]`, ending at or below `0`. -/
def Down (h c : ℝ) : Set (ℝ≥0 → ℝ) := Box h c ∩ {f | f h.toNNReal ≤ 0}

theorem measurableSet_down (h c : ℝ) : MeasurableSet (Down h c) :=
  (measurableSet_box h c).inter (measurableSet_le (measurable_pi_apply _) measurable_const)

theorem neg_mem_down {h c : ℝ} {f : ℝ≥0 → ℝ} : -f ∈ Down h c ↔ f ∈ Box h c ∧ 0 ≤ f h.toNNReal := by
  simp only [Down, mem_inter_iff, mem_box, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg, neg_nonpos]

/-- **The one-step event has positive probability** for some rational step `1/(m+1)`. -/
theorem exists_down (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t => B t ω) (hB0 : ∀ ω, B 0 ω = 0) [IsProbabilityMeasure P]
    {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, 0 < P (path B ⁻¹' Down (1 / ((m : ℝ) + 1)) c) := by
  have h34 : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  obtain ⟨m, hm⟩ := ((tendsto_box (P := P) hBc hB0 hc).eventually (lt_mem_nhds h34)).exists
  refine ⟨m, pos_iff_ne_zero.2 fun h0 => ?_⟩
  have hsub : path B ⁻¹' Box (1 / ((m : ℝ) + 1)) c ⊆
      path B ⁻¹' Down (1 / ((m : ℝ) + 1)) c ∪ {ω | 0 < B (1 / ((m : ℝ) + 1)).toNNReal ω} := by
    intro ω hω
    by_cases hpos : 0 < B (1 / ((m : ℝ) + 1)).toNNReal ω
    · exact Or.inr hpos
    · exact Or.inl ⟨hω, not_lt.1 hpos⟩
  have := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
  rw [h0, zero_add] at this
  have h2 := this.trans (pos_le_half hB hBm _)
  exact absurd hm (not_lt.2 h2)

end Step

/-! ### Chaining by the weak Markov property -/

section Chain

/-- The step `1/(m+1)`. -/
def hs (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem hs_pos (m : ℕ) : 0 < hs m := by unfold hs; positivity

theorem hs_rat (m : ℕ) : ((1 / ((m : ℚ) + 1) : ℚ) : ℝ) = hs m := by unfold hs; push_cast; rfl

theorem toNNReal_step (m n : ℕ) :
    (((n : ℝ) + 1) * hs m).toNNReal = ((n : ℝ) * hs m).toNNReal + (hs m).toNNReal := by
  rw [← Real.toNNReal_add (by have := hs_pos m; positivity) (hs_pos m).le]
  ring_nf

/-- **The deterministic step.** -/
theorem step_det {f : ℝ≥0 → ℝ} {m n : ℕ} {c : ℝ}
    (hf : f ∈ Box ((n : ℝ) * hs m) (2 * c)) (hx : |f ((n : ℝ) * hs m).toNNReal| ≤ c)
    (hg : (fun t => f (((n : ℝ) * hs m).toNNReal + t) - f ((n : ℝ) * hs m).toNNReal) ∈
      Box (hs m) c)
    (hend : |f (((n : ℝ) * hs m).toNNReal + (hs m).toNNReal)| ≤ c) :
    f ∈ Box (((n : ℝ) + 1) * hs m) (2 * c) ∧ |f (((n : ℝ) + 1) * hs m).toNNReal| ≤ c := by
  refine ⟨mem_box.2 fun q h0 hq => ?_, by rw [toNNReal_step]; exact hend⟩
  by_cases hqn : (q : ℝ) ≤ (n : ℝ) * hs m
  · exact mem_box.1 hf q h0 hqn
  · rw [not_le] at hqn
    set q' : ℚ := q - (n : ℚ) * (1 / ((m : ℚ) + 1))
    have hq' : (q' : ℝ) = q - (n : ℝ) * hs m := by
      simp only [q']; push_cast; rw [← hs_rat]; push_cast; ring
    have h1 := mem_box.1 hg q' (by rw [hq']; linarith) (by rw [hq']; nlinarith)
    have e : ((n : ℝ) * hs m).toNNReal + (q' : ℝ).toNNReal = (q : ℝ).toNNReal := by
      rw [← Real.toNNReal_add (by have := hs_pos m; positivity) (by rw [hq']; linarith), hq']
      ring_nf
    simp only [e] at h1
    have := abs_sub_abs_le_abs_sub (f (q : ℝ).toNNReal) (f ((n : ℝ) * hs m).toNNReal)
    linarith

variable {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The extension by `0` of a path on `[0, a]`. -/
def ext (a : ℝ≥0) (g : Iic a → ℝ) : ℝ≥0 → ℝ := fun t => if ht : t ≤ a then g ⟨t, ht⟩ else 0

theorem measurable_ext (a : ℝ≥0) : Measurable (ext a) := by
  refine Measurable.of_eval fun t => ?_
  by_cases ht : t ≤ a
  · simp only [ext, ht, ↓reduceDIte]; exact measurable_pi_apply _
  · simp only [ext, ht, ↓reduceDIte]; exact measurable_const

theorem ext_past_box (ω : Ω) {L c : ℝ} {a : ℝ≥0} (ha : a = L.toNNReal) :
    ext a (fun t : Iic a => B t ω) ∈ Box L c ↔ path B ω ∈ Box L c := by
  simp only [mem_box]
  refine forall_congr' fun q => forall_congr' fun h0 => forall_congr' fun hq => ?_
  have ht : (q : ℝ).toNNReal ≤ a := ha ▸ Real.toNNReal_le_toNNReal hq
  simp only [ext, ht, dite_true, path]

theorem ext_past_end (ω : Ω) (a : ℝ≥0) : ext a (fun t : Iic a => B t ω) a = B a ω := by
  simp [ext]

/-- The tube event after `n` steps, ending within `c` of `0`. -/
def A (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (c : ℝ) (n : ℕ) : Set Ω :=
  path B ⁻¹' (Box ((n : ℝ) * hs m) (2 * c) ∩ {f | |f ((n : ℝ) * hs m).toNNReal| ≤ c})

/-- **The probabilistic step.** -/
theorem chain_step (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) {m : ℕ} {c : ℝ}
    (n : ℕ) : P (path B ⁻¹' Down (hs m) c) * P (A B m c n) ≤ P (A B m c (n + 1)) := by
  set a : ℝ≥0 := ((n : ℝ) * hs m).toNNReal with ha
  set W : ℝ≥0 → Ω → ℝ := fun t ω => B (a + t) ω - B a ω with hWdef
  have hW : IsPreBrownianReal W P := hB.shift a
  have hWm : ∀ t, Measurable (W t) := fun t => (hBm _).sub (hBm _)
  have hind : IndepFun (path W) (fun ω (t : Iic a) => B t ω) P := hB.indepFun_shift a
  set past : Ω → (Iic a → ℝ) := fun ω t => B t ω with hpast
  have hpm : Measurable past := Measurable.of_eval fun t => hBm _
  set Tp : Set (Iic a → ℝ) := ext a ⁻¹' (Box ((n : ℝ) * hs m) (2 * c) ∩
    {f | |f a| ≤ c ∧ 0 ≤ f a}) with hTp
  set Tm : Set (Iic a → ℝ) := ext a ⁻¹' (Box ((n : ℝ) * hs m) (2 * c) ∩
    {f | |f a| ≤ c ∧ f a < 0}) with hTm
  have hTpm : MeasurableSet Tp := (measurable_ext a) ((measurableSet_box _ _).inter
    ((measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _))
      measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply _))))
  have hTmm : MeasurableSet Tm := (measurable_ext a) ((measurableSet_box _ _).inter
    ((measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _))
      measurable_const).inter
      (measurableSet_lt (measurable_pi_apply _) measurable_const)))
  set Up : Set (ℝ≥0 → ℝ) := (fun f => -f) ⁻¹' Down (hs m) c with hUp
  have hneg : Measurable fun f : ℝ≥0 → ℝ => -f :=
    Measurable.of_eval fun t => (measurable_pi_apply t).neg
  have hUpm : MeasurableSet Up := hneg (measurableSet_down _ _)
  -- the two halves of `A n`
  have hsplit : P (A B m c n) = P (past ⁻¹' Tp) + P (past ⁻¹' Tm) := by
    rw [← measure_union (Set.disjoint_left.2 fun ω h1 h2 => ?_) (hpm hTmm)]
    · congr 1
      ext ω
      simp only [A, Tp, Tm, past, mem_preimage, mem_union, mem_inter_iff, Set.mem_ofPred_eq,
        ext_past_box ω ha, ext_past_end]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt 0 (path B ω a) with h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
      · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2⟩
    · simp only [Tp, Tm, past, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, ext_past_end]
        at h1 h2
      exact absurd h1.2.2 (not_le.2 h2.2.2)
  have hqW : P (path W ⁻¹' Down (hs m) c) = P (path B ⁻¹' Down (hs m) c) :=
    prob_eq hW hWm hB hBm (measurableSet_down _ _)
  have hqU : P (path W ⁻¹' Up) = P (path B ⁻¹' Down (hs m) c) := by
    have e : path W ⁻¹' Up = path (-W) ⁻¹' Down (hs m) c := by
      ext ω; simp only [hUp, mem_preimage]; rfl
    rw [e]
    exact prob_eq hW.neg (fun t => (hWm t).neg) hB hBm (measurableSet_down _ _)
  have h1 := hind.measure_inter_preimage_eq_mul _ _ (measurableSet_down (hs m) c) hTpm
  have h2 := hind.measure_inter_preimage_eq_mul _ _ hUpm hTmm
  -- the inclusion
  have hsub : (path W ⁻¹' Down (hs m) c ∩ past ⁻¹' Tp) ∪ (path W ⁻¹' Up ∩ past ⁻¹' Tm) ⊆
      A B m c (n + 1) := by
    have hhq := hs_rat m
    rintro ω (⟨hD, hT⟩ | ⟨hD, hT⟩)
    · simp only [Tp, past, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq,
        ext_past_box ω ha, ext_past_end] at hT
      obtain ⟨hbox, hx, hx0⟩ := hT
      obtain ⟨hWb, hWe⟩ := hD
      have hWh := mem_box.1 hWb (1 / ((m : ℚ) + 1)) (by rw [hhq]; exact (hs_pos m).le)
        (by rw [hhq])
      rw [hhq] at hWh
      simp only [Set.mem_ofPred_eq, path, W] at hWe hWh
      have := step_det (f := path B ω) (n := n) hbox hx hWb (by
        simp only [path] at hx hx0 ⊢
        rw [abs_le] at hx hWh ⊢; constructor <;> linarith [hWh.1, hWh.2, hx.1, hx.2])
      simp only [A, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq]
      push_cast
      exact this
    · simp only [Tm, past, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq,
        ext_past_box ω ha, ext_past_end] at hT
      obtain ⟨hbox, hx, hx0⟩ := hT
      simp only [hUp, mem_preimage, neg_mem_down] at hD
      obtain ⟨hWb, hWe⟩ := hD
      have hWh := mem_box.1 hWb (1 / ((m : ℚ) + 1)) (by rw [hhq]; exact (hs_pos m).le)
        (by rw [hhq])
      rw [hhq] at hWh
      simp only [path, W] at hWe hWh
      have := step_det (f := path B ω) (n := n) hbox hx hWb (by
        simp only [path] at hx hx0 ⊢
        rw [abs_le] at hx hWh ⊢; constructor <;> linarith [hWh.1, hWh.2, hx.1, hx.2])
      simp only [A, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq]
      push_cast
      exact this
  have hdisj : Disjoint (path W ⁻¹' Down (hs m) c ∩ past ⁻¹' Tp)
      (path W ⁻¹' Up ∩ past ⁻¹' Tm) := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    simp only [Tp, Tm, past, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, ext_past_end]
      at h1 h2
    exact absurd h1.2.2.2 (not_le.2 h2.2.2.2)
  calc P (path B ⁻¹' Down (hs m) c) * P (A B m c n)
      = P (path W ⁻¹' Down (hs m) c ∩ past ⁻¹' Tp) + P (path W ⁻¹' Up ∩ past ⁻¹' Tm) := by
        rw [hsplit, mul_add, h1, h2, hqW, hqU]
    _ = P ((path W ⁻¹' Down (hs m) c ∩ past ⁻¹' Tp) ∪ (path W ⁻¹' Up ∩ past ⁻¹' Tm)) :=
        (measure_union hdisj (((measurable_path hWm) hUpm).inter (hpm hTmm))).symm
    _ ≤ P (A B m c (n + 1)) := measure_mono hsub

end Chain

/-- **Brownian small-ball positivity.** -/
theorem small_ball {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t => B t ω)
    (hB0 : ∀ ω, B 0 ω = 0) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    0 < P {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ T → |B t ω| ≤ ε} := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set c := ε / 2
  have hc : 0 < c := by positivity
  obtain ⟨m, hq⟩ := exists_down hB.toIsPreBrownianReal hBm hBc hB0 hc
  have hm : 1 / ((m : ℝ) + 1) = hs m := rfl
  rw [hm] at hq
  have hchain : ∀ n : ℕ, P (path B ⁻¹' Down (hs m) c) ^ n ≤ P (A B m c n) := by
    intro n
    induction n with
    | zero =>
      have hA0 : A B m c 0 = univ := by
        refine eq_univ_of_forall fun ω => ⟨mem_box.2 fun q h0 hq0 => ?_, ?_⟩
        · have hq0' : (q : ℝ) = 0 := le_antisymm (by simpa using hq0) h0
          simp only [path, hq0', Real.toNNReal_zero, hB0 ω, abs_zero]; positivity
        · simp only [Set.mem_ofPred_eq, path, Nat.cast_zero, zero_mul, Real.toNNReal_zero,
            hB0 ω, abs_zero]; exact hc.le
      rw [pow_zero, hA0, measure_univ]
    | succ n ih =>
      rw [pow_succ, mul_comm]
      calc P (path B ⁻¹' Down (hs m) c) * P (path B ⁻¹' Down (hs m) c) ^ n
          ≤ P (path B ⁻¹' Down (hs m) c) * P (A B m c n) := by gcongr
        _ ≤ P (A B m c (n + 1)) := chain_step hB.toIsPreBrownianReal hBm n
  obtain ⟨N, hN⟩ := exists_nat_ge (T / hs m)
  have hTN : T ≤ (N : ℝ) * hs m := by
    have := hs_pos m
    rw [div_le_iff₀ this] at hN; linarith
  refine lt_of_lt_of_le (ENNReal.pow_pos hq N) ((hchain N).trans (measure_mono fun ω hω => ?_))
  intro t ht
  have := box_of_continuous (hBc ω) hω.1 (ht.trans hTN)
  simp only [c] at this
  linarith

end IGBlueprint.Lib.N20_1S
