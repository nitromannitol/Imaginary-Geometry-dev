import InteractingSLE.Foundations.Brownian.Existence
import QuantumZipper.Proofs.Probability.Williams.Markov
import MoT.Pf.S02_Hit

/-!
# 1.E5, the Brownian part

For two independent Brownian motions, on an interval away from the ends of `[0, L]`, the two processes
"motion minus its running minimum from a chosen end of `[0, L]`" never vanish at the same time.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Zeros through a dense sequence -/

/-- A nonnegative continuous function on a compact space has a zero if and only if it is small along a dense sequence. -/
lemma exists_zero_iff_dense {α : Type*} [TopologicalSpace α] [CompactSpace α] [Nonempty α] {F : α → ℝ}
    (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x) {d : ℕ → α} (hd : DenseRange d) :
    (∃ x, F x = 0) ↔ ∀ n : ℕ, ∃ k, F (d k) < 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨x, hx⟩ n
    have hopen : IsOpen {y | F y < 1 / ((n : ℝ) + 1)} := isOpen_lt hF continuous_const
    have hmem : x ∈ {y | F y < 1 / ((n : ℝ) + 1)} := by
      show F x < 1 / ((n : ℝ) + 1)
      rw [hx]
      positivity
    exact hd.exists_mem_open hopen ⟨x, hmem⟩
  · intro h
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
    refine ⟨x, le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (h0 x)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h n
    rw [zero_add]
    exact ((isMinOn_iff.1 hx) _ (mem_univ (d k))).trans_lt (hk.trans hn)

/-- Both sequences come within `1/(n+1)` of zero at a common index. -/
def Hit (v₁ v₂ : ℕ → ℝ) : Prop := ∀ n : ℕ, ∃ k, |v₁ k| + |v₂ k| < 1 / ((n : ℝ) + 1)

lemma measurableSet_hit {α : Type*} [MeasurableSpace α] {f g : α → ℕ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | Hit (f a) (g a)} := by
  have : {a | Hit (f a) (g a)} = ⋂ n : ℕ, ⋃ k, {a | |f a k| + |g a k| < 1 / ((n : ℝ) + 1)} := by
    ext a
    simp [Hit]
  rw [this]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  have h1 : Measurable fun a => f a k := (measurable_pi_apply k).comp hf
  have h2 : Measurable fun a => g a k := (measurable_pi_apply k).comp hg
  exact measurableSet_lt (by fun_prop) measurable_const

lemma hit_iff {α : Type*} [TopologicalSpace α] [CompactSpace α] [Nonempty α] {F G : α → ℝ}
    (hF : Continuous F) (hG : Continuous G) {d : ℕ → α} (hd : DenseRange d) :
    Hit (fun k => F (d k)) (fun k => G (d k)) ↔ ∃ x, F x = 0 ∧ G x = 0 := by
  have key := exists_zero_iff_dense (F := fun x => |F x| + |G x|) (by fun_prop) (fun x => by positivity) hd
  rw [Hit, ← key]
  refine exists_congr fun x => ?_
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_eq_zero, abs_eq_zero]

/-! ### Independence -/

/-- A set is null for an independent pair if it is null for almost every fixed value of the first one. -/
lemma measure_eq_zero_of_indep {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [IsFiniteMeasure P]
    {X : Ω → β} {Y : Ω → γ} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y P)
    {A : Set (β × γ)} (hA : MeasurableSet A) (h0 : ∀ᵐ x ∂(P.map X), P {ω | (x, Y ω) ∈ A} = 0) :
    P {ω | (X ω, Y ω) ∈ A} = 0 := by
  have h1 : P {ω | (X ω, Y ω) ∈ A} = (P.map fun ω => (X ω, Y ω)) A :=
    (Measure.map_apply (hX.prodMk hY) hA).symm
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h, Measure.prod_apply hA]
  refine lintegral_eq_zero_of_ae_eq_zero (h0.mono fun x hx => ?_)
  show (P.map Y) (Prod.mk x ⁻¹' A) = 0
  rw [Measure.map_apply hY (measurable_prodMk_left hA)]
  exact hx

/-- If `A₁ ⫫ C₁`, `A₂ ⫫ C₂` and the two pairs are independent, then `(A₁, A₂) ⫫ (C₁, C₂)`. -/
lemma indep_pairs {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] [IsProbabilityMeasure P] {A₁ : Ω → α} {A₂ : Ω → β} {C₁ : Ω → γ} {C₂ : Ω → δ}
    (hA₁ : Measurable A₁) (hA₂ : Measurable A₂) (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (h₁ : IndepFun A₁ C₁ P) (h₂ : IndepFun A₂ C₂ P)
    (h : IndepFun (fun ω => (A₁ ω, C₁ ω)) (fun ω => (A₂ ω, C₂ ω)) P) :
    IndepFun (fun ω => (A₁ ω, A₂ ω)) (fun ω => (C₁ ω, C₂ ω)) P := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hA₁.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hA₂.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hC₁.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hC₂.aemeasurable).2 inferInstance
  have hAA : IndepFun A₁ A₂ P := h.comp measurable_fst measurable_fst
  have hCC : IndepFun C₁ C₂ P := h.comp measurable_snd measurable_snd
  have hm : Measurable (fun p : (α × γ) × (β × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) :=
    InteractingSLE.PlanarBM.measurable_rearrange
  have h1 := hA₁.prodMk hC₁
  have h2 := hA₂.prodMk hC₂
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA₁.prodMk hA₂).aemeasurable (hC₁.prodMk hC₂).aemeasurable]
  have e : (fun ω => ((A₁ ω, A₂ ω), (C₁ ω, C₂ ω))) =
      (fun p : (α × γ) × (β × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
        fun ω => ((A₁ ω, C₁ ω), (A₂ ω, C₂ ω)) := rfl
  rw [e, ← Measure.map_map hm (h1.prodMk h2),
    (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).1 h,
    (indepFun_iff_map_prod_eq_prod_map_map hA₁.aemeasurable hC₁.aemeasurable).1 h₁,
    (indepFun_iff_map_prod_eq_prod_map_map hA₂.aemeasurable hC₂.aemeasurable).1 h₂,
    InteractingSLE.PlanarBM.map_rearrange,
    (indepFun_iff_map_prod_eq_prod_map_map hA₁.aemeasurable hA₂.aemeasurable).1 hAA,
    (indepFun_iff_map_prod_eq_prod_map_map hC₁.aemeasurable hC₂.aemeasurable).1 hCC]

/-! ### The planar motion does not hit points -/

/-- A pair of independent continuous Brownian motions. -/
structure BMPair (w₁ w₂ : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  pre₁ : IsPreBrownianReal w₁ P
  pre₂ : IsPreBrownianReal w₂ P
  meas₁ : ∀ t, Measurable (w₁ t)
  meas₂ : ∀ t, Measurable (w₂ t)
  cont₁ : ∀ ω, Continuous (w₁ · ω)
  cont₂ : ∀ ω, Continuous (w₂ · ω)
  indep : IndepFun (fun ω t => w₁ t ω) (fun ω t => w₂ t ω) P

namespace BMPair

variable {w₁ w₂ : ℝ≥0 → Ω → ℝ}

lemma prob (h : BMPair w₁ w₂ P) : IsProbabilityMeasure P := h.pre₁.isGaussianProcess.isProbabilityMeasure

lemma symm (h : BMPair w₁ w₂ P) : BMPair w₂ w₁ P :=
  ⟨h.pre₂, h.pre₁, h.meas₂, h.meas₁, h.cont₂, h.cont₁, h.indep.symm⟩

lemma path₁ (h : BMPair w₁ w₂ P) : Measurable fun ω t => w₁ t ω := measurable_pi_iff.2 h.meas₁

lemma path₂ (h : BMPair w₁ w₂ P) : Measurable fun ω t => w₂ t ω := measurable_pi_iff.2 h.meas₂

/-- The increments after `s` of both motions are independent of both pasts up to `s`. -/
lemma indep_after (h : BMPair w₁ w₂ P) (s : ℝ≥0) :
    IndepFun (fun ω => ((fun t => w₁ (s + t) ω - w₁ s ω), (fun t => w₂ (s + t) ω - w₂ s ω)))
      (fun ω => ((fun r : Iic s => w₁ r ω), (fun r : Iic s => w₂ r ω))) P := by
  have := h.prob
  refine indep_pairs (measurable_pi_iff.2 fun t => (h.meas₁ _).sub (h.meas₁ _))
    (measurable_pi_iff.2 fun t => (h.meas₂ _).sub (h.meas₂ _))
    (measurable_pi_iff.2 fun r : Iic s => h.meas₁ r) (measurable_pi_iff.2 fun r : Iic s => h.meas₂ r)
    (h.pre₁.indepFun_shift s) (h.pre₂.indepFun_shift s) ?_
  have hm : Measurable fun x : ℝ≥0 → ℝ => ((fun t => x (s + t) - x s), (fun r : Iic s => x r)) :=
    (measurable_pi_iff.2 fun t => (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)).prodMk
      (measurable_pi_iff.2 fun r : Iic s => measurable_pi_apply (r : ℝ≥0))
  exact h.indep.comp hm hm

/-- The motions after `s`. -/
lemma shift (h : BMPair w₁ w₂ P) (s : ℝ≥0) :
    BMPair (fun t ω => w₁ (s + t) ω - w₁ s ω) (fun t ω => w₂ (s + t) ω - w₂ s ω) P where
  pre₁ := h.pre₁.shift s
  pre₂ := h.pre₂.shift s
  meas₁ t := (h.meas₁ _).sub (h.meas₁ _)
  meas₂ t := (h.meas₂ _).sub (h.meas₂ _)
  cont₁ ω := ((h.cont₁ ω).comp (continuous_const.add continuous_id)).sub continuous_const
  cont₂ ω := ((h.cont₂ ω).comp (continuous_const.add continuous_id)).sub continuous_const
  indep := by
    have hm : Measurable fun x : ℝ≥0 → ℝ => fun t => x (s + t) - x s :=
      measurable_pi_iff.2 fun t => (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
    exact h.indep.comp hm hm

/-- The joint past of the pair. -/
def filt (h : BMPair w₁ w₂ P) : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) where
  seq s := MeasurableSpace.comap (fun ω => ((fun r : Iic s => w₁ r ω), (fun r : Iic s => w₂ r ω))) inferInstance
  mono' s t hst := by
    have hres : Measurable (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        ((fun r : Iic s => p.1 ⟨r, r.2.trans hst⟩), (fun r : Iic s => p.2 ⟨r, r.2.trans hst⟩))) :=
      (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_snd)
    have e : (fun ω => ((fun r : Iic s => w₁ r ω), (fun r : Iic s => w₂ r ω))) =
        (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
          ((fun r : Iic s => p.1 ⟨r, r.2.trans hst⟩), (fun r : Iic s => p.2 ⟨r, r.2.trans hst⟩))) ∘
          fun ω => ((fun r : Iic t => w₁ r ω), (fun r : Iic t => w₂ r ω)) := rfl
    show MeasurableSpace.comap _ _ ≤ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  le' s := ((measurable_pi_iff.2 fun r : Iic s => h.meas₁ r).prodMk
    (measurable_pi_iff.2 fun r : Iic s => h.meas₂ r)).comap_le

/-- A pair started at the origin does not visit any other point. -/
lemma ae_not_hit (h : BMPair w₁ w₂ P) (h₁ : ∀ ω, w₁ 0 ω = 0) (h₂ : ∀ ω, w₂ 0 ω = 0) {x y : ℝ}
    (hxy : ¬ (x = 0 ∧ y = 0)) : ∀ᵐ ω ∂P, ∀ t, ¬ (x + w₁ t ω = 0 ∧ y + w₂ t ω = 0) := by
  have := h.prob
  set Z : ℝ≥0 → Ω → ℂ := fun t ω => Complex.measurableEquivRealProd.symm (w₁ t ω, w₂ t ω) with hZ
  have hZb : InteractingSLE.IsPlanarBrownian h.filt Z P := by
    refine ⟨fun t => ?_, fun ω => ?_, fun s t hst => ?_, fun s t hst => ?_⟩
    · have hm : Measurable[h.filt t] fun ω => ((fun r : Iic t => w₁ r ω), (fun r : Iic t => w₂ r ω)) :=
        comap_measurable _
      have hg : Measurable fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
          Complex.measurableEquivRealProd.symm (p.1 ⟨t, self_mem_Iic⟩, p.2 ⟨t, self_mem_Iic⟩) :=
        Complex.measurableEquivRealProd.symm.measurable.comp
          (((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))
      exact hg.comp hm
    · have e : (fun t => Z t ω) = fun t => (w₁ t ω : ℂ) + (w₂ t ω : ℂ) * Complex.I := by
        funext t
        apply Complex.ext <;> simp [hZ, Complex.measurableEquivRealProd]
      rw [e]
      exact (Complex.continuous_ofReal.comp (h.cont₁ ω)).add
        ((Complex.continuous_ofReal.comp (h.cont₂ ω)).mul continuous_const)
    · obtain ⟨u, rfl⟩ : ∃ u, t = s + u := ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
      have hg : Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) =>
          Complex.measurableEquivRealProd.symm (p.1 u, p.2 u) :=
        Complex.measurableEquivRealProd.symm.measurable.comp
          (((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))
      have hi := (h.indep_after s).comp hg measurable_id
      have e : (fun ω => Z (s + u) ω - Z s ω) = fun ω =>
          Complex.measurableEquivRealProd.symm (w₁ (s + u) ω - w₁ s ω, w₂ (s + u) ω - w₂ s ω) := by
        funext ω
        apply Complex.ext <;> simp [hZ, Complex.measurableEquivRealProd]
      rw [e]
      exact (IndepFun_iff_Indep _ _ _).1 hi
    · obtain ⟨u, rfl⟩ : ∃ u, t = s + u := ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
      rw [add_tsub_cancel_left]
      have e : (fun ω => Z (s + u) ω - Z s ω) = Complex.measurableEquivRealProd.symm ∘ fun ω =>
          (w₁ (s + u) ω - w₁ s ω, w₂ (s + u) ω - w₂ s ω) := by
        funext ω
        apply Complex.ext <;> simp [hZ, Complex.measurableEquivRealProd]
      have hs := h.shift s
      have hm : Measurable fun ω => (w₁ (s + u) ω - w₁ s ω, w₂ (s + u) ω - w₂ s ω) :=
        (hs.meas₁ u).prodMk (hs.meas₂ u)
      have hi : IndepFun (fun ω => w₁ (s + u) ω - w₁ s ω) (fun ω => w₂ (s + u) ω - w₂ s ω) P :=
        hs.indep.comp (measurable_pi_apply u) (measurable_pi_apply u)
      rw [e, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable hm,
        (indepFun_iff_map_prod_eq_prod_map_map (hs.meas₁ u).aemeasurable (hs.meas₂ u).aemeasurable).1 hi,
        (hs.pre₁.hasLaw_eval u).map_eq, (hs.pre₂.hasLaw_eval u).map_eq]
      rfl
  have hz : ∀ ω, Z 0 ω = 0 := fun ω => by
    apply Complex.ext <;> simp [hZ, Complex.measurableEquivRealProd, h₁, h₂]
  have hp : (0 : ℂ) ≠ Complex.measurableEquivRealProd.symm (-x, -y) := by
    intro e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [Complex.measurableEquivRealProd] at e1 e2
    exact hxy ⟨e1, e2⟩
  filter_upwards [MoT.Pf.S02_Hit.ae_ne_of_ne hZb hz hp] with ω hω t ht
  apply hω t
  have e1 : w₁ t ω = -x := by linarith [ht.1]
  have e2 : w₂ t ω = -y := by linarith [ht.2]
  simp only [hZ, e1, e2]

/-- The same from a random starting point independent of the two motions, not the origin. -/
lemma ae_not_hit_random (h : BMPair w₁ w₂ P) (h₁ : ∀ ω, w₁ 0 ω = 0) (h₂ : ∀ ω, w₂ 0 ω = 0) {ξ η : Ω → ℝ}
    (hξ : Measurable ξ) (hη : Measurable η)
    (hi : IndepFun (fun ω => (ξ ω, η ω)) (fun ω => ((fun t => w₁ t ω), (fun t => w₂ t ω))) P)
    (h0 : ∀ᵐ ω ∂P, ¬ (ξ ω = 0 ∧ η ω = 0)) (R : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 R, ¬ (ξ ω + w₁ t ω = 0 ∧ η ω + w₂ t ω = 0) := by
  have := h.prob
  have : Nonempty (Icc (0 : ℝ≥0) R) := ⟨⟨0, le_rfl, zero_le⟩⟩
  set d := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) R) with hd
  set A : Set ((ℝ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))) :=
    {p | Hit (fun k => p.1.1 + p.2.1 (d k).1) (fun k => p.1.2 + p.2.2 (d k).1)} with hA
  have hAm : MeasurableSet A := by
    refine measurableSet_hit (measurable_pi_iff.2 fun k => ?_) (measurable_pi_iff.2 fun k => ?_)
    · exact (measurable_fst.fst).add ((measurable_pi_apply _).comp measurable_snd.fst)
    · exact (measurable_fst.snd).add ((measurable_pi_apply _).comp measurable_snd.snd)
  have hiff : ∀ (x y : ℝ) (ω : Ω), ((x, y), ((fun t => w₁ t ω), (fun t => w₂ t ω))) ∈ A ↔
      ∃ t ∈ Icc 0 R, x + w₁ t ω = 0 ∧ y + w₂ t ω = 0 := by
    intro x y ω
    have k := hit_iff (α := Icc (0 : ℝ≥0) R) (F := fun t => x + w₁ t.1 ω) (G := fun t => y + w₂ t.1 ω)
      (continuous_const.add ((h.cont₁ ω).comp continuous_subtype_val))
      (continuous_const.add ((h.cont₂ ω).comp continuous_subtype_val))
      (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) R))
    refine k.trans ⟨fun ⟨t, ht⟩ => ⟨t.1, t.2, ht⟩, fun ⟨t, ht, ht'⟩ => ⟨⟨t, ht⟩, ht'⟩⟩
  have hY : Measurable fun ω => ((fun t => w₁ t ω), (fun t => w₂ t ω)) := h.path₁.prodMk h.path₂
  have key : P {ω | ((ξ ω, η ω), ((fun t => w₁ t ω), (fun t => w₂ t ω))) ∈ A} = 0 := by
    refine measure_eq_zero_of_indep (hξ.prodMk hη) hY hi hAm ?_
    have hS : MeasurableSet {p : ℝ × ℝ | ¬ (p.1 = 0 ∧ p.2 = 0)} :=
      ((measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_eq_fun measurable_snd measurable_const)).compl
    have h0' : ∀ᵐ p ∂(P.map fun ω => (ξ ω, η ω)), ¬ (p.1 = 0 ∧ p.2 = 0) :=
      (ae_map_iff (hξ.prodMk hη).aemeasurable hS).2 h0
    filter_upwards [h0'] with p hp
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (h.ae_not_hit h₁ h₂ hp))
    obtain ⟨t, -, ht⟩ := (hiff p.1 p.2 ω).1 hω
    exact fun hall => hall t ht
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) key)
  simp only [mem_ofPred_eq, not_forall, not_not] at hω
  obtain ⟨t, ht, ht'⟩ := hω
  exact (hiff _ _ ω).2 ⟨t, ht, ht'⟩

end BMPair

end MoT.Pf.S01_E5
