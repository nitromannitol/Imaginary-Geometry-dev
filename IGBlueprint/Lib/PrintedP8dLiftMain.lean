import IGBlueprint.Lib.PrintedP8dLiftVar
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N42_1FinRead
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun

/-!
# A zero boundary field off a line, known modulo a period

If a field of the plane has, given a stopped line, the characters of the zero boundary field off the
line at all resonant tests, then one can add a measurably chosen multiple of the period such that it
has those characters at all tests. The multiple is read from the pairings of the field with densities spread
over many scales around a point of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.PrintedIV.LiftVar

namespace LiftMain

/-- The densities with mass one spread over an interval of length `8 ^ n`. -/
def spreadConst : ℝ := Classical.choose LiftBump.exists_spread

lemma spreadConst_pos : 0 < spreadConst := (Classical.choose_spec LiftBump.exists_spread).1

def spread (s : ℝ) (n : ℕ) : ℝ → ℝ :=
  Classical.choose ((Classical.choose_spec LiftBump.exists_spread).2 s ((8 : ℝ) ^ n) (by positivity))

lemma spread_spec (s : ℝ) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spread s n) ∧ Function.support (spread s n) ⊆ Ioo s (s + 8 ^ n) ∧
      (∀ t, 0 ≤ spread s n t) ∧ (∫ t, spread s n t) = 1 ∧ (∫ t, spread s n t ^ 2) ≤ spreadConst / 8 ^ n :=
  Classical.choose_spec ((Classical.choose_spec LiftBump.exists_spread).2 s ((8 : ℝ) ^ n) (by positivity))

/-- The centre and the inner logarithmic radius with code `k`. -/
def centre (k : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ k.unpair.1

def depth (k : ℕ) : ℝ := (Equiv.intEquivNat.symm k.unpair.2 : ℤ)

/-- The test function with code `k` at scale `n`. -/
def chi (n k : ℕ) : PlaneTest :=
  ⟨LiftBump.ann (centre k) (spread (depth k) n),
    LiftBump.ann_contDiff (spread_spec _ _).1 (spread_spec _ _).2.1,
    LiftBump.ann_hasCompactSupport (spread_spec _ _).2.1, fun _ _ => trivial⟩

lemma chi_apply (n k : ℕ) (z : ℂ) : chi n k z = LiftBump.ann (centre k) (spread (depth k) n) z := rfl

lemma mass_chi (n k : ℕ) : mass (chi n k) = 1 := by
  show ∫ z, LiftBump.ann (centre k) (spread (depth k) n) z = 1
  rw [LiftBump.integral_ann (spread_spec _ _).1 (spread_spec _ _).2.1, (spread_spec _ _).2.2.2.1]

/-- The line meets the annulus with code `k` from inside to outside. -/
def Spans (n k : ℕ) (K : Set ℂ) : Prop :=
  (K ∩ closedBall (centre k) (Real.exp (depth k))).Nonempty ∧
    (K ∩ (ball (centre k) (Real.exp (depth k + 8 ^ n)))ᶜ).Nonempty

lemma exists_spans (n : ℕ) {K : Set ℂ} (hK : K.Nontrivial) : ∃ k, Spans n k K := by
  obtain ⟨w1, h1, w2, h2, hne⟩ := hK
  have hd : 0 < dist w1 w2 := dist_pos.2 hne
  set t : ℤ := ⌊Real.log (dist w1 w2 / 3) - 8 ^ n⌋ with ht
  have htL : Real.exp ((t : ℝ) + 8 ^ n) ≤ dist w1 w2 / 3 := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    have := Int.floor_le (Real.log (dist w1 w2 / 3) - 8 ^ n)
    rw [← ht] at this; linarith
  have ht0 : Real.exp (t : ℝ) ≤ dist w1 w2 / 3 := by
    refine le_trans (Real.exp_le_exp.2 ?_) htL
    have : (0 : ℝ) ≤ 8 ^ n := by positivity
    linarith
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) w1 (Real.exp (t : ℝ))
    (Real.exp_pos _)
  refine ⟨Nat.pair j (Equiv.intEquivNat t), ?_⟩
  have ec : centre (Nat.pair j (Equiv.intEquivNat t)) = TopologicalSpace.denseSeq ℂ j := by
    simp only [centre, Nat.unpair_pair]
  have ed : depth (Nat.pair j (Equiv.intEquivNat t)) = (t : ℝ) := by
    simp only [depth, Nat.unpair_pair, Equiv.symm_apply_apply]
  refine ⟨⟨w1, h1, ?_⟩, ⟨w2, h2, ?_⟩⟩
  · rw [ec, ed, mem_closedBall]; exact hj.le
  · rw [ec, ed, mem_compl_iff, mem_ball, not_lt]
    have h3 := dist_triangle w1 (TopologicalSpace.denseSeq ℂ j) w2
    rw [dist_comm (TopologicalSpace.denseSeq ℂ j) w2] at h3
    linarith

/-- The first code whose annulus the line spans at scale `n`. -/
def index (n : ℕ) (c : Curve) : ℕ :=
  if h : ∃ k, Spans n k (offSet c) then Nat.find h else 0

lemma index_spans (n : ℕ) {c : Curve} (h : (offSet c).Nontrivial) : Spans n (index n c) (offSet c) := by
  have e := exists_spans n h
  rw [index, dif_pos e]
  exact Nat.find_spec e

lemma measurableSet_disjoint {F : Set ℂ} (hF : IsClosed F) :
    MeasurableSet {c : Curve | Disjoint (offSet c) F} := by
  have e : {c : Curve | Disjoint (offSet c) F} = {c : Curve | Disjoint c.finiteTrace (Complex.exp ⁻¹' F)} := by
    ext c
    exact Set.disjoint_image_left
  rw [e]
  exact IGBlueprint.Lib.N4_1.measurableSet_disjoint_finiteTrace (hF.preimage Complex.continuous_exp)

lemma measurableSet_spans (n k : ℕ) : MeasurableSet {c : Curve | Spans n k (offSet c)} := by
  have e : {c : Curve | Spans n k (offSet c)} =
      {c | Disjoint (offSet c) (closedBall (centre k) (Real.exp (depth k)))}ᶜ ∩
        {c | Disjoint (offSet c) (ball (centre k) (Real.exp (depth k + 8 ^ n)))ᶜ}ᶜ := by
    ext c
    simp only [Spans, mem_setOf_eq, mem_inter_iff, mem_compl_iff, Set.not_disjoint_iff_nonempty_inter]
  rw [e]
  exact (measurableSet_disjoint isClosed_closedBall).compl.inter
    (measurableSet_disjoint isOpen_ball.isClosed_compl).compl

lemma measurable_index (n : ℕ) : Measurable (index n) := by
  refine measurable_to_countable' fun k => ?_
  have e : index n ⁻¹' {k} =
      ({c | Spans n k (offSet c)} ∩ ⋂ j ∈ Iio k, {c | Spans n j (offSet c)}ᶜ) ∪
        {c | k = 0 ∧ ∀ j, ¬Spans n j (offSet c)} := by
    ext c
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_Iio,
      mem_compl_iff]
    unfold index
    split_ifs with h
    · rw [Nat.find_eq_iff]
      refine ⟨Or.inl, fun hh => hh.elim id fun hh => ?_⟩
      obtain ⟨j, hj⟩ := h
      exact (hh.2 j hj).elim
    · rw [not_exists] at h
      exact ⟨fun hk => Or.inr ⟨hk.symm, h⟩, fun hh => hh.elim (fun hh => (h k hh.1).elim) fun hh => hh.1.symm⟩
  rw [e]
  refine ((measurableSet_spans n k).inter (MeasurableSet.biInter (to_countable _) fun j _ =>
    (measurableSet_spans n j).compl)).union ?_
  by_cases hk : k = 0
  · have e2 : {c : Curve | k = 0 ∧ ∀ j, ¬Spans n j (offSet c)} = ⋂ j, {c | Spans n j (offSet c)}ᶜ := by
      ext c; simp [hk]
    rw [e2]
    exact MeasurableSet.iInter fun j => (measurableSet_spans n j).compl
  · have e2 : {c : Curve | k = 0 ∧ ∀ j, ¬Spans n j (offSet c)} = ∅ := by
      ext c; simp [hk]
    rw [e2]; exact MeasurableSet.empty

lemma measurable_eval (φ : PlaneTest) : Measurable fun y : PlaneField => y φ := by
  have h : Measurable fun y : PlaneField => fun ψ : PlaneTest => y ψ := comap_measurable _
  exact (measurable_pi_apply φ).comp h

/-- A measurable choice from a countable family of tests gives a measurable pairing. -/
lemma measurable_eval_index {α : Type} [MeasurableSpace α] {κ : α → ℕ} (hκ : Measurable κ) {Y : α → PlaneField}
    (hY : Measurable Y) (ψ : ℕ → PlaneTest) : Measurable fun x => Y x (ψ (κ x)) := by
  have h : Measurable fun p : α × ℕ => Y p.1 (ψ p.2) :=
    measurable_from_prod_countable_left fun k => (measurable_eval (ψ k)).comp hY
  exact h.comp (measurable_id.prodMk hκ)

lemma norm_cis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

lemma continuous_cis : Continuous cis := by
  unfold cis; fun_prop

lemma charGaussian_zero (v : ℝ) : charGaussian 0 v = (Real.exp (-v / 2) : ℂ) := by
  rw [charGaussian, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- A limit of functions which are measurable for a smaller sigma-algebra up to null sets is so. -/
lemma aesm_limit {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} (hm : m ≤ m₀) {f : ℕ → Ω → ℂ} {g : Ω → ℂ}
    (hf : ∀ n, AEStronglyMeasurable[m] (f n) μ) (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    AEStronglyMeasurable[m] g μ := by
  set f' : ℕ → Ω → ℂ := fun n => (hf n).mk (f n) with hf'def
  have hf' : ∀ n, StronglyMeasurable[m] (f' n) := fun n => (hf n).stronglyMeasurable_mk
  have h' : ∀ᵐ x ∂μ, Tendsto (fun n => f' n x) atTop (𝓝 (g x)) := by
    have e : ∀ᵐ x ∂μ, ∀ n, f n x = f' n x := ae_all_iff.2 fun n => (hf n).ae_eq_mk
    filter_upwards [e, h] with x hx hl
    exact hl.congr hx
  have hC : MeasurableSet[m] {x | ∃ l, Tendsto (fun n => f' n x) atTop (𝓝 l)} := by
    letI := m
    exact measurableSet_exists_tendsto fun n => (hf' n).measurable
  have hc : ∀ᵐ x ∂μ.trim hm, ∃ l, Tendsto (fun n => f' n x) atTop (𝓝 l) := by
    rw [ae_iff, trim_measurableSet_eq hm]
    · exact ae_iff.1 (h'.mono fun x hx => ⟨_, hx⟩)
    · exact hC.compl
  obtain ⟨F, hF, hFl⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae (μ := μ.trim hm)
    (fun n => (hf' n).aestronglyMeasurable) hc
  refine ⟨F, hF, ?_⟩
  filter_upwards [h', ae_of_ae_trim hm hFl] with x hx hy
  exact tendsto_nhds_unique hx hy

/-- The setting: a measurable line and field with the characters at resonant tests. -/
structure Data {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → Curve) (Y : Ω → PlaneField) (P0 : ℝ) :
    Prop where
  pos : 0 < P0
  measH : Measurable H
  measY : Measurable Y
  line : ∀ᵐ x ∂P, IsCompact (offSet (H x)) ∧ IsConnected (offSet (H x)) ∧ (offSet (H x)).Nontrivial
  law : ∀ φ : PlaneTest, resonant P0 φ →
    condExp (readSigma P H) P (fun x => cis (Y x φ)) =ᵐ[P]
      fun x => charGaussian 0 (greenCov (offSet (H x))ᶜ φ φ)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Curve}
  {Y : Ω → PlaneField} {P0 : ℝ}

/-- The variance of a test function off the line. -/
def var (H : Ω → Curve) (φ : PlaneTest) (x : Ω) : ℝ := ‖riesz (offSet (H x))ᶜ φ‖ ^ 2

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma cov_eq_var {x : Ω} (h : IsCompact (offSet (H x)) ∧ IsConnected (offSet (H x)) ∧ (offSet (H x)).Nontrivial)
    (φ : PlaneTest) : greenCov (offSet (H x))ᶜ φ φ = var H φ x := by
  have hg := good_test h.1.isClosed h.2.1 h.2.2 φ
  show zeroGFFTestCov (offSet (H x))ᶜ φ φ = _
  rw [cov_eq h.1.isClosed.isOpen_compl hg hg, real_inner_self_eq_norm_sq]
  rfl

omit [IsProbabilityMeasure P] in
lemma cov_ae (D : Data P H Y P0) (φ : PlaneTest) :
    (fun x => charGaussian 0 (greenCov (offSet (H x))ᶜ φ φ)) =ᵐ[P]
      fun x => (Real.exp (-var H φ x / 2) : ℂ) := by
  filter_upwards [D.line] with x hx
  rw [cov_eq_var hx, charGaussian_zero]

lemma le_sigma : readSigma P H ≤ (inferInstance : MeasurableSpace Ω) := IGBlueprint.Lib.N42_1Fin.readSigma_le H

omit [IsProbabilityMeasure P] in
lemma meas_sigma (D : Data P H Y P0) {f : Curve → ℕ} (hf : Measurable f) :
    Measurable[readSigma P H] fun x => f (H x) :=
  IGBlueprint.Lib.N42_1Fin.measurable_readSigma_of hf (hf.comp D.measH) (ae_of_all _ fun _ => rfl)

/-- The variance read off the line is measurable with respect to the line, at resonant tests. -/
lemma aesm_var (D : Data P H Y P0) {φ : PlaneTest} (hφ : resonant P0 φ) :
    AEStronglyMeasurable[readSigma P H] (fun x => (Real.exp (-var H φ x / 2) : ℂ)) P :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr ((D.law φ hφ).trans (cov_ae D φ))

lemma integrable_cis {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun x => cis (f x)) P :=
  Integrable.of_bound (continuous_cis.measurable.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (norm_cis _).le)

lemma set_integral_res (D : Data P H Y P0) {φ : PlaneTest} (hφ : resonant P0 φ) {S : Set Ω}
    (hS : MeasurableSet[readSigma P H] S) :
    ∫ x in S, cis (Y x φ) ∂P = ∫ x in S, (Real.exp (-var H φ x / 2) : ℂ) ∂P := by
  have h1 : Integrable (fun x => cis (Y x φ)) P := integrable_cis ((measurable_eval φ).comp D.measY)
  rw [← setIntegral_condExp (le_sigma (P := P) (H := H)) h1 hS]
  exact integral_congr_ae (ae_restrict_of_ae ((D.law φ hφ).trans (cov_ae D φ)))

/-- A family of variance terms indexed by the line. -/
lemma aesm_index (D : Data P H Y P0) {f : Curve → ℕ} (hf : Measurable f) {ψ : ℕ → PlaneTest}
    (hψ : ∀ k, resonant P0 (ψ k)) :
    AEStronglyMeasurable[readSigma P H] (fun x => (Real.exp (-var H (ψ (f (H x))) x / 2) : ℂ)) P := by
  have hk := fun k => aesm_var D (hψ k)
  set G : ℕ → Ω → ℂ := fun k => (hk k).mk _ with hGdef
  have hG : ∀ k, StronglyMeasurable[readSigma P H] (G k) := fun k => (hk k).stronglyMeasurable_mk
  have hF : StronglyMeasurable[readSigma P H] fun x => G (f (H x)) x := by
    have hi := meas_sigma D hf
    letI := readSigma P H
    have h1 : Measurable fun p : Ω × ℕ => G p.2 p.1 :=
      measurable_from_prod_countable_left fun k => (hG k).measurable
    exact (h1.comp (measurable_id.prodMk hi)).stronglyMeasurable
  refine ⟨_, hF, ?_⟩
  have h : ∀ᵐ x ∂P, ∀ k, (Real.exp (-var H (ψ k) x / 2) : ℂ) = G k x :=
    ae_all_iff.2 fun k => (hk k).ae_eq_mk
  filter_upwards [h] with x hx
  exact hx _

lemma norm_expvar (φ : PlaneTest) (x : Ω) : ‖(Real.exp (-var H φ x / 2) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ var H φ x := sq_nonneg _
  linarith

/-- **The characters at a resonant test chosen by the line.** -/
lemma set_integral_index (D : Data P H Y P0) {f : Curve → ℕ} (hf : Measurable f) {ψ : ℕ → PlaneTest}
    (hψ : ∀ k, resonant P0 (ψ k)) {S : Set Ω} (hS : MeasurableSet[readSigma P H] S) :
    ∫ x in S, cis (Y x (ψ (f (H x)))) ∂P = ∫ x in S, (Real.exp (-var H (ψ (f (H x))) x / 2) : ℂ) ∂P := by
  have hSm : MeasurableSet S := le_sigma (P := P) (H := H) S hS
  have hE : ∀ k, MeasurableSet[readSigma P H] {x | f (H x) = k} := fun k =>
    meas_sigma D hf (measurableSet_singleton k)
  have hEm : ∀ k, MeasurableSet (S ∩ {x | f (H x) = k}) := fun k =>
    hSm.inter (le_sigma (P := P) (H := H) _ (hE k))
  have hU : S = ⋃ k, S ∩ {x | f (H x) = k} := by
    ext x
    simp
  have hd : Pairwise (Function.onFun Disjoint fun k => S ∩ {x | f (H x) = k}) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact hij (hi.2.symm.trans hj.2)
  have i1 : Integrable (fun x => cis (Y x (ψ (f (H x))))) P :=
    integrable_cis (measurable_eval_index (hf.comp D.measH) D.measY ψ)
  have i2 : Integrable (fun x => (Real.exp (-var H (ψ (f (H x))) x / 2) : ℂ)) P :=
    Integrable.of_bound ((aesm_index D hf hψ).mono (le_sigma (P := P) (H := H))) 1
      (ae_of_all _ fun x => norm_expvar _ x)
  have key : ∀ k, ∫ x in S ∩ {x | f (H x) = k}, cis (Y x (ψ (f (H x)))) ∂P =
      ∫ x in S ∩ {x | f (H x) = k}, (Real.exp (-var H (ψ (f (H x))) x / 2) : ℂ) ∂P := by
    intro k
    have e1 : ∫ x in S ∩ {x | f (H x) = k}, cis (Y x (ψ (f (H x)))) ∂P =
        ∫ x in S ∩ {x | f (H x) = k}, cis (Y x (ψ k)) ∂P :=
      setIntegral_congr_fun (hEm k) fun x hx => by
        simp only [show f (H x) = k from hx.2]
    have e2 : ∫ x in S ∩ {x | f (H x) = k}, (Real.exp (-var H (ψ (f (H x))) x / 2) : ℂ) ∂P =
        ∫ x in S ∩ {x | f (H x) = k}, (Real.exp (-var H (ψ k) x / 2) : ℂ) ∂P :=
      setIntegral_congr_fun (hEm k) fun x hx => by
        simp only [show f (H x) = k from hx.2]
    rw [e1, e2]
    exact set_integral_res D (hψ k) (hS.inter (hE k))
  have a := integral_iUnion hEm hd (i1.integrableOn (s := ⋃ k, S ∩ {x | f (H x) = k}))
  have b := integral_iUnion hEm hd (i2.integrableOn (s := ⋃ k, S ∩ {x | f (H x) = k}))
  rw [← hU] at a b
  rw [a, b]
  exact tsum_congr key

/-- The test chosen by the line at scale `n`. -/
def chiH (H : Ω → Curve) (n : ℕ) (x : Ω) : PlaneTest := chi n (index n (H x))

/-- The bound of the variance. -/
def varConst : ℝ := 4 * π ^ 2 * spreadConst

lemma varConst_nonneg : 0 ≤ varConst := mul_nonneg (by positivity) spreadConst_pos.le

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma var_chi {x : Ω} (h : IsCompact (offSet (H x)) ∧ IsConnected (offSet (H x)) ∧ (offSet (H x)).Nontrivial)
    (n : ℕ) : var H (chiH H n x) x ≤ varConst / 8 ^ n := by
  have hs := index_spans n h.2.2
  set k := index n (H x) with hk
  have hpos : ∃ g ∈ zeroSpace (offSet (H x))ᶜ, 0 < dirichletEnergyOn (offSet (H x))ᶜ g := by
    refine exists_pos_energy h.1.isClosed.isOpen_compl ?_
    rw [nonempty_compl]
    intro e
    have := h.1
    rw [e] at this
    exact noncompact_univ ℂ this
  have hsp := spread_spec (depth k) n
  have := norm_sq_riesz_ann (z0 := centre k) hsp.1 hsp.2.1 hsp.2.2.1 h.2.1.isPreconnected hs.1 hs.2
    h.1.isClosed hpos
  refine this.trans ?_
  rw [varConst, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsp.2.2.2.2 (by positivity)

lemma pairing_smul (y : PlaneField) (a : ℝ) (φ : PlaneTest) : y (a • φ) = a * y φ := by
  rw [map_smul, smul_eq_mul]

lemma mass_smul (a : ℝ) (φ : PlaneTest) : mass (a • φ) = a * mass φ := by
  show ∫ z, a * φ z = a * ∫ z, φ z
  rw [integral_const_mul]

lemma mass_sub (φ ψ : PlaneTest) : mass (φ - ψ) = mass φ - mass ψ := by
  show ∫ z, (φ z - ψ z) = (∫ z, φ z) - ∫ z, ψ z
  exact integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

lemma resonant_of_mass_zero {φ : PlaneTest} (h : mass φ = 0) : resonant P0 φ := ⟨0, by simp [h]⟩

/-- At the multiple of the test which has the period, the character is close to one. -/
lemma ae_cis_tendsto (D : Data P H Y P0) :
    ∀ᵐ x ∂P, Tendsto (fun n => cis (2 * π / P0 * Y x (chiH H n x))) atTop (𝓝 1) := by
  set m : ℝ := 2 * π / P0 with hm
  have hP := D.pos
  have hres : ∀ n k, resonant P0 (m • chi n k) := by
    intro n k
    refine ⟨1, ?_⟩
    rw [mass_smul, mass_chi, hm]
    field_simp
    norm_num
  have hmeas : ∀ n, Measurable fun x => Y x (chiH H n x) := fun n =>
    measurable_eval_index ((measurable_index n).comp D.measH) D.measY (chi n)
  have hbound : ∀ n, ∫ x, ‖cis (m * Y x (chiH H n x)) - 1‖ ^ 2 ∂P ≤ m ^ 2 * varConst / 8 ^ n := by
    intro n
    have h1 := set_integral_index D (measurable_index n) (hres n) (S := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at h1
    have e1 : ∀ x, cis (Y x (m • chi n (index n (H x)))) = cis (m * Y x (chiH H n x)) := fun x => by
      rw [pairing_smul]; rfl
    simp only [e1] at h1
    have e2 : ∀ u : ℝ, ‖cis u - 1‖ ^ 2 = 2 - 2 * (cis u).re := by
      intro u
      have h := norm_cis u
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at h
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      nlinarith
    have i1 : Integrable (fun x => cis (m * Y x (chiH H n x))) P := integrable_cis ((hmeas n).const_mul _)
    have i2 : Integrable (fun x => (Real.exp (-var H (m • chi n (index n (H x))) x / 2) : ℂ)) P :=
      Integrable.of_bound ((aesm_index D (measurable_index n) (hres n)).mono (le_sigma (P := P) (H := H))) 1
        (ae_of_all _ fun x => norm_expvar _ x)
    have i1r : Integrable (fun x => (cis (m * Y x (chiH H n x))).re) P := i1.re
    have i2r : Integrable (fun x => Real.exp (-var H (m • chi n (index n (H x))) x / 2)) P := by
      have := i2.re
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using this
    have h2 : ∫ x, (cis (m * Y x (chiH H n x))).re ∂P =
        ∫ x, Real.exp (-var H (m • chi n (index n (H x))) x / 2) ∂P := by
      have a := integral_re i1
      have b := integral_re i2
      simp only [RCLike.re_to_complex, Complex.ofReal_re] at a b
      rw [a, b, h1]
    simp only [e2]
    rw [integral_sub (integrable_const _) (i1r.const_mul _), integral_const_mul, h2, ← integral_const_mul,
      ← integral_sub (integrable_const _) (i2r.const_mul _)]
    refine (integral_mono_ae ((integrable_const _).sub (i2r.const_mul _))
      (integrable_const (m ^ 2 * varConst / 8 ^ n)) ?_).trans_eq (by simp)
    filter_upwards [D.line] with x hx
    have hv := var_chi (H := H) hx n
    have e3 : var H (m • chi n (index n (H x))) x = m ^ 2 * var H (chiH H n x) x := by
      have h0 := cov_eq_var (H := H) hx (m • chi n (index n (H x)))
      rw [← h0]
      have h3 := cov_eq_var (H := H) hx (chiH H n x)
      rw [← h3]
      have hg := good_test hx.1.isClosed hx.2.1 hx.2.2 (chiH H n x)
      have hgm := good_test hx.1.isClosed hx.2.1 hx.2.2 (m • chi n (index n (H x)))
      have hU := hx.1.isClosed.isOpen_compl
      show zeroGFFTestCov _ _ _ = m ^ 2 * zeroGFFTestCov _ _ _
      have hpos : ∃ g ∈ zeroSpace (offSet (H x))ᶜ, 0 < dirichletEnergyOn (offSet (H x))ᶜ g := by
        refine exists_pos_energy hU ?_
        rw [nonempty_compl]
        intro e
        have := hx.1
        rw [e] at this
        exact noncompact_univ ℂ this
      have hr : riesz (offSet (H x))ᶜ (m • chi n (index n (H x)) : PlaneTest) =
          m • riesz (offSet (H x))ᶜ (chiH H n x) := by
        refine eq_of_mem (riesz_mem _ _) (Submodule.smul_mem _ _ (riesz_mem _ _)) fun f hf => ?_
        rw [real_inner_smul_left, pairing hU hgm hpos hf, pairing hU hg hpos hf, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show f z * (m * chiH H n x z) = m * (f z * chiH H n x z)
        ring
      rw [cov_eq hU hgm hgm, cov_eq hU hg hg, hr, real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [Pi.sub_apply]
    rw [e3]
    have h4 := Real.add_one_le_exp (-(m ^ 2 * var H (chiH H n x) x) / 2)
    have h5 : m ^ 2 * var H (chiH H n x) x ≤ m ^ 2 * varConst / 8 ^ n := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    linarith
  have hsum : ∀ᵐ x ∂P, Summable fun n => ‖cis (m * Y x (chiH H n x)) - 1‖ ^ 2 := by
    have hm' : ∀ n, Measurable fun x => ENNReal.ofReal (‖cis (m * Y x (chiH H n x)) - 1‖ ^ 2) := fun n =>
      (((continuous_cis.measurable.comp ((hmeas n).const_mul _)).sub measurable_const).norm.pow_const 2).ennreal_ofReal
    have hfin : ∫⁻ x, ∑' n, ENNReal.ofReal (‖cis (m * Y x (chiH H n x)) - 1‖ ^ 2) ∂P ≠ ∞ := by
      rw [lintegral_tsum fun n => (hm' n).aemeasurable]
      have hg : Summable fun n : ℕ => m ^ 2 * varConst / 8 ^ n := by
        have : Summable fun n : ℕ => m ^ 2 * varConst * (1 / 8 : ℝ) ^ n :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine this.congr fun n => ?_
        rw [one_div, inv_pow, ← div_eq_mul_inv]
      refine ne_top_of_le_ne_top hg.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
      have hi : Integrable (fun x => ‖cis (m * Y x (chiH H n x)) - 1‖ ^ 2) P := by
        refine Integrable.of_bound (((continuous_cis.measurable.comp ((hmeas n).const_mul _)).sub
          measurable_const).norm.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := norm_sub_le (cis (m * Y x (chiH H n x))) 1
        rw [norm_cis, norm_one] at h1
        nlinarith [norm_nonneg (cis (m * Y x (chiH H n x)) - 1)]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbound n)
    filter_upwards [ae_lt_top (Measurable.tsum hm') hfin] with x hx
    have := ENNReal.summable_toReal hx.ne
    refine this.congr fun n => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  filter_upwards [hsum] with x hx
  have h0 := hx.tendsto_atTop_zero.sqrt
  rw [Real.sqrt_zero] at h0
  simp only [Real.sqrt_sq (norm_nonneg _)] at h0
  exact tendsto_iff_norm_sub_tendsto_zero.2 h0

/-- The pairings converge. -/
lemma ae_exists_limit (D : Data P H Y P0) :
    ∀ᵐ x ∂P, ∃ L, Tendsto (fun n => Y x (chiH H n x)) atTop (𝓝 L) := by
  have hmeas : ∀ n, Measurable fun x => Y x (chiH H n x) := fun n =>
    measurable_eval_index ((measurable_index n).comp D.measH) D.measY (chi n)
  set Δ : ℕ → Ω → ℝ := fun n x => Y x (chiH H (n + 1) x) - Y x (chiH H n x) with hΔ
  have hΔm : ∀ n, Measurable (Δ n) := fun n => (hmeas (n + 1)).sub (hmeas n)
  -- the characteristic function
  have hchar : ∀ (n : ℕ) (t : ℝ), ‖1 - charFun (P.map (Δ n)) t‖ ≤ t ^ 2 * (4 * varConst / 8 ^ n) / 2 := by
    intro n t
    set ψ : ℕ → PlaneTest := fun j => t • (chi (n + 1) j.unpair.1 - chi n j.unpair.2) with hψ
    set f : Curve → ℕ := fun c => Nat.pair (index (n + 1) c) (index n c) with hf
    have hfm : Measurable f := by
      have : Measurable fun p : ℕ × ℕ => Nat.pair p.1 p.2 := measurable_of_countable _
      exact this.comp ((measurable_index (n + 1)).prodMk (measurable_index n))
    have hres : ∀ j, resonant P0 (ψ j) := fun j => by
      refine resonant_of_mass_zero ?_
      simp only [hψ]
      rw [mass_smul, mass_sub, mass_chi, mass_chi, sub_self, mul_zero]
    have h1 := set_integral_index D hfm hres (S := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at h1
    have e0 : ∀ x, ψ (f (H x)) = t • (chiH H (n + 1) x - chiH H n x) := fun x => by
      simp only [hψ, hf, Nat.unpair_pair]; rfl
    have e1 : ∀ x, cis (Y x (ψ (f (H x)))) = cis (t * Δ n x) := fun x => by
      rw [e0, pairing_smul, map_sub]
    simp only [e1] at h1
    have e2 : charFun (P.map (Δ n)) t = ∫ x, cis (t * Δ n x) ∂P := by
      rw [charFun_apply_real, integral_map (hΔm n).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [cis, Complex.ofReal_mul]
    have i2 : Integrable (fun x => (Real.exp (-var H (ψ (f (H x))) x / 2) : ℂ)) P :=
      Integrable.of_bound ((aesm_index D hfm hres).mono (le_sigma (P := P) (H := H))) 1
        (ae_of_all _ fun x => norm_expvar _ x)
    have e3 : (1 : ℂ) - charFun (P.map (Δ n)) t =
        ∫ x, (1 - (Real.exp (-var H (ψ (f (H x))) x / 2) : ℂ)) ∂P := by
      rw [e2, h1, integral_sub (integrable_const _) i2]
      simp
    rw [e3]
    refine (norm_integral_le_of_norm_le (integrable_const (t ^ 2 * (4 * varConst / 8 ^ n) / 2)) ?_).trans_eq
      (by simp)
    filter_upwards [D.line] with x hx
    have hU := hx.1.isClosed.isOpen_compl
    have hpos : ∃ g ∈ zeroSpace (offSet (H x))ᶜ, 0 < dirichletEnergyOn (offSet (H x))ᶜ g := by
      refine exists_pos_energy hU ?_
      rw [nonempty_compl]
      intro e
      have := hx.1
      rw [e] at this
      exact noncompact_univ ℂ this
    have hg : ∀ φ : PlaneTest, Good (offSet (H x))ᶜ φ := good_test hx.1.isClosed hx.2.1 hx.2.2
    have hr : riesz (offSet (H x))ᶜ (ψ (f (H x))) =
        t • (riesz (offSet (H x))ᶜ (chiH H (n + 1) x) - riesz (offSet (H x))ᶜ (chiH H n x)) := by
      refine eq_of_mem (riesz_mem _ _) (Submodule.smul_mem _ _ (sub_mem (riesz_mem _ _) (riesz_mem _ _)))
        fun g hgz => ?_
      rw [real_inner_smul_left, inner_sub_left, pairing hU (hg _) hpos hgz, pairing hU (hg _) hpos hgz,
        pairing hU (hg _) hpos hgz]
      have i : ∀ φ : PlaneTest, Integrable fun z => g z * φ z := fun φ =>
        (hgz.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
      rw [← integral_sub (i _) (i _), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show g z * ψ (f (H x)) z = t * (g z * chiH H (n + 1) x z - g z * chiH H n x z)
      rw [e0]
      show g z * (t * (chiH H (n + 1) x z - chiH H n x z)) = _
      ring
    have hv : var H (ψ (f (H x))) x ≤ t ^ 2 * (4 * varConst / 8 ^ n) := by
      unfold var
      rw [hr, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have a := var_chi (H := H) hx (n + 1)
      have b := var_chi (H := H) hx n
      unfold var at a b
      have c : varConst / 8 ^ (n + 1) ≤ varConst / 8 ^ n :=
        div_le_div_of_nonneg_left varConst_nonneg (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
      set u := riesz (offSet (H x))ᶜ (chiH H (n + 1) x)
      set v := riesz (offSet (H x))ᶜ (chiH H n x)
      have d : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have h := parallelogram_law_with_norm ℝ u v
        nlinarith [sq_nonneg ‖u + v‖]
      rw [mul_div_assoc]
      linarith
    have h0 : 0 ≤ var H (ψ (f (H x))) x := sq_nonneg _
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · have := Real.add_one_le_exp (-var H (ψ (f (H x))) x / 2)
      linarith
    · have : Real.exp (-var H (ψ (f (H x))) x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
  have htail : ∀ n : ℕ, P.real {x | (1 / 2 : ℝ) ^ n < |Δ n x|} ≤ 16 * varConst * (1 / 2) ^ n := by
    intro n
    have : IsProbabilityMeasure (P.map (Δ n)) := (Measure.isProbabilityMeasure_map_iff (hΔm n).aemeasurable).2 inferInstance
    set r : ℝ := (1 / 2) ^ n with hr
    have hr0 : 0 < r := by positivity
    have h1 := measureReal_abs_gt_le_integral_charFun (μ := P.map (Δ n)) hr0
    have e : (P.map (Δ n)).real {x | r < |x|} = P.real {x | r < |Δ n x|} := by
      rw [map_measureReal_apply (hΔm n) (measurableSet_lt measurable_const measurable_abs)]
      rfl
    rw [e] at h1
    set B : ℝ := 4 * varConst / 8 ^ n with hB
    have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) varConst_nonneg) (by positivity)
    have h2 : ‖∫ t in (-2 * r⁻¹)..(2 * r⁻¹), 1 - charFun (P.map (Δ n)) t‖ ≤
        (2 * r⁻¹) ^ 2 * B / 2 * |2 * r⁻¹ - -2 * r⁻¹| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => (hchar n t).trans ?_
      have h3 : |t| ≤ 2 * r⁻¹ := by
        have hi : 0 < r⁻¹ := inv_pos.2 hr0
        rw [uIoc_of_le (by linarith)] at ht
        rw [abs_le]
        exact ⟨by linarith [ht.1], ht.2⟩
      have h4 : t ^ 2 ≤ (2 * r⁻¹) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have h5 := mul_le_mul_of_nonneg_right h4 hB0
      linarith
    have h6 : |2 * r⁻¹ - -2 * r⁻¹| = 4 * r⁻¹ := by
      have hi : 0 < r⁻¹ := inv_pos.2 hr0
      rw [abs_of_nonneg (by linarith)]; ring
    rw [h6] at h2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    have e8 : (8 : ℝ) ^ n = r⁻¹ ^ 3 := by
      rw [hr, ← inv_pow, ← pow_mul, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, mul_comm, pow_mul]
      norm_num
    rw [hB, e8]
    field_simp
    ring
  have hfin : (∑' n, P {x | (1 / 2 : ℝ) ^ n < |Δ n x|}) ≠ ∞ := by
    have hg : Summable fun n : ℕ => 16 * varConst * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine ne_top_of_le_ne_top hg.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail n)
  filter_upwards [ae_eventually_notMem hfin] with x hx
  have hs : Summable fun n => Δ n x := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n => (1 / 2 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    filter_upwards [hx] with n hn
    rw [Real.norm_eq_abs]
    exact not_lt.1 hn
  refine ⟨Y x (chiH H 0 x) + ∑' n, Δ n x, ?_⟩
  have h := hs.hasSum.tendsto_sum_nat.const_add (Y x (chiH H 0 x))
  refine h.congr fun n => ?_
  have e : ∑ i ∈ Finset.range n, Δ i x = Y x (chiH H n x) - Y x (chiH H 0 x) :=
    Finset.sum_range_sub (fun i => Y x (chiH H i x)) n
  rw [e]; ring

/-- The multiple of the period. -/
def lift (P0 : ℝ) (p : Curve × PlaneField) : ℤ :=
  ⌊-(limsup (fun n => p.2 (chi n (index n p.1))) atTop) / P0 + 1 / 2⌋

lemma measurable_lift (P0 : ℝ) : Measurable (lift P0) := by
  have h : ∀ n, Measurable fun p : Curve × PlaneField => p.2 (chi n (index n p.1)) := fun n =>
    measurable_eval_index (κ := fun p : Curve × PlaneField => index n p.1) ((measurable_index n).comp measurable_fst)
      measurable_snd (chi n)
  have h2 : Measurable fun p : Curve × PlaneField => limsup (fun n => p.2 (chi n (index n p.1))) atTop :=
    Measurable.limsup h
  exact Int.measurable_floor.comp ((h2.neg.div_const P0).add_const _)

/-- The limit of the pairings is minus the multiple. -/
lemma ae_limit (D : Data P H Y P0) :
    ∀ᵐ x ∂P, Tendsto (fun n => Y x (chiH H n x)) atTop (𝓝 (-((lift P0 (H x, Y x) : ℝ) * P0))) := by
  have hP := D.pos
  have hπ := Real.pi_pos
  filter_upwards [ae_cis_tendsto D, ae_exists_limit D] with x h1 h2
  obtain ⟨L, hL⟩ := h2
  have h3 : cis (2 * π / P0 * L) = 1 :=
    tendsto_nhds_unique ((continuous_cis.tendsto _).comp (hL.const_mul _)) h1
  rw [cis, Complex.exp_eq_one_iff] at h3
  obtain ⟨j, hj⟩ := h3
  have h4 : 2 * π / P0 * L = j * (2 * π) := by
    have := congrArg Complex.im hj
    simpa using this
  have h5 : L = j * P0 := by
    field_simp at h4
    linear_combination h4
  have h6 : lift P0 (H x, Y x) = -j := by
    have e : limsup (fun n => Y x (chiH H n x)) atTop = L := hL.limsup_eq
    have e2 : -L / P0 + 1 / 2 = ((-j : ℤ) : ℝ) + 1 / 2 := by
      rw [h5]; push_cast; field_simp
    show ⌊-(limsup (fun n => Y x (chiH H n x)) atTop) / P0 + 1 / 2⌋ = -j
    rw [e, e2, Int.floor_intCast_add, show ⌊(1 / 2 : ℝ)⌋ = 0 by norm_num, add_zero]
  rw [h6]
  have : -(((-j : ℤ) : ℝ) * P0) = L := by rw [h5]; push_cast; ring
  rw [this]; exact hL

/-- **The lifted field has the characters at all tests.** -/
lemma condExp_lift (D : Data P H Y P0) (φ : PlaneTest) :
    condExp (readSigma P H) P (fun x => cis (shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ)) =ᵐ[P]
      fun x => charGaussian 0 (greenCov (offSet (H x))ᶜ φ φ) := by
  set M : ℝ := mass φ with hM
  set ψ : ℕ → ℕ → PlaneTest := fun n k => φ - M • chi n k with hψ
  have hres : ∀ n k, resonant P0 (ψ n k) := fun n k => by
    refine resonant_of_mass_zero ?_
    simp only [hψ]
    rw [mass_sub, mass_smul, mass_chi, mul_one, hM, sub_self]
  have hmeas : ∀ n, Measurable fun x => Y x (ψ n (index n (H x))) := fun n =>
    measurable_eval_index ((measurable_index n).comp D.measH) D.measY (ψ n)
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => cis (Y x (ψ n (index n (H x))))) atTop
      (𝓝 (cis (shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ))) := by
    filter_upwards [ae_limit D] with x hx
    refine (continuous_cis.tendsto _).comp ?_
    have e : ∀ n, Y x (ψ n (index n (H x))) = Y x φ - M * Y x (chiH H n x) := fun n => by
      simp only [hψ]
      rw [map_sub, pairing_smul]; rfl
    have e2 : shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ =
        Y x φ - M * -((lift P0 (H x, Y x) : ℝ) * P0) := by
      rw [IGBlueprint.Lib.N25_2Pin.shift_apply, ← hM]; ring
    simp only [e, e2]
    exact (hx.const_mul M).const_sub _
  -- the variances converge
  have hvar : ∀ᵐ x ∂P, Tendsto (fun n => (Real.exp (-var H (ψ n (index n (H x))) x / 2) : ℂ)) atTop
      (𝓝 (Real.exp (-var H φ x / 2) : ℂ)) := by
    filter_upwards [D.line] with x hx
    have hU := hx.1.isClosed.isOpen_compl
    have hpos : ∃ g ∈ zeroSpace (offSet (H x))ᶜ, 0 < dirichletEnergyOn (offSet (H x))ᶜ g := by
      refine exists_pos_energy hU ?_
      rw [nonempty_compl]
      intro e
      have := hx.1
      rw [e] at this
      exact noncompact_univ ℂ this
    have hg : ∀ ρ : PlaneTest, Good (offSet (H x))ᶜ ρ := good_test hx.1.isClosed hx.2.1 hx.2.2
    have hr : ∀ n, riesz (offSet (H x))ᶜ (ψ n (index n (H x))) =
        riesz (offSet (H x))ᶜ φ - M • riesz (offSet (H x))ᶜ (chiH H n x) := fun n =>
      riesz_sub_smul hU (hg φ) (hg _) (hg _) (fun _ => rfl) hpos
    have h0 : Tendsto (fun n => riesz (offSet (H x))ᶜ (chiH H n x)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hg0 : Tendsto (fun n : ℕ => Real.sqrt (varConst * (1 / 8) ^ n)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
          (by norm_num)).const_mul varConst).sqrt
        simpa using this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) hg0
      have := var_chi (H := H) hx n
      unfold var at this
      rwa [div_pow, one_pow, mul_one_div]
    have h1 : Tendsto (fun n => var H (ψ n (index n (H x))) x) atTop (𝓝 (var H φ x)) := by
      unfold var
      simp only [hr]
      have := ((h0.const_smul M).const_sub (riesz (offSet (H x))ᶜ φ)).norm.pow 2
      simpa using this
    exact (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (h1.neg.div_const 2))
  -- measurability of the limit variance
  have hg_meas : AEStronglyMeasurable[readSigma P H] (fun x => (Real.exp (-var H φ x / 2) : ℂ)) P :=
    aesm_limit (le_sigma (P := P) (H := H)) (fun n => aesm_index D (measurable_index n) (hres n)) hvar
  have hg_int : Integrable (fun x => (Real.exp (-var H φ x / 2) : ℂ)) P :=
    Integrable.of_bound (hg_meas.mono (le_sigma (P := P) (H := H))) 1 (ae_of_all _ fun x => norm_expvar _ x)
  have hfm : Measurable fun x => cis (shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ) := by
    have h : Measurable fun x => shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ := by
      have e : (fun x => shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ) =
          fun x => Y x φ + (lift P0 (H x, Y x) : ℝ) * P0 * M := by
        funext x
        rw [IGBlueprint.Lib.N25_2Pin.shift_apply]
      rw [e]
      have h1 : Measurable fun x => lift P0 (H x, Y x) := (measurable_lift P0).comp (D.measH.prodMk D.measY)
      have h2 : Measurable fun x => ((lift P0 (H x, Y x) : ℤ) : ℝ) :=
        (measurable_of_countable (fun j : ℤ => (j : ℝ))).comp h1
      exact ((measurable_eval φ).comp D.measY).add ((h2.mul_const _).mul_const _)
    exact continuous_cis.measurable.comp h
  have hf_int : Integrable (fun x => cis (shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ)) P :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_cis _).le)
  have key : (fun x => (Real.exp (-var H φ x / 2) : ℂ)) =ᵐ[P]
      condExp (readSigma P H) P (fun x => cis (shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ)) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (le_sigma (P := P) (H := H)) hf_int
      (fun s _ _ => hg_int.integrableOn) (fun S hS _ => ?_) hg_meas
    have a : Tendsto (fun n => ∫ x in S, cis (Y x (ψ n (index n (H x)))) ∂P) atTop
        (𝓝 (∫ x in S, cis (shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (continuous_cis.measurable.comp (hmeas n)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun _ => (norm_cis _).le) (ae_restrict_of_ae hlim)
    have b : Tendsto (fun n => ∫ x in S, (Real.exp (-var H (ψ n (index n (H x))) x / 2) : ℂ) ∂P) atTop
        (𝓝 (∫ x in S, (Real.exp (-var H φ x / 2) : ℂ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => ((aesm_index D (measurable_index n) (hres n)).mono
          (le_sigma (P := P) (H := H))).restrict) (integrable_const _)
        (fun n => ae_of_all _ fun x => norm_expvar _ x) (ae_restrict_of_ae hvar)
    have c : (fun n => ∫ x in S, cis (Y x (ψ n (index n (H x)))) ∂P) =
        fun n => ∫ x in S, (Real.exp (-var H (ψ n (index n (H x))) x / 2) : ℂ) ∂P := by
      funext n
      exact set_integral_index D (measurable_index n) (hres n) hS
    rw [c] at a
    exact tendsto_nhds_unique b a
  exact key.symm.trans (cov_ae D φ).symm

end LiftMain

open LiftMain in
/-- **A zero boundary field off a line, known modulo a period.** The multiple of the period is a measurable
function of the line and the field. -/
theorem zeroBoundary_lift_of (P0 : ℝ) (hP0 : 0 < P0) :
    ∃ I : Curve × PlaneField → ℤ, Measurable I ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (H : Ω → Curve) (Y : Ω → PlaneField), AEMeasurable H P → AEMeasurable Y P →
      (∀ᵐ x ∂P, IsCompact (offSet (H x)) ∧ IsConnected (offSet (H x)) ∧ (offSet (H x)).Nontrivial) →
      (∀ φ : PlaneTest, resonant P0 φ →
        condExp (readSigma P H) P (fun x => cis (Y x φ)) =ᵐ[P]
          fun x => charGaussian 0 (greenCov (offSet (H x))ᶜ φ φ)) →
      ∀ φ : PlaneTest,
        condExp (readSigma P H) P
            (fun x => cis (shift (Y x) ((I (H x, Y x) : ℝ) * P0) φ)) =ᵐ[P]
          fun x => charGaussian 0 (greenCov (offSet (H x))ᶜ φ φ) := by
  refine ⟨lift P0, measurable_lift P0, ?_⟩
  intro Ω _ P hP H Y hH hY hline hlaw φ
  set H' := hH.mk H with hH'
  set Y' := hY.mk Y with hY'
  have eH : H =ᵐ[P] H' := hH.ae_eq_mk
  have eY : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have es : readSigma P H = readSigma P H' := by
    refine MeasurableSpace.ext fun A => ?_
    rw [IGBlueprint.Lib.N42_1Fin.mem_readSigma, IGBlueprint.Lib.N42_1Fin.mem_readSigma]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨B, ⟨C, hC, rfl⟩, h⟩
      refine ⟨H' ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
      filter_upwards [h, eH] with x hx e
      rw [hx, mem_preimage, mem_preimage, e]
    · rintro ⟨B, ⟨C, hC, rfl⟩, h⟩
      refine ⟨H ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
      filter_upwards [h, eH] with x hx e
      rw [hx, mem_preimage, mem_preimage, e]
  have D : Data P H' Y' P0 := by
    refine ⟨hP0, hH.measurable_mk, hY.measurable_mk, ?_, ?_⟩
    · filter_upwards [hline, eH] with x hx e
      rwa [← e]
    · intro ρ hρ
      rw [← es]
      have e1 : (fun x => cis (Y' x ρ)) =ᵐ[P] fun x => cis (Y x ρ) := by
        filter_upwards [eY] with x e
        rw [e]
      refine (condExp_congr_ae e1).trans ((hlaw ρ hρ).trans ?_)
      filter_upwards [eH] with x e
      rw [e]
  have h := condExp_lift D φ
  rw [← es] at h
  have e1 : (fun x => cis (shift (Y x) ((lift P0 (H x, Y x) : ℝ) * P0) φ)) =ᵐ[P]
      fun x => cis (shift (Y' x) ((lift P0 (H' x, Y' x) : ℝ) * P0) φ) := by
    filter_upwards [eH, eY] with x e f
    rw [e, f]
  refine (condExp_congr_ae e1).trans (h.trans ?_)
  filter_upwards [eH] with x e
  rw [e]

end IGBlueprint.PrintedIV
