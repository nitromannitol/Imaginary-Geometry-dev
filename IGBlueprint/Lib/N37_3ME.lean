import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Inherited

/-!
# Node 37.3, input ME: the edge of the graph stage is a.e. measurable

`d.edge a B = a.segment (exit a B)` reads the trace `η` of the stage up to its first time in the
closed set `T = B.edge.trace`. Under `d.trace a`, `η` is continuous on `[0, t']` for every
`t' < life` (the stopped stages are generating traces), and the path crosses `T` before `life`.

* The exit time agrees with the measurable `eT T a` (`eT_eq`): the supremum over `m` of the least
  rational time before `life` at which `η` is within `1/(m+1)` of `T`.
* The segment is the uniform limit of the measurable raw curves `approx T n a`
  (`tendsto_approx`): `η` read through tent interpolation of its values at the times `k/2^n`.
* Hence `a ↦ d.edge a B` is a.e. measurable along any measurable `G` with `d.trace (G h)` a.e.
  (`aemeasurable_edge_comp`), and input ME of report 03 holds for the graph version (`ME`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_3

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] sphMetric sph_secondCountable sph_borel

local notation "I" => unitInterval

/-! ### A measurable first time in a closed set -/

/-- Rational times. -/
def gq (q : ℚ) : ℝ≥0 := Real.toNNReal q

/-- `η` is within `1/(m+1)` of `T` at the rational time `q`, before `life`. -/
def hitCond (T : Set Sph) (m : ℕ) (a : Stage) (q : ℚ) : Prop :=
  ((gq q : ℝ≥0) : ℝ≥0∞) < a.life ∧ Metric.infDist (pt (a.η (gq q))) T < 1 / ((m : ℝ) + 1)

def eM (T : Set Sph) (m : ℕ) (a : Stage) : ℝ≥0∞ :=
  ⨅ q : ℚ, if hitCond T m a q then ((gq q : ℝ≥0) : ℝ≥0∞) else ⊤

/-- The measurable first time in `T`. -/
def eT (T : Set Sph) (a : Stage) : ℝ≥0∞ := ⨆ m : ℕ, eM T m a

theorem measurableSet_hitCond (T : Set Sph) (m : ℕ) (q : ℚ) :
    MeasurableSet {a : Stage | hitCond T m a q} :=
  (measurableSet_lt measurable_const measurable_life).inter
    (measurableSet_lt ((Metric.continuous_infDist_pt T).measurable.comp
      (measurable_pt.comp (measurable_eta_at _))) measurable_const)

theorem measurable_eT (T : Set Sph) : Measurable (eT T) :=
  Measurable.iSup fun m => Measurable.iInf fun q =>
    Measurable.ite (measurableSet_hitCond T m q) measurable_const measurable_const

theorem isCompact_Iic' (b : ℝ≥0) : IsCompact (Iic b) := by
  rw [← Icc_bot]
  exact isCompact_Icc

theorem eT_eq {T : Set Sph} (hT : IsClosed T) {a : Stage} {t t' : ℝ≥0} (htt : t < t')
    (ht'L : (t' : ℝ≥0∞) < a.life) (hc : ContinuousOn a.η (Iic t')) (hhit : pt (a.η t) ∈ T) :
    eT T a = ((sInf {s : ℝ≥0 | pt (a.η s) ∈ T} : ℝ≥0) : ℝ≥0∞) := by
  set S := {s : ℝ≥0 | pt (a.η s) ∈ T} with hS
  set x := sInf S with hx
  have hpc : ContinuousOn (fun s => pt (a.η s)) (Iic t') :=
    OnePoint.continuous_coe.comp_continuousOn hc
  have hxt : x ≤ t := csInf_le (OrderBot.bddBelow S) hhit
  have hxt' : x < t' := hxt.trans_lt htt
  have hxS : x ∈ S := by
    set S' := Iic t ∩ (fun s => pt (a.η s)) ⁻¹' T with hS'
    have hS'c : IsClosed S' :=
      (hpc.mono (Iic_subset_Iic.2 htt.le)).preimage_isClosed_of_isClosed isClosed_Iic hT
    have hK : IsCompact S' := (isCompact_Iic' t).of_isClosed_subset hS'c inter_subset_left
    have hne : S'.Nonempty := ⟨t, mem_Iic.2 le_rfl, hhit⟩
    have hm := hK.sInf_mem hne
    have heq : sInf S' = x := by
      apply le_antisymm
      · refine le_csInf ⟨t, hhit⟩ fun s hs => ?_
        rcases le_or_gt s t with hst | hst
        · exact csInf_le (OrderBot.bddBelow _) ⟨mem_Iic.2 hst, hs⟩
        · exact (csInf_le (OrderBot.bddBelow S') (show t ∈ S' from ⟨mem_Iic.2 le_rfl, hhit⟩)).trans
            hst.le
      · exact csInf_le_csInf (OrderBot.bddBelow S) hne inter_subset_right
    rw [heq] at hm
    exact hm.2
  have hlt : ∀ s < x, s ∉ S := fun s hs hsS =>
    not_le.2 hs (csInf_le (OrderBot.bddBelow S) hsS)
  apply le_antisymm
  · show (⨆ m : ℕ, eM T m a) ≤ _
    refine iSup_le fun m => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hcx := hpc x (show x ∈ Iic t' from hxt'.le)
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 hcx (1 / ((m : ℝ) + 1)) (by positivity)
    have hgap : (0 : ℝ) < (t' : ℝ) - x := sub_pos.2 (by exact_mod_cast hxt')
    set w := min (min (ε : ℝ) δ) ((t' : ℝ) - x) with hw
    have hwpos : 0 < w := lt_min (lt_min (by exact_mod_cast hε) hδ) hgap
    have hw1 : w ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hw2 : w ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    have hw3 : w ≤ (t' : ℝ) - x := min_le_right _ _
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (x : ℝ) < x + w by linarith)
    have hq0 : (0 : ℝ) ≤ q := x.2.trans hq1.le
    have hgq : ((gq q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
    have hqt' : gq q ≤ t' := by
      rw [← NNReal.coe_le_coe, hgq]
      linarith
    have hcond : hitCond T m a q := by
      refine ⟨(ENNReal.coe_le_coe.2 hqt').trans_lt ht'L, ?_⟩
      have hd : dist (gq q) x < δ := by
        rw [NNReal.dist_eq, hgq, abs_of_nonneg (by linarith)]
        linarith
      exact (Metric.infDist_le_dist_of_mem (show pt (a.η x) ∈ T from hxS)).trans_lt
        (hδc (show gq q ∈ Iic t' from hqt') hd)
    have h1 : eM T m a ≤ (if hitCond T m a q then ((gq q : ℝ≥0) : ℝ≥0∞) else ⊤) :=
      iInf_le (fun q => if hitCond T m a q then ((gq q : ℝ≥0) : ℝ≥0∞) else ⊤) q
    rw [if_pos hcond] at h1
    refine h1.trans ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, hgq, NNReal.coe_add]
    linarith
  · by_contra hcon
    rw [not_le] at hcon
    obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcon
    have hcx : c < x := by exact_mod_cast hc2
    have hTne : T.Nonempty := ⟨_, hhit⟩
    have hcont : ContinuousOn (fun s => Metric.infDist (pt (a.η s)) T) (Iic c) :=
      (Metric.continuous_infDist_pt T).comp_continuousOn
        (hpc.mono (Iic_subset_Iic.2 (hcx.le.trans hxt'.le)))
    obtain ⟨s0, hs0, hmin⟩ := (isCompact_Iic' c).exists_isMinOn ⟨0, mem_Iic.2 zero_le⟩ hcont
    have hpos : 0 < Metric.infDist (pt (a.η s0)) T :=
      (hT.notMem_iff_infDist_pos hTne).1 (hlt s0 (lt_of_le_of_lt hs0 hcx))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    have hlt' : eM T m a < c := (le_iSup (fun m => eM T m a) m).trans_lt hc1
    obtain ⟨q, hq⟩ := iInf_lt_iff.1 hlt'
    by_cases hcond : hitCond T m a q
    · simp only [if_pos hcond] at hq
      have hqc : gq q ∈ Iic c := (ENNReal.coe_lt_coe.1 hq).le
      have h2 : Metric.infDist (pt (a.η s0)) T ≤ Metric.infDist (pt (a.η (gq q))) T := hmin hqc
      exact absurd hcond.2 (not_lt.2 (hm.le.trans h2))
    · simp only [if_neg hcond] at hq
      exact absurd hq (not_lt.2 le_top)

/-! ### Tent interpolation -/

def tent (y : ℝ) : ℝ := max 0 (1 - |y|)

theorem continuous_tent : Continuous tent :=
  continuous_const.max (continuous_const.sub continuous_abs)

theorem tent_nonneg (y : ℝ) : 0 ≤ tent y := le_max_left _ _

theorem tent_eq_zero {y : ℝ} (h : 1 ≤ |y|) : tent y = 0 := max_eq_left (by linarith)

theorem sum_tent {M : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ (M : ℝ) - 1) :
    ∑ k ∈ Finset.range M, tent (y - k) = 1 := by
  set m := ⌊y⌋₊ with hm
  have h1 : (m : ℝ) ≤ y := Nat.floor_le hy0
  have h2 : y < m + 1 := Nat.lt_floor_add_one y
  rw [Finset.sum_eq_add m (m + 1) (by omega)]
  · have e1 : tent (y - m) = 1 - (y - m) := by
      unfold tent
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    have e2 : tent (y - ((m + 1 : ℕ) : ℝ)) = y - m := by
      unfold tent
      push_cast
      rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
      ring
    rw [e1, e2]
    ring
  · intro c _ hc
    apply tent_eq_zero
    rcases lt_or_gt_of_ne hc.1 with h | h
    · have : (c : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h' : m + 2 ≤ c := by omega
      have : (m : ℝ) + 2 ≤ c := by exact_mod_cast h'
      rw [abs_of_neg (by linarith)]
      linarith
  · intro h
    have : (m : ℝ) < M := by linarith
    exact absurd (Finset.mem_range.2 (by exact_mod_cast this)) h
  · intro h
    apply tent_eq_zero
    rw [Finset.mem_range, not_lt] at h
    have : (M : ℝ) ≤ m + 1 := by exact_mod_cast h
    push_cast
    rw [abs_of_neg (by linarith)]
    linarith

theorem norm_sum_tent_sub_le {M : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ (M : ℝ) - 1)
    (v : ℕ → ℂ) (z : ℂ) {ε : ℝ} (h : ∀ k < M, |y - k| < 1 → ‖v k - z‖ ≤ ε) :
    ‖∑ k ∈ Finset.range M, (tent (y - k) : ℂ) * v k - z‖ ≤ ε := by
  have hs := sum_tent hy0 hyM
  have hz : z = ∑ k ∈ Finset.range M, (tent (y - k) : ℂ) * z := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul]
  have e : ∑ k ∈ Finset.range M, (tent (y - k) : ℂ) * v k - z =
      ∑ k ∈ Finset.range M, (tent (y - k) : ℂ) * (v k - z) := by
    conv_lhs => rw [hz]
    rw [← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [e]
  calc _ ≤ ∑ k ∈ Finset.range M, ‖(tent (y - k) : ℂ) * (v k - z)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range M, tent (y - k) * ε := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _)]
        by_cases hk1 : |y - k| < 1
        · exact mul_le_mul_of_nonneg_left (h k (Finset.mem_range.1 hk) hk1) (tent_nonneg _)
        · rw [tent_eq_zero (not_lt.1 hk1), zero_mul, zero_mul]
    _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

/-! ### The approximating raw curves -/

def gk (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

def Mn (n : ℕ) : ℕ := (n + 2) * 2 ^ n

/-- Tent interpolation of `η` at the times `k/2^n`. -/
def lin (n : ℕ) (a : Stage) (τ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (Mn n), (tent ((2 : ℝ) ^ n * τ - k) : ℂ) * a.η (gk n k)

theorem continuous_lin (n : ℕ) (a : Stage) : Continuous (lin n a) :=
  continuous_finsetSum _ fun _ _ =>
    (Complex.continuous_ofReal.comp (continuous_tent.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).mul continuous_const

theorem measurable_lin {f : Stage → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable fun a => lin n a (f a) :=
  Finset.measurable_sum _ fun _ _ =>
    (Complex.measurable_ofReal.comp (continuous_tent.measurable.comp
      ((hf.const_mul _).sub_const _))).mul (measurable_eta_at _)

def exitE (T : Set Sph) (a : Stage) : ℝ := ((eT T a).toNNReal : ℝ)

def approx (T : Set Sph) (n : ℕ) (a : Stage) : RawCurve :=
  ⟨fun s => pt (lin n a (exitE T a * s)),
    OnePoint.continuous_coe.comp
      ((continuous_lin n a).comp (continuous_const.mul continuous_subtype_val))⟩

theorem measurable_approx (T : Set Sph) (n : ℕ) : Measurable (approx T n) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  exact measurable_pt.comp
    (measurable_lin ((measurable_eT T).ennreal_toNNReal.coe_nnreal_real.mul_const _) n)

theorem dist_pt_le (z w : ℂ) : dist (pt z) (pt w) ≤ 2 * ‖z - w‖ := by
  rw [sph_dist]
  have h : sarg (pt z) (pt w) =
      ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := rfl
  rw [h]
  have h1 : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have := div_le_self (norm_nonneg (z - w)) (one_le_mul_of_one_le_of_one_le h1 h2)
  linarith

/-- **The approximants converge to the segment up to the first time in `T`.** -/
theorem tendsto_approx {T : Set Sph} (hT : IsClosed T) {a : Stage} {t t' : ℝ≥0} (htt : t < t')
    (ht'L : (t' : ℝ≥0∞) < a.life) (hc : ContinuousOn a.η (Iic t')) (hhit : pt (a.η t) ∈ T) :
    Tendsto (fun n => Curve.ofRaw (approx T n a)) atTop
      (𝓝 (a.segment (sInf {s : ℝ≥0 | pt (a.η s) ∈ T}))) := by
  set x := sInf {s : ℝ≥0 | pt (a.η s) ∈ T} with hx
  have hE : exitE T a = x := by
    unfold exitE
    rw [eT_eq hT htt ht'L hc hhit, ENNReal.toNNReal_coe]
  have hxt' : x < t' := (csInf_le (OrderBot.bddBelow {s : ℝ≥0 | pt (a.η s) ∈ T})
    (show t ∈ {s : ℝ≥0 | pt (a.η s) ∈ T} from hhit)).trans_lt htt
  have hmem : ∀ s : I, ((x : ℝ) * s).toNNReal ∈ Iic t' := fun s => by
    refine mem_Iic.2 (Real.toNNReal_le_iff_le_coe.2 ?_)
    calc (x : ℝ) * s ≤ x * 1 := mul_le_mul_of_nonneg_left s.2.2 x.2
      _ ≤ t' := by rw [mul_one]; exact_mod_cast hxt'.le
  have hm : Continuous fun s : I => ((x : ℝ) * s).toNNReal :=
    continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
  have hφc : Continuous fun s : I => a.η ((x : ℝ) * s).toNNReal :=
    hc.comp_continuous hm hmem
  let Φ : RawCurve := ⟨fun s => pt (a.η ((x : ℝ) * s).toNNReal),
    OnePoint.continuous_coe.comp hφc⟩
  have hseg : a.segment x = Curve.ofRaw Φ := by
    unfold Stage.segment
    exact N1_2.ofFun_eq_ofRaw fun u => rfl
  rw [hseg]
  refine (continuous_ofRaw.tendsto Φ).comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Iic' t').uniformContinuousOn_of_continuous hc) (ε / 4) (by positivity)
  have hgap : (0 : ℝ) < (t' : ℝ) - x := sub_pos.2 (by exact_mod_cast hxt')
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one (lt_min hδ hgap) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (x : ℝ)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : (1 / 2 : ℝ) ^ n < min δ ((t' : ℝ) - x) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hn)).trans_lt hN1
  have hnδ : (1 / 2 : ℝ) ^ n < δ := hn1.trans_le (min_le_left _ _)
  have hngap : (1 / 2 : ℝ) ^ n < (t' : ℝ) - x := hn1.trans_le (min_le_right _ _)
  have hn2 : (x : ℝ) ≤ n := hN2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp0 : (0 : ℝ) < 2 ^ n := by positivity
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2 fun s => ?_)
    (by linarith : ε / 2 < ε)
  show dist (pt (lin n a (exitE T a * s))) (pt (a.η ((x : ℝ) * s).toNNReal)) ≤ ε / 2
  refine (dist_pt_le _ _).trans ?_
  rw [hE]
  have hmems := hmem s
  set τ : ℝ := (x : ℝ) * s with hτ
  have hτ0 : 0 ≤ τ := mul_nonneg x.2 s.2.1
  have hτx : τ ≤ x := by
    calc τ ≤ x * 1 := mul_le_mul_of_nonneg_left s.2.2 x.2
      _ = x := mul_one _
  have key : ‖lin n a τ - a.η τ.toNNReal‖ ≤ ε / 4 := by
    unfold lin
    refine norm_sum_tent_sub_le (by positivity) ?_ (fun k => a.η (gk n k)) _ fun k _ hk => ?_
    · have h3 : (2 : ℝ) ^ n * τ ≤ 2 ^ n * n := mul_le_mul_of_nonneg_left (hτx.trans hn2) hp0.le
      unfold Mn
      push_cast
      nlinarith
    · have hgk : ((gk n k : ℝ≥0) : ℝ) = k / 2 ^ n := by
        unfold gk
        push_cast
        rfl
      have hk' : |τ - k / 2 ^ n| < (1 / 2) ^ n := by
        have e : τ - k / 2 ^ n = (2 ^ n * τ - k) / 2 ^ n := by field_simp
        rw [e, abs_div, abs_of_pos hp0, div_lt_iff₀ hp0, one_div_pow, one_div,
          inv_mul_cancel₀ hp0.ne']
        exact hk
      have hkmem : gk n k ∈ Iic t' := by
        show gk n k ≤ t'
        rw [← NNReal.coe_le_coe, hgk]
        have := (abs_lt.1 hk').1
        linarith
      have hd : dist (gk n k) τ.toNNReal < δ := by
        rw [NNReal.dist_eq, hgk, Real.coe_toNNReal _ hτ0, abs_sub_comm]
        exact hk'.trans hnδ
      have := hδu (gk n k) hkmem τ.toNNReal hmems hd
      rw [dist_eq_norm] at this
      exact this.le
  linarith

/-- **The edge is a.e. measurable along a measurable graph.** -/
theorem aemeasurable_edge_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Stage}
    (hG : Measurable G) (d : RootData) {B : Cap} (hB : B.valid) (hBI : B.flat ⊆ d.I)
    (htr : ∀ᵐ h ∂P, d.trace (G h)) :
    AEMeasurable (fun h => d.edge (G h) B) P := by
  have hT : IsClosed B.edge.trace := (isCompact_trace _).isClosed
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n h => Curve.ofRaw (approx B.edge.trace n (G h)))
    (fun n => (continuous_ofRaw.measurable.comp ((measurable_approx _ n).comp hG)).aemeasurable) ?_
  filter_upwards [htr] with h ht
  obtain ⟨t, htL, hthit⟩ := ht.2.2.2.2.2 B hB hBI
  obtain ⟨t', htt', ht'L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htL
  have hgen := (ht.2.2.2.2.1 t' ht'L).1.1
  have h1 : ContinuousOn ((G h).η ∘ min t') {s : ℝ≥0 | (s : ℝ≥0∞) ≤ (t' : ℝ≥0∞)} := hgen.2.1
  have hset : {s : ℝ≥0 | (s : ℝ≥0∞) ≤ (t' : ℝ≥0∞)} = Iic t' := by
    ext s
    simp
  rw [hset] at h1
  have hc : ContinuousOn (G h).η (Iic t') := h1.congr fun s hs => by
    show (G h).η s = (G h).η (min t' s)
    rw [min_eq_right hs]
  exact tendsto_approx hT (ENNReal.coe_lt_coe.1 htt') ht'L hc hthit

/-- **ME** (report 03), for the graph version: the edge of the graph stage is a.e. measurable. -/
theorem ME (d : RootData) (u : ℂ → ℝ) (N : Nest) (hN : N.valid) (hflat : N.outer.flat ⊆ d.I)
    (hg : d.graph u (d.version u)) :
    AEMeasurable (fun h => d.edge (d.version u h) N.inner) (gffLaw hWin u) := by
  have hin : N.inner.flat ⊆ N.outer.flat := by
    obtain ⟨-, -, -, ⟨h1, h2, -, -⟩, ⟨h3, h4, -, -⟩⟩ := hN
    exact Icc_subset_Icc (h3.trans h1).le (h2.trans h4).le
  exact aemeasurable_edge_comp hg.1 d hN.1 (hin.trans hflat) hg.2.1

end IGBlueprint.Lib.N37_3
