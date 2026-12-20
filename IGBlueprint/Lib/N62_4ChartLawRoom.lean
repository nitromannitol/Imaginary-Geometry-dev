import IGBlueprint.Lib.N62_4ChartLawRoomMap
import Mathlib.Probability.Independence.InfinitePi

/-!
# Q007 §1: room for a prescribed compact piece

Advisor answer 007 §1: "Fix `d ∈ (0,1)`. The event that `A_X` is uniformly close to the
constant `log d` on the closed unit disk has positive Gaussian probability. Condition the first
`N` coordinates into a small box and use the summable tail bound for the remaining coefficients."
"For any compact `K ⊂ D` choose `d` and rational `0 < a < b < c < 1` with `max_K |z| < d a`.
Then `K ⊂ R_X(D_a)` throughout a positive-probability event."

* `indep_cylinderEvents`: under the product law, coordinates in disjoint index sets are
  independent.
* `exists_tail_prob`: Markov's inequality for the weighted absolute tail.
* `exists_near_event`: for every constant `a` and `ε > 0`, a measurable event of positive mass
  on which `AbsGood`, `SqGood` and `‖A_X − a‖ ≤ ε` on the closed disk.
* `Univ`, `measurableSet_univGood`, `Univ.injOn`: a Borel quantitative univalence event.
* `logCode_conj`, `primCode_conj`: real symmetry of the codes.
* **`exists_room`**: every `0 ≤ r < 1` admits rational `0 < a < b < c < 1` and a measurable
  event of positive mass inside `Good` and `Univ`, on which `R_X` is univalent on the disk, maps
  the closed disk into a strictly smaller disk, and `closedBall 0 r ⊆ R_X '' ball 0 a`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology ProbabilityTheory intervalIntegral
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N62_4ChartLaw

/-! ### Prefix and tail are independent -/

theorem indep_cylinderEvents {S T : Set ℕ} (hST : Disjoint S T) :
    Indep (cylinderEvents (X := fun _ : ℕ => ℝ) S) (cylinderEvents T) gauss := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at h
  exact indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) h hST

/-- The tail of a sequence. -/
def tailSeq (N : ℕ) (X : ℕ → ℝ) : ℕ → ℝ := fun n => X (n + N)

theorem measurable_tailSeq (N : ℕ) : Measurable (tailSeq N) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (n + N)

theorem measurable_tailSeq_cyl (N : ℕ) :
    Measurable[cylinderEvents (X := fun _ : ℕ => ℝ) {i | N ≤ i}] (tailSeq N) := by
  rw [@measurable_pi_iff]
  intro n
  exact measurable_cylinderEvent_apply (X := fun _ : ℕ => ℝ) (i := n + N) (Nat.le_add_left N n)

theorem measurableSet_pre_cyl (N : ℕ) {B : Set (GaussianPast N)} (hB : MeasurableSet B) :
    MeasurableSet[cylinderEvents (X := fun _ : ℕ => ℝ) {i | i < N}] (pre N ⁻¹' B) := by
  have hm : Measurable[cylinderEvents (X := fun _ : ℕ => ℝ) {i | i < N}] (pre N) := by
    rw [@measurable_pi_iff]
    intro i
    exact measurable_cylinderEvent_apply (X := fun _ : ℕ => ℝ) (i := (i : ℕ)) i.2
  exact hm hB

/-- The weighted absolute tail. -/
def tailW (N : ℕ) (Y : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (|Y n| / (((n + N : ℕ) : ℝ) + 1) ^ 2)

theorem measurable_weight (k : ℕ) (c : ℝ) :
    Measurable fun Y : ℕ → ℝ => ENNReal.ofReal (|Y k| / c) := by
  have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  have hk : Measurable (fun Y : ℕ → ℝ => Y k) := measurable_pi_apply k
  exact ENNReal.measurable_ofReal.comp ((habs.comp hk).div_const _)

theorem measurable_tailW (N : ℕ) : Measurable (tailW N) :=
  Measurable.tsum fun n => measurable_weight n _

theorem lintegral_tailW (N : ℕ) :
    ∫⁻ X, tailW N (tailSeq N X) ∂gauss =
      (∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1) *
        ∑' n, ENNReal.ofReal (1 / (((n + N : ℕ) : ℝ) + 1) ^ 2) := by
  have hm : ∀ n, Measurable (fun X : ℕ → ℝ =>
      ENNReal.ofReal (|X (n + N)| / (((n + N : ℕ) : ℝ) + 1) ^ 2)) := fun n =>
    measurable_weight (n + N) _
  simp only [tailW, tailSeq]
  rw [lintegral_tsum fun n => (hm n).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h1 : (fun X : ℕ → ℝ => ENNReal.ofReal (|X (n + N)| / (((n + N : ℕ) : ℝ) + 1) ^ 2)) =
      fun X => ENNReal.ofReal |X (n + N)| * ENNReal.ofReal (1 / (((n + N : ℕ) : ℝ) + 1) ^ 2) := by
    funext X
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]
  have hmn : Measurable (fun X : ℕ → ℝ => ENNReal.ofReal |X (n + N)|) := by
    have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
    have hk : Measurable (fun Y : ℕ → ℝ => Y (n + N)) := measurable_pi_apply (n + N)
    exact ENNReal.measurable_ofReal.comp (habs.comp hk)
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal |x|) :=
    ENNReal.measurable_ofReal.comp continuous_abs.measurable
  rw [h1, lintegral_mul_const _ hmn]
  congr 1
  rw [← map_eval_gauss (n + N), lintegral_map hm1 (measurable_pi_apply _)]

/-- Markov's inequality for the weighted tail. -/
theorem exists_tail_prob {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧
      gauss {X | ENNReal.ofReal η ≤ tailW N (tailSeq N X)} ≤ ENNReal.ofReal (1 / 2) := by
  set c := ∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1 with hc
  have hcfin : c ≠ ∞ := by
    have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).abs
    exact hi.lintegral_lt_top.ne
  set C := c.toReal with hC
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hsum : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have hT := tendsto_sum_nat_add (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  have hpos : 0 < η / (2 * (C + 1)) := div_pos hη (by linarith)
  obtain ⟨N, hN1, hN⟩ :=
    ((eventually_ge_atTop 1).and (hT.eventually (gt_mem_nhds hpos))).exists
  refine ⟨N, hN1, ?_⟩
  have hs0 : 0 ≤ ∑' k : ℕ, 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 :=
    tsum_nonneg fun k => by positivity
  have hsN : Summable fun k : ℕ => 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 :=
    (summable_nat_add_iff N).2 hsum
  have hmeas : AEMeasurable (fun X => tailW N (tailSeq N X)) gauss :=
    ((measurable_tailW N).comp (measurable_tailSeq N)).aemeasurable
  refine (meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top).trans ?_
  rw [lintegral_tailW, ← hc, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsN,
    ← ENNReal.ofReal_toReal hcfin, ← hC, ← ENNReal.ofReal_mul hC0,
    ← ENNReal.ofReal_div_of_pos hη]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hη]
  have hle : C * ∑' k : ℕ, 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 ≤
      (C + 1) * ∑' k : ℕ, 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hs0
  have hlt : (C + 1) * ∑' k : ℕ, 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 ≤ η / 2 := by
    have h1 := hN.le
    have h2 : (C + 1) * (η / (2 * (C + 1))) = η / 2 := by
      have := hC1.ne'
      field_simp
    calc _ ≤ (C + 1) * (η / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = η / 2 := h2
  linarith

/-- The first `N` coordinates lie in a box with positive probability. -/
theorem gauss_pre_box_ne_zero (N : ℕ) (c : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    gauss (pre N ⁻¹' Set.pi univ (fun i : Fin N => Icc (c i - τ) (c i + τ))) ≠ 0 := by
  rw [← Measure.map_apply (measurable_pre N) (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    map_pre_gauss, finiteGaussian, Measure.pi_pi, Finset.prod_ne_zero_iff]
  intro i _ h0
  have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
  linarith

/-! ### The codes near a constant -/

theorem absGood_sub_center {X : ℕ → ℝ} (hX : AbsGood X) (a : ℝ) :
    AbsGood (fun n => X n - if n = 0 then a else 0) := by
  unfold AbsGood
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).2 hX).congr fun n => ?_
  simp

theorem logCode_sub_center {X : ℕ → ℝ} (hX : AbsGood X) (a : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    logCode X z - a = logCode (fun n => X n - if n = 0 then a else 0) z := by
  have hY := absGood_sub_center hX a
  set Y : ℕ → ℝ := fun n => X n - if n = 0 then a else 0 with hYdef
  have hs : ∀ W : ℕ → ℝ, AbsGood W → Summable fun n => coef W n * z ^ n := fun W hW =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
      (summable_norm_coef hW))
  rw [logCode, logCode, (hs X hX).tsum_eq_zero_add, (hs Y hY).tsum_eq_zero_add]
  have h1 : ∀ b : ℕ, coef Y (b + 1) = coef X (b + 1) := fun b => by simp [coef, hYdef]
  have h2 : ∑' b : ℕ, coef Y (b + 1) * z ^ (b + 1) = ∑' b : ℕ, coef X (b + 1) * z ^ (b + 1) :=
    tsum_congr fun b => by rw [h1]
  have h0 : coef Y 0 = coef X 0 - a := by simp [coef, hYdef]
  rw [h2, h0]
  simp only [pow_zero, mul_one]
  ring

theorem norm_logCode_sub_le {N : ℕ} (hN : 0 < N) {a τ η : ℝ} (hη : 0 < η) {X : ℕ → ℝ}
    (hX : AbsGood X) (hbox : ∀ i < N, |X i - if i = 0 then a else 0| ≤ τ)
    (htail : tailW N (tailSeq N X) < ENNReal.ofReal η) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖logCode X z - a‖ ≤ N * τ + η := by
  rw [logCode_sub_center hX a hz]
  have hY := absGood_sub_center hX a
  set Y : ℕ → ℝ := fun n => X n - if n = 0 then a else 0 with hYdef
  refine (norm_logCode_le hY hz).trans ?_
  rw [← Summable.sum_add_tsum_nat_add N hY]
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ Finset.range N, |Y i| / ((i : ℝ) + 1) ^ 2 ≤ ∑ _i ∈ Finset.range N, τ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 : 1 ≤ ((i : ℝ) + 1) ^ 2 := by
            have : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
            nlinarith
          exact (div_le_self (abs_nonneg _) h1).trans (hbox i (Finset.mem_range.1 hi))
      _ = N * τ := by simp
  · have hYt : ∀ n, Y (n + N) = X (n + N) := fun n => by
      simp [hYdef, hN.ne']
    have hsX : Summable fun n => |X (n + N)| / (((n + N : ℕ) : ℝ) + 1) ^ 2 :=
      (summable_nat_add_iff N).2 hX
    have hEq : tailW N (tailSeq N X) =
        ENNReal.ofReal (∑' n, |X (n + N)| / (((n + N : ℕ) : ℝ) + 1) ^ 2) := by
      simp only [tailW, tailSeq]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsX]
    rw [hEq, ENNReal.ofReal_lt_ofReal_iff hη] at htail
    simp only [hYt]
    exact htail.le

/-- **Positive probability near a constant.** -/
theorem exists_near_event (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gauss E ≠ 0 ∧ ∀ X ∈ E, AbsGood X ∧ SqGood X ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - a‖ ≤ ε := by
  obtain ⟨N, hN, hP⟩ := exists_tail_prob (half_pos hε)
  set c : ℕ → ℝ := fun i => if i = 0 then a else 0 with hcdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set τ : ℝ := ε / 2 / N with hτdef
  have hτ : 0 < τ := by positivity
  set B : Set (GaussianPast N) := Set.pi univ (fun i : Fin N => Icc (c i - τ) (c i + τ)) with hB
  set T : Set (ℕ → ℝ) := {X | tailW N (tailSeq N X) < ENNReal.ofReal (ε / 2)} with hTdef
  set M : Set (ℕ → ℝ) := {X | ENNReal.ofReal (ε / 2) ≤ tailW N (tailSeq N X)} with hMdef
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hTm : MeasurableSet T :=
    measurableSet_lt ((measurable_tailW N).comp (measurable_tailSeq N)) measurable_const
  refine ⟨pre N ⁻¹' B ∩ T ∩ {X | AbsGood X} ∩ {X | SqGood X},
    (((measurable_pre N hBm).inter hTm).inter measurableSet_absGood).inter measurableSet_sqGood,
    ?_, ?_⟩
  · have hA : gauss {X : ℕ → ℝ | AbsGood X}ᶜ = 0 := mem_ae_iff.1 ae_absGood
    have hS : gauss {X : ℕ → ℝ | SqGood X}ᶜ = 0 := mem_ae_iff.1 ae_sqGood
    have hTcyl : MeasurableSet[cylinderEvents (X := fun _ : ℕ => ℝ) {i | N ≤ i}] T :=
      measurable_tailSeq_cyl N (measurableSet_lt (measurable_tailW N) measurable_const)
    have hdisj : Disjoint {i : ℕ | i < N} {i : ℕ | N ≤ i} :=
      Set.disjoint_left.2 fun i (h1 : i < N) (h2 : N ≤ i) => absurd h2 (not_le.2 h1)
    have hInd := (Indep_iff _ _ _).1 (indep_cylinderEvents hdisj) (pre N ⁻¹' B) T
      (measurableSet_pre_cyl N hBm) hTcyl
    have hT0 : gauss T ≠ 0 := by
      intro h0
      have hU : T ∪ M = univ := by
        ext X
        simp only [mem_union, mem_univ, iff_true]
        exact lt_or_ge (tailW N (tailSeq N X)) (ENNReal.ofReal (ε / 2))
      have h1 : gauss (univ : Set (ℕ → ℝ)) ≤ gauss T + gauss M := by
        rw [← hU]
        exact measure_union_le _ _
      rw [measure_univ, h0, zero_add] at h1
      have h2 := h1.trans hP
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
      norm_num at h2
    rw [measure_inter_conull hS, measure_inter_conull hA, hInd]
    exact mul_ne_zero (gauss_pre_box_ne_zero N c hτ) hT0
  · rintro X ⟨⟨⟨hXB, hXT⟩, hXA⟩, hXS⟩
    refine ⟨hXA, hXS, fun z hz => ?_⟩
    have hbox : ∀ i < N, |X i - if i = 0 then a else 0| ≤ τ := by
      intro i hi
      have h : (if i = 0 then a else 0) - τ ≤ X i ∧ X i ≤ (if i = 0 then a else 0) + τ :=
        hXB ⟨i, hi⟩ (mem_univ _)
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    have hb := norm_logCode_sub_le hN (half_pos hε) hXA hbox hXT (mem_closedBall_zero_iff.1 hz)
    have hNt : (N : ℝ) * τ = ε / 2 := by
      have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
      rw [hτdef]
      field_simp
    linarith

/-! ### A Borel univalence event -/

/-- Quantitative univalence on the disk. -/
def Univ (X : ℕ → ℝ) : Prop :=
  ∃ q : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
    ‖w - z‖ ≤ ((q : ℝ) + 1) * ‖primCode X w - primCode X z‖

theorem Univ.injOn {X : ℕ → ℝ} (h : Univ X) : InjOn (primCode X) (ball 0 1) := by
  obtain ⟨q, hq⟩ := h
  intro z hz w hw hzw
  have h1 := hq z hz w hw
  rw [hzw, sub_self, norm_zero, mul_zero] at h1
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm

theorem measurableSet_univGood : MeasurableSet {X : ℕ → ℝ | AbsGood X ∧ Univ X} := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (ball (0 : ℂ) 1)
  have hE : {X : ℕ → ℝ | AbsGood X ∧ Univ X} = {X | AbsGood X} ∩
      ⋃ q : ℕ, ⋂ z ∈ s, ⋂ w ∈ s,
        {X | ‖(w : ℂ) - z‖ ≤ ((q : ℝ) + 1) * ‖primCode X w - primCode X z‖} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Univ]
    constructor
    · rintro ⟨h1, q, hq⟩
      exact ⟨h1, q, fun z _ w _ => hq z z.2 w w.2⟩
    · rintro ⟨h1, q, hq⟩
      refine ⟨h1, q, fun z hz w hw => ?_⟩
      have hR : Continuous (fun u : ball (0 : ℂ) 1 => primCode X u) :=
        (differentiableOn_primCode h1).continuousOn.domRestrict
      have hc : Continuous (fun p : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 =>
          ((q : ℝ) + 1) * ‖primCode X p.2 - primCode X p.1‖ - ‖(p.2 : ℂ) - p.1‖) :=
        (continuous_const.mul ((hR.comp continuous_snd).sub (hR.comp continuous_fst)).norm).sub
          ((continuous_subtype_val.comp continuous_snd).sub
            (continuous_subtype_val.comp continuous_fst)).norm
      have hcl : IsClosed {p : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 |
          0 ≤ ((q : ℝ) + 1) * ‖primCode X p.2 - primCode X p.1‖ - ‖(p.2 : ℂ) - p.1‖} :=
        isClosed_le continuous_const hc
      have hsub : s ×ˢ s ⊆ {p : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 |
          0 ≤ ((q : ℝ) + 1) * ‖primCode X p.2 - primCode X p.1‖ - ‖(p.2 : ℂ) - p.1‖} := by
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        have h2 := hq u hu v hv
        show 0 ≤ ((q : ℝ) + 1) * ‖primCode X v - primCode X u‖ - ‖(v : ℂ) - u‖
        linarith
      have hcs := hcl.closure_subset_iff.2 hsub
      rw [(hsd.prod hsd).closure_eq] at hcs
      have h3 := hcs (mem_univ ((⟨z, hz⟩, ⟨w, hw⟩) : ball (0 : ℂ) 1 × ball (0 : ℂ) 1))
      dsimp only [mem_ofPred_eq] at h3
      linarith
  rw [hE]
  refine measurableSet_absGood.inter (MeasurableSet.iUnion fun q => ?_)
  refine MeasurableSet.biInter hsc fun z _ => MeasurableSet.biInter hsc fun w _ =>
    measurableSet_le measurable_const ?_
  have hm : ∀ u : ℂ, Measurable fun X : ℕ → ℝ => primCode X u := fun u =>
    measurable_primCode.comp (measurable_id.prodMk (measurable_const (a := u)))
  exact measurable_const.mul ((hm _).sub (hm _)).norm

theorem univ_of_near {X : ℕ → ℝ} (hX : AbsGood X) {d ε : ℝ} (hd : 0 < d) (hε : ε < 1 / 2)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - Real.log d‖ ≤ ε) : Univ X := by
  obtain ⟨q, hq⟩ := exists_nat_ge (1 / (d * (1 - 2 * ε)))
  refine ⟨q, fun z hz w hw => ?_⟩
  have hl := dil_lipschitz hX hd hε.le h hz hw
  have hk : 0 < d * (1 - 2 * ε) := mul_pos hd (by linarith)
  have htri : d * ‖w - z‖ ≤ ‖primCode X w - primCode X z‖ + d * (2 * ε) * ‖w - z‖ := by
    have he : (d : ℂ) * (w - z) = (primCode X w - primCode X z) -
        ((primCode X w - d * w) - (primCode X z - d * z)) := by ring
    have h1 := norm_sub_le (primCode X w - primCode X z)
      ((primCode X w - d * w) - (primCode X z - d * z))
    rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le] at h1
    linarith
  have h1 : d * (1 - 2 * ε) * ‖w - z‖ ≤ ‖primCode X w - primCode X z‖ := by linarith
  have h2 : ‖w - z‖ ≤ 1 / (d * (1 - 2 * ε)) * ‖primCode X w - primCode X z‖ := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hk]
    linarith
  calc ‖w - z‖ ≤ 1 / (d * (1 - 2 * ε)) * ‖primCode X w - primCode X z‖ := h2
    _ ≤ ((q : ℝ) + 1) * ‖primCode X w - primCode X z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-! ### Real symmetry -/

theorem logCode_conj (X : ℕ → ℝ) (z : ℂ) :
    logCode X (starRingEnd ℂ z) = starRingEnd ℂ (logCode X z) := by
  rw [logCode, logCode, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, map_pow, coef, Complex.conj_ofReal]

theorem primCode_conj (X : ℕ → ℝ) (z : ℂ) :
    primCode X (starRingEnd ℂ z) = starRingEnd ℂ (primCode X z) := by
  have h : ∀ t : ℝ, Complex.exp (logCode X ((t : ℂ) * starRingEnd ℂ z)) =
      starRingEnd ℂ (Complex.exp (logCode X ((t : ℂ) * z))) := fun t => by
    have ht : (t : ℂ) * starRingEnd ℂ z = starRingEnd ℂ ((t : ℂ) * z) := by
      rw [map_mul, Complex.conj_ofReal]
    rw [ht, logCode_conj, Complex.exp_conj]
  rw [primCode, primCode, map_mul]
  simp only [h]
  rw [intervalIntegral_conj]

/-! ### Room -/

/-- **Room for a prescribed compact piece.** -/
theorem exists_room {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ a b c : ℚ, 0 < a ∧ a < b ∧ b < c ∧ (c : ℝ) < 1 ∧
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gauss E ≠ 0 ∧ E ⊆ {X | Good X} ∧
        E ⊆ {X | AbsGood X ∧ Univ X} ∧ ∀ X ∈ E,
          InjOn (primCode X) (ball 0 1) ∧
          (∃ ρ < 1, primCode X '' closedBall 0 1 ⊆ closedBall 0 ρ) ∧
          closedBall 0 r ⊆ primCode X '' ball 0 (a : ℝ) := by
  set ε : ℝ := (1 - r) / 16 with hεdef
  have hε0 : 0 < ε := by rw [hεdef]; linarith
  have hε1 : ε ≤ 1 / 16 := by rw [hεdef]; linarith
  set d : ℝ := 1 - 3 * ε with hddef
  have hd : 0 < d := by rw [hddef]; linarith
  have hρ : d * (1 + 2 * ε) < 1 := by rw [hddef]; nlinarith
  have h5 : 0 < 1 - 5 * ε := by linarith
  set L : ℝ := r / (1 - 5 * ε) with hLdef
  have hL0 : 0 ≤ L := div_nonneg hr0 h5.le
  have hL1 : L < 1 := by
    rw [hLdef, div_lt_one h5, hεdef]
    linarith
  obtain ⟨s, hLs, hs1⟩ := exists_rat_btwn hL1
  obtain ⟨a, hsa, ha1⟩ := exists_rat_btwn hs1
  obtain ⟨b, hab, hb1⟩ := exists_rat_btwn ha1
  obtain ⟨c, hbc, hc1⟩ := exists_rat_btwn hb1
  have hs0 : (0 : ℝ) ≤ s := hL0.trans hLs.le
  have ha0 : (0 : ℝ) < a := hs0.trans_lt hsa
  refine ⟨a, b, c, by exact_mod_cast ha0, by exact_mod_cast hab, by exact_mod_cast hbc, hc1, ?_⟩
  obtain ⟨E, hEm, hE0, hE⟩ := exists_near_event (Real.log d) hε0
  have hε2 : ε < 1 / 2 := by linarith
  have hrs : r ≤ d * s * (1 - 2 * ε) := by
    have h1 : r = L * (1 - 5 * ε) := by rw [hLdef, div_mul_cancel₀ r h5.ne']
    have h2 : 1 - 5 * ε ≤ d * (1 - 2 * ε) := by rw [hddef]; nlinarith
    rw [h1]
    calc L * (1 - 5 * ε) ≤ s * (1 - 5 * ε) := mul_le_mul_of_nonneg_right hLs.le h5.le
      _ ≤ s * (d * (1 - 2 * ε)) := mul_le_mul_of_nonneg_left h2 hs0
      _ = d * s * (1 - 2 * ε) := by ring
  refine ⟨E, hEm, hE0, fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨hA, hS, h⟩ := hE X hX
    exact good_of_bound hA hS hρ fun z hz =>
      norm_primCode_le_of_near hA hd hε2.le h (ball_subset_closedBall hz)
  · obtain ⟨hA, -, h⟩ := hE X hX
    exact ⟨hA, univ_of_near hA hd hε2 h⟩
  · obtain ⟨hA, -, h⟩ := hE X hX
    refine ⟨injOn_primCode_of_near hA hd hε2 h, ⟨d * (1 + 2 * ε), hρ, ?_⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 (norm_primCode_le_of_near hA hd hε2.le h hz)
    · refine (closedBall_subset_image_of_near hA hd hε2 h hs0 hs1 hrs).trans ?_
      exact image_mono (closedBall_subset_ball hsa)

end IGBlueprint.Lib.N62_4ChartLaw
