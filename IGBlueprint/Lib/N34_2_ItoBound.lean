import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N34_2_ItoSums
import InteractingSLE.Stochastic.LocalTime.Bridge
import MathFin.Probability.Brownian.Ito.ItoIsometryAdapted

/-! Card 34.2/23: the Itô bound and the limit of the bounded variation sums. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

theorem sq_norm_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℝ 2 μ) :
    ‖g‖^2 = ∫ x, (g x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [sq]

theorem sq_norm_toLp_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖^2 = ∫ x, (f x - g x)^2 ∂μ := by
  rw [sq_norm_Lp]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

theorem sq_norm_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [sq_norm_Lp]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x h
  rw [h]

theorem ae_subseq_of_integral_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : ℕ → α → ℝ} (hi : ∀ n, Integrable (H n) μ) (h0 : ∀ n x, 0 ≤ H n x)
    (h : Tendsto (fun n => ∫ x, H n x ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => H (ns i) x) atTop (𝓝 0) := by
  have he : Tendsto (fun n => eLpNorm (H n - fun _ => (0:ℝ)) 1 μ) atTop (𝓝 0) := by
    have e : ∀ n, eLpNorm (H n - fun _ => (0:ℝ)) 1 μ = ENNReal.ofReal (∫ x, H n x ∂μ) := by
      intro n
      have : (H n - fun _ => (0:ℝ)) = H n := by funext x; simp
      rw [this, eLpNorm_one_eq_lintegral_enorm,
        ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (h0 n x))
    simp only [e]
    simpa using ENNReal.tendsto_ofReal h
  have hm := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n => (hi n).aestronglyMeasurable) aestronglyMeasurable_const he
  exact hm.exists_seq_tendsto_ae

theorem abs_taylor_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y ε : ℝ}
    (h : ∀ z ∈ uIcc x y, |deriv (deriv f) z - deriv (deriv f) x| ≤ ε) :
    |f y - f x - deriv f x*(y-x) - deriv (deriv f) x*(y-x)^2/2| ≤ ε*(y-x)^2 := by
  have h2 : ContDiff ℝ (1+1) f := by rwa [one_add_one_eq_two]
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 h2).2.2
  have hd : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd1 : Differentiable ℝ (deriv f) := hf1.differentiable one_ne_zero
  set c := deriv (deriv f) x with hc
  have hx : x ∈ uIcc x y := left_mem_uIcc
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h x hx)
  have hg1 : ∀ z, HasDerivAt (fun z => deriv f z - c*(z-x)) (deriv (deriv f) z - c) z := by
    intro z
    have h3 := (hd1 z).hasDerivAt.sub (((hasDerivAt_id z).sub_const x).const_mul c)
    rw [mul_one] at h3
    exact h3
  have hb1 : ∀ z ∈ uIcc x y, |deriv f z - deriv f x - c*(z-x)| ≤ ε*|y-x| := by
    intro z hz
    have h3 := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => deriv f z - c*(z-x)) (C := ε)
      (fun w _ => (hg1 w).hasDerivWithinAt) (fun w hw => by
        rw [Real.norm_eq_abs]; exact h w hw) hx hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_self, mul_zero, sub_zero] at h3
    have e : deriv f z - deriv f x - c*(z-x) = deriv f z - c*(z-x) - deriv f x := by ring
    rw [e]
    exact h3.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hε)
  have hg : ∀ z, HasDerivAt (fun z => f z - deriv f x*(z-x) - c*(z-x)^2/2)
      (deriv f z - deriv f x - c*(z-x)) z := by
    intro z
    have h3 := ((hd z).hasDerivAt.sub (((hasDerivAt_id z).sub_const x).const_mul (deriv f x))).sub
      (((((hasDerivAt_id z).sub_const x).pow 2).const_mul c).div_const 2)
    refine h3.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have h3 := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f z - deriv f x*(z-x) - c*(z-x)^2/2) (C := ε*|y-x|)
    (fun w _ => (hg w).hasDerivWithinAt) (fun w hw => by
      rw [Real.norm_eq_abs]; exact hb1 w hw) hx right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq] at h3
  have e : f y - f x - deriv f x*(y-x) - c*(y-x)^2/2 =
      f y - deriv f x*(y-x) - c*(y-x)^2/2 - (f x - deriv f x*(x-x) - c*(x-x)^2/2) := by ring
  rw [e]
  exact h3

variable {p : Seed}

set_option maxHeartbeats 1600000 in
theorem ItoBound (hp : p.good) (w : CircleWord) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hc : w.legal ∧
      (M).map Prod.snd = gffLaw dWin (w.harmonic p.q (p.C+p.P)) ∧
      ∀ᵐ x ∂(M), let r := x.1
        w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen w ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0)) (hb : ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair),
      Adapted F (fun t x => x.1.past t) ∧
      InteractingSLE.IsFilteredBrownianReal F (fun t : ℝ≥0 => fun x : DiskPair =>
      (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t) M) (T : ℝ≥0) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    let X := fun (u : ℝ) (x : DiskPair) => x.1.W u.toNNReal - x.1.V 0 u.toNNReal
    let V := fun (u : ℝ) (x : DiskPair) => Real.sqrt p.q*p.b*u -
      (1+p.ρ/2)*x.1.V 0 u.toNNReal
    let t := fun n k : ℕ => (T:ℝ)*k/2^n
    ∃ Z : DiskPair → ℝ, MemLp Z 2 M ∧
      (∫ x, (Z x)^2 ∂M) ≤ p.q * ∫ x, (∫ u in (0:ℝ)..T, (deriv f (X u x))^2) ∂M ∧
      ∀ᵐ x ∂M, Tendsto (fun n : ℕ =>
        ∑ k ∈ Finset.range (2^n), deriv f (X (t n k) x) *
          (V (t n (k+1)) x - V (t n k) x))
        atTop (𝓝 (f (X T x) - f (X 0 x) - Z x -
          p.q/2 * ∫ u in (0:ℝ)..T, deriv (deriv f) (X u x))) := by
  intro X V t
  obtain ⟨F, hA, hB⟩ := hb
  set B : ℝ≥0 → DiskPair → ℝ := fun t x =>
    (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t with hBdef
  have hF : IsFilteredPreBrownian B F M :=
    InteractingSLE.LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hBm : ∀ s, Measurable (B s) := fun s => (hB.2.1 s).mono (F.le s) le_rfl
  have hT : (0:ℝ) ≤ T := T.coe_nonneg
  have hq : 0 < p.q := hp.1
  have hsq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  -- clamped weights
  have h2 : ContDiff ℝ (1+1) f := by rwa [one_add_one_eq_two]
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 h2).2.2
  have hfull : (0:ℝ) ≤ fullTurn := by unfold fullTurn; positivity
  set cl : ℝ → ℝ := fun y => max 0 (min y fullTurn) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm : ∀ y, cl y ∈ Icc 0 fullTurn := fun y => ⟨le_max_left _ _, max_le hfull (min_le_right _ _)⟩
  have hcleq : ∀ y ∈ Icc 0 fullTurn, cl y = y := fun y hy => by
    simp only [hcl]; rw [min_eq_left hy.2, max_eq_right hy.1]
  set g1 : ℝ → ℝ := fun y => deriv f (cl y) with hg1
  set g2 : ℝ → ℝ := fun y => deriv (deriv f) (cl y) with hg2
  have hg1c : Continuous g1 := hf1.continuous.comp hclc
  have hg2c : Continuous g2 := (hf1.continuous_deriv le_rfl).comp hclc
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 fullTurn)
    (hf1.continuous.continuousOn)
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 fullTurn)
    ((hf1.continuous_deriv le_rfl).continuousOn)
  have hb1 : ∀ y, |g1 y| ≤ C1 := fun y => by
    rw [← Real.norm_eq_abs]; exact hC1 _ (hclm y)
  have hb2 : ∀ y, |g2 y| ≤ C2 := fun y => by
    rw [← Real.norm_eq_abs]; exact hC2 _ (hclm y)
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hb1 0)
  have hC20 : 0 ≤ C2 := (abs_nonneg _).trans (hb2 0)
  -- grid
  set τ : ℕ → ℕ → ℝ≥0 := fun n k => (dyT T n k).toNNReal with hτ
  have hτm : ∀ n, Monotone (τ n) := fun n i j h => Real.toNNReal_mono (dyT_mono hT n h)
  have hτ0 : ∀ n, τ n 0 = 0 := fun n => by simp [hτ, dyT_zero]
  have hτc : ∀ n k, (τ n k : ℝ) = dyT T n k := fun n k => by
    refine Real.coe_toNNReal _ ?_
    unfold dyT; positivity
  have hτd : ∀ n k, (τ n (k+1) : ℝ) - τ n k = T/2^n := fun n k => by
    rw [hτc, hτc, dyT_succ_sub]
  have hXm : ∀ s : ℝ≥0, Measurable[F s] (fun x : DiskPair => x.1.W s - x.1.V 0 s) := by
    intro s
    have h := hA s
    have h1 : Measurable[F s] (fun x : DiskPair => (x.1.past s).1 s) :=
      (measurable_pi_apply s).comp h.fst
    have h3 : Measurable[F s] (fun x : DiskPair => (x.1.past s).2.1 0 s) :=
      (measurable_pi_apply s).comp ((measurable_pi_apply 0).comp h.snd.fst)
    have e : (fun x : DiskPair => x.1.W s - x.1.V 0 s) =
        fun x => (x.1.past s).1 s - (x.1.past s).2.1 0 s := by
      funext x; simp [Radial.past]
    rw [e]
    exact h1.sub h3
  set φ : ℕ → ℕ → DiskPair → ℝ := fun n k x => g1 (x.1.W (τ n k) - x.1.V 0 (τ n k)) with hφ
  set ψ : ℕ → ℕ → DiskPair → ℝ := fun n k x => g2 (x.1.W (τ n k) - x.1.V 0 (τ n k)) with hψ
  have hφa : ∀ n k, Measurable[F (τ n k)] (φ n k) := fun n k => hg1c.measurable.comp (hXm _)
  have hψa : ∀ n k, Measurable[F (τ n k)] (ψ n k) := fun n k => hg2c.measurable.comp (hXm _)
  have hφm : ∀ n k, Measurable (φ n k) := fun n k => (hφa n k).mono (F.le _) le_rfl
  have hφb : ∀ n k x, |φ n k x| ≤ C1 := fun n k x => hb1 _
  have hψb : ∀ n k x, |ψ n k x| ≤ C2 := fun n k x => hb2 _
  have hL2 : ∀ (g : DiskPair → ℝ) (K : ℝ), Measurable g → (∀ x, |g x| ≤ K) → MemLp g 2 M :=
    fun g K hg h => MemLp.of_bound hg.aestronglyMeasurable K
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  have hΔL2 : ∀ a b : ℝ≥0, MemLp (fun x => B b x - B a x) 2 M := fun a b =>
    (MathFin.QuadraticVariationL2.memLp_increment_four hF.toIsPreBrownianReal a b).mono_exponent
      (by norm_num)
  set S : ℕ → DiskPair → ℝ := fun n x => Real.sqrt p.q *
    ∑ k ∈ Finset.range (2^n), φ n k x*(B (τ n (k+1)) x - B (τ n k) x) with hS
  have hk : ∀ n k : ℕ, MemLp (fun x => φ n k x*(B (τ n (k+1)) x - B (τ n k) x)) 2 M := by
    intro n k
    refine MemLp.of_le_mul (c := C1) (hΔL2 (τ n k) (τ n (k+1)))
      ((hφm n k).aestronglyMeasurable.mul (hΔL2 _ _).1) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hφb n k x) (norm_nonneg _)
  have hSL : ∀ n, MemLp (S n) 2 M := by
    intro n
    have h := memLp_finsetSum (μ := M) (p := 2) (Finset.range (2^n))
      (f := fun k x => φ n k x*(B (τ n (k+1)) x - B (τ n k) x)) (fun k _ => hk n k)
    exact h.const_mul (Real.sqrt p.q)
  -- isometry
  have hiso : ∀ (m : ℕ) (a : ℕ → DiskPair → ℝ) (K : ℝ), (∀ j, Measurable[F (τ m j)] (a j)) →
      (∀ j x, |a j x| ≤ K) →
      ∫ x, (Real.sqrt p.q*∑ j ∈ Finset.range (2^m), a j x*(B (τ m (j+1)) x - B (τ m j) x))^2 ∂M =
        p.q * ∫ x, ∑ j ∈ Finset.range (2^m), (a j x)^2*(T/2^m) ∂M := by
    intro m a K ha hK
    have hL : ∀ j, MemLp (a j) 2 M := fun j => hL2 _ K ((ha j).mono (F.le _) le_rfl) (hK j)
    have h := MathFin.ItoIsometryAdapted.ito_isometry_discrete (μ := M) (B := B) (𝓕 := F) hF
      (N := 2^m) (t := τ m) (hτm m) (φ := a) ha hL
    simp only [mul_pow, Real.sq_sqrt hq.le]
    rw [integral_const_mul, h, integral_finsetSum _ fun j _ => (hL j).integrable_sq.mul_const _]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, hτd]
  -- paths
  have hpath : ∀ᵐ x ∂M,
      Continuous (fun u : ℝ => x.1.W u.toNNReal) ∧
      Continuous (fun u : ℝ => x.1.V 0 u.toNNReal) ∧
      (∀ u : ℝ, 0 ≤ u → X u x ∈ Icc 0 fullTurn) ∧
      BoundedVariationOn (fun u : ℝ => x.1.V 0 u.toNNReal) (Icc 0 T) := by
    filter_upwards [hc.2.2] with x hx
    obtain ⟨-, hfr, -, hsep, hbv⟩ := hx
    refine ⟨hfr.1.comp continuous_real_toNNReal, (hfr.2.1 0).comp continuous_real_toNNReal,
      fun u hu => (hsep.2.2 u hu).1, ?_⟩
    have h := hbv 0 T self_mem_Ici (mem_Ici.2 hT)
    rwa [inter_eq_self_of_subset_right Icc_subset_Ici_self] at h
  have hXc : ∀ᵐ x ∂M, Continuous (fun u => X u x) := by
    filter_upwards [hpath] with x hx
    exact hx.1.sub hx.2.1
  have hgX : ∀ (g : ℝ → ℝ), Continuous g → ∀ᵐ x ∂M,
      Tendsto (fun n => ∑ k ∈ Finset.range (2^n), g (X (dyT T n k) x)*(T/2^n)) atTop
        (𝓝 (∫ u in (0:ℝ)..T, g (X u x))) := by
    intro g hg
    filter_upwards [hXc] with x hx
    exact dyT_riemann hT (hg.comp hx).continuousOn
  -- L² Cauchy
  set D : ℕ → DiskPair → ℝ := fun n x => ⨆ m : {m : ℕ // n ≤ m},
    ∑ j ∈ Finset.range (2^m.1), (φ m.1 j x - φ n (j/2^(m.1-n)) x)^2*(T/2^m.1) with hD
  have hsum1 : ∀ m : ℕ, ∑ _j ∈ Finset.range (2^m), (T:ℝ)/2^m = T := by
    intro m
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have : (2:ℝ)^m ≠ 0 := pow_ne_zero m two_ne_zero
    field_simp
  have hdiff : ∀ (n m j : ℕ) x, (φ m j x - φ n (j/2^(m-n)) x)^2 ≤ (2*C1)^2 := by
    intro n m j x
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith [hφb m j x, hφb n (j/2^(m-n)) x]
  have hDterm : ∀ (n m : ℕ) x, ∑ j ∈ Finset.range (2^m),
      (φ m j x - φ n (j/2^(m-n)) x)^2*(T/2^m) ≤ (2*C1)^2*T := by
    intro n m x
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdiff n m j x)
      (div_nonneg hT (by positivity))).trans_eq ?_
    rw [← Finset.mul_sum, hsum1]
  have hDbdd : ∀ n x, BddAbove (range fun m : {m : ℕ // n ≤ m} =>
      ∑ j ∈ Finset.range (2^m.1), (φ m.1 j x - φ n (j/2^(m.1-n)) x)^2*(T/2^m.1)) := by
    intro n x
    exact ⟨(2*C1)^2*T, by rintro _ ⟨m, rfl⟩; exact hDterm n m.1 x⟩
  have hne : ∀ n, Nonempty {m : ℕ // n ≤ m} := fun n => ⟨⟨n, le_rfl⟩⟩
  have hD0 : ∀ n x, 0 ≤ D n x := by
    intro n x
    have := hne n
    refine le_ciSup_of_le (hDbdd n x) ⟨n, le_rfl⟩ (Finset.sum_nonneg fun j _ => ?_)
    exact mul_nonneg (sq_nonneg _) (div_nonneg hT (by positivity))
  have hDle : ∀ n x, D n x ≤ (2*C1)^2*T := fun n x => by
    have := hne n
    exact ciSup_le fun m => hDterm n m.1 x
  have hDm : ∀ n, Measurable (D n) := by
    intro n
    refine Measurable.iSup fun m => Finset.measurable_sum _ fun j _ => ?_
    exact (((hφm _ _).sub (hφm _ _)).pow_const 2).mul_const _
  have hDi : ∀ n, Integrable (D n) M := fun n =>
    (integrable_const ((2*C1)^2*T)).mono' (hDm n).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD0 n x)]; exact hDle n x)
  have hDlim : ∀ᵐ x ∂M, Tendsto (fun n => D n x) atTop (𝓝 0) := by
    filter_upwards [hXc] with x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := Real.sqrt (ε/(2*(T+1))) with hη
    have hη0 : 0 < η := Real.sqrt_pos.2 (div_pos hε (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (dyT_osc (T := T) (h := fun u => g1 (X u x)) (hg1c.comp hx).continuousOn hη0)
    refine ⟨N, fun n hn => ?_⟩
    have := hne n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 n x)]
    have hle : D n x ≤ η^2*T := by
      refine ciSup_le fun m => ?_
      have hterm : ∀ j ∈ Finset.range (2^m.1),
          (φ m.1 j x - φ n (j/2^(m.1-n)) x)^2*(T/2^m.1) ≤ η^2*(T/2^m.1) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hT (by positivity))
        have hb := dyT_block hT m.2 j
        have h := hN n hn _ (dyT_mem hT hj'.le) _ (dyT_mem hT (dyT_block_lt m.2 hj').le)
          (by rw [abs_of_nonneg (sub_nonneg.2 hb.1)]; exact hb.2)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.mul_sum, hsum1]
    refine hle.trans_lt ?_
    rw [hη, Real.sq_sqrt (div_pos hε (by linarith)).le, div_mul_eq_mul_div,
      div_lt_iff₀ (by linarith)]
    nlinarith
  have hDint : Tendsto (fun n => ∫ x, D n x ∂M) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := M) (F := D) (f := fun _ => (0:ℝ))
      (fun _ => (2*C1)^2*T) (fun n => (hDm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD0 n x)]; exact hDle n x) hDlim
    simpa using h
  have hSdiff : ∀ n m, n ≤ m → ∫ x, (S m x - S n x)^2 ∂M ≤ p.q * ∫ x, D n x ∂M := by
    intro n m hnm
    have e : ∀ x, S m x - S n x = Real.sqrt p.q*∑ j ∈ Finset.range (2^m),
        (φ m j x - φ n (j/2^(m-n)) x)*(B (τ m (j+1)) x - B (τ m j) x) := by
      intro x
      have h : (∑ k ∈ Finset.range (2^n), φ n k x*(B (τ n (k+1)) x - B (τ n k) x)) =
          ∑ j ∈ Finset.range (2^m), φ n (j/2^(m-n)) x*(B (τ m (j+1)) x - B (τ m j) x) :=
        dyT_block_sum (fun k => φ n k x) (fun u => B u.toNNReal x) T hnm
      simp only [hS]
      rw [h, ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
    have ha : ∀ j, Measurable[F (τ m j)] (fun x => φ m j x - φ n (j/2^(m-n)) x) := fun j =>
      (hφa m j).sub ((hφa n _).mono
        (F.mono (Real.toNNReal_mono (dyT_block hT hnm j).1)) le_rfl)
    have h := hiso m (fun j x => φ m j x - φ n (j/2^(m-n)) x) (2*C1) ha
      (fun j x => (abs_sub _ _).trans (by linarith [hφb m j x, hφb n (j/2^(m-n)) x]))
    simp only [e]
    rw [h]
    refine mul_le_mul_of_nonneg_left (integral_mono ?_ (hDi n) fun x => ?_) hq.le
    · exact integrable_finsetSum _ fun j _ =>
        ((hL2 _ (2*C1) ((hφm _ _).sub (hφm _ _)) fun x => (abs_sub _ _).trans
          (by linarith [hφb m j x, hφb n (j/2^(m-n)) x])).integrable_sq).mul_const _
    · exact le_ciSup (hDbdd n x) (⟨m, hnm⟩ : {m : ℕ // n ≤ m})
  set G : ℕ → Lp ℝ 2 M := fun n => (hSL n).toLp (S n) with hG
  have hdist : ∀ n m, n ≤ m → dist (G m) (G n) ≤ Real.sqrt (p.q * ∫ x, D n x ∂M) := by
    intro n m hnm
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hG, sq_norm_toLp_sub]
    exact hSdiff n m hnm
  have hcau : CauchySeq G := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2*Real.sqrt (p.q * ∫ x, D N x ∂M))
      (fun n m N hn hm => ?_) ?_
    · calc dist (G n) (G m) ≤ dist (G n) (G N) + dist (G m) (G N) := dist_triangle_right _ _ _
        _ ≤ _ := by rw [two_mul]; exact add_le_add (hdist N n hn) (hdist N m hm)
    · have h := ((hDint.const_mul p.q).sqrt).const_mul 2
      simpa using h
  obtain ⟨Zl, hZl⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨fun x => Zl x, Lp.memLp Zl, ?_, ?_⟩
  · -- second moment
    have h1 : Tendsto (fun n => ‖G n‖^2) atTop (𝓝 (‖Zl‖^2)) := (hZl.norm).pow 2
    set R : ℕ → DiskPair → ℝ := fun n x =>
      ∑ k ∈ Finset.range (2^n), (φ n k x)^2*(T/2^n) with hR
    have hGR : ∀ n, ‖G n‖^2 = p.q * ∫ x, R n x ∂M := by
      intro n
      rw [hG, sq_norm_toLp]
      exact hiso n (φ n) C1 (hφa n) (hφb n)
    have h2' : Tendsto (fun n => ∫ x, R n x ∂M) atTop
        (𝓝 (∫ x, (∫ u in (0:ℝ)..T, (g1 (X u x))^2) ∂M)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C1^2*T)
        (fun n => (Finset.measurable_sum _ fun k _ =>
          ((hφm n k).pow_const 2).mul_const _).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
      · have h0 : 0 ≤ R n x := Finset.sum_nonneg fun k _ =>
          mul_nonneg (sq_nonneg _) (div_nonneg hT (by positivity))
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        refine (Finset.sum_le_sum (g := fun _ => C1^2*(T/2^n)) fun k _ => ?_).trans_eq ?_
        · refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hT (by positivity))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hφb n k x) 2
        · rw [← Finset.mul_sum, hsum1]
      · filter_upwards [hgX (fun y => (g1 y)^2) (hg1c.pow 2)] with x hx
        exact hx
    have h3 : ‖Zl‖^2 = p.q * ∫ x, (∫ u in (0:ℝ)..T, (g1 (X u x))^2) ∂M := by
      refine tendsto_nhds_unique h1 ?_
      simp only [hGR]
      exact h2'.const_mul p.q
    rw [← sq_norm_Lp Zl, h3]
    refine le_of_eq ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hpath] with x hx
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hT] at hu
    simp only [hg1, hcleq _ (hx.2.2.1 u hu.1)]
  · -- almost sure limit
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hZl).exists_seq_tendsto_ae
    have hGS : ∀ᵐ x ∂M, ∀ n, G n x = S n x := ae_all_iff.2 fun n => (hSL n).coeFn_toLp
    set δ : ℕ → ℝ := fun n => (T:ℝ)/2^n with hδ
    set Q : ℕ → DiskPair → ℝ := fun n x =>
      ∑ k ∈ Finset.range (2^n), (B (τ n (k+1)) x - B (τ n k) x)^2 with hQ
    set U : ℕ → DiskPair → ℝ := fun n x => ∑ k ∈ Finset.range (2^n),
      ψ n k x*((B (τ n (k+1)) x - B (τ n k) x)^2 - ((τ n (k+1) : ℝ) - τ n k)) with hU
    have hlast : ∀ n, τ n (2^n) = T := fun n => by
      simp only [hτ, dyT_last, Real.toNNReal_coe]
    have hsq2 : ∀ n, ∑ k ∈ Finset.range (2^n), 2*((τ n (k+1) : ℝ) - τ n k)^2 = 2*(δ n*T) := by
      intro n
      simp only [hτd, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
      push_cast
      have : (2:ℝ)^n ≠ 0 := pow_ne_zero n two_ne_zero
      field_simp
    have hQi : ∀ n, Integrable (fun x => (Q n x - T)^2) M := by
      intro n
      have h := (weighted_qv hF (hτm n) (w := fun _ _ => (1:ℝ)) (fun _ => measurable_const)
        (C := 1) (fun _ _ => by simp) (2^n)).1
      have h' : MemLp (fun x => Q n x - T) 2 M := by
        refine (memLp_two_iff_integrable_sq ?_).2 (h.congr (Eventually.of_forall fun x => ?_))
        · exact ((Finset.measurable_sum _ fun k _ =>
            ((hBm _).sub (hBm _)).pow_const 2).sub_const _).aestronglyMeasurable
        · simp only [hQ, one_mul]
          rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => (τ n k : ℝ)), hlast, hτ0]
          simp
      exact h'.integrable_sq
    have hQle : ∀ n, ∫ x, (Q n x - T)^2 ∂M ≤ 2*(δ n*T) := by
      intro n
      have h := (weighted_qv hF (hτm n) (w := fun _ _ => (1:ℝ)) (fun _ => measurable_const)
        (C := 1) (fun _ _ => by simp) (2^n)).2
      rw [one_pow, one_mul, hsq2] at h
      refine le_trans (le_of_eq ?_) h
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hQ, one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => (τ n k : ℝ)), hlast, hτ0]
      simp
    have hUi : ∀ n, Integrable (fun x => (U n x)^2) M := fun n =>
      (weighted_qv hF (hτm n) (hψa n) (hψb n) (2^n)).1
    have hUle : ∀ n, ∫ x, (U n x)^2 ∂M ≤ C2^2*(2*(δ n*T)) := by
      intro n
      have h := (weighted_qv hF (hτm n) (hψa n) (hψb n) (2^n)).2
      rwa [hsq2] at h
    have hH0 : Tendsto (fun n => ∫ x, ((Q n x - T)^2 + (U n x)^2) ∂M) atTop (𝓝 0) := by
      have hδ0 : Tendsto δ atTop (𝓝 0) :=
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop (T:ℝ)
      have hbound : Tendsto (fun n => 2*(δ n*T) + C2^2*(2*(δ n*T))) atTop (𝓝 0) := by
        have h := (hδ0.mul_const (T:ℝ)).const_mul 2
        simpa using h.add (h.const_mul (C2^2))
      refine squeeze_zero (fun n => integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun n => ?_) hbound
      rw [integral_add (hQi n) (hUi n)]
      exact add_le_add (hQle n) (hUle n)
    obtain ⟨ms, hms, hae2⟩ := ae_subseq_of_integral_tendsto
      (H := fun i x => (Q (ns i) x - T)^2 + (U (ns i) x)^2)
      (fun i => (hQi _).add (hUi _)) (fun i x => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hH0.comp hns.tendsto_atTop)
    filter_upwards [hpath, hae, hae2, hGS, hgX g2 hg2c] with x hx hZx hHx hGx hRx
    obtain ⟨hWc, hVc, hXI, hbv⟩ := hx
    set k : ℕ → ℕ := fun i => ns (ms i) with hk
    have hkt : Tendsto k atTop atTop := hns.tendsto_atTop.comp hms.tendsto_atTop
    set v : ℝ → ℝ := fun u => x.1.V 0 u.toNNReal with hv
    set Vt : ℝ → ℝ := fun u => V u x with hVt
    have hVtbv : BoundedVariationOn Vt (Icc 0 T) := by
      have h1 : BoundedVariationOn (fun u => Real.sqrt p.q*p.b*u) (Icc 0 (T:ℝ)) := by
        have h := (LipschitzWith.locallyBoundedVariationOn
          (f := fun u : ℝ => Real.sqrt p.q*p.b*u) (C := ‖Real.sqrt p.q*p.b‖₊)
          (lipschitzWith_smul (Real.sqrt p.q*p.b)) (Icc 0 (T:ℝ)))
          0 T (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
        rwa [inter_self] at h
      have h3 : BoundedVariationOn (fun u => (1+p.ρ/2)*v u) (Icc 0 (T:ℝ)) :=
        (lipschitzWith_smul (1+p.ρ/2)).comp_boundedVariationOn hbv
      have h4 : eVariationOn Vt (Icc 0 (T:ℝ)) ≤
          eVariationOn (fun u => Real.sqrt p.q*p.b*u) (Icc 0 (T:ℝ)) +
          eVariationOn (fun u => (1+p.ρ/2)*v u) (Icc 0 (T:ℝ)) := by
        refine iSup_le fun P => ?_
        refine le_trans (Finset.sum_le_sum (g := fun i =>
          edist (Real.sqrt p.q*p.b*(P.2.1 (i+1))) (Real.sqrt p.q*p.b*(P.2.1 i)) +
          edist ((1+p.ρ/2)*v (P.2.1 (i+1))) ((1+p.ρ/2)*v (P.2.1 i))) fun i _ => ?_) ?_
        · show edist (Real.sqrt p.q*p.b*(P.2.1 (i+1)) - (1+p.ρ/2)*v (P.2.1 (i+1)))
            (Real.sqrt p.q*p.b*(P.2.1 i) - (1+p.ρ/2)*v (P.2.1 i)) ≤ _
          rw [sub_eq_add_neg, sub_eq_add_neg]
          exact (edist_add_add_le _ _ _ _).trans (by rw [edist_neg_neg])
        · rw [Finset.sum_add_distrib]
          exact add_le_add
            (eVariationOn.sum_le (f := fun u => Real.sqrt p.q*p.b*u) P.2.2.1 P.2.2.2)
            (eVariationOn.sum_le (f := fun u => (1+p.ρ/2)*v u) P.2.2.1 P.2.2.2)
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h3⟩) h4
    have hXcx : Continuous (fun u => X u x) := hWc.sub hVc
    obtain ⟨L, hL⟩ := dyT_stieltjes hT (h := fun u => g1 (X u x)) (v := Vt)
      (hg1c.comp hXcx).continuousOn hVtbv
    -- identify the limit along the subsequence
    have hXg : ∀ n j, j ≤ 2^n → X (dyT T n j) x ∈ Icc 0 fullTurn := fun n j hj =>
      hXI _ (dyT_mem hT hj).1
    set LS : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (2^n),
      g1 (X (dyT T n j) x)*(Vt (dyT T n (j+1)) - Vt (dyT T n j)) with hLS
    set Rm : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (2^n),
      (f (X (dyT T n (j+1)) x) - f (X (dyT T n j) x) -
        g1 (X (dyT T n j) x)*(X (dyT T n (j+1)) x - X (dyT T n j) x)) with hRm
    set Bt : ℝ → ℝ := fun u => (x.1.W u.toNNReal - x.1.W 0 + p.ρ/2*(v u - x.1.V 0 0))/
      Real.sqrt p.q - p.b*u with hBt
    have hBtc : Continuous Bt :=
      (((hWc.sub continuous_const).add (continuous_const.mul (hVc.sub continuous_const))).div_const
        _).sub (continuous_const.mul continuous_id)
    have hBτ : ∀ n j, B (τ n j) x = Bt (dyT T n j) := fun n j => by
      simp only [hBdef, hBt, hv, hτc]
      rfl
    set ΔB : ℕ → ℕ → ℝ := fun n j => Bt (dyT T n (j+1)) - Bt (dyT T n j) with hΔB
    set ΔV : ℕ → ℕ → ℝ := fun n j => Vt (dyT T n (j+1)) - Vt (dyT T n j) with hΔV
    have hΔX : ∀ n j, X (dyT T n (j+1)) x - X (dyT T n j) x =
        Real.sqrt p.q*ΔB n j + ΔV n j := by
      intro n j
      simp only [hΔB, hΔV, hBt, hVt, hv, V, X]
      field_simp
      ring
    have hφx : ∀ n j, φ n j x = g1 (X (dyT T n j) x) := fun n j => rfl
    have hψx : ∀ n j, ψ n j x = g2 (X (dyT T n j) x) := fun n j => rfl
    have hsplit : ∀ n, LS n = f (X T x) - f (X 0 x) - S n x - Rm n := by
      intro n
      have htel : ∑ j ∈ Finset.range (2^n),
          (f (X (dyT T n (j+1)) x) - f (X (dyT T n j) x)) = f (X T x) - f (X 0 x) := by
        rw [Finset.sum_range_sub (fun j => f (X (dyT T n j) x)), dyT_last, dyT_zero]
      have hSx : S n x = ∑ j ∈ Finset.range (2^n),
          g1 (X (dyT T n j) x)*(Real.sqrt p.q*ΔB n j) := by
        simp only [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hBτ, hBτ, hφx]
        ring
      rw [← htel, hSx]
      simp only [hLS, hRm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΔX]
      simp only [hΔV]
      ring
    have hSlim : Tendsto (fun i => S (k i) x) atTop (𝓝 (Zl x)) := by
      have h := hZx.comp hms.tendsto_atTop
      exact h.congr fun i => hGx _
    have hQlim : Tendsto (fun i => Q (k i) x) atTop (𝓝 T) := by
      have h : Tendsto (fun i => (Q (k i) x - T)^2) atTop (𝓝 0) :=
        squeeze_zero (fun i => sq_nonneg _) (fun i => le_add_of_nonneg_right (sq_nonneg _)) hHx
      have h' := h.sqrt
      simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h'
      have h0 := (tendsto_zero_iff_abs_tendsto_zero _).2 h'
      simpa using h0.add_const (T:ℝ)
    have hUlim : Tendsto (fun i => U (k i) x) atTop (𝓝 0) := by
      have h : Tendsto (fun i => (U (k i) x)^2) atTop (𝓝 0) :=
        squeeze_zero (fun i => sq_nonneg _) (fun i => le_add_of_nonneg_left (sq_nonneg _)) hHx
      have h' := h.sqrt
      simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h'
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 h'
    set I2 : ℝ := ∫ u in (0:ℝ)..T, g2 (X u x) with hI2
    have hR2 : Tendsto (fun i => ∑ j ∈ Finset.range (2^(k i)),
        g2 (X (dyT T (k i) j) x)*(T/2^(k i))) atTop (𝓝 I2) := hRx.comp hkt
    set K : ℝ := (eVariationOn Vt (Icc 0 (T:ℝ))).toReal with hK
    have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
    have hKle : ∀ n, ∑ j ∈ Finset.range (2^n), |ΔV n j| ≤ K := fun n =>
      dyT_variation hT hVtbv n
    set W2 : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (2^n),
      g2 (X (dyT T n j) x)*(Real.sqrt p.q*ΔB n j*ΔV n j + (ΔV n j)^2/2) with hW2
    set E : ℕ → ℝ := fun n => Rm n - ∑ j ∈ Finset.range (2^n),
      g2 (X (dyT T n j) x)*(X (dyT T n (j+1)) x - X (dyT T n j) x)^2/2 with hE
    have hRdec : ∀ n, Rm n = E n + p.q/2*(∑ j ∈ Finset.range (2^n),
        g2 (X (dyT T n j) x)*(T/2^n)) + p.q/2*U n x + W2 n := by
      intro n
      have hUx : U n x = ∑ j ∈ Finset.range (2^n),
          g2 (X (dyT T n j) x)*((ΔB n j)^2 - T/2^n) := by
        simp only [hU]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hBτ, hBτ, hτd, hψx]
      have hmain : ∑ j ∈ Finset.range (2^n),
          g2 (X (dyT T n j) x)*(X (dyT T n (j+1)) x - X (dyT T n j) x)^2/2 =
          p.q/2*(∑ j ∈ Finset.range (2^n), g2 (X (dyT T n j) x)*(T/2^n)) +
            p.q/2*U n x + W2 n := by
        simp only [hUx, hW2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : Real.sqrt p.q^2 = p.q := Real.sq_sqrt hq.le
        rw [hΔX]
        linear_combination (g2 (X (dyT T n j) x)*(ΔB n j)^2/2)*hs
      simp only [hE]
      rw [hmain]
      ring
    -- small errors
    have hosc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j < 2^n, |ΔB n j| ≤ ε ∧ |ΔV n j| ≤ ε ∧
        ∀ z ∈ uIcc (X (dyT T n j) x) (X (dyT T n (j+1)) x),
          |deriv (deriv f) z - deriv (deriv f) (X (dyT T n j) x)| ≤ ε := by
      intro ε hε
      have hVtc : Continuous Vt :=
        (continuous_const.mul continuous_id).sub (continuous_const.mul hVc)
      obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff_le.1
        (isCompact_Icc.uniformContinuousOn_of_continuous
          (s := Icc 0 fullTurn) (hf1.continuous_deriv le_rfl).continuousOn) ε hε
      filter_upwards [dyT_osc (T := T) (h := Bt) hBtc.continuousOn hε,
        dyT_osc (T := T) (h := Vt) hVtc.continuousOn hε,
        dyT_osc (T := T) (h := fun u => X u x) hXcx.continuousOn hη] with n h1 h3 h4
      intro j hj
      have hm0 := dyT_mem hT (n := n) hj.le
      have hm1 := dyT_mem hT (n := n) (Nat.succ_le_of_lt hj)
      have hgap : |dyT T n (j+1) - dyT T n j| ≤ T/2^n := by
        rw [dyT_succ_sub, abs_of_nonneg (div_nonneg hT (by positivity))]
      refine ⟨h1 _ hm1 _ hm0 hgap, h3 _ hm1 _ hm0 hgap, fun z hz => ?_⟩
      have hX0 := hXg n j hj.le
      have hX1 := hXg n (j+1) (Nat.succ_le_of_lt hj)
      have hzI : z ∈ Icc 0 fullTurn := (convex_Icc (0:ℝ) fullTurn).ordConnected.uIcc_subset hX0 hX1 hz
      have hd : dist z (X (dyT T n j) x) ≤ η := by
        rw [Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hz).trans (h4 _ hm1 _ hm0 hgap)
      have := hη' z hzI _ hX0 hd
      rwa [Real.dist_eq] at this
    have hW2lim : Tendsto W2 atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set c : ℝ := C2*(Real.sqrt p.q+1)*K+1 with hcdef
      have hc0 : 0 < c := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hosc (ε/c) (div_pos hε hc0))
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hterm : ∀ j ∈ Finset.range (2^n),
          |g2 (X (dyT T n j) x)*(Real.sqrt p.q*ΔB n j*ΔV n j + (ΔV n j)^2/2)| ≤
            C2*((Real.sqrt p.q+1)*(ε/c))*|ΔV n j| := by
        intro j hj
        obtain ⟨h1, h3, -⟩ := hN n hn j (Finset.mem_range.1 hj)
        have he0 : 0 ≤ ε/c := (div_pos hε hc0).le
        have h4 : |Real.sqrt p.q*ΔB n j*ΔV n j + (ΔV n j)^2/2| ≤
            (Real.sqrt p.q+1)*(ε/c)*|ΔV n j| := by
          refine (abs_add_le _ _).trans ?_
          have ha : |Real.sqrt p.q*ΔB n j*ΔV n j| ≤ Real.sqrt p.q*(ε/c)*|ΔV n j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) (abs_nonneg _)
          have hb' : |(ΔV n j)^2/2| ≤ (ε/c)*|ΔV n j| := by
            rw [abs_of_nonneg (by positivity), ← sq_abs, sq]
            have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (ΔV n j))
            have h6 := mul_nonneg (abs_nonneg (ΔV n j)) (abs_nonneg (ΔV n j))
            linarith
          calc |Real.sqrt p.q*ΔB n j*ΔV n j| + |(ΔV n j)^2/2|
              ≤ Real.sqrt p.q*(ε/c)*|ΔV n j| + (ε/c)*|ΔV n j| := add_le_add ha hb'
            _ = (Real.sqrt p.q+1)*(ε/c)*|ΔV n j| := by ring
        rw [abs_mul, mul_assoc C2]
        exact mul_le_mul (hb2 _) h4 (abs_nonneg _) hC20
      have he0 : 0 ≤ ε/c := (div_pos hε hc0).le
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_lt ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hKle n) (by positivity)).trans_lt ?_
      have e : C2*((Real.sqrt p.q+1)*(ε/c))*K = ε*((C2*(Real.sqrt p.q+1)*K)/c) := by ring
      rw [e]
      refine (mul_lt_iff_lt_one_right hε).2 ((div_lt_one hc0).2 ?_)
      rw [hcdef]; linarith
    have hElim : Tendsto (fun i => E (k i)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set c : ℝ := 2*p.q*(T+1) + 2*K + 1 with hcdef
      have hc0 : 0 < c := by positivity
      set η : ℝ := min 1 (ε/c) with hη
      have hη0 : 0 < η := lt_min one_pos (div_pos hε hc0)
      have h1 := hkt.eventually (hosc η hη0)
      have h3 : ∀ᶠ i in atTop, Q (k i) x < T+1 :=
        hQlim.eventually (gt_mem_nhds (lt_add_one _))
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h3)
      refine ⟨N, fun i hi => ?_⟩
      obtain ⟨ho, hQb⟩ := hN i hi
      rw [Real.dist_eq, sub_zero]
      set n := k i with hn
      have hterm : ∀ j ∈ Finset.range (2^n),
          |f (X (dyT T n (j+1)) x) - f (X (dyT T n j) x) -
              g1 (X (dyT T n j) x)*(X (dyT T n (j+1)) x - X (dyT T n j) x) -
            g2 (X (dyT T n j) x)*(X (dyT T n (j+1)) x - X (dyT T n j) x)^2/2| ≤
            η*(2*p.q*(ΔB n j)^2 + 2*|ΔV n j|) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        obtain ⟨-, h4, h5⟩ := ho j hj'
        have hX0 := hXg n j hj'.le
        have ht := abs_taylor_le hf (ε := η) h5
        simp only [hg1, hg2, hcleq _ hX0]
        refine ht.trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
        rw [hΔX]
        have hs : Real.sqrt p.q^2 = p.q := Real.sq_sqrt hq.le
        have h6 : (ΔV n j)^2 ≤ |ΔV n j| := by
          rw [← sq_abs, sq]
          exact mul_le_of_le_one_left (abs_nonneg _) (h4.trans (min_le_left _ _))
        nlinarith [sq_nonneg (Real.sqrt p.q*ΔB n j - ΔV n j)]
      have hEn : E n = ∑ j ∈ Finset.range (2^n),
          (f (X (dyT T n (j+1)) x) - f (X (dyT T n j) x) -
              g1 (X (dyT T n j) x)*(X (dyT T n (j+1)) x - X (dyT T n j) x) -
            g2 (X (dyT T n j) x)*(X (dyT T n (j+1)) x - X (dyT T n j) x)^2/2) := by
        simp only [hE, hRm, ← Finset.sum_sub_distrib]
      have hQn : Q n x = ∑ j ∈ Finset.range (2^n), (ΔB n j)^2 := by
        simp only [hQ]
        exact Finset.sum_congr rfl fun j _ => by rw [hBτ, hBτ]
      rw [hEn]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_lt ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hQn]
      have h7 : 2*p.q*Q n x + 2*∑ j ∈ Finset.range (2^n), |ΔV n j| < c := by
        have h8 := mul_le_mul_of_nonneg_left hQb.le (by positivity : (0:ℝ) ≤ 2*p.q)
        have h9 := hKle n
        rw [hcdef]; linarith
      refine (mul_lt_mul_of_pos_left h7 hη0).trans_le ?_
      refine (mul_le_mul_of_nonneg_right (min_le_right 1 (ε/c)) hc0.le).trans_eq ?_
      exact div_mul_cancel₀ ε hc0.ne'
    have hRlim : Tendsto (fun i => Rm (k i)) atTop (𝓝 (p.q/2*I2)) := by
      have h := ((hElim.add (hR2.const_mul (p.q/2))).add (hUlim.const_mul (p.q/2))).add
        (hW2lim.comp hkt)
      simp only [zero_add, mul_zero, add_zero] at h
      exact h.congr fun i => (hRdec (k i)).symm
    have hLlim : Tendsto (fun i => LS (k i)) atTop
        (𝓝 (f (X T x) - f (X 0 x) - Zl x - p.q/2*I2)) := by
      have h := (tendsto_const_nhds (x := f (X T x) - f (X 0 x))).sub hSlim |>.sub hRlim
      exact h.congr fun i => (hsplit (k i)).symm
    have hLval : L = f (X T x) - f (X 0 x) - Zl x - p.q/2*I2 :=
      tendsto_nhds_unique (hL.comp hkt) hLlim
    have hI : I2 = ∫ u in (0:ℝ)..T, deriv (deriv f) (X u x) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hT] at hu
      simp only [hg2, hcleq _ (hXI u hu.1)]
    rw [← hI, ← hLval]
    refine hL.congr fun n => Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have e : g1 (X (dyT T n j) x) = deriv f (X (dyT T n j) x) := by
      simp only [hg1, hcleq _ (hXg n j hj'.le)]
    rw [e]
    simp only [hVt, t, dyT, Nat.cast_add, Nat.cast_one]

end IGBlueprint.Lib.N34_2
