import MoT.S10Ch

/-!
# S10, comparison, part i: the rate

`E |∫ f edD_s - ∫ f dν| ≤ C e^{-c s}` for `ν` the boundary measure of the pinned sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov foldedCircle radius bdryApprox qBoundaryMeasure)
open QuantumZipper.BdryExist (bU bDens zField bdryRate log_one_div_radius)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

theorem k_sel {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) : ∃ k : ℕ, (1 + a) * (k * Real.log 2) ≤ s ∧
    s ≤ (1 + a) * (k * Real.log 2 + Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : 0 < (1 + a) * Real.log 2 := by positivity
  refine ⟨⌊s / ((1 + a) * Real.log 2)⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (div_nonneg hs hp.le)
    rw [le_div_iff₀ hp] at this; linarith
  · have := (Nat.lt_floor_add_one (s / ((1 + a) * Real.log 2))).le
    rw [div_le_iff₀ hp] at this; linarith

theorem q_le {r r' x : ℝ} (hr : 0 < r) (hx : r' = x * r) (h0 : 0 ≤ x) (h1 : x ≤ 3 / 4) :
    r ^ 2 / (r - r') ^ 2 - 1 ≤ 32 * x := by
  have h2 : 0 < 1 - x := by linarith
  have e : r ^ 2 / (r - r') ^ 2 = 1 / (1 - x) ^ 2 := by
    rw [hx, show r - x * r = r * (1 - x) by ring, mul_pow]
    field_simp
  rw [e, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have h3 : (1 / 4 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith

/-- The defect of the balayage energy is small. -/
theorem vD_le {s R a L : ℝ} {k : ℕ} (hL : L = k * Real.log 2) (h1 : (1 + a) * L ≤ s) (ha : 0 < a)
    (N : Near (eta s 0) 0 (radius k) (3 / 4 * Real.exp (-s)) R) :
    vD s (radius k) ≤ 48 * Real.exp (-(a * L)) := by
  have hL0 : 0 ≤ L := by rw [hL]; have := Real.log_pos one_lt_two; positivity
  have hr : radius k = Real.exp (-L) := by
    rw [hL, ← log_one_div_radius, one_div, Real.log_inv, neg_neg, Real.exp_log (QuantumZipper.radius_pos k)]
  have h := Eb_le N
  have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have he : Real.exp (-(s - L)) ≤ Real.exp (-(a * L)) := Real.exp_le_exp.2 (by linarith)
  have he1 : Real.exp (-(a * L)) ≤ 1 := by rw [Real.exp_le_one_iff]; have := mul_nonneg ha.le hL0; linarith
  have hq := q_le (r' := 3 / 4 * Real.exp (-s)) (x := 3 / 4 * Real.exp (-(s - L))) (QuantumZipper.radius_pos k) (by
    rw [hr, mul_assoc, ← Real.exp_add]; congr 2; ring) (by positivity) (by linarith)
  unfold vD
  refine h.trans ?_
  nlinarith [Real.exp_pos (-(s - L)), Real.exp_pos (-(a * L))]

/-- The decay number. -/
def ra (γ : ℝ) : ℝ := (1 - γ ^ 2 / 2 + (max 0 ((3 * γ - 2) / 4)) ^ 2) / 4

theorem ra_pos {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) : 0 < ra γ := by
  have := QuantumZipper.BdryExist.bdryRate_e1_pos hγ hγ2
  unfold ra; positivity

theorem rate_one (hG : IsFree hWin kerH P G) (hm : Measurable G) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {S : Set ℝ} (hS : MeasurableSet S) (hSf : volume S < ⊤) {R : ℝ} (hSR : ∀ t ∈ S, |t| + 1 ≤ R)
    (hR1 : 1 ≤ R) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (s : ℝ), (1 + ra γ) * (k * Real.log 2) ≤ s →
      s ≤ (1 + ra γ) * (k * Real.log 2 + Real.log 2) →
      ∫ ω, |∫ t in S, (f t * edD γ G R s t ω - f t * bDens γ (fun ω => smp (G ω)) R k t ω)| ∂P ≤
        C * Real.exp (-(min (ra γ / 2) ((2 - γ) ^ 2 / 16) * (k * Real.log 2))) := by
  have ha := ra_pos hγ hγ2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hR1
  set a := ra γ with had
  set θ := max 0 ((3 * γ - 2) / 4) with hθ
  set m := volume.real S with hmS
  have hm0 : 0 ≤ m := measureReal_nonneg
  set K := 48 + 2 * Real.log R with hK
  set w0 := 2 * ((1 + a) * Real.log 2) + |K0| with hw0
  set C1 := Real.exp ((γ - θ) ^ 2 * K / 2) with hC1
  set C2 := Real.exp ((γ / 2 + (2 - γ) / 4) ^ 2 * K / 2) with hC2
  set C3 := Real.exp (γ ^ 2 / 4 * Real.log R) with hC3
  set b0 := √(48 * Real.exp 48) with hb0
  set D := M ^ 2 * (2 * Real.exp w0 * C1) * (4 * m) with hD
  have p1 := Real.exp_pos ((γ - θ) ^ 2 * K / 2)
  have p2 : 0 < C2 := Real.exp_pos _
  have p3 : 0 < C3 := Real.exp_pos _
  have hb0p : 0 < b0 := Real.sqrt_pos.2 (by positivity)
  have hD0 : 0 ≤ D := by positivity
  refine ⟨√D + M * (2 * C2) * m + M * (C3 * b0) * m, by positivity, fun k s h1 h2 => ?_⟩
  set L := k * Real.log 2 with hL
  have h20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL0 : 0 ≤ L := by positivity
  have hrad := QuantumZipper.radius_pos k
  have hr : radius k = Real.exp (-L) := by
    rw [hL, ← log_one_div_radius, one_div, Real.log_inv, neg_neg, Real.exp_log hrad]
  have hr1 : radius k ≤ 1 := QuantumZipper.BdryExist.radius_le_one k
  have haL : 0 ≤ a * L := by positivity
  have hrs : 3 / 4 * Real.exp (-s) < radius k := by
    have : Real.exp (-s) ≤ radius k := by rw [hr]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  have N0 : Near (eta s 0) 0 (radius k) (3 / 4 * Real.exp (-s)) R := near hrs (by simpa using hr1.trans hR1)
  have hv := vD_le hL h1 ha N0
  have hv0 : 0 ≤ vD s (radius k) := Eb_ge hG hm N0
  have hEb : -2 * Real.log (radius k) ≤ Eb s (radius k) := by unfold vD at hv0; linarith
  have hlr : Real.log (radius k) = -L := by rw [hr, Real.log_exp]
  rw [hlr] at hEb
  have he1 : Real.exp (-(a * L)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hg4 : γ ^ 2 / 4 ≤ 1 := by nlinarith
  have hB2 : Real.exp (γ ^ 2 / 4 * vD s (radius k)) - 1 ≤ (b0 * Real.exp (-(a * L / 2))) ^ 2 := by
    set y := γ ^ 2 / 4 * vD s (radius k) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 48 * Real.exp (-(a * L)) := (mul_le_of_le_one_left hv0 hg4).trans hv
    have hy2 : Real.exp y - 1 ≤ y * Real.exp y := by
      have h := Real.add_one_le_exp (-y)
      have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos y]
    have hy3 : Real.exp y ≤ Real.exp 48 := Real.exp_le_exp.2 (by linarith)
    have e : (b0 * Real.exp (-(a * L / 2))) ^ 2 = 48 * Real.exp (-(a * L)) * Real.exp 48 := by
      rw [mul_pow, hb0, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      rw [show ((2 : ℕ) : ℝ) * -(a * L / 2) = -(a * L) by push_cast; ring]; ring
    rw [e]
    exact hy2.trans (mul_le_mul hy1 hy3 (Real.exp_pos _).le (by positivity))
  have hst := step hG hm hγ hγ2 hS hSf hSR hR1 hf hM (K := K) (W := 2 * (a * L) + w0) hrs
    (by rw [hK]; linarith) (by positivity)
    (by rw [hw0]; linarith [le_abs_self K0]) (B := b0 * Real.exp (-(a * L / 2))) (by positivity) hB2
  refine hst.trans ?_
  rw [log_one_div_radius k, ← hL, ← hθ, ← hC1, ← hC2, ← hC3, ← hmS]
  set c := min (a / 2) ((2 - γ) ^ 2 / 16) with hc
  have c1 : c * L ≤ a / 2 * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL0
  have c2 : c * L ≤ (2 - γ) ^ 2 / 16 * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL0
  have t1 : √(M ^ 2 * ((1 + Real.exp (γ ^ 2 / 4 * (2 * (a * L) + w0))) *
      (C1 * Real.exp ((γ ^ 2 / 2 - θ ^ 2) * L))) * (2 * (2 * radius k) * m)) ≤ √D * Real.exp (-(c * L)) := by
    have hw : 0 ≤ 2 * (a * L) + w0 := by positivity
    have h3 : 1 + Real.exp (γ ^ 2 / 4 * (2 * (a * L) + w0)) ≤ 2 * Real.exp (2 * (a * L) + w0) := by
      have h4 : Real.exp (γ ^ 2 / 4 * (2 * (a * L) + w0)) ≤ Real.exp (2 * (a * L) + w0) :=
        Real.exp_le_exp.2 (mul_le_of_le_one_left hw hg4)
      have h5 : 1 ≤ Real.exp (2 * (a * L) + w0) := Real.one_le_exp hw
      linarith
    have h6 : M ^ 2 * ((1 + Real.exp (γ ^ 2 / 4 * (2 * (a * L) + w0))) *
        (C1 * Real.exp ((γ ^ 2 / 2 - θ ^ 2) * L))) * (2 * (2 * radius k) * m) ≤
        D * Real.exp (-(a * L)) ^ 2 := by
      have e : D * Real.exp (-(a * L)) ^ 2 = M ^ 2 * (2 * Real.exp (2 * (a * L) + w0) *
          (C1 * Real.exp ((γ ^ 2 / 2 - θ ^ 2) * L))) * (2 * (2 * radius k) * m) := by
        have e1 : Real.exp (-(a * L)) ^ 2 = Real.exp (2 * (a * L)) * Real.exp ((γ ^ 2 / 2 - θ ^ 2) * L) *
            Real.exp (-L) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1
          rw [had, ra, ← hθ]; push_cast; ring
        rw [e1, hD, hr, show Real.exp (2 * (a * L) + w0) = Real.exp (2 * (a * L)) * Real.exp w0 from Real.exp_add _ _]
        ring
      rw [e]
      gcongr
    calc _ ≤ √(D * Real.exp (-(a * L)) ^ 2) := Real.sqrt_le_sqrt h6
      _ = √D * Real.exp (-(a * L)) := by rw [Real.sqrt_mul hD0, Real.sqrt_sq (Real.exp_pos _).le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.sqrt_nonneg _)
  have t2 : M * (2 * (C2 * Real.exp (-((2 - γ) ^ 2 / 16) * L))) * m ≤ M * (2 * C2) * m * Real.exp (-(c * L)) := by
    have h3 : Real.exp (-((2 - γ) ^ 2 / 16) * L) ≤ Real.exp (-(c * L)) := Real.exp_le_exp.2 (by linarith)
    calc _ = M * (2 * C2) * m * Real.exp (-((2 - γ) ^ 2 / 16) * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have t3 : M * (C3 * (b0 * Real.exp (-(a * L / 2)))) * m ≤ M * (C3 * b0) * m * Real.exp (-(c * L)) := by
    have h3 : Real.exp (-(a * L / 2)) ≤ Real.exp (-(c * L)) := Real.exp_le_exp.2 (by linarith)
    calc _ = M * (C3 * b0) * m * Real.exp (-(a * L / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- **The rate.** -/
theorem rate (hG : IsFree hWin kerH P G) (hm : Measurable G) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {S : Set ℝ} (hS : MeasurableSet S) (hSf : volume S < ⊤) {R : ℝ} (hSR : ∀ t ∈ S, |t| + 1 ≤ R)
    (hR1 : 1 ≤ R) {f : ℝ → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) (hfS : ∀ t ∉ S, f t = 0) :
    ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∀ s, 0 ≤ s →
      Integrable (fun ω => (∫ t in S, f t * edD γ G R s t ω) -
        ∫ t, f t ∂qBoundaryMeasure γ (zField (fun ω => smp (G ω)) R ω)) P ∧
      ∫ ω, |(∫ t in S, f t * edD γ G R s t ω) -
        ∫ t, f t ∂qBoundaryMeasure γ (zField (fun ω => smp (G ω)) R ω)| ∂P ≤ C * Real.exp (-(c * s)) := by
  have := hG.prob
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hcs
  have hM' : ∀ t, |f t| ≤ M := fun t => by simpa [Real.norm_eq_abs] using hM t
  have hX := smp_free hG hm
  obtain ⟨C1, hC1, H1⟩ := rate_one hG hm hγ hγ2 hS hSf hSR hR1 hf.measurable hM'
  obtain ⟨C2, hC2, H2⟩ := QuantumZipper.BdryExist.integral_abs_bdryApprox_sub_qBoundaryMeasure_le hX hγ hγ2 hS hSf
    hSR hf hcs hfS
  have ha := ra_pos hγ hγ2
  have hβ := QuantumZipper.BdryExist.bdryRate_pos hγ hγ2
  have h20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c1 := min (ra γ / 2) ((2 - γ) ^ 2 / 16) with hc1
  have hc1p : 0 < c1 := lt_min (by positivity) (by have : 0 < 2 - γ := by linarith
                                                   positivity)
  set c := min c1 (bdryRate γ) with hc
  have hcp : 0 < c := lt_min hc1p hβ
  refine ⟨(C1 + C2) * Real.exp (c * Real.log 2), c / (1 + ra γ), by positivity, by positivity, fun s hs => ?_⟩
  obtain ⟨k, h1, h2⟩ := k_sel ha hs
  set L := k * Real.log 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hrk : radius k = Real.exp (-L) := by
    rw [hL, ← log_one_div_radius, one_div, Real.log_inv, neg_neg, Real.exp_log (QuantumZipper.radius_pos k)]
  have hr1 : radius k ≤ 1 := QuantumZipper.BdryExist.radius_le_one k
  have hrs : 3 / 4 * Real.exp (-s) < radius k := by
    have haL : 0 ≤ ra γ * L := by positivity
    have : Real.exp (-s) ≤ radius k := by rw [hrk]; exact Real.exp_le_exp.2 (by linarith)
    have := QuantumZipper.radius_pos k
    linarith
  have N : ∀ t ∈ S, Near (eta s t) t (radius k) (3 / 4 * Real.exp (-s)) R := fun t ht =>
    near hrs (by linarith [hSR t ht])
  have i1 := int_edD hG hm hS hSf N hf.measurable hM' γ
  have i2 := QuantumZipper.BdryExist.integrable_fDens hX hS hSf hSR γ hf.measurable hM' k
  obtain ⟨j2, b2⟩ := H2 k
  have b1 := H1 k s h1 h2
  have j1 : Integrable (fun ω => ∫ t in S, (f t * edD γ G R s t ω -
      f t * bDens γ (fun ω => smp (G ω)) R k t ω)) P := (i1.sub i2).integral_prod_left
  have e : ∀ᵐ ω ∂P, (∫ t in S, f t * edD γ G R s t ω) -
        ∫ t, f t ∂qBoundaryMeasure γ (zField (fun ω => smp (G ω)) R ω) =
      (∫ t in S, (f t * edD γ G R s t ω - f t * bDens γ (fun ω => smp (G ω)) R k t ω)) +
        ((∫ t, f t ∂bdryApprox γ (zField (fun ω => smp (G ω)) R ω) k) -
          ∫ t, f t ∂qBoundaryMeasure γ (zField (fun ω => smp (G ω)) R ω)) := by
    filter_upwards [i1.prod_right_ae, i2.prod_right_ae] with ω k1 k2
    have k3 := integral_sub k1 k2
    rw [k3, QuantumZipper.BdryExist.integral_bdryApprox_zField γ R k hS hfS ω]; ring
  have j := j1.add j2
  refine ⟨j.congr (e.mono fun ω h => h.symm), ?_⟩
  have hcL : Real.exp (-(c * L)) ≤ Real.exp (c * Real.log 2) * Real.exp (-(c / (1 + ra γ) * s)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : c / (1 + ra γ) * s ≤ c / (1 + ra γ) * ((1 + ra γ) * (L + Real.log 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : c / (1 + ra γ) * ((1 + ra γ) * (L + Real.log 2)) = c * (L + Real.log 2) := by field_simp
    linarith
  have e1 : Real.exp (-(c1 * L)) ≤ Real.exp (-(c * L)) := by
    have := mul_le_mul_of_nonneg_right (min_le_left c1 (bdryRate γ)) hL0
    exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-bdryRate γ * L) ≤ Real.exp (-(c * L)) := by
    have := mul_le_mul_of_nonneg_right (min_le_right c1 (bdryRate γ)) hL0
    exact Real.exp_le_exp.2 (by linarith)
  calc _ = _ := integral_congr_ae (e.mono fun ω h => by simp only [h]; rfl)
    _ ≤ ∫ ω, (|∫ t in S, (f t * edD γ G R s t ω - f t * bDens γ (fun ω => smp (G ω)) R k t ω)| +
        |(∫ t, f t ∂bdryApprox γ (zField (fun ω => smp (G ω)) R ω) k) -
          ∫ t, f t ∂qBoundaryMeasure γ (zField (fun ω => smp (G ω)) R ω)|) ∂P :=
        integral_mono j.abs (j1.abs.add j2.abs) fun ω => abs_add_le _ _
    _ ≤ C1 * Real.exp (-(c1 * L)) + C2 * Real.exp (-bdryRate γ * L) := by
        rw [integral_add j1.abs j2.abs]; exact add_le_add b1 b2
    _ ≤ (C1 + C2) * Real.exp (-(c * L)) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left e1 hC1) (mul_le_mul_of_nonneg_left e2 hC2)
    _ ≤ _ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcL (by positivity)

end MoT.S10
