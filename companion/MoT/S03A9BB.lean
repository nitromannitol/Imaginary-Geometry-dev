import MoT.S03A5H
import MoT.S03A1AH
import MoT.S03A2D

/-!
# A9b, part B: the density of the approximants is a Wick exponential, with the covariance known on both sides

`cutl s d = min (s, log 1/d)`. `TwoLog`: a centered Gaussian process on scales and points with `Cov = b · cutl (min (s, s'), |t-u|) + O(C)` on all
of `K` (in `S03A5.LF` the lower bound is asked only for near points; Kahane's inequality needs it everywhere). `loc_two`: this holds for the
scheme `S` of area or length and a field with the kernel `-log|z-w| - σ log|z-w̄| + g`, `g` continuous up to the base points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A9B

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S03A1A MoT.S03A2 MoT.S03A5

/-- `min (s, log 1/d)`. -/
def cutl (s d : ℝ) : ℝ := if d = 0 then s else s - max 0 (s + Real.log d)

/-- Smaller distances cost at most the logarithm of the factor. -/
theorem cutl_scale {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (s : ℝ) {d : ℝ} (hd : 0 ≤ d) : cutl s (r * d) ≤ cutl s d + -Real.log r := by
  have hl : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  unfold cutl
  rcases hd.eq_or_lt with h | h
  · rw [← h]; simp only [mul_zero, ite_true]; linarith
  · rw [ite_eq_right h.ne', ite_eq_right (mul_pos hr h).ne', Real.log_mul hr.ne' h.ne']
    have : max 0 (s + Real.log d) ≤ max 0 (s + (Real.log r + Real.log d)) + -Real.log r :=
      max_le (by linarith [le_max_left 0 (s + (Real.log r + Real.log d))]) (by linarith [le_max_right 0 (s + (Real.log r + Real.log d))])
    linarith

variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

structure TwoLog (P : Measure Ω) (Y : ℝ × X → Ω → ℝ) (K : Set X) (s₀ b C : ℝ) : Prop where
  gauss : IsGaussianProcess Y P
  cent : ∀ i, P[Y i] = 0
  meas : Measurable fun p : (ℝ × X) × Ω => Y p.1 p.2
  b0 : 0 ≤ b
  C0 : 0 ≤ C
  cov : ∀ s ≥ s₀, ∀ s' ≥ s₀, ∀ t ∈ K, ∀ u ∈ K, |covK Y P (s, t) (s', u) - b * cutl (min s s') (dist t u)| ≤ C

theorem TwoLog.meas_wk {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ b C : ℝ} (H : TwoLog P Y K s₀ b C) :
    Measurable fun p : (ℝ × X) × Ω => wk Y P p.1 p.2 := by
  have := H.gauss.isProbabilityMeasure
  have h2 := ((H.meas.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have h3 : Measurable fun i : ℝ × X => covK Y P i i := by
    convert h2 using 2 with i
    unfold covK
    rw [covariance_eq_sub ((H.gauss.hasGaussianLaw_eval i).memLp_two) ((H.gauss.hasGaussianLaw_eval i).memLp_two), H.cent, zero_mul,
      sub_zero]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])
  exact measurable_ex.comp (H.meas.sub ((h3.comp measurable_fst).div_const 2))

/-- The density of the scheme `S` for the field `h` is, on `K` and from the scale `s₀` on, a Wick exponential up to the factor `e^{±C}`. -/
structure Wck (S : Sch X) {U : Window} (P : Measure Ω) (h : Ω → Fld U) (Y : ℝ × X → Ω → ℝ) (K : Set X) (s₀ b C : ℝ) : Prop
    extends TwoLog P Y K s₀ b C where
  ok : ∀ s ≥ s₀, ∀ t ∈ K, (s, t) ∈ S.ok U
  lo : ∀ s ≥ s₀, ∀ t ∈ K, ∀ ω, ex (-C) * wk Y P (s, t) ω ≤ ENNReal.ofReal (S.D (h ω) s t)
  up : ∀ s ≥ s₀, ∀ t ∈ K, ∀ ω, ENNReal.ofReal (S.D (h ω) s t) ≤ ex C * wk Y P (s, t) ω

variable {U : Window} {g : ℂ → ℂ → ℝ} {σ I₀ : ℝ} {K : Set X} {φ : ℂ → ℝ} {h : Ω → Fld U} {A : Set ℂ} {S : Sch X}

/-- What is used of the scheme: it is the profile `φ` at the scale `e^{-s}` around `e t`, with the exponent of the logarithm of the kernel. -/
structure Fit (S : Sch X) (σ I₀ : ℝ) (φ : ℂ → ℝ) : Prop where
  iso : Isometry S.e
  refl : σ = 0 ∨ ∀ t, star (S.e t) = S.e t
  σ0 : 0 ≤ σ
  σ1 : σ ≤ 1
  prof : Dns φ
  test : ∀ s t, atScale S.φ (S.y s t) (s + S.a) = atScale φ (S.e t) s
  c : ∀ s, S.c s = Real.exp (-(S.lam ^ 2 / 2) * ((1 + σ) * s + I₀))

theorem loc_two (F : Fit S σ I₀ φ) (hUA : points U ⊆ A) (hg : Cont2 g A) (H : IsGauss U (lk σ g) P h) (hm : Measurable h)
    (hK : IsCompact K) (hKA : ∀ t ∈ K, S.e t ∈ A) {s₂ : ℝ} (hok : ∀ s ≥ s₂, ∀ t ∈ K, (s, t) ∈ S.ok U) :
    ∃ (Y : ℝ × X → Ω → ℝ) (s₁ C : ℝ), Wck S P h Y K s₁ (S.lam ^ 2 * (1 + σ)) C := by
  classical
  set lam := S.lam
  have hc : Cts U g := hg.mono (prod_mono hUA hUA)
  obtain ⟨B, hB, pB⟩ := F.prof.prof
  obtain ⟨M, r, hM, hr0, hb⟩ := near_bdd hg ((hK.image F.iso.continuous).prod (hK.image F.iso.continuous))
    (prod_mono (image_subset_iff.2 hKA) (image_subset_iff.2 hKA))
  obtain ⟨s₃, hs₃⟩ := small_scale hr0
  set s₁ := max s₂ s₃ with hs₁
  have tsub : ∀ {s t}, s₁ ≤ s → t ∈ K → tsupport (atScale φ (S.e t) s) ⊆ points U := fun {s t} hs ht => by
    rw [← F.test]
    exact (atScale_tsupport S.moll _ _).trans (hok s ((le_max_left _ _).trans hs) t ht)
  have bd : ∀ t ∈ K, ∀ u ∈ K, ∀ s ≥ s₁, ∀ s' ≥ s₁, ∀ z w, ‖z - S.e t‖ ≤ 10 * Real.exp (-s') → ‖w - S.e u‖ ≤ 10 * Real.exp (-s) →
      atScale φ (S.e t) s' z ≠ 0 → atScale φ (S.e u) s w ≠ 0 → |sy U g z w| ≤ M := by
    intro t ht u hu s hs s' hs' z w hz hw nz nw
    have zU : z ∈ points U := tsub hs' ht (subset_tsupport _ nz)
    have wU : w ∈ points U := tsub hs hu (subset_tsupport _ nw)
    have dz : ‖z - S.e t‖ < r := hz.trans_lt (hs₃ s' ((le_max_right _ _).trans hs'))
    have dw : ‖w - S.e u‖ < r := hw.trans_lt (hs₃ s ((le_max_right _ _).trans hs))
    have b1 := hb (S.e t, S.e u) ⟨mem_image_of_mem _ ht, mem_image_of_mem _ hu⟩ (z, w) ⟨hUA zU, hUA wU⟩
      (by rw [Prod.dist_eq]; exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
    have b2 := hb (S.e u, S.e t) ⟨mem_image_of_mem _ hu, mem_image_of_mem _ ht⟩ (w, z) ⟨hUA wU, hUA zU⟩
      (by rw [Prod.dist_eq]; exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
    rw [sy_eq zU wU]
    simp only at b1 b2
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  set c := 2 * B + 80 + M with hcd
  have hc0 : 0 ≤ c := by positivity
  set ts : ℝ × X → Test U := fun p => if p ∈ S.ok U then S.test U p.1 p.2 else 0 with hts
  have tsE : ∀ {s t}, s₁ ≤ s → t ∈ K → ts (s, t) = S.test U s t := fun hs ht => ite_eq_left (hok _ ((le_max_left _ _).trans hs) _ ht)
  have coe : ∀ {s t}, s₁ ≤ s → t ∈ K → (ts (s, t) : ℂ → ℝ) = atScale φ (S.e t) s := fun {s t} hs ht => by
    rw [tsE hs ht, ← F.test]
    funext w; exact S.test_coe (hok _ ((le_max_left _ _).trans hs) _ ht) w
  set Y : ℝ × X → Ω → ℝ := fun p => Yp lam h (ts p) with hY
  have cov : ∀ {s s' t u}, s₁ ≤ s → s₁ ≤ s' → t ∈ K → u ∈ K →
      covK Y P (s, t) (s', u) = lam ^ 2 * pair (lk σ (sy U g)) (atScale φ (S.e t) s) (atScale φ (S.e u) s') := fun hs hs' ht hu => by
    show covK (Yp lam h) P (ts _) (ts _) = _
    rw [covK_Yp hc H, coe hs ht, coe hs' hu]
  have hu' : ∀ u, σ = 0 ∨ star (S.e u) = S.e u := fun u => F.refl.imp_right fun h => h u
  have hl := sq_nonneg lam
  have hlc : 0 ≤ lam ^ 2 * c := mul_nonneg hl hc0
  -- the covariance, first for `s ≤ s'`
  have one : ∀ {s s' t u}, s₁ ≤ s → s ≤ s' → t ∈ K → u ∈ K →
      |covK Y P (s', t) (s, u) - lam ^ 2 * (1 + σ) * cutl s (dist t u)| ≤ lam ^ 2 * c := by
    intro s s' t u hs hss ht hu
    have hd : dist t u = ‖S.e t - S.e u‖ := by rw [← dist_eq_norm, F.iso.dist_eq]
    rw [cov (hs.trans hss) hs ht hu]
    have fin : ∀ l x : ℝ, |x - (1 + σ) * l| ≤ c → |lam ^ 2 * x - lam ^ 2 * (1 + σ) * l| ≤ lam ^ 2 * c := fun l x hx => by
      rw [show lam ^ 2 * x - lam ^ 2 * (1 + σ) * l = lam ^ 2 * (x - (1 + σ) * l) by ring, abs_mul, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left hx hl
    refine fin _ _ ?_
    unfold cutl
    rcases pair_two F.σ0 F.σ1 pB (measurable_sy hc) (hu' u) hss (bd t ht u hu s hs s' (hs.trans hss)) with ⟨hne, h2⟩ | ⟨htu, h2⟩
    · rw [ite_eq_right (by rw [hd]; exact norm_ne_zero_iff.2 (sub_ne_zero.2 hne)), hd]; exact h2
    · rw [ite_eq_left (by rw [hd, htu, sub_self, norm_zero])]; exact h2
  have two : ∀ s ≥ s₁, ∀ s' ≥ s₁, ∀ t ∈ K, ∀ u ∈ K,
      |covK Y P (s, t) (s', u) - lam ^ 2 * (1 + σ) * cutl (min s s') (dist t u)| ≤ lam ^ 2 * c := by
    intro s hs s' hs' t ht u hu
    rcases le_total s s' with hss | hss
    · rw [min_eq_left hss, S03A5.covK_comm, dist_comm]; exact one hs hss hu ht
    · rw [min_eq_right hss]; exact one hs' hss ht hu
  set C := lam ^ 2 * c + lam ^ 2 * |I₀| with hC
  have hC0 : 0 ≤ lam ^ 2 * |I₀| := by positivity
  have hD : ∀ s ≥ s₁, ∀ t ∈ K, ∀ ω, ENNReal.ofReal (S.D (h ω) s t) =
      ex (covK Y P (s, t) (s, t) / 2 - lam ^ 2 / 2 * ((1 + σ) * s + I₀)) * wk Y P (s, t) ω := by
    intro s hs t ht ω
    rw [S.D_ok (h ω) (hok s ((le_max_left _ _).trans hs) t ht), F.c, ← Real.exp_add]
    unfold wk
    rw [← ex_add]
    unfold ex
    congr 2
    show _ = _ + (lam * h ω (ts (s, t)) - _)
    rw [tsE hs ht]; ring
  have hv : ∀ s ≥ s₁, ∀ t ∈ K, |covK Y P (s, t) (s, t) / 2 - lam ^ 2 / 2 * ((1 + σ) * s + I₀)| ≤ C := by
    intro s hs t ht
    have h2 := two s hs s hs t ht t ht
    rw [min_self, dist_self, show cutl s 0 = s from ite_eq_left rfl] at h2
    have h3 : |lam ^ 2 * I₀| ≤ lam ^ 2 * |I₀| := by rw [abs_mul, abs_of_nonneg hl]
    rw [abs_le] at *
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  refine ⟨Y, s₁, C, ⟨(gauss_Yp hc H).comp_right ts, fun i => cent_Yp hc H _, ?_, mul_nonneg hl (by linarith [F.σ0]), by positivity,
    fun s hs s' hs' t ht u hu => (two s hs s' hs' t ht u hu).trans (by linarith)⟩, fun s hs => hok s ((le_max_left _ _).trans hs),
    fun s hs t ht ω => ?_, fun s hs t ht ω => ?_⟩
  · have hy : Measurable fun p : ℝ × X => (p.1 + S.a, S.y p.1 p.2) := ((continuous_fst.add continuous_const).prodMk S.cont_y).measurable
    have h1 := ((measurable_ev S.moll U).comp ((hy.comp measurable_fst).prodMk (hm.comp (measurable_snd (α := ℝ × X))))).const_mul lam
    convert h1 using 1
    funext p
    show lam * h p.2 (ts p.1) = lam * ev U S.φ ((p.1.1 + S.a, S.y p.1.1 p.1.2), h p.2)
    congr 1
    unfold ev
    by_cases hp : p.1 ∈ S.ok U
    · have hp' : (p.1.1 + S.a, S.y p.1.1 p.1.2) ∈ good U := hp
      simp only [hts, hp, hp', ite_true]; rfl
    · have hp' : (p.1.1 + S.a, S.y p.1.1 p.1.2) ∉ good U := hp
      simp only [hts, hp, hp', ite_false]; exact map_zero _
  · rw [hD s hs t ht]
    exact mul_le_mul' (ex_mono (by linarith [(abs_le.1 (hv s hs t ht)).1])) le_rfl
  · rw [hD s hs t ht]
    exact mul_le_mul' (ex_mono (abs_le.1 (hv s hs t ht)).2) le_rfl

/-! ## The two schemes -/

theorem fit_area (γ : ℝ) : Fit (areaS γ) 0 (logEnergy bulkBump) bulkBump := by
  have M := isMoll_bulkBump
  refine ⟨isometry_id, Or.inl rfl, le_rfl, zero_le_one, ⟨M.smooth.continuous, M.nonneg, M.mass, fun z hz => ?_⟩, fun s t => ?_, fun s => ?_⟩
  · by_contra hn; exact hz (M.supp z (by linarith))
  · show atScale (bmp 2) t (s + 0) = _
    rw [add_zero, bmp_two]; rfl
  · show Real.exp _ = Real.exp (-(γ ^ 2 / 2) * _)
    congr 1; ring

theorem fit_edge (γ : ℝ) : Fit (edgeS γ) 1 (2 * logEnergy (evenPart edgeBump)) edgeBump := by
  have M : IsMoll (bmp (4 / 3)) := isMoll_bmp (by norm_num)
  have e : edgeBump = atScale (bmp (4 / 3)) (up 0 0) (0 + Real.log 3) := by
    rw [edge_scale]; funext w; unfold atScale; simp
  refine ⟨Complex.isometry_ofReal, Or.inr fun t => Complex.conj_ofReal t, zero_le_one, le_rfl, ⟨?_, ?_, ?_, fun z hz => ?_⟩,
    fun s t => edge_scale s t, fun s => ?_⟩
  · rw [e]; exact (atScale_smooth M _ _).continuous
  · rw [e]; exact atScale_nonneg M _ _
  · rw [e]; exact integral_atScale_one M _ _
  · rw [e] at hz
    have h1 := atScale_tsupport M _ _ (subset_tsupport _ hz)
    rw [exp_log3, mem_closedBall_iff_norm] at h1
    have h2 := up_sub 0 0
    have h3 : ‖z‖ ≤ ‖z - up 0 0‖ + ‖up 0 0 - ((0 : ℝ) : ℂ)‖ := by
      have := norm_add_le (z - up 0 0) (up 0 0); simpa using this
    simp only [neg_zero, Real.exp_zero] at h1 h2
    linarith
  · show Real.exp _ = Real.exp (-((γ / 2) ^ 2 / 2) * _)
    congr 1; ring

end MoT.S03A9B
