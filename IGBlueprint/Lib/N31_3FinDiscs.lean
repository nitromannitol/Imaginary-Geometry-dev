import IGBlueprint.Lib.N31_3FinTest

/-!
# Node 31.3: heights on all discs

`discHeights_of`: countably many rational discs, integers and tests give the comparison on every disc of the domain at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {k θ : ℝ}

/-- The dyadic points are dense. -/
theorem dyadic_dense (U : Window) : points U ⊆ closure (dyadicSeeds U) := by
  intro u hu
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 U.isOpen u hu
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < min ε ρ / 2 by positivity) (show (1/2 : ℝ) < 1 by norm_num)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hone : ∀ x : ℝ, |x - (⌊x * 2 ^ n⌋ : ℝ) / 2 ^ n| ≤ (1/2) ^ n := fun x => by
    have e : x - (⌊x * 2 ^ n⌋ : ℝ) / 2 ^ n = (x * 2 ^ n - ⌊x * 2 ^ n⌋) / 2 ^ n := by field_simp
    rw [e, abs_of_nonneg (div_nonneg (sub_nonneg.2 (Int.floor_le _)) h2.le), one_div, inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (x * 2 ^ n)]) h2.le
  set v : ℂ := ((⌊u.re * 2 ^ n⌋ : ℂ) + (⌊u.im * 2 ^ n⌋ : ℂ) * Complex.I) / 2 ^ n with hv
  have hve : v = (((⌊u.re * 2 ^ n⌋ : ℝ) / 2 ^ n : ℝ) : ℂ) + (((⌊u.im * 2 ^ n⌋ : ℝ) / 2 ^ n : ℝ) : ℂ) * Complex.I := by
    rw [hv]; push_cast; ring
  have hd : dist u v < min ε ρ := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h3 : (u - v).re = u.re - (⌊u.re * 2 ^ n⌋ : ℝ) / 2 ^ n := by
      rw [hve, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have h4 : (u - v).im = u.im - (⌊u.im * 2 ^ n⌋ : ℝ) / 2 ^ n := by
      rw [hve, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rw [h3, h4]
    linarith [hone u.re, hone u.im]
  exact ⟨v, ⟨hρU (by rw [mem_ball']; exact hd.trans_le (min_le_right _ _)), n, _, _, hv⟩, hd.trans_le (min_le_left _ _)⟩

/-- The discs with centre in a countable dense set and rational radius. -/
def disc (n : ℕ) (ρ : ℚ) : Window := ⟨ball (TopologicalSpace.denseSeq ℂ n) ρ, isOpen_ball⟩

/-- A compact set in a disc lies in a disc of the countable family. -/
theorem exists_disc {K : Set ℂ} {o : ℂ} {ρ : ℝ} (hK : IsCompact K) (hKo : K ⊆ ball o ρ) (hρ : 0 < ρ) :
    ∃ (n : ℕ) (σ : ℚ), K ⊆ points (disc n σ) ∧ points (disc n σ) ⊆ ball o ρ := by
  obtain ⟨ρ', hρ', hK'⟩ := exists_pos_lt_subset_ball hρ hK.isClosed hKo
  set δ := (ρ - ρ') / 3 with hδ
  have hδ0 : 0 < δ := by have := hρ'.2; positivity
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt o hδ0
  obtain ⟨σ, h1, h2⟩ := exists_rat_btwn (show ρ' + δ < ρ - δ by rw [hδ]; linarith [hρ'.2])
  refine ⟨n, σ, fun x hx => ?_, fun x hx => ?_⟩
  · have h3 := mem_ball.1 (hK' hx)
    refine mem_ball.2 ((dist_triangle x o _).trans_lt ?_)
    linarith
  · have h3 : dist x (TopologicalSpace.denseSeq ℂ n) < σ := hx
    refine mem_ball.2 ((dist_triangle x (TopologicalSpace.denseSeq ℂ n) o).trans_lt ?_)
    rw [dist_comm] at hn
    linarith

/-- Two samples with the same additional geometries give pairs at every seed. -/
theorem seedPair_of {z w : ℕ → ℂ} {a b : TreeSample U Ω} (ha : a.valid P m k θ z w) (hb : b.valid P m k θ z w)
    (hab : ∀ᵐ x ∂P, a.additional w x = b.additional w x) (j : ℕ) :
    SeedPair P U m k θ (w j) a.field b.field (fun x => a.extra x j) fun x => b.extra x j where
  prob := ha.2.2.2.2.2.1
  mean := ha.1
  flow := ha.2.2.2.1
  aem₁ := ha.2.2.2.2.2.2.1.1
  aem₂ := hb.2.2.2.2.2.2.1.1
  one := ha.2.2.2.2.2.2.2 j
  two := hb.2.2.2.2.2.2.2 j
  same := hab.mono fun _ h => congrFun h j

theorem field_law {z w : ℕ → ℂ} {a : TreeSample U Ω} (ha : a.valid P m k θ z w) : HasLawOn P a.field (gffLaw U m) := by
  have h1 := ha.2.2.2.2.2.2.1
  rwa [Background.law, ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from ha.1.2.1)] at h1

/-- **Heights on discs.** -/
theorem discHeights_of (hO : OneSeed) (hS : SameIndex) : DiscHeights := by
  intro Ω _ P U m k θ z w a b ha hb hw hab
  have hall : ∀ᵐ x ∂P, ∀ (n : ℕ) (σ : ℚ) (c : ℤ) (i : ℕ × ℕ), disc n σ ≤ U →
      (∀ j, w j ∈ points (disc n σ) → jump U w (a.extra x) (b.extra x) j = c) →
      (a.field x - b.field x) (testIncl (disc n σ) U (LQGMetric.distGen (disc n σ) i)) =
        period k * c * ∫ v, LQGMetric.distGen (disc n σ) i v := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun σ => ae_all_iff.2 fun c => ae_all_iff.2 fun i => ?_
    by_cases hD : disc n σ ≤ U
    · have hd : points (disc n σ) ⊆ closure (range w) := by
        rw [hw]; exact fun v hv => dyadic_dense U (hD hv)
      exact (disc_test hO hS hD (field_law ha) (field_law hb) (seedPair_of ha hb hab) hd c _).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hD
  filter_upwards [hall] with x hx o ρ hρ hoU c hc φ hφ
  obtain ⟨n, σ, h1, h2⟩ := exists_disc φ.hasCompactSupport hφ hρ
  have hD : disc n σ ≤ U := fun v hv => hoU (h2 hv)
  set T : Fld (disc n σ) := InteractingSLE.GFF.restrictDist (disc n σ) (a.field x - b.field x) with hT
  have hTe : T = regular (disc n σ) fun _ => period k * c := by
    refine LQGMetric.injective_distOn_pairings (disc n σ) (funext fun i => ?_)
    show T _ = regular (disc n σ) (fun _ => period k * c) _
    rw [N25_2Pin.regular_const]
    exact hx n σ c i hD fun j hj => hc j (h2 hj)
  let ψ : Test (disc n σ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, h1⟩
  have hψ : testIncl (disc n σ) U ψ = φ := by
    ext v
    exact congrFun (coe_testIncl hD ψ) v
  have h3 : T ψ = (a.field x - b.field x) φ := by
    rw [hT, InteractingSLE.GFF.restrictDist_apply, hψ]
  rw [← h3, hTe, N25_2Pin.regular_const, integral_const_mul]
  rfl

end IGBlueprint.Lib.N31_3Fin
