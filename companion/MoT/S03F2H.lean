import MoT.S03F2G
import MoT.S03F2C

/-!
# F2, part H: the even part of the local field is a function of the half-plane field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace MoT.S03F2

open MoT.S03F1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A random field whose pairings are functions of `X` is a function of `X`. -/
theorem read_of_pairings {W : Window} {E : Type} [mE : MeasurableSpace E] {X : Ω → E} {T : Ω → Fld W}
    (h : ∀ φ : Test W, AEStronglyMeasurable[mE.comap X] (fun ω => T ω φ) P) :
    ∃ Φ : E → Fld W, Measurable Φ ∧ ∀ᵐ ω ∂P, T ω = Φ (X ω) := by
  have h1 : ∀ φ : Test W, ∃ g : E → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, T ω φ = g (X ω) := fun φ => by
    obtain ⟨u, hu, hTu⟩ := h φ
    obtain ⟨g, hg, hgu⟩ := hu.measurable.exists_eq_measurable_comp
    exact ⟨g, hg, hTu.mono fun ω hω => hω.trans (congrFun hgu ω)⟩
  choose g hg hgT using h1
  refine ⟨fun x => pairJInv W fun c => g (comb W c) x,
    (measurable_pairJInv W).comp (measurable_pi_iff.2 fun c => hg _), ?_⟩
  filter_upwards [ae_all_iff.2 fun c : CoordJ => hgT (comb W c)] with ω hω
  rw [← pairJInv_pairJ W (T ω)]
  congr 1
  funext c; exact hω c

theorem aesm_of_lim [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {T : Ω → ℝ}
    {S : ℕ → Ω → ℝ} (hT : MemLp T 2 P) (hS : ∀ n, MemLp (S n) 2 P)
    (hl : Tendsto (fun n => ‖(hT.sub (hS n)).toLp‖) atTop (𝓝 0))
    (h : ∀ n, AEStronglyMeasurable[m] (S n) P) : AEStronglyMeasurable[m] T P := by
  have h1 : Tendsto (fun n => (hS n).toLp) atTop (𝓝 hT.toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hl.congr fun n => ?_
    rw [MemLp.toLp_sub, norm_sub_rev]
  have h2 := (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) hm).mem_of_tendsto h1
    (Eventually.of_forall fun n => (h n).congr (hS n).coeFn_toLp.symm)
  exact AEStronglyMeasurable.congr h2 hT.coeFn_toLp

section
variable [IsProbabilityMeasure P] {τ : Measure ℂ} {G Y : Ω → PlaneField} {V : Window}

theorem measurable_even (hm : Measurable G) : Measurable fun ω => evenFld hWin (G ω) :=
  (measurable_evenFld top_star le_top).comp hm

theorem even_eval (T : PlaneField) (φ : HTest) : evenFld hWin T φ = T (evenTest ⊤ φ) :=
  evenFld_eval top_star le_top T φ

/-- pairings of `G` with even tests are functions of the even part of `G` in `ℍ` -/
theorem aesm_even (hτ : IsPin ⊤ τ) (hm : Measurable G) (hG : IsGauss ⊤ (pinKer kerC τ) P G)
    (χ : PlaneTest) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun ω => evenFld hWin (G ω)) inferInstance]
      (fun ω => G ω (χ + cj χ)) P := by
  have h2 := gau_mem hτ hG
  refine aesm_of_lim (measurable_even hm).comap_le (h2 _)
    (S := fun n ω => G ω (√2 • evenTest (⊤ : Window) (cutTest n χ))) (fun n => h2 _) ?_ fun n => ?_
  · have h3 : ∀ n, ‖((h2 (χ + cj χ)).sub (h2 (√2 • evenTest (⊤ : Window) (cutTest n χ)))).toLp‖ ^ 2 =
        pair (pinKer kerC τ) (cutOff n χ) (cutOff n χ) := fun n => by
      have e : ((h2 (χ + cj χ)).sub (h2 (√2 • evenTest (⊤ : Window) (cutTest n χ)))).toLp =
          (h2 (cutOff n χ)).toLp :=
        MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => (map_sub (G ω) _ _).symm)
      rw [e, ← real_inner_self_eq_norm_sq, gau_inner hτ hG]
    have h4 := (pair_cutOff (ker_pin hτ) χ).sqrt
    rw [Real.sqrt_zero] at h4
    refine h4.congr fun n => ?_
    rw [← h3, Real.sqrt_sq (norm_nonneg _)]
  · have e : (fun ω => G ω (√2 • evenTest (⊤ : Window) (cutTest n χ))) =
        fun ω => √2 * evenFld hWin (G ω) (cutTest n χ) := funext fun ω => by
      rw [map_smul, smul_eq_mul, even_eval]
    rw [e]
    have h5 : Measurable fun g : HField => √2 * g (cutTest n χ) := (measurable_eval _).const_mul _
    exact (h5.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

theorem harm_star {g : ℂ → ℝ} (hs : ∀ z, z ∈ V → star z ∈ V)
    (hg : InnerProductSpace.HarmonicOnNhd g (V : Set ℂ)) :
    InnerProductSpace.HarmonicOnNhd (fun z => g (star z)) (V : Set ℂ) := fun z hz =>
  QuantumZipper.FieldLawler.fl_harmonicAt_conj (hg _ (hs z hz))

omit [IsProbabilityMeasure P] in
theorem Part.lap_cj (hs : ∀ z, z ∈ V → star z ∈ V) (h : Part P G V Y) (f : zsSub (V : Set ℂ)) :
    ∀ᵐ ω ∂P, Y ω (cj (lp f)) = G ω (cj (lp f)) := by
  filter_upwards [h.harm] with ω ⟨g, hg, hgφ⟩
  let ψ : Test V := Lib.N76_1Reflection.conjTest (U := V) (fun z hz => hs z hz) (cmTestOn f)
  have h1 := hgφ ψ
  have h2 : ∫ x, g x * ψ x = 0 := by
    have h3 : ∫ x, g (star x) * cmTestOn f x = 0 :=
      HarmLoc.integral_mul_cmTest_of_harmonic V.isOpen (harm_star hs hg) (zsTest f.2) f.2.2.2
    rw [← integral_star, ← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change g (star x) * cmTestOn f (star (star x)) = _
    rw [star_star]
  have h3 : LQGMetric.GM.testIncl V ⊤ ψ = cj (lp f) :=
    DFunLike.ext _ _ fun x => congrFun (LQGMetric.GM.coe_testIncl le_top ψ) x
  change G ω (LQGMetric.GM.testIncl V ⊤ ψ) - Y ω (LQGMetric.GM.testIncl V ⊤ ψ) = _ at h1
  rw [h2, h3] at h1
  linarith

theorem Part.norm_sq (h : Part P G V Y) (φ : PlaneTest) : ‖(h.memLp φ).toLp‖ ^ 2 = gq V φ φ := by
  rw [← h.sq, ← real_inner_self_eq_norm_sq, inner_toLp_eq_cov _ _ (h.ext.centered _),
    covariance_eq_sub (h.memLp _) (h.memLp _), h.ext.centered, mul_zero, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]; ring

theorem cj_even (φ : HTest) : cj (evenTest ⊤ φ) = evenTest ⊤ φ :=
  DFunLike.ext _ _ fun z => by rw [cj_apply, evenTest_apply, evenTest_apply, star_star, add_comm]

theorem aesm_part (hτ : IsPin ⊤ τ) (hm : Measurable G) (hG : IsGauss ⊤ (pinKer kerC τ) P G)
    (hs : ∀ z, z ∈ V → star z ∈ V) (hV : Bornology.IsBounded (V : Set ℂ)) (h : Part P G V Y)
    (φ : HTest) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun ω => evenFld hWin (G ω)) inferInstance]
      (fun ω => evenFld hWin (Y ω) φ) P := by
  simp only [even_eval]
  set ψ := evenTest (⊤ : Window) φ
  choose f h1 h2 using fun n : ℕ => exists_approx hV ψ (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let χ : ℕ → PlaneTest := fun n => (2⁻¹ : ℝ) • lp (f n)
  have hg := gau_mem hτ hG
  refine aesm_of_lim (measurable_even hm).comap_le (h.memLp ψ)
    (S := fun n ω => G ω (χ n + cj (χ n))) (fun n => hg _) ?_ fun n => aesm_even hτ hm hG _
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  set d := ψ - lp (f n)
  have hcd : cj d = ψ - cj (lp (f n)) := by rw [cj_sub, cj_even]
  have e : ((h.memLp ψ).sub (hg (χ n + cj (χ n)))).toLp =
      (2⁻¹ : ℝ) • ((h.memLp d).toLp + (h.memLp (cj d)).toLp) := by
    rw [← MemLp.toLp_add, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [h.lap (f n), h.lap_cj hs (f n)] with ω h3 h4
    have h5 : cj (χ n) = (2⁻¹ : ℝ) • cj (lp (f n)) := map_smul _ _ _
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hcd, h5, d, χ, map_sub,
      map_add, map_smul, h3, h4]
    ring
  have hn : ∀ θ, gq V θ θ < (1 / ((n : ℝ) + 1)) ^ 2 → ‖(h.memLp θ).toLp‖ ≤ 1 / ((n : ℝ) + 1) :=
    fun θ hθ => by
      rw [← h.norm_sq] at hθ
      exact (abs_le_of_sq_le_sq hθ.le (by positivity) |> fun h => (le_abs_self _).trans h)
  have h6 : gq V (cj d) (cj d) = gq V d d :=
    zcov_conj V d d fun z => ⟨fun hz => hs z hz, fun hz => by rw [← star_star z]; exact hs _ hz⟩
  rw [e, norm_smul]
  have h7 := (norm_add_le (h.memLp d).toLp (h.memLp (cj d)).toLp).trans
    (add_le_add (hn d (h2 n)) (hn (cj d) (by rw [h6]; exact h2 n)))
  have h8 : ‖(2⁻¹ : ℝ)‖ = 2⁻¹ := by norm_num
  rw [h8]; linarith

theorem read_even (hτ : IsPin ⊤ τ) (hm : Measurable G) (hG : IsGauss ⊤ (pinKer kerC τ) P G)
    (hs : ∀ z, z ∈ V → star z ∈ V) (hV : Bornology.IsBounded (V : Set ℂ)) (h : Part P G V Y) :
    ∃ Φ : HField → HField, Measurable Φ ∧ ∀ᵐ ω ∂P, evenFld hWin (Y ω) = Φ (evenFld hWin (G ω)) :=
  read_of_pairings fun φ => aesm_part hτ hm hG hs hV h φ

end

end MoT.S03F2
