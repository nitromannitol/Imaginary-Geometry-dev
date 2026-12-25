import IGBlueprint.Lib.PrintedP16CutoffStep10Mark

/-!
# Components cut off by the path: the limit of the corrected mean

`step10_of`: from the convergence of the normalized chart maps (`K5`), the shrinking of the rest of
the path (`K6`), the matching of the closing ends (`ClosingEnd`) and the values on an arc (`Step8`),
the corrected mean converges, uniformly away from the closing end and the mark, to an explicit
function.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate Uniformity

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

theorem step10_of (h5 : K5) (h6 : K6) (hC : ClosingEnd) (h8 : Step8) : Step10 := by
  intro p e s V F LF LD uP m hp hadm hcut hF hb hS
  obtain ⟨hSs, hA⟩ := atCutOf e s V F hadm.1 hcut hF
  obtain ⟨S, hSd⟩ : ∃ S, S = e.loss (F 0) := ⟨_, rfl⟩
  rw [← hSd] at hSs hA hS ⊢
  have hco : e.coherentTo S := fun a b hab hbS => hadm.2 a b hab (hbS.trans hSs)
  obtain ⟨uP', -, -, hgood, hrest, hy⟩ := h6 e F S hA
  have hPP : cis uP = cis uP' := hC e F S uP m uP' hA hS hgood
  rw [← hPP] at hgood hrest hy
  obtain ⟨P, hPd⟩ : ∃ z : ℂ, z = cis uP := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ z : ℂ, z = cis m := ⟨_, rfl⟩
  have hP1 : ‖P‖ = 1 := hPd ▸ norm_cis_one uP
  have hM1 : ‖M‖ = 1 := hMd ▸ norm_cis_one m
  have hP0 : P ≠ 0 := norm_ne_zero_iff.1 (by rw [hP1]; exact one_ne_zero)
  have hM0 : M ≠ 0 := norm_ne_zero_iff.1 (by rw [hM1]; exact one_ne_zero)
  have hlt : ∀ᶠ t in 𝓝[<] S, t < S := self_mem_nhdsWithin
  -- convergence of the normalized maps on compact sets without the closing end
  have hloc : ∀ K : Set ℂ, IsCompact K → K ⊆ closedBall 0 1 → cis uP ∉ K →
      TendstoUniformlyOn (hmap e F) id (𝓝[<] S) (K ∩ D) ∧
        TendstoUniformlyOn (fun t => deriv (hmap e F t)) (fun _ => 1) (𝓝[<] S) (K ∩ D) := by
    intro K hK hKb hKP
    have h1 : ∀ Z ∈ K, ∃ t₀ < S, Z ∈ D ∪ good e F S t₀ := by
      intro Z hZ
      rcases (mem_closedBall_zero_iff.1 (hKb hZ)).lt_or_eq with h | h
      · exact ⟨S - 1, by linarith, Or.inl (mem_D.2 h)⟩
      · obtain ⟨t₀, ht₀, hg⟩ := hgood Z (mem_sphere_zero_iff_norm.2 h) fun h => hKP (h ▸ hZ)
        exact ⟨t₀, ht₀, Or.inr hg⟩
    constructor
    · refine unif_of_local hK fun Z hZ => ?_
      obtain ⟨t₀, ht₀, hZg⟩ := h1 Z hZ
      obtain ⟨N, hN, h2, -⟩ := h5 e F S t₀ hA ht₀ Z hZg
      exact ⟨N, hN, h2⟩
    · refine unif_of_local hK fun Z hZ => ?_
      obtain ⟨t₀, ht₀, hZg⟩ := h1 Z hZ
      obtain ⟨N, hN, -, h2, -⟩ := h5 e F S t₀ hA ht₀ Z hZg
      exact ⟨N, hN, h2⟩
  have hmark : Tendsto (fun t => norm e F t (cis (-e.U t - e.X t))) (𝓝[<] S) (𝓝 M) :=
    hMd ▸ mark_tendsto hA hS fun K hK hKb hKP => (hloc K hK hKb hKP).1
  have htip : Tendsto (fun t => norm e F t (cis (-e.U t))) (𝓝[<] S) (𝓝 P) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hrest ε hε, hlt] with t h ht
    rw [hPd]
    exact mem_ball.1 (h (mem_image_of_mem _ (tip_mem_rest hA.1 ht)))
  have hyt : Tendsto (fun t => norm e F t 0) (𝓝[<] S) (𝓝 P) := hPd ▸ hy
  -- the explicit formula before the cut
  have h9 : ∀ t : ℝ, ∃ (A B : ℂ → ℂ) (k : ℝ), t < S → DifferentiableOn ℂ A D ∧
      DifferentiableOn ℂ B D ∧ ∀ x ∈ D,
      Complex.exp (A x) = (hmap e F t x - norm e F t 0) *
        (1 - conj (norm e F t 0) * hmap e F t x) ∧
      Complex.exp (B x) = deriv (hmap e F t) x ∧
      Ht p e F LF LD t x =
        k - 2 / Real.sqrt p.q * (1 - hmap e F t x / norm e F t (cis (-e.U t))).arg -
        p.ρ / Real.sqrt p.q * (1 - hmap e F t x / norm e F t (cis (-e.U t - e.X t))).arg +
        p.a * (A x).im - p.σ * (B x).im + p.b * Real.log ‖psi e F t x‖ := by
    intro t
    by_cases ht : t < S
    · obtain ⟨A, B, k, h⟩ := step9 p e F LF LD S t hp hA hb ht
      exact ⟨A, B, k, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h ht⟩
  choose A B k hABk using h9
  -- the varying part as one continuous function of seven quantities
  obtain ⟨Φ, hΦ⟩ : ∃ f : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ → ℝ, f = fun z =>
      -(2 / Real.sqrt p.q) * (1 - z.1 / z.2.1).arg -
      p.ρ / Real.sqrt p.q * (1 - z.1 / z.2.2.1).arg +
      p.a * (((1 - z.1 / z.2.2.2.1) * (1 - conj z.2.2.2.1 * z.1) /
          ((1 - z.2.2.2.2.2.2 / P) * (1 - z.2.2.2.2.2.2 / P))).arg +
        2 * (1 - z.2.2.2.2.2.2 / P).arg) -
      p.σ * (z.2.2.2.2.1 / z.2.2.2.2.2.1).arg +
      p.b * Real.log ‖(z.1 - z.2.2.2.1) / (1 - conj z.2.2.2.1 * z.1)‖ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ f : ℝ → ℂ → ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ, f = fun t x =>
      (hmap e F t x, norm e F t (cis (-e.U t)), norm e F t (cis (-e.U t - e.X t)),
        norm e F t 0, deriv (hmap e F t) x, deriv (hmap e F t) 0, x) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ f : ℂ → ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ, f = fun x =>
      (x, P, M, P, 1, 1, x) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ f : ℂ → ℝ, f = fun x => -(2 / Real.sqrt p.q) * (1 - x / P).arg -
      p.ρ / Real.sqrt p.q * (1 - x / M).arg + 2 * p.a * (1 - x / P).arg := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ f : ℝ → Set ℂ, f = fun δ => closedBall 0 1 ∩
      ({x | (x * conj P).re ≤ 1 - δ} ∩ {x | (x * conj M).re ≤ 1 - δ}) := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ f : ℝ → Set ℂ, f = fun δ => D ∩
      ({x | (x * conj P).re ≤ 1 - δ} ∩ {x | (x * conj M).re ≤ 1 - δ}) := ⟨_, rfl⟩
  have hre : ∀ Q : ℂ, Continuous fun x : ℂ => (x * conj Q).re := fun Q =>
    Complex.continuous_re.comp (continuous_id.mul continuous_const)
  have hUK : ∀ δ, U δ ⊆ K δ := fun δ => by
    rw [hUd, hKd]
    exact inter_subset_inter_left _ ball_subset_closedBall
  have hUD : ∀ δ, U δ ⊆ D := fun δ => by
    rw [hUd]
    exact inter_subset_left
  have hKc : ∀ δ, IsCompact (K δ) := fun δ => by
    rw [hKd]
    exact (isCompact_closedBall _ _).inter_right
      ((isClosed_le (hre P) continuous_const).inter (isClosed_le (hre M) continuous_const))
  have hKne : ∀ δ > 0, ∀ x ∈ K δ, ‖x‖ ≤ 1 ∧ x ≠ P ∧ x ≠ M ∧
      δ ≤ (1 - x / P).re ∧ δ ≤ (1 - x / M).re := by
    intro δ hδ x hx
    rw [hKd] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have h2' : (x * conj P).re ≤ 1 - δ := h2
    have h3' : (x * conj M).re ≤ 1 - δ := h3
    refine ⟨mem_closedBall_zero_iff.1 h1, fun h => ?_, fun h => ?_, ?_, ?_⟩
    · rw [h, Complex.mul_conj', hP1] at h2'
      norm_num at h2'
      linarith
    · rw [h, Complex.mul_conj', hM1] at h3'
      norm_num at h3'
      linarith
    · rw [div_unit x hP1, Complex.sub_re, Complex.one_re]
      linarith
    · rw [div_unit x hM1, Complex.sub_re, Complex.one_re]
      linarith
  have hU0 : ∀ δ ≤ (1 : ℝ), (0 : ℂ) ∈ U δ := fun δ hδ => by
    rw [hUd]
    refine ⟨mem_D.2 (by simp), ?_, ?_⟩ <;>
    · show (0 * conj _ : ℂ).re ≤ 1 - δ
      rw [zero_mul, Complex.zero_re]
      linarith
  have hUc : ∀ δ, IsPreconnected (U δ) := fun δ => by
    have hlin : ∀ Q : ℂ, IsLinearMap ℝ fun x : ℂ => (x * conj Q).re := fun Q =>
      ⟨fun x y => by rw [add_mul, Complex.add_re],
        fun c x => by rw [smul_mul_assoc, Complex.smul_re]⟩
    rw [hUd]
    exact ((convex_ball _ _).inter ((convex_halfSpace_le (hlin P) _).inter
      (convex_halfSpace_le (hlin M) _))).isPreconnected
  have hslit : ∀ δ > 0, ∀ x ∈ K δ,
      1 - x / P ∈ Complex.slitPlane ∧ 1 - x / M ∈ Complex.slitPlane := fun δ hδ x hx =>
    ⟨Or.inl (hδ.trans_le (hKne δ hδ x hx).2.2.2.1),
      Or.inl (hδ.trans_le (hKne δ hδ x hx).2.2.2.2)⟩
  have hconjP : conj P = P⁻¹ := (Complex.inv_eq_conj hP1).symm
  -- uniform convergence of the seven quantities
  have hXY : ∀ δ, 0 < δ → δ ≤ 1 → TendstoUniformlyOn X Y (𝓝[<] S) (U δ) := by
    intro δ hδ hδ1
    have hKP : cis uP ∉ K δ := fun h => (hKne δ hδ _ h).2.1 hPd.symm
    obtain ⟨h1, h2⟩ := hloc (K δ) (hKc δ) (by rw [hKd]; exact inter_subset_left) hKP
    have hsub : U δ ⊆ K δ ∩ D := fun x hx => ⟨hUK δ hx, hUD δ hx⟩
    have h3 : Tendsto (fun t => deriv (hmap e F t) 0) (𝓝[<] S) (𝓝 1) :=
      h2.tendsto_at (hsub (hU0 δ hδ1))
    have hid : TendstoUniformlyOn (fun (_ : ℝ) (x : ℂ) => x) (fun x => x) (𝓝[<] S) (U δ) :=
      fun u hu => Eventually.of_forall fun t x _ => refl_mem_uniformity hu
    rw [hX, hY]
    exact unif_pair (h1.mono hsub) (unif_pair (unif_const htip) (unif_pair (unif_const hmark)
      (unif_pair (unif_const hyt) (unif_pair (h2.mono hsub) (unif_pair (unif_const h3) hid)))))
  have hYc : ∀ δ, IsCompact (Y '' K δ) := fun δ => by
    refine (hKc δ).image ?_
    rw [hY]
    fun_prop
  have hYm : ∀ δ, ∀ x ∈ U δ, Y x ∈ Y '' K δ := fun δ x hx => mem_image_of_mem _ (hUK δ hx)
  have hPx : ∀ x : ℂ, 1 - conj P * x = 1 - x / P := fun x => by
    rw [hconjP, inv_mul_eq_div]
  have hΦY : ∀ δ > 0, ∀ x ∈ K δ, Φ (Y x) = G x := by
    intro δ hδ x hx
    have h1 := Complex.slitPlane_ne_zero (hslit δ hδ x hx).1
    have h2 : (x - P) / (1 - x / P) = -P := by
      rw [div_eq_iff h1]
      field_simp
      ring
    rw [hΦ, hY, hG]
    dsimp only
    rw [hPx, div_self (mul_ne_zero h1 h1), h2, norm_neg, hP1, Real.log_one, Complex.arg_one,
      div_one, Complex.arg_one]
    ring
  have hΦc : ∀ δ > 0, ∀ z ∈ Y '' K δ, ContinuousAt Φ z := by
    rintro δ hδ z ⟨x, hx, rfl⟩
    have h1 := (hslit δ hδ x hx).1
    have h2 := (hslit δ hδ x hx).2
    have h10 := Complex.slitPlane_ne_zero h1
    have h11 : x - P ≠ 0 := sub_ne_zero.2 (hKne δ hδ x hx).2.1
    rw [hY]
    dsimp only
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ, z0 = (x, P, M, P, 1, 1, x) := ⟨_, rfl⟩
    rw [← hz0]
    have e1 : z0.1 = x := by rw [hz0]
    have e2 : z0.2.1 = P := by rw [hz0]
    have e3 : z0.2.2.1 = M := by rw [hz0]
    have e4 : z0.2.2.2.1 = P := by rw [hz0]
    have e5 : z0.2.2.2.2.1 = 1 := by rw [hz0]
    have e6 : z0.2.2.2.2.2.1 = 1 := by rw [hz0]
    have e7 : z0.2.2.2.2.2.2 = x := by rw [hz0]
    have harg : ∀ f : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ → ℂ, ContinuousAt f z0 →
        f z0 ∈ Complex.slitPlane → ContinuousAt (fun z => (f z).arg) z0 := fun f hf hs =>
      (Complex.continuousAt_arg hs).comp hf
    have c1 : ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ => (1 - z.1 / z.2.1).arg) z0 :=
      harg _ (continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop)
        (by rw [e2]; exact hP0))) (by rw [e1, e2]; exact h1)
    have c2 : ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ => (1 - z.1 / z.2.2.1).arg) z0 :=
      harg _ (continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop)
        (by rw [e3]; exact hM0))) (by rw [e1, e3]; exact h2)
    have c3 : ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
        (1 - z.2.2.2.2.2.2 / P).arg) z0 :=
      harg _ (by fun_prop) (by rw [e7]; exact h1)
    have c4 : ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
        ((1 - z.1 / z.2.2.2.1) * (1 - conj z.2.2.2.1 * z.1) /
          ((1 - z.2.2.2.2.2.2 / P) * (1 - z.2.2.2.2.2.2 / P))).arg) z0 := by
      refine harg _ (ContinuousAt.div (ContinuousAt.mul (continuousAt_const.sub
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [e4]; exact hP0))) (by fun_prop))
        (by fun_prop) (by rw [e7]; exact mul_ne_zero h10 h10)) ?_
      rw [e1, e4, e7, hPx, div_self (mul_ne_zero h10 h10)]
      exact Complex.one_mem_slitPlane
    have c5 : ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
        (z.2.2.2.2.1 / z.2.2.2.2.2.1).arg) z0 := by
      refine harg _ (ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [e6]; exact one_ne_zero)) ?_
      rw [e5, e6, div_one]
      exact Complex.one_mem_slitPlane
    have c6 : ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
        Real.log ‖(z.1 - z.2.2.2.1) / (1 - conj z.2.2.2.1 * z.1)‖) z0 := by
      have h3 : 1 - conj z0.2.2.2.1 * z0.1 ≠ 0 := by rw [e1, e4, hPx]; exact h10
      have h4 : ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
          (z.1 - z.2.2.2.1) / (1 - conj z.2.2.2.1 * z.1)) z0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) h3
      refine h4.norm.log ?_
      rw [norm_ne_zero_iff]
      exact div_ne_zero (by rw [e1, e4]; exact h11) h3
    rw [hΦ]
    exact ((((continuousAt_const.mul c1).sub (continuousAt_const.mul c2)).add
      (continuousAt_const.mul (c4.add (continuousAt_const.mul c3)))).sub
      (continuousAt_const.mul c5)).add (continuousAt_const.mul c6)
  have hΦG : ∀ δ, 0 < δ → δ ≤ 1 →
      TendstoUniformlyOn (fun t x => Φ (X t x)) G (𝓝[<] S) (U δ) := by
    intro δ hδ hδ1
    exact (unif_comp (hYc δ) (hΦc δ hδ) (hYm δ) (hXY δ hδ hδ1)).congr_right
      fun x hx => hΦY δ hδ x (hUK δ hx)
  -- before the cut the corrected mean is this function plus a constant
  obtain ⟨k', hk'⟩ : ∃ f : ℝ → ℝ, f = fun t => k t + p.a * (A t 0).im - p.σ * (B t 0).im :=
    ⟨_, rfl⟩
  have hrep : ∀ δ, 0 < δ → δ ≤ 1 →
      ∀ᶠ t in 𝓝[<] S, ∀ x ∈ U δ, Ht p e F LF LD t x = k' t + Φ (X t x) := by
    intro δ hδ hδ1
    -- the first logarithm
    obtain ⟨E, hE⟩ : ∃ g : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ → ℂ, g = fun z =>
        (1 - z.1 / z.2.2.2.1) * (1 - conj z.2.2.2.1 * z.1) /
          ((1 - z.2.2.2.2.2.2 / P) * (1 - z.2.2.2.2.2.2 / P)) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ g : ℝ → ℂ → ℂ, g = fun t x => A t x - A t 0 -
        (Complex.log (1 - x / P) + Complex.log (1 - x / P)) := ⟨_, rfl⟩
    have hEu : TendstoUniformlyOn (fun t x => E (X t x)) (fun _ => 1) (𝓝[<] S) (U δ) := by
      have hEc : ∀ z ∈ Y '' K δ, ContinuousAt E z := by
        rintro z ⟨x, hx, rfl⟩
        have h10 := Complex.slitPlane_ne_zero (hslit δ hδ x hx).1
        rw [hE, hY]
        refine ContinuousAt.div (ContinuousAt.mul (continuousAt_const.sub
          (ContinuousAt.div (by fun_prop) (by fun_prop) hP0)) (by fun_prop)) (by fun_prop)
          (mul_ne_zero h10 h10)
      refine (unif_comp (hYc δ) hEc (hYm δ) (hXY δ hδ hδ1)).congr_right fun x hx => ?_
      have h10 := Complex.slitPlane_ne_zero (hslit δ hδ x (hUK δ hx)).1
      show E (Y x) = 1
      rw [hE, hY]
      dsimp only
      rw [hPx, div_self (mul_ne_zero h10 h10)]
    have h10 : ∀ x ∈ U δ, 1 - x / P ≠ 0 := fun x hx =>
      Complex.slitPlane_ne_zero (hslit δ hδ x (hUK δ hx)).1
    have hReq : ∀ᶠ t in 𝓝[<] S, ∀ x ∈ U δ, Complex.exp (R t x) = E (X t x) := by
      filter_upwards [hlt] with t ht x hx
      obtain ⟨-, -, hv⟩ := hABk t ht
      obtain ⟨-, -, -, -, -, -, h00, -, -⟩ := chart_facts hA ht
      have h0 := (hv 0 (mem_D.2 (by simp))).1
      rw [h00, zero_sub, mul_zero, sub_zero, mul_one] at h0
      have hy0 : norm e F t 0 ≠ 0 := fun h => by
        rw [h, neg_zero] at h0
        exact Complex.exp_ne_zero _ h0
      have h1 := h10 x hx
      have h2 : Complex.exp (Complex.log (1 - x / P)) = 1 - x / P := Complex.exp_log h1
      rw [hR, hE, hX]
      dsimp only
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, h2, (hv x (hUD δ hx)).1, h0]
      congr 1
      field_simp
      ring
    have hRl : ∀ᶠ t in 𝓝[<] S, ∀ x ∈ U δ, R t x = Complex.log (Complex.exp (R t x)) := by
      refine log_branch (hUc δ) (hU0 δ hδ1) ?_ ?_ ?_
      · filter_upwards [hlt] with t ht
        obtain ⟨hAd, -, -⟩ := hABk t ht
        have h1 : ContinuousOn (fun x => Complex.log (1 - x / P)) (U δ) :=
          (continuousOn_const.sub (continuousOn_id.div_const _)).clog
            fun x hx => (hslit δ hδ x (hUK δ hx)).1
        rw [hR]
        exact ((hAd.continuousOn.mono (hUD δ)).sub continuousOn_const).sub (h1.add h1)
      · refine Eventually.of_forall fun t => ?_
        rw [hR]
        simp
      · exact hEu.congr (hReq.mono fun t h x hx => (h x hx).symm)
    -- the second logarithm
    obtain ⟨T, hT⟩ : ∃ g : ℝ → ℂ → ℂ, g = fun t x => B t x - B t 0 := ⟨_, rfl⟩
    have hTeq : ∀ᶠ t in 𝓝[<] S, ∀ x ∈ U δ,
        Complex.exp (T t x) = deriv (hmap e F t) x / deriv (hmap e F t) 0 := by
      filter_upwards [hlt] with t ht x hx
      obtain ⟨-, -, hv⟩ := hABk t ht
      rw [hT]
      dsimp only
      rw [Complex.exp_sub, (hv x (hUD δ hx)).2.1, (hv 0 (mem_D.2 (by simp))).2.1]
    have hTu : TendstoUniformlyOn (fun t x => (X t x).2.2.2.2.1 / (X t x).2.2.2.2.2.1)
        (fun _ => 1) (𝓝[<] S) (U δ) := by
      have hc : ∀ z ∈ Y '' K δ, ContinuousAt (fun z : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ =>
          z.2.2.2.2.1 / z.2.2.2.2.2.1) z := by
        rintro z ⟨x, -, rfl⟩
        rw [hY]
        exact ContinuousAt.div (by fun_prop) (by fun_prop) one_ne_zero
      refine (unif_comp (hYc δ) hc (hYm δ) (hXY δ hδ hδ1)).congr_right fun x _ => ?_
      show (Y x).2.2.2.2.1 / (Y x).2.2.2.2.2.1 = 1
      rw [hY]
      exact div_one 1
    have hTl : ∀ᶠ t in 𝓝[<] S, ∀ x ∈ U δ, T t x = Complex.log (Complex.exp (T t x)) := by
      refine log_branch (hUc δ) (hU0 δ hδ1) ?_ ?_ ?_
      · filter_upwards [hlt] with t ht
        obtain ⟨-, hBd, -⟩ := hABk t ht
        rw [hT]
        exact (hBd.continuousOn.mono (hUD δ)).sub continuousOn_const
      · refine Eventually.of_forall fun t => ?_
        rw [hT]
        simp
      · refine hTu.congr (hTeq.mono fun t h x hx => ?_)
        rw [hX]
        exact (h x hx).symm
    filter_upwards [hlt, hReq, hRl, hTeq, hTl] with t ht h1 h2 h3 h4 x hx
    obtain ⟨-, -, hv⟩ := hABk t ht
    obtain ⟨-, -, -, -, -, -, -, -, hf⟩ := chart_facts hA ht
    have hRim := congrArg Complex.im (h2 x hx)
    rw [h1 x hx, Complex.log_im, hR] at hRim
    simp only [Complex.sub_im, Complex.add_im, Complex.log_im] at hRim
    have hTim := congrArg Complex.im (h4 x hx)
    rw [h3 x hx, Complex.log_im, hT] at hTim
    simp only [Complex.sub_im] at hTim
    have hAim : (A t x).im = (A t 0).im + (E (X t x)).arg + 2 * (1 - x / P).arg := by linarith
    have hBim : (B t x).im = (B t 0).im +
        (deriv (hmap e F t) x / deriv (hmap e F t) 0).arg := by linarith
    rw [(hv x (hUD δ hx)).2.2, hAim, hBim, ← (hf x (hUD δ hx)).2.2, hk', hΦ, hE, hX]
    dsimp only
    ring
  -- one point of the circle fixes the constant
  obtain ⟨u0, hu0P, hu0M, hu0s⟩ : ∃ u0 : ℝ, cis u0 ≠ P ∧ cis u0 ≠ M ∧
      ∃ (t₀ c : ℝ), t₀ < S ∧ period p c ∧ ∃ L : ℝ, ∀ t ∈ Ico t₀ S,
        BdryValue (Ht p e F LF LD t) u0 L := by
    obtain ⟨-, hm, hR, hL, -⟩ := hS
    have hfp : (0 : ℝ) < fullTurn := by
      unfold fullTurn
      positivity
    have main : ∀ u0 η : ℝ, 0 < η → ∀ I : ℝ → Set ℝ,
        (∀ᶠ t in 𝓝[<] S, OnArc e F S t (Icc (u0 - η) (u0 + η)) (I t)) →
        ∃ t₀ < S, (∀ u ∈ Icc u0 u0, cis u ∈ good e F S t₀) ∧
          ∀ u ∈ Icc u0 u0, SeenIn e F t₀ u (I t₀) := by
      intro u0 η hη I h
      obtain ⟨t₀, h1, h2⟩ := (h.and hlt).exists
      have h3 := good_of_onArc hη h1
      refine ⟨t₀, h2, fun u hu => ?_, fun u hu => ?_⟩ <;> rw [Icc_self] at hu <;> rw [hu]
      exacts [h3.1, h3.2]
    by_cases hmlt : m < uP + fullTurn
    · obtain ⟨u0, hu0⟩ : ∃ a : ℝ, a = (m + (uP + fullTurn)) / 2 := ⟨_, rfl⟩
      obtain ⟨η, hη⟩ : ∃ a : ℝ, a = (uP + fullTurn - m) / 4 := ⟨_, rfl⟩
      have hη0 : 0 < η := by rw [hη]; linarith
      obtain ⟨t₀, ht₀, hg, hs⟩ := main u0 η hη0 (leftArc e)
        (hL (u0 - η) (u0 + η) (by rw [hu0, hη]; linarith) (by linarith)
          (by rw [hu0, hη]; linarith))
      obtain ⟨c, hc, h⟩ := (h8 p e F LF LD S t₀ u0 u0 hp hA hco hb ht₀ le_rfl (by linarith)
        hg).1 hs
      refine ⟨u0, hPd ▸ cis_ne_of_sub ⟨by rw [hu0]; linarith [hm.1], by rw [hu0]; linarith⟩,
        hMd ▸ cis_ne_of_sub ⟨by rw [hu0]; linarith, by rw [hu0]; linarith [hm.1]⟩, t₀, c, ht₀, hc, _,
        fun t ht => h t ht u0 ⟨le_rfl, le_rfl⟩⟩
    · have hme : m = uP + fullTurn := le_antisymm hm.2 (not_lt.1 hmlt)
      obtain ⟨u0, hu0⟩ : ∃ a : ℝ, a = uP + fullTurn / 2 := ⟨_, rfl⟩
      obtain ⟨η, hη⟩ : ∃ a : ℝ, a = fullTurn / 4 := ⟨_, rfl⟩
      have hη0 : 0 < η := by rw [hη]; linarith
      obtain ⟨t₀, ht₀, hg, hs⟩ := main u0 η hη0 (rightArc e)
        (hR (u0 - η) (u0 + η) (by rw [hu0, hη]; linarith) (by linarith)
          (by rw [hu0, hη, hme]; linarith))
      obtain ⟨c, hc, h⟩ := (h8 p e F LF LD S t₀ u0 u0 hp hA hco hb ht₀ le_rfl (by linarith)
        hg).2.1 hs
      have h1 : cis u0 ≠ cis uP := cis_ne_of_sub ⟨by rw [hu0]; linarith, by rw [hu0]; linarith⟩
      have h2 : cis m = cis uP := by
        rw [hme]
        unfold cis fullTurn
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact ⟨u0, hPd ▸ h1, hMd ▸ h2.symm ▸ h1, t₀, c, ht₀, hc, _,
        fun t ht => h t ht u0 ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨t₀, -, ht₀, -, L, hL⟩ := hu0s
  obtain ⟨z0, hz0⟩ : ∃ z : ℂ, z = cis u0 := ⟨_, rfl⟩
  rw [← hz0] at hu0P hu0M
  have hz1 : ‖z0‖ = 1 := hz0 ▸ norm_cis_one u0
  have hz0P := re_lt hz1.le hP1 hu0P
  have hz0M := re_lt hz1.le hM1 hu0M
  obtain ⟨δ0, hδ0, hδ01, hδ0P, hδ0M⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (z0 * conj P).re < 1 - δ ∧
      (z0 * conj M).re < 1 - δ := by
    have h1 : 0 < min 1 (min (1 - (z0 * conj P).re) (1 - (z0 * conj M).re)) :=
      lt_min one_pos (lt_min (by linarith) (by linarith))
    refine ⟨_ / 2, half_pos h1, ?_, ?_, ?_⟩
    · linarith [min_le_left 1 (min (1 - (z0 * conj P).re) (1 - (z0 * conj M).re))]
    · linarith [(min_le_right 1 (min (1 - (z0 * conj P).re) (1 - (z0 * conj M).re))).trans
        (min_le_left _ _)]
    · linarith [(min_le_right 1 (min (1 - (z0 * conj P).re) (1 - (z0 * conj M).re))).trans
        (min_le_right _ _)]
  have hz0K : z0 ∈ K δ0 := by
    rw [hKd]
    exact ⟨mem_closedBall_zero_iff.2 hz1.le, hδ0P.le, hδ0M.le⟩
  have hGc : ContinuousAt G z0 := by
    have h1 := (hslit δ0 hδ0 z0 hz0K).1
    have h2 := (hslit δ0 hδ0 z0 hz0K).2
    have h3 : ContinuousAt (fun x : ℂ => (1 - x / P).arg) z0 :=
      (Complex.continuousAt_arg h1).comp (f := fun x : ℂ => 1 - x / P) (by fun_prop)
    have h4 : ContinuousAt (fun x : ℂ => (1 - x / M).arg) z0 :=
      (Complex.continuousAt_arg h2).comp (f := fun x : ℂ => 1 - x / M) (by fun_prop)
    rw [hG]
    exact ((continuousAt_const.mul h3).sub (continuousAt_const.mul h4)).add
      (continuousAt_const.mul h3)
  have hk'lim : Tendsto k' (𝓝[<] S) (𝓝 (L - G z0)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hΦG δ0 hδ0 hδ01) (ε / 2) (half_pos hε),
      hrep δ0 hδ0 hδ01, Ico_mem_nhdsLT ht₀] with t h1 h2 h3
    have := neBot_circle (mem_sphere_zero_iff_norm.2 hz1)
    have h4 : ∀ᶠ x in 𝓝[D] z0, x ∈ U δ0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hre P) continuous_const).mem_nhds hδ0P),
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hre M) continuous_const).mem_nhds hδ0M)]
        with x hx hxP hxM
      rw [hUd]
      exact ⟨hx, le_of_lt (show (x * conj P).re < _ from hxP),
        le_of_lt (show (x * conj M).re < _ from hxM)⟩
    have h5 : Tendsto (Ht p e F LF LD t) (𝓝[D] z0) (𝓝 L) := hz0 ▸ hL t h3
    have h6 : Tendsto (fun x => dist (G x) (Ht p e F LF LD t x - k' t)) (𝓝[D] z0)
        (𝓝 (dist (G z0) (L - k' t))) :=
      (hGc.mono_left nhdsWithin_le_nhds).dist (h5.sub_const _)
    have h7 : dist (G z0) (L - k' t) ≤ ε / 2 := by
      refine le_of_tendsto h6 (h4.mono fun x hx => ?_)
      rw [h2 x hx, add_sub_cancel_left]
      exact (h1 x hx).le
    have h8 : dist (k' t) (L - G z0) = dist (G z0) (L - k' t) := by
      rw [Real.dist_eq, Real.dist_eq]
      congr 1
      ring
    rw [h8]
    exact h7.trans_lt (half_lt_self hε)
  have hlim : ∀ δ, 0 < δ → δ ≤ 1 → TendstoUniformlyOn (Ht p e F LF LD)
      (fun x => L - G z0 + G x) (𝓝[<] S) (U δ) := by
    intro δ hδ hδ1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hk'lim (ε / 2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.1 (hΦG δ hδ hδ1) (ε / 2) (half_pos hε), hrep δ hδ hδ1]
      with t h1 h2 h3 x hx
    rw [h3 x hx]
    refine (dist_add_add_le _ _ _ _).trans_lt ?_
    rw [dist_comm] at h1
    linarith [h2 x hx]
  -- the corrected mean in the limit
  have hmean : ∀ x ∈ D, ∀ δ, 0 < δ → δ ≤ 1 → x ∈ U δ →
      corrected p F LF LD (e.mean p s) x = L - G z0 + G x := by
    intro x hx δ hδ hδ1 hxU
    obtain ⟨-, W, hW, hWF, hWl, hWo⟩ := hA
    have hFx : F x ∈ W := hWF.2.2.2 ▸ mem_image_of_mem F hx
    have h1 : F x ∉ e.exterior s := disjoint_left.1 hcut.2 (by
      obtain ⟨-, -, -, hF4⟩ := hF
      exact hF4 ▸ mem_image_of_mem F hx)
    have h2 : e.loss (F x) = S := hWl _ hFx
    have h3 := (hlim δ hδ hδ1).tendsto_at hxU
    have h4 : Tendsto (fun t => e.extMean p t (F x)) (𝓝[<] S) (𝓝 (L - G z0 + G x +
        (p.A * (LF x).im + p.b * (LF x).re + p.σ * (LD x).im))) := by
      refine (h3.add_const _).congr fun t => ?_
      unfold Ht corrected
      ring
    have h5 : e.mean p s (F x) = limUnder (𝓝[<] S) fun t => e.extMean p t (F x) := by
      unfold PlaneRay.mean
      rw [ite_eq_right h1, h2]
    unfold corrected
    rw [h5, h4.limUnder_eq]
    ring
  have hδx : ∀ x : ℂ, ‖x‖ ≤ 1 → x ≠ P → x ≠ M →
      0 < min (1 - (x * conj P).re) (1 - (x * conj M).re) := fun x h1 h2 h3 => by
    have h4 := re_lt h1 hP1 h2
    have h5 := re_lt h1 hM1 h3
    exact lt_min (by linarith) (by linarith)
  have hmemU : ∀ x ∈ D, ∀ δ : ℝ, δ ≤ min (1 - (x * conj P).re) (1 - (x * conj M).re) →
      x ∈ U δ := fun x hx δ h => by
    rw [hUd]
    refine ⟨hx, ?_, ?_⟩
    · show (x * conj P).re ≤ 1 - δ
      linarith [h.trans (min_le_left _ _)]
    · show (x * conj M).re ≤ 1 - δ
      linarith [h.trans (min_le_right _ _)]
  refine ⟨fun J hJ hJsub => ?_, L - G z0, fun x hx => ?_⟩
  · have hJ1 : ∀ x ∈ J, 0 < min (1 - (x * conj P).re) (1 - (x * conj M).re) := fun x hx => by
      have h1 := hJsub hx
      rw [N24_3Fin.closure_D] at h1
      refine hδx x (mem_closedBall_zero_iff.1 h1.1) ?_ ?_
      · exact fun h => h1.2 (Or.inl (h.trans hPd))
      · exact fun h => h1.2 (Or.inr (mem_singleton_iff.2 (h.trans hMd)))
    have hmc : Continuous fun x : ℂ => min (1 - (x * conj P).re) (1 - (x * conj M).re) :=
      (continuous_const.sub (hre P)).min (continuous_const.sub (hre M))
    obtain ⟨δ1, hδ1, hδJ⟩ := hJ.exists_forall_le' hmc.continuousOn hJ1
    have hδ : 0 < min δ1 δ0 := lt_min hδ1 hδ0
    have hsub : J ∩ D ⊆ U (min δ1 δ0) := fun x hx =>
      hmemU x hx.2 _ ((min_le_left _ _).trans (hδJ x hx.1))
    refine ((hlim _ hδ ((min_le_right _ _).trans hδ01)).mono hsub).congr_right fun x hx => ?_
    exact (hmean x hx.2 _ hδ ((min_le_right _ _).trans hδ01) (hsub hx)).symm
  · have hxP : x ≠ P := fun h => by
      have h1 := mem_D.1 hx
      rw [h, hP1] at h1
      exact lt_irrefl _ h1
    have hxM : x ≠ M := fun h => by
      have h1 := mem_D.1 hx
      rw [h, hM1] at h1
      exact lt_irrefl _ h1
    have h1 := hδx x (mem_D.1 hx).le hxP hxM
    have hδ : 0 < min (min (1 - (x * conj P).re) (1 - (x * conj M).re)) 1 := lt_min h1 one_pos
    rw [hmean x hx _ hδ (min_le_right _ _) (hmemU x hx _ (min_le_left _ _)), hG, ← hPd, ← hMd]
    ring

end IGBlueprint.PrintedIV.Cutoff
