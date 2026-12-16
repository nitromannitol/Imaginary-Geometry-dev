import IGBlueprint.Lib.N74_1Area

/-!
# Node 74.1: uniform arc modulus

For a compact family `B` of simple curves (in `fd`), subarcs with close endpoints are uniformly
small (`arc_modulus`): for every `ε > 0` there is `δ > 0` such that for `A ∈ B` and parameters
`σ ≤ τ ≤ σ'`, `sdist (A σ) (A σ') < δ` gives `sdist (A σ) (A τ) < ε`.

Proof by contradiction: pass to a subsequence converging in `fd`, match parametrizations, and use
compactness of `[0,1]³` and injectivity of the limit curve.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N74_1Mod

open IGBlueprint

section Raw

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

theorem tendsto_sdist_of_tendsto {X : ℕ → Sph} {Y : ℕ → Sph} {x : Sph}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 x)) :
    Tendsto (fun k => sdist (X k) (Y k)) atTop (𝓝 0) := by
  have h : Tendsto (fun k => dist (X k) (Y k)) atTop (𝓝 (dist x x)) := hX.dist hY
  rw [dist_self] at h
  have h' : Tendsto (fun k => π / 2 * dist (X k) (Y k)) atTop (𝓝 0) := by
    simpa using h.const_mul (π / 2)
  exact squeeze_zero (fun k => IGBlueprint.Lib.sdist_nonneg _ _)
    (fun k => IGBlueprint.Lib.CurveBorel.sdist_le_dist _ _) h'

theorem eq_of_sdist_tendsto {X Y : ℕ → Sph} {x y : Sph}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (h : Tendsto (fun k => sdist (X k) (Y k)) atTop (𝓝 0)) : x = y := by
  have h1 : Tendsto (fun k => dist (X k) (Y k)) atTop (𝓝 (dist x y)) := hX.dist hY
  have h2 : Tendsto (fun k => dist (X k) (Y k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => dist_nonneg) (fun k => IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _) h
  exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- The raw core: matched curves converging to an injective curve cannot carry subarcs with
coalescing ends and a far middle point. -/
theorem raw_core {p : ℕ → RawCurve} {a : RawCurve} (ha : Function.Injective a)
    (h : Tendsto (fun k => matchCost (p k) a) atTop (𝓝 0))
    {σ τ σ' : ℕ → unitInterval} (h1 : ∀ k, σ k ≤ τ k) (h2 : ∀ k, τ k ≤ σ' k)
    (hd : Tendsto (fun k => sdist (p k (σ k)) (p k (σ' k))) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, sdist (p k (σ k)) (p k (τ k)) < ε := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  obtain ⟨E, η, hη, hE⟩ := N74_1Prefix.exists_matchings h
  set T : ℕ → unitInterval × unitInterval × unitInterval :=
    fun k => (E k (σ k), E k (τ k), E k (σ' k)) with hT
  obtain ⟨⟨x, y, z⟩, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq (x := T)
    (fun k => mem_univ _)
  have hx : Tendsto (fun k => E (ψ k) (σ (ψ k))) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hlim
  have hy : Tendsto (fun k => E (ψ k) (τ (ψ k))) atTop (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hz : Tendsto (fun k => E (ψ k) (σ' (ψ k))) atTop (𝓝 z) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hη' : Tendsto (fun k => η (ψ k)) atTop (𝓝 0) := hη.comp hψ.tendsto_atTop
  have hd' := hd.comp hψ.tendsto_atTop
  -- the ends coalesce in the limit
  have hax := (a.continuous.tendsto x).comp hx
  have hay := (a.continuous.tendsto y).comp hy
  have haz := (a.continuous.tendsto z).comp hz
  have hxz : x = z := by
    refine ha (eq_of_sdist_tendsto hax haz ?_)
    have hup : Tendsto (fun k => η (ψ k) + sdist (p (ψ k) (σ (ψ k))) (p (ψ k) (σ' (ψ k))) +
        η (ψ k)) atTop (𝓝 0) := by
      simpa using (hη'.add hd').add hη'
    refine squeeze_zero (fun k => IGBlueprint.Lib.sdist_nonneg _ _) (fun k => ?_) hup
    have e1 := hE (ψ k) (σ (ψ k))
    have e2 := hE (ψ k) (σ' (ψ k))
    have t1 := IGBlueprint.Lib.CurveBorel.sdist_triangle (a (E (ψ k) (σ (ψ k))))
      (p (ψ k) (σ (ψ k))) (a (E (ψ k) (σ' (ψ k))))
    have t2 := IGBlueprint.Lib.CurveBorel.sdist_triangle (p (ψ k) (σ (ψ k)))
      (p (ψ k) (σ' (ψ k))) (a (E (ψ k) (σ' (ψ k))))
    rw [IGBlueprint.Lib.CurveBorel.sdist_comm] at e1
    simp only [Function.comp_apply]
    linarith
  have hxy : x ≤ y := le_of_tendsto_of_tendsto' hx hy fun k => (E (ψ k)).monotone (h1 _)
  have hyz : y ≤ z := le_of_tendsto_of_tendsto' hy hz fun k => (E (ψ k)).monotone (h2 _)
  have hyx : y = x := le_antisymm (hxz ▸ hyz) hxy
  rw [hyx] at hay
  have hs := tendsto_sdist_of_tendsto hax hay
  have hup : Tendsto (fun k => η (ψ k) + sdist (a (E (ψ k) (σ (ψ k)))) (a (E (ψ k) (τ (ψ k)))) +
      η (ψ k)) atTop (𝓝 0) := by
    simpa using (hη'.add hs).add hη'
  have hlow : ∀ k, ε ≤ η (ψ k) + sdist (a (E (ψ k) (σ (ψ k)))) (a (E (ψ k) (τ (ψ k)))) +
      η (ψ k) := fun k => by
    have e1 := hE (ψ k) (σ (ψ k))
    have e2 := hE (ψ k) (τ (ψ k))
    have t1 := IGBlueprint.Lib.CurveBorel.sdist_triangle (p (ψ k) (σ (ψ k)))
      (a (E (ψ k) (σ (ψ k)))) (p (ψ k) (τ (ψ k)))
    have t2 := IGBlueprint.Lib.CurveBorel.sdist_triangle (a (E (ψ k) (σ (ψ k))))
      (a (E (ψ k) (τ (ψ k)))) (p (ψ k) (τ (ψ k)))
    rw [IGBlueprint.Lib.CurveBorel.sdist_comm (a (E (ψ k) (τ (ψ k))))] at t2
    have := hcon (ψ k)
    linarith
  have := ge_of_tendsto' hup hlow
  linarith

end Raw

theorem injective_rep {A : Curve} (hA : A.Simple) : Function.Injective A.rep := fun u v h => by
  have hu := N17_2Chart.run_coe A u
  have hv := N17_2Chart.run_coe A v
  exact Subtype.ext (hA u.2 v.2 (by rw [hu, hv, h]))

theorem matchCost_rep (A A' : Curve) : matchCost A.rep A'.rep = A.fd A' := by
  conv_rhs => rw [← N17_2Chart.ofRaw_rep A, ← N17_2Chart.ofRaw_rep A']
  exact (IGBlueprint.Lib.CurveBorel.fd_ofRaw _ _).symm

/-- **Uniform arc modulus** for a compact family of simple curves. -/
theorem arc_modulus {B : Set Curve} (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : ∀ A ∈ B, A.Simple) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A ∈ B, ∀ σ τ σ' : unitInterval, σ ≤ τ → τ ≤ σ' →
      sdist (A.rep σ) (A.rep σ') < δ → sdist (A.rep σ) (A.rep τ) < ε := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_lt, exists_prop] at hcon
  have hex : ∀ k : ℕ, ∃ A ∈ B, ∃ σ τ σ' : unitInterval, σ ≤ τ ∧ τ ≤ σ' ∧
      sdist (A.rep σ) (A.rep σ') < 1 / ((k : ℝ) + 1) ∧ ε ≤ sdist (A.rep σ) (A.rep τ) := by
    intro k
    obtain ⟨A, hA, σ, τ, σ', h1, h2, h3, h4⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨A, hA, σ, τ, σ', h1, h2, h3, h4⟩
  choose A hA σ τ σ' h1 h2 h3 h4 using hex
  obtain ⟨A₀, hA₀, φ, hφ, hlim⟩ := N74_1Scale.exists_subseq hB hA
  have hmc : Tendsto (fun k => matchCost (A (φ k)).rep A₀.rep) atTop (𝓝 0) := by
    simpa only [matchCost_rep] using hlim
  have hd : Tendsto (fun k => sdist ((A (φ k)).rep (σ (φ k))) ((A (φ k)).rep (σ' (φ k))))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact squeeze_zero (fun k => IGBlueprint.Lib.sdist_nonneg _ _) (fun k => (h3 _).le) h0
  obtain ⟨k, hk⟩ := raw_core (p := fun k => (A (φ k)).rep) (injective_rep (hs A₀ hA₀)) hmc
    (σ := fun k => σ (φ k)) (τ := fun k => τ (φ k)) (σ' := fun k => σ' (φ k))
    (fun k => h1 _) (fun k => h2 _) hd hε
  exact absurd (h4 (φ k)) (not_le.2 hk)

/-- Diameter form: every pair of points of the subarc is within `2ε`. -/
theorem arc_modulus' {B : Set Curve} (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : ∀ A ∈ B, A.Simple) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A ∈ B, ∀ σ σ' : unitInterval, σ ≤ σ' →
      sdist (A.rep σ) (A.rep σ') < δ → ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' →
        sdist (A.rep τ) (A.rep τ') < 2 * ε := by
  obtain ⟨δ, hδ, h⟩ := arc_modulus hB hs hε
  refine ⟨δ, hδ, fun A hA σ σ' hσ hd τ τ' hτ hτ' => ?_⟩
  have e1 := h A hA σ τ σ' hτ.1 hτ.2 hd
  have e2 := h A hA σ τ' σ' hτ'.1 hτ'.2 hd
  have t := IGBlueprint.Lib.CurveBorel.sdist_triangle (A.rep τ) (A.rep σ) (A.rep τ')
  have c := IGBlueprint.Lib.CurveBorel.sdist_comm (A.rep τ) (A.rep σ)
  linarith

end IGBlueprint.Lib.N74_1Mod
