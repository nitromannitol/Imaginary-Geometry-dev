import IGBlueprint.Lib.N29_15FinFib
import IGBlueprint.Lib.N29_15FinPath
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 29.15: two rays of one field

`pair_meet`: if the gap between the angles is so small that the chord touches the first ray from its left side, then the
whole paths of the two rays meet almost surely. `pair_apart`: if the chord touches no wall, then the open traces of the
two paths are disjoint almost surely, as soon as both paths are simple.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_15Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
  IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray}

/-- A property of the pair of the first ray and the second ray which holds in the fibres over the first ray. -/
theorem from_fibres {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} (S : Smp P p θ h γ e j)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) {A : PlaneRay → Prop} {B : Set (RayPath × RayPath)} (hB : MeasurableSet B)
    (hF : ∀ (a : RayPath) (κ : Measure Fib), A (rayDecode a) →
      FibreData κ p (θ 0) (θ 1) (rayDecode a) (fun y => rayDecode y.1) (fun y => y.2.1) (fun t y => y.2.2 t) →
        ∀ᵐ y ∂κ, (a, y.1) ∉ B) :
    ∀ᵐ x ∂P, A (e x 0) → ∃ s t : RayPath, rayDecode s = e x 0 ∧ rayDecode t = nu e j x ∧ (s, t) ∉ B := by
  obtain ⟨R, γ', hR, hRe, hstd, S'⟩ := exists_std S
  obtain ⟨ν, κ, Z, hν, hκ, hZ, hdis, hread, hfib⟩ := exists_fibres
    (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) N29_8Fin.banks S' hstd hd
  have hm : Measurable fun z : RayPath × Fib => (z.1, z.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h1 : ∀ᵐ z ∂(ν ⊗ₘ κ), A (rayDecode z.1) → (z.1, z.2.1) ∉ B := by
    filter_upwards [ae_fst hfib, back (hm hB).nullMeasurableSet (ν := ν) (κ := κ)] with z h2 h3 hA
    refine h3 (measure_eq_zero_iff_ae_notMem.2 ?_)
    exact hF z.1 (κ z.1) hA h2
  rw [← hdis] at h1
  have h2 := ae_of_ae_map hZ.aemeasurable h1
  have h3 : ∀ᵐ x ∂P.map R, A (we x 0) →
      ∃ s t : RayPath, rayDecode s = we x 0 ∧ rayDecode t = nu we wj x ∧ (s, t) ∉ B := by
    filter_upwards [h2, hread] with x h4 h5 hA
    exact ⟨_, _, h5.1, h5.2.1, h4 (by rw [h5.1]; exact hA)⟩
  filter_upwards [ae_of_ae_map hR.aemeasurable h3, hRe] with x h4 h5
  rw [h5] at h4
  exact h4

theorem limit_sample {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} (S : Smp P p θ h γ e j) :
    ∀ᵐ x ∂P, ∀ k, Ray.limitPath ⊤ 0 (γ x k) = whole (e x k) := by
  filter_upwards [S.nice, S.seq] with x h1 h2 k
  rw [h2 k]
  exact limit_whole (h1 k).1 _

/-- **Close rays meet.** -/
theorem pair_meet (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hs : (θ 1 - θ 0) * p.σ / lam p.q - 2 < avoid p.q) :
    ∀ᵐ x ∂P, ¬ Disjoint (Ray.limitPath ⊤ 0 (γ x 0)).openTrace (Ray.limitPath ⊤ 0 (γ x 1)).openTrace := by
  obtain ⟨e, j, S⟩ := exists_smp hp hk hg
  have h1 := from_fibres S hd (A := fun _ => True) measurable_meets.compl fun a κ _ F => by
    filter_upwards [fibre_meet hp hk hσ hd F hs] with y hy hn using hn hy
  filter_upwards [h1, S.nice, limit_sample S] with x h2 h3 h4
  obtain ⟨s, t, hs', ht', h5⟩ := h2 trivial
  obtain ⟨u, v, h6⟩ : Meets (rayDecode s) (rayDecode t) := not_not.1 h5
  rw [hs', ht'] at h6
  rw [h4 0, h4 1]
  exact meet_of_common (h3 0).1 (h3 0).2 (h3 1).1 (h3 1).2 h6

/-- **Rays which are far apart on both sides are disjoint.** -/
theorem pair_apart (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hr : avoid p.q ≤ (θ 1 - θ 0) * p.σ / lam p.q - 2)
    (hl : avoid p.q ≤ (p.r - (θ 1 - θ 0) * p.σ) / lam p.q - 2) :
    ∀ᵐ x ∂P, (Ray.limitPath ⊤ 0 (γ x 0)).Simple → (Ray.limitPath ⊤ 0 (γ x 1)).Simple →
      Disjoint (Ray.limitPath ⊤ 0 (γ x 0)).openTrace (Ray.limitPath ⊤ 0 (γ x 1)).openTrace := by
  obtain ⟨e, j, S⟩ := exists_smp hp hk hg
  have h1 := from_fibres S hd (A := fun a => Function.Injective a.η) measurable_meets fun a κ hA F =>
    fibre_apart hp hk hσ hd F hr hl hA
  filter_upwards [h1, S.nice, limit_sample S] with x h2 h3 h4 h5 h6
  rw [h4 0] at h5 ⊢
  rw [h4 1] at h6 ⊢
  have h7 := (simple_iff (h3 0).1 (h3 0).2).1 h5
  have h8 := (simple_iff (h3 1).1 (h3 1).2).1 h6
  obtain ⟨s, t, hs', ht', h9⟩ := h2 h7
  refine disjoint_of (h3 0).1 (h3 0).2 (h3 1).1 (h3 1).2 h7 h8 fun h10 => h9 ?_
  show Meets (rayDecode s) (rayDecode t)
  rw [hs', ht']
  exact h10

end IGBlueprint.Lib.N29_15Fin
