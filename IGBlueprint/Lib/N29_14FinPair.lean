import IGBlueprint.Lib.Stm29_2
import IGBlueprint.Lib.Stm29_1
import IGBlueprint.Lib.N29_14FinOff

/-!
# Node 29.14: the rays as they are sampled

`ae_raw`: the first two rays of a sample, with their own numbers of turns, are a `Pair`. `ae_simple`: the canonical ray
is simple. `limit_simple`: then the limit path of the ray is a simple curve.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_14Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- **The sampled rays are a pair**, each with its own number of turns. -/
theorem ae_raw (h291 : IGBlueprint.Lib.Stm.n29_1) (h292 : IGBlueprint.Lib.Stm.n29_2) (S : Smp P p θ h γ e j)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P, Pair p (θ 0) (θ 1) ((e x 0).addIndex (j x 0)) ((e x 1).addIndex (j x 1)) := by
  filter_upwards [h292 p P θ h γ S.good S.lt S.fam hd, ae_share h291 S.good S.lt S.fam hd, S.nice, S.seq]
    with x b1 b2 b3 b4
  rw [b4 0, b4 1] at b1 b2
  exact ⟨(b3 0).2.addIndex _, (b3 1).2.addIndex _, b2, b1⟩

/-- **The canonical ray is simple.** -/
theorem ae_simple (S : Smp P p θ h γ e j) (hav : avoid p.q ≤ p.ρ) : ∀ᵐ x ∂P, Function.Injective (e x 0).η := by
  have h3 : P.map (fun x => e x 0) = p.rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance S.good, ← (S.law 0).2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law 0).1]
    rfl
  have h2 := N29_1.ae_injective_rayLaw_of_avoid S.good S.lt hav
  rw [← h3] at h2
  exact ae_of_ae_map (S.meas_e 0) h2

/-- **The limit path of a simple ray is a simple curve.** -/
theorem limit_simple {a : PlaneRay} (hn : Nice a) (hf : Fine a) (hi : Function.Injective a.η) (i : ℤ) :
    (Ray.limitPath ⊤ 0 (a.addIndex i).sequence).Simple := by
  rw [hn.limitPath, crv_eq (hn.ridge 0)]
  refine N4_5B.simple_ofRaw ?_
  have h0 : rawX (hn.ridge 0) 0 = pt 0 := pathX_zero
  have h1 : rawX (hn.ridge 0) 1 = pole := by
    show pathX (pos a 0) 0 1 = pole
    unfold pathX; norm_num
  have h2 : ∀ s, rawX (hn.ridge 0) (sg s) = pt (a.η s) := fun s => by
    rw [rawX_sg]; show pt (a.η s + 0) = _; rw [add_zero]
  have cases : ∀ u : unitInterval, u = 0 ∨ u = 1 ∨ ∃ s, sg s = u := fun u => by
    by_cases hu : u = 0
    · exact Or.inl hu
    · by_cases hu' : u = 1
      · exact Or.inr (Or.inl hu')
      · exact Or.inr (Or.inr (exists_sg hu hu'))
  have n0 : ∀ s, pt (a.η s) ≠ pt 0 := fun s h => hf.ne s (OnePoint.coe_injective h)
  have n1 : ∀ z : ℂ, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  intro u v huv
  rcases cases u with rfl | rfl | ⟨s, rfl⟩ <;> rcases cases v with rfl | rfl | ⟨t, rfl⟩
  · rfl
  · rw [h0, h1] at huv; exact absurd huv (n1 _)
  · rw [h0, h2] at huv; exact absurd huv.symm (n0 _)
  · rw [h0, h1] at huv; exact absurd huv.symm (n1 _)
  · rfl
  · rw [h1, h2] at huv; exact absurd huv.symm (n1 _)
  · rw [h0, h2] at huv; exact absurd huv (n0 _)
  · rw [h1, h2] at huv; exact absurd huv (n1 _)
  · rw [h2, h2] at huv
    rw [hi (OnePoint.coe_injective huv)]

/-- The constants of the node: `κ = 2` and weight `2`. -/
theorem constants : let p := Seed.flow 2 (chi 2) 0
    p.ρ = 2 ∧ p.r = 4 * lam 2 ∧ 0 < lam 2 ∧ π * p.σ = lam 2 ∧ p.q = 2 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hl : lam 2 = π / Real.sqrt 2 := rfl
  have hc : chi 2 = 2 / Real.sqrt 2 - Real.sqrt 2 / 2 := rfl
  have hl0 : 0 < lam 2 := by rw [hl]; positivity
  have hpc : π * chi 2 = lam 2 := by
    rw [hl, hc]; field_simp; nlinarith
  have hρ : (Seed.flow 2 (chi 2) 0).ρ = 2 := by
    show 2 - 2 + fullTurn * chi 2 / lam 2 = 2
    rw [show fullTurn * chi 2 = 2 * lam 2 by unfold fullTurn; rw [← hpc]; ring]
    field_simp; ring
  refine ⟨hρ, ?_, hl0, hpc, rfl⟩
  show ((Seed.flow 2 (chi 2) 0).ρ + 2) * lam 2 = 4 * lam 2
  rw [hρ]; ring

end IGBlueprint.Lib.N29_14Fin
