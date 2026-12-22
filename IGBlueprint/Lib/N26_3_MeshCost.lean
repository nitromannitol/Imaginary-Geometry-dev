import IGBlueprint.Lib.N26_3_RaysMeas
import IGBlueprint.Lib.N26_3_ProperRing
import IGBlueprint.Lib.N26_3_PlaneRings
import IGBlueprint.Lib.N26_3_MassBalance
import IGBlueprint.Lib.N26_3_SumCost

/-! 26.3: the phase of a ring mesh is nearly a reading of all the geometries. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem mesh_cost {Ω : Type} [MeasurableSpace Ω] {b : Background} {k θ : ℝ}
    {P : Measure Ω} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hs : SameField b k P z (fun _ => θ) h γ)
    (hx : b.U = ⊤ ∨ (∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i)))
    {φ : Test b.U} (hr : b.U = ⊤ → resonant (Seed.flow k 0 0).r φ)
    {d : ℝ} (hd : 0 < d) (M : RingMesh b.U z φ d) :
    Cost P (fun x => geometries b.U z (γ x)) (fun x => cis (h x M.approx))
      (3 * d * (∫ y, |φ y|)) := by
  haveI : IsProbabilityMeasure P := hs.2.2.1
  have hz := rays_meas hs hx
  have hh : AEMeasurable h P := hs.2.2.2.1.1
  have hlift : ∀ (i : ℕ) (Y : Ω → ℂ) (e : ℝ),
      Cost P (fun x => Ray.geometry b.U (z i) (γ x i)) Y e →
      Cost P (fun x => geometries b.U z (γ x)) Y e := by
    intro i Y e ⟨g, hg, hu, he⟩
    exact ⟨fun Z => g (Z i), hg.comp (measurable_pi_apply i), fun _ => hu _, he⟩
  have hL : 0 ≤ ∫ y, |φ y| := integral_nonneg fun _ => abs_nonneg _
  by_cases hu : b.U = ⊤
  · have key : ∀ (U : Window) (φ : Test U) (M : RingMesh U z φ d), U = ⊤ →
        resonant (Seed.flow k 0 0).r φ →
        ∃ (A B : ℝ) (G : PlaneTest) (v : ℕ → ℝ) (ψ : ℕ → Test U),
          RingTest G 0 A B d ∧ (∑ i ∈ M.s, ψ i) = M.approx ∧
          (∑ i ∈ M.s, |v i|) ≤ 2 * (∫ x, |φ x|) ∧
          ∀ i ∈ M.s, ‖z i‖ ≤ A ∧ resonant (Seed.flow k 0 0).r (ψ i) ∧
            ∀ x, ψ i x = M.w i * M.F (x - z i) + v i * G x := by
      intro U φ M hU hr
      subst hU
      exact mass_balance hd M hr
    obtain ⟨A, B, G, v, ψ, hG, hsum, hv, hψ⟩ := key b.U φ M hu (hr hu)
    rw [← hsum]
    refine sum_cost hz hh (d := fun i => |M.w i| * d + |v i| * d) (fun i hi => hlift i _ _ ?_) ?_
    · obtain ⟨hzA, hres, he⟩ := hψ i hi
      exact plane_rings hs.1 hu (hs.2.2.2.2 i) (ψ i) hres hd.le M.ring hG hzA (M.w i) (v i) he
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have h1 := mul_le_mul_of_nonneg_right M.bound hd.le
      have h2 := mul_le_mul_of_nonneg_right hv hd.le
      nlinarith
  · refine sum_cost hz hh (ψ := fun i => M.w i • M.T i) (d := fun i => |M.w i| * d)
      (fun i hi => hlift i _ _ ?_) ?_
    · have hR := ring_shift M.ring (-z i) (M.w i)
      have e : (fun x => M.w i * M.F (x + -z i)) = fun x => (M.w i • M.T i : Test b.U) x := by
        funext x
        show _ = M.w i * M.T i x
        rw [M.val i hi, sub_eq_add_neg]
      rw [e, zero_sub, neg_neg] at hR
      exact proper_ring hs.1 hs.2.1 hu (hs.2.2.2.2 i)
        ((hx.resolve_left hu).mono fun x h => h i) _ (mul_nonneg (abs_nonneg _) hd.le) hR
        (M.fit i hi)
    · rw [← Finset.sum_mul]
      have h1 := mul_le_mul_of_nonneg_right M.bound hd.le
      nlinarith [mul_nonneg hd.le hL]

end IGBlueprint.Lib.N26_3
