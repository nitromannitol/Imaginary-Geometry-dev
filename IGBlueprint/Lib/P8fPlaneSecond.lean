import IGBlueprint.Lib.PrintedP8fPlane
import IGBlueprint.Lib.P8fLastStep
import IGBlueprint.Lib.P8fPlaneRead
import IGBlueprint.Lib.P8fPlaneStd
import IGBlueprint.Lib.P8fPlaneGiven

/-!
# The second line in the plane

`secondLinePlane`: in the whole plane, given all of the second line, the first line up to its exit of the component of the
complement of the second line is a flow line there. The sample is first placed on a standard space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P8f
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.Lib.N22_1Fin

/-- Turns of a line change only the integers of its reading. -/
theorem cutReading_addIndex (D : Window) (z : ℂ) (W : ℕ → Window) (a : Ray) (n : ℤ) :
    cutReading D z W (Ray.addIndex a n) = ((cutReading D z W a).1, fun i => (cutReading D z W a).2 i + n) := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact N26_1Fin.index_addIndex _ _ _

theorem measurable_shift_pair : Measurable fun q : ℝ × PlaneField => shift q.2 q.1 := N21_2.measurable_shift_eval

/-- The statement on a standard space. -/
theorem second_std {κ : ℝ} (hk : flowing κ) {z : Fin 2 → ℂ} (hz : z 0 ≠ z 1) {θ : Fin 2 → ℝ}
    (c : ℕ → Window) (k : OpenPath → ℕ → ℕ) (hkm : ∀ n, Measurable fun y => k y n)
    (hW : SideExhausts ⊤ (z 0) (fun y n => c (k y n)))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hP : StdAe P) {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    let W := fun (y : OpenPath) n => c (k y n)
    let e := fun x => Ray.geometry ⊤ (z 1) (γ x 1)
    let n₂ := fun x => Ray.indices (around ⊤ (z 1)) (γ x 1) 0
    let R := fun x => let r := cutReading ⊤ (z 0) (W (e x)) (γ x 0); (r.1, fun i => r.2 i - n₂ x)
    AEMeasurable e P ∧ AEMeasurable R P ∧
    ∃ Q₀ : Kernel OpenPath (OpenPath × (ℕ → ℤ)), IsMarkovKernel Q₀ ∧
      P.map (fun x => (e x, R x)) = (P.map e).compProd Q₀ ∧
      ∀ᵐ y ∂P.map e, z 0 ∈ points (otherSide ⊤ (z 0) y) →
        ∃ m : ℂ → ℝ, let bU := Background.proper (otherSide ⊤ (z 0) y) m
          bU.fits (Seed.flow κ 0 0) ∧
          ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (h' : Ω' → Fld bU.U) (γ' : Ω' → Ray),
            IsProbabilityMeasure Q ∧ HasLawOn Q h' bU.law ∧ RaySample bU (Seed.flow κ 0 0) Q (z 0) (θ 0) h' γ' ∧
            Q₀ y = Q.map (fun x => cutReading bU.U (z 0) (W y) (γ' x)) := by
  intro W e n₂ R
  have hr : (Seed.flow κ 0 0).r = period κ := N26_1Fin.flow_r κ hk
  have hPr : IsProbabilityMeasure P := hg.2.1
  obtain ⟨he, hn, hside, hA, M, hM, hH, hG⟩ := plane_given hk hP hz hg
  let g : Ω → PlaneField := fun x => shift (h x) (-(n₂ x : ℝ) * period κ)
  let a : Ω → Ray := fun x => Ray.addIndex (γ x 0) (-(n₂ x))
  have hgm : AEMeasurable (β := PlaneField) g P := by
    have h1 : AEMeasurable (fun x => -(n₂ x : ℝ) * period κ) P :=
      (measurable_from_top (f := fun m : ℤ => -(m : ℝ) * period κ)).comp_aemeasurable hn
    exact measurable_shift_pair.comp_aemeasurable (h1.prodMk hg.2.2.1.1)
  have hRa : R = fun x => cutReading ⊤ (z 0) (W (e x)) (a x) := by
    funext x
    show _ = cutReading ⊤ (z 0) (W (e x)) (Ray.addIndex (γ x 0) (-(n₂ x)))
    rw [cutReading_addIndex]
    exact Prod.ext rfl (funext fun i => sub_eq_add_neg _ _)
  have hs0 : RaySample (.plane (Seed.flow κ 0 0).r) (Seed.flow κ 0 0) P (z 0) (θ 0) h (fun x => γ x 0) := by
    rw [hr]; exact hg.2.2.2.1 0
  have key := last_step hk ⊤ (z 0) (by rw [N29_1.points_top]; trivial) (θ 0) c k hkm hW P e he g hgm a M hM
    (hside.mono fun x hx => (mem_side_iff ⊤ (z 0) (e x)).2 hx) hA hH hG (fun V O hV hO => by
      have hVt : exitWindow V ⊤ := ⟨hV.1, hV.2.1, hV.2.2.1, fun w _ => by rw [N29_1.points_top]; trivial⟩
      have h1 := plane_read hk hVt (G := locG hk hV hO)
        (Classical.choose_spec (Classical.choose_spec (exit_ray_local hk hV hO)).2).2.2 hs0 (fun x => -(n₂ x))
      filter_upwards [h1] with x hx _
      rw [N25_1Fin.around_top rfl]
      refine hx.trans ?_
      show _ = locG hk hV hO (restrictDist (locA hk hV hO)
        (moveField ⊤ (z 0) (θ 0 * (Seed.flow κ 0 0).σ) (shift (h x) (-(n₂ x : ℝ) * period κ))))
      rw [hr, Int.cast_neg])
  obtain ⟨h1, h2⟩ := key
  rw [hRa]
  exact ⟨he, h1, h2⟩

/-- **The second line in the plane.** -/
theorem secondLinePlane : SecondLinePlaneStmt := by
  intro κ θ₁ θ₂ z₁ z₂ h0 h4 hne b
  have hk : flowing κ := ⟨h0, h4⟩
  have hp : (Seed.flow κ 0 0).good := N27_1.flow_good' hk
  have hr : (Seed.flow κ 0 0).r = period κ := N26_1Fin.flow_r κ hk
  obtain ⟨c, k, hkm, hW⟩ := exists_side_exhaustion (⊤ : Window) z₁
  refine ⟨fun y n => c (k y n), hW, ?_⟩
  intro Ω _ P h γ hf e n₂ R
  have hf0 : RayFamily (.plane (Seed.flow κ 0 0).r) (Seed.flow κ 0 0) P ![z₁, z₂] ![θ₁, θ₂] h γ := by
    rw [hr]; exact hf
  obtain ⟨T, γ', hT, hstd, hPr, hf', hsame⟩ := exists_std_family hp h4 hf0
  rw [hr] at hf'
  obtain ⟨he, hR, Q₀, hQ, hmap, hside⟩ := second_std hk (z := ![z₁, z₂]) hne c k hkm hW hstd hf'
  have hee : (fun x => Ray.geometry ⊤ z₂ (γ' (T x) 1)) =ᵐ[P] e := hsame.mono fun x hx => by
    show _ = Ray.geometry ⊤ z₂ (γ x 1)
    rw [hx.2]
  have hRR : (fun x => (fun w => let r := cutReading ⊤ z₁ (fun n => c (k (Ray.geometry ⊤ z₂ (γ' w 1)) n)) (γ' w 0)
      ((r.1, fun i => r.2 i - Ray.indices (around ⊤ z₂) (γ' w 1) 0) : OpenPath × (ℕ → ℤ))) (T x)) =ᵐ[P] R :=
    hsame.mono fun x hx => congrArg (fun w : Fin 2 → Ray =>
      let r := cutReading ⊤ z₁ (fun n => c (k (Ray.geometry ⊤ z₂ (w 1)) n)) (w 0)
      ((r.1, fun i => r.2 i - Ray.indices (around ⊤ z₂) (w 1) 0) : OpenPath × (ℕ → ℤ))) hx.2.symm
  have hme : (P.map T).map (fun w => Ray.geometry ⊤ z₂ (γ' w 1)) = P.map e :=
    (AEMeasurable.map_map_of_aemeasurable he hT.aemeasurable).trans (Measure.map_congr hee)
  refine ⟨(he.comp_measurable hT).congr hee, (hR.comp_measurable hT).congr hRR, Q₀, hQ, ?_, ?_⟩
  · refine Eq.trans ?_ (hmap.trans (congrArg (fun μ => Measure.compProd μ Q₀) hme))
    refine Eq.trans ?_ (AEMeasurable.map_map_of_aemeasurable (he.prodMk hR) hT.aemeasurable).symm
    refine Measure.map_congr ?_
    filter_upwards [hee, hRR] with x h1 h2
    exact Prod.ext h1.symm h2.symm
  · rw [← hme]; exact hside

end IGBlueprint.Lib.P8f
