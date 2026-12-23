import IGBlueprint.Lib.N32_3FinKe
import IGBlueprint.Lib.N32_3FinCl

/-!
# Node 36.2, step `FieldStep`: the marked kernel for rays of any angles

`genKer`: `N32_3Fin.kernelStep` for the two rays from `z` and finitely many other rays with any angles. The open set `N32_3Fin.offs` is the
complement of all these rays, and the record determines all of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin.Fie

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {n : ℕ} {z : ℂ} {w : Fin n → ℂ} {θ : Fin n → ℝ}
  {S : Fin (n + 2) → PlaneField → Ray}

/-- The angles. -/
def ang (θ : Fin n → ℝ) : Fin (n + 2) → ℝ := Fin.cons (π / 2) (Fin.cons (-π / 2) θ)

theorem pair_same {x y : PlaneField} (hx : Dat k F (pts z w) (ang θ) S x) (hy : Dat k F (pts z w) (ang θ) S y)
    (h : Same F (pts z w) (ang θ) S x y) : recd (S 0) (S 1) x = recd (S 0) (S 1) y := by
  have key : ∀ i, Ray.addIndex (S i x) (S 0 x).groundIndex = Ray.addIndex (S i y) (S 0 y).groundIndex := fun i => by
    rw [hx.comp, hy.comp, (h i).1]
    have h1 := (h i).2
    have h2 : -(S i x).groundIndex + (S 0 x).groundIndex = -(S i y).groundIndex + (S 0 y).groundIndex := by omega
    rw [h2]
  exact Prod.ext (key 0) (key 1)

theorem pair_aem (H : Fam k F (pts z w) (ang θ) S) : AEMeasurable (recd (S 0) (S 1)) (plaw (sd k)) :=
  (N30_2Rec.measurable_rayAddIndex.comp_aemeasurable ((H.meas 0).aemeasurable.prodMk (H.ground_aem 0))).prodMk
    (N30_2Rec.measurable_rayAddIndex.comp_aemeasurable ((H.meas 1).aemeasurable.prodMk (H.ground_aem 0)))

theorem pair_dec {h : PlaneField} (hD : Dat k F (pts z w) (ang θ) S h) :
    decP (codeP (recd (S 0) (S 1) h)) = recd (S 0) (S 1) h :=
  Prod.ext (decR_encR (hD.good 0 _)) (decR_encR (hD.good 1 _))

/-- **The marked kernel** for the two rays from `z` and finitely many other rays with any angles. -/
theorem genKer (hk : flowing k) (hF : PlaneVersion (sd k) F) {L R : PlaneField → Ray} (hL : Smp k z (π / 2) L)
    (hR : Smp k z (-π / 2) R) (w : Fin n → ℂ) (θ : Fin n → ℝ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (Q : PlaneField → Y) (N : PlaneField → PlaneField),
      Recovers (plaw (sd k)) Q (recd L R) ∧
      Reads (plaw (sd k)) Q (fun h i => ray F (ang θ i) (pts z w i) h) ∧
      Ker (plaw (sd k)) Q (gfld k L) N (offs F (pts z w) (ang θ)) := by
  have hP := isProb_plaw (good hk)
  obtain ⟨S₀, m₀, r₀, e₀⟩ := exists_version hk hF z (π / 2)
  obtain ⟨S₁, m₁, r₁, e₁⟩ := exists_version hk hF z (-π / 2)
  have e₀ := e₀ L hL
  have e₁ := e₁ R hR
  choose T mT rT _ using fun i => exists_version hk hF (w i) (θ i)
  let S : Fin (n + 2) → PlaneField → Ray := Fin.cons S₀ (Fin.cons S₁ T)
  have H : Fam k F (pts z w) (ang θ) S :=
    ⟨hk, hF, Fin.cases m₀ (Fin.cases m₁ mT), Fin.cases r₀ (Fin.cases r₁ rT)⟩
  have eR : recd (S 0) (S 1) =ᵐ[plaw (sd k)] recd L R := by
    filter_upwards [e₀, e₁] with h h0 h1
    unfold recd; rw [h0, h1]; rfl
  have eG : gfld k L =ᵐ[plaw (sd k)] gfld k (S 0) := by
    filter_upwards [e₀] with h h0
    unfold gfld; rw [h0]; rfl
  obtain ⟨M, hM, -⟩ := H.ker
  refine ⟨Reports (n + 2), inferInstance, (run k (pts z w) (ang θ) S).R, M, ?_, H.reads, ?_⟩
  · exact recovers_ae (H.read measurable_codeP measurable_decP (pair_aem H) (H.dat.mono fun x hx => pair_dec hx)
      fun x y hx hy h => pair_same hx hy h) (EventuallyEq.refl _ _) eR
  · exact ⟨hM.mean, hM.dom, hM.adm, hM.law.1, hM.law.2.1, fun φ => (condExp_congr_ae (by
      filter_upwards [eG] with x hx
      rw [hx])).trans (hM.law.2.2 φ)⟩

end IGBlueprint.Lib.N36_2Fin.Fie
