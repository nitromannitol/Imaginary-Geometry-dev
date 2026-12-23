import IGBlueprint.Lib.N22_1FinPlaneChar
import IGBlueprint.Lib.N22_1FinBack
import IGBlueprint.Lib.N22_1Noise
import IGBlueprint.Lib.N22_1Ray
import IGBlueprint.Lib.N22_1Mdual
import IGBlueprint.Lib.N22_1Weight

/-!
# Node 22.1: uniqueness of the exit law, from the four facts about couplings

The lifts of two exit laws satisfy `PlaneChar`; their rays have the same law by `noise_unique`; the
lifts are then equal, and so are the exit laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- An almost sure property of the first coordinate holds almost surely for its law, without any
measurability of the property. -/
theorem ae_map_fst_of {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    [Nonempty B] {Q : Measure (A × B)} [SFinite Q] {q : A → Prop} (h : ∀ᵐ y ∂Q, q y.1) :
    ∀ᵐ a ∂Q.map Prod.fst, q a := by
  let R := Q.toFinite
  have hR : ∀ᵐ y ∂R, q y.1 := by
    rw [show ae R = ae Q from ae_toFinite]; exact h
  have hac : Q.map Prod.fst ≪ R.map Prod.fst :=
    (absolutelyContinuous_toFinite Q).map measurable_fst
  refine hac.ae_le ?_
  have hd : R.fst ⊗ₘ R.condKernel = R := R.disintegrate _
  rw [← hd] at hR
  have h2 := Measure.ae_ae_of_ae_compProd hR
  show ∀ᵐ a ∂R.fst, q a
  filter_upwards [h2] with a ha
  obtain ⟨b, hb⟩ := ha.exists
  exact hb

/-- passivity of the ray of a coupling, for charged seeds -/
def PassiveCharged (p : Seed) (V : Window) : Prop :=
  p.ρ ≠ 0 → ∀ (Q : Measure (RayPath × Fld ⊤)) (Mh : ℝ → TestC → ℝ × PlaneRay → ℝ),
    PlaneChar p V Q Mh → ∀ᵐ y ∂Q, PassiveUp (rayDecode y.1) ((rayDecode y.1).exitTime V)

/-- the bounds of the exit time, the early centre values and the exponentials of the increments -/
def NoiseChar (p : Seed) (V : Window) : Prop :=
  ∃ S₀ T₀ : ℝ,
    ∀ (Q : Measure (RayPath × Fld ⊤)) (Mh : ℝ → TestC → ℝ × PlaneRay → ℝ), PlaneChar p V Q Mh →
      (∀ᵐ s ∂Q.map Prod.fst, S₀ ≤ (rayDecode s).exitTime V ∧ (rayDecode s).exitTime V ≤ T₀) ∧
      (∀ S ≤ S₀, (Q.map Prod.fst).map (fun s => centerValue (rayDecode s) p S) = volume) ∧
      ∀ a b : ℝ, a ≤ b → ∀ (ξ : ℝ) (w : ℝ × PlaneRay → ℂ), Measurable w →
        (∃ C, ∀ y, ‖w y‖ ≤ C) →
        Integrable (fun s => w (capRec V a (rayDecode s))) (Q.map Prod.fst) →
        ∫ s, w (capRec V a (rayDecode s)) * capExp p V ξ a b (rayDecode s) ∂Q.map Prod.fst =
          ∫ s, w (capRec V a (rayDecode s)) ∂Q.map Prod.fst

/-- couplings with the same ray law are equal -/
def LiftUnique (p : Seed) (V : Window) : Prop :=
  ∀ (Q Q' : Measure (RayPath × Fld ⊤)) (Mh Mh' : ℝ → TestC → ℝ × PlaneRay → ℝ),
    PlaneChar p V Q Mh → PlaneChar p V Q' Mh' → ∀ S₀ T₀ : ℝ,
      NoiseLaw p V S₀ T₀ (Q.map Prod.fst) → Q.map Prod.fst = Q'.map Prod.fst → Q = Q'

/-- passivity at zero weight -/
def PassiveZero (p : Seed) (V : Window) : Prop :=
  p.ρ = 0 → ∀ (S₀ T₀ : ℝ) (P : Measure RayPath), (∀ᵐ s ∂P, Adm p V (rayDecode s)) →
    (∀ᵐ s ∂P, S₀ ≤ (rayDecode s).exitTime V ∧ (rayDecode s).exitTime V ≤ T₀) →
    (∀ S ≤ S₀, P.map (fun s => centerValue (rayDecode s) p S) = volume) →
    (∀ a b : ℝ, a ≤ b → ∀ (ξ : ℝ) (w : ℝ × PlaneRay → ℂ), Measurable w →
      (∃ C, ∀ y, ‖w y‖ ≤ C) → Integrable (fun s => w (capRec V a (rayDecode s))) P →
      ∫ s, w (capRec V a (rayDecode s)) * capExp p V ξ a b (rayDecode s) ∂P =
        ∫ s, w (capRec V a (rayDecode s)) ∂P) →
    ∀ᵐ s ∂P, PassiveUp (rayDecode s) ((rayDecode s).exitTime V)

/-- The lift of an exit law is a coupling with the flat field. -/
theorem exists_planeChar (hp : p.good) (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) (hVO : insideCompactly V O) {J : Measure (ExitPair U)}
    [IsProbabilityMeasure J] (hJ : ExitPrescription p m V J) :
    ∃ Mh : ℝ → TestC → ℝ × PlaneRay → ℝ, PlaneChar p V (flatLift J O) Mh :=
  plane_char hp (N22_1Mdual.mean_dual hp) hU hV hO hVO hJ fun S =>
    N22_1Weight.finite_weight hp hU hV hO hVO hJ
      (fun _ hv hvb _ hg hgb => N22_1Kern.cond_ray hp hU hV hO hVO hJ hv hvb hg hgb) S

theorem uniqueExit_of (hp : p.good) (hU : properData U m) (hV : exitWindow V U)
    (h1 : PassiveCharged p V) (h2 : NoiseChar p V) (h3 : LiftUnique p V) (h4 : PassiveZero p V) :
    UniqueExit p U m V := by
  intro J J' hJ hJ'
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  have := hJ.1.1
  have := hJ'.1.1
  obtain ⟨Mh, hM⟩ := exists_planeChar hp hU hV hO hVO hJ
  obtain ⟨Mh', hM'⟩ := exists_planeChar hp hU hV hO hVO hJ'
  obtain ⟨S₀, T₀, hN⟩ := h2
  have key : ∀ (Q : Measure (RayPath × Fld ⊤)) [SFinite Q] (M : ℝ → TestC → ℝ × PlaneRay → ℝ),
      PlaneChar p V Q M → NoiseLaw p V S₀ T₀ (Q.map Prod.fst) := fun Q _ M hQ => by
    obtain ⟨a1, a2, a3⟩ := hN Q M hQ
    have hadm : ∀ᵐ s ∂Q.map Prod.fst, Adm p V (rayDecode s) := ae_map_fst_of hQ.adm
    refine ⟨hadm, a1, ?_, a2, a3⟩
    by_cases hρ : p.ρ = 0
    · exact h4 hρ S₀ T₀ _ hadm a1 a2 a3
    · exact ae_map_fst_of (h1 hρ Q M hQ)
  have hK := key _ _ hM
  have hK' := key _ _ hM'
  have e1 := N22_1Noise.noise_unique hp hV.1 hV.2.2.1
    (fun e e' h h' hP hP' hN => N22_1Ray.ray_eq_of_noise hp hV.1 hV.2.2.1 h h' hP hP' hN) hK hK'
  exact exit_eq_of_lift hp hU hV hO hVO hJ hJ' (h3 _ _ _ _ hM hM' S₀ T₀ hK e1)

end IGBlueprint.Lib.N22_1Fin
