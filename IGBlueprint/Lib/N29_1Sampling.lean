import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The chart move at the plane seed adds its constant to the field. -/
theorem moveField_plane_zero (d : ℝ) (h : PlaneField) : moveField ⊤ 0 d h = shift h d := by
  have hchart : (fun w : ℂ => w + 0) = fun w => 1 * w := by funext w; simp
  unfold moveField
  rw [hchart]
  refine N21_2.field_ext fun φ => ?_
  have hp : N24_5.push (a := (1 : ℂ)) one_ne_zero φ = φ := by
    refine TestFunction.ext fun w => ?_
    rw [N24_5.push_apply]
    simp
  rw [N24_5.pullAdd_scale_apply one_ne_zero, hp, N21_2.shift_apply]

/-- Changing the angle of a sample at the plane seed changes the reduced field by a constant. -/
theorem reduced_plane_angle_eq {p : Seed} (hp : p.good) (h : PlaneField) (θ φ : ℝ) :
    reduceField p.r (moveField ⊤ 0 (φ * p.σ) h) =
      (reduceField p.r (moveField ⊤ 0 (θ * p.σ) h)).raise ((φ - θ) * p.σ) := by
  rw [moveField_plane_zero, moveField_plane_zero, modField_raise_reduce (N21_2.seed_r_pos hp),
    N25_2Pin.shift_shift]
  congr 2
  ring

/-- The field used in a sample at one fixed angle has the whole-plane field law after reduction. -/
theorem RaySample.hasLaw_reduced {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} (hp : p.good)
    (hγ : RaySample (.plane p.r) p P 0 θ h γ) :
    HasLawOn P (fun ω => reduceField p.r (moveField ⊤ 0 (θ * p.σ) (h ω))) (wpField p.r) := by
  obtain ⟨-, -, hsample⟩ := hγ
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hsample
  obtain ⟨e, he, -⟩ := hsample
  refine ⟨measurable_snd.comp_aemeasurable he.1, ?_⟩
  rw [← N24_5.map_snd_entrance hp, ← he.2, AEMeasurable.map_map_of_aemeasurable
    measurable_snd.aemeasurable he.1]
  rfl

/-- An actual sampled plane ray is an aligned deck lift of the measurable normalized version. -/
theorem ae_sample_from_planeVersion {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} {F : WPField p.r → PlaneRay}
    (hγ : RaySample (.plane p.r) p P 0 θ h γ) (hF : PlaneVersion p F) :
    ∀ᵐ ω ∂P, let H := moveField ⊤ 0 (θ * p.σ) (h ω)
      ∃ j : ℤ, ((F (reduceField p.r H)).addIndex j).aligned p H ∧
        γ ω = ((F (reduceField p.r H)).addIndex j).sequence := by
  obtain ⟨-, -, hsample⟩ := hγ
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hsample
  obtain ⟨e, he, hseq⟩ := hsample
  have hrecover : ∀ᵐ ω ∂P, F (reduceField p.r (moveField ⊤ 0 (θ * p.σ) (h ω))) = e ω := by
    refine ae_of_ae_map (p := fun x : PlanePair p => F x.2 = x.1) he.1 ?_
    rw [he.2]
    exact hF.2
  filter_upwards [hseq, hrecover] with ω hω heω
  dsimp only
  rw [heω]
  exact hω

/-- The normalized pair of a two-angle sample has the common-field law used in the dyadic
invariance calculation. -/
theorem normalized_pair_hasLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} {F : WPField p.r → PlaneRay}
    (hp : p.good) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) (hF : PlaneVersion p F) :
    HasLawOn P (fun ω => (F (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h ω))),
      F (reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω)))))
      ((wpField p.r).map (fun y => (F y, F (y.raise ((θ 1 - θ 0) * p.σ))))) := by
  let Y := fun ω => reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h ω))
  let Φ := fun y : WPField p.r => (F y, F (y.raise ((θ 1 - θ 0) * p.σ)))
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hΦ : Measurable Φ := hF.1.prodMk (hF.1.comp (measurable_modField_raise (N21_2.seed_r_pos hp) _))
  have hfun : (fun ω => (F (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h ω))),
      F (reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω))))) = Φ ∘ Y := by
    funext ω
    rw [reduced_plane_angle_eq hp (h ω) (θ 0) (θ 1)]
    rfl
  rw [hfun]
  refine ⟨hΦ.comp_aemeasurable hY.1, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hY.1, hY.2]

theorem ae_planeVersion_of_property {p : Seed} (hp : p.good)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂p.rayLaw, Q e) : ∀ᵐ y ∂wpField p.r, Q (F y) := by
  have hE : ∀ᵐ x ∂entrance p, Q x.1 := by
    refine ae_of_ae_map (p := Q) measurable_fst.aemeasurable ?_
    rwa [N24_5.map_fst_entrance hp]
  rw [entrance_eq_map hp hF] at hE
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable hE

/-- Every good seed is a flow seed. -/
theorem seed_eq_flow {p : Seed} (hp : p.good) :
    ∃ α, -chi p.q < α ∧ p = Seed.flow p.q α p.b := by
  have hq := hp.1
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hsq : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hq.le
  have hl : 0 < lam p.q := div_pos Real.pi_pos hs
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  refine ⟨(p.ρ - 2 + p.q) * lam p.q / fullTurn, ?_, ?_⟩
  · show -QuantumZipper.chiC p.q < _
    have hlam : lam p.q = Real.pi / Real.sqrt p.q := rfl
    rw [hlam]
    unfold QuantumZipper.chiC fullTurn
    have h2 := hp.2
    rw [show (p.ρ - 2 + p.q) * (Real.pi / Real.sqrt p.q) / (2 * Real.pi) =
      (p.ρ - 2 + p.q) / (2 * Real.sqrt p.q) by field_simp]
    rw [lt_div_iff₀ (by positivity)]
    have : -(2 / Real.sqrt p.q - Real.sqrt p.q / 2) * (2 * Real.sqrt p.q) = p.q - 4 := by
      field_simp
      rw [hsq]
      ring
    rw [this]
    linarith
  · obtain ⟨q, ρ, b⟩ := p
    simp only [Seed.flow, Seed.mk.injEq, true_and, and_true]
    field_simp
    ring

theorem exists_planeVersion_of_good {p : Seed} (hp : p.good) (hk : p.q < 4) :
    ∃ F, PlaneVersion p F := by
  obtain ⟨α, hα, hpe⟩ := seed_eq_flow hp
  have h := (n28_3 p.q α p.b ⟨hp.1, hk⟩ hα).2.2.2.1
  rw [← hpe] at h
  exact h

end IGBlueprint.Lib.N29_1
