import IGBlueprint.Lib.N29_2CanonicalLine
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N29_1C

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- The canonical section removes exactly the integer floor of the unit-test height. -/
theorem rep_actual_shift {p : Seed} (hp : p.good) (H : PlaneField) :
    shift (reduceField p.r H).rep ((⌊H (unitTest ⊤) / p.r⌋ : ℤ) * p.r) = H := by
  rw [N21_2.rep_reduce (N21_2.seed_r_pos hp), N21_2.canon, N25_2Pin.shift_shift]
  push_cast
  rw [neg_mul, neg_add_cancel, N25_2Pin.shift_zero]

/-- Adding a constant to the actual field changes its removed index by the offset computed
from its canonical representative. -/
theorem floor_shift_eq {p : Seed} (hp : p.good) (H : PlaneField) (d : ℝ) :
    ⌊shift H d (unitTest ⊤) / p.r⌋ = ⌊H (unitTest ⊤) / p.r⌋ + angleOffset p d (reduceField p.r H) := by
  let h := reduceField p.r H
  let m := ⌊H (unitTest ⊤) / p.r⌋
  let k := angleOffset p d h
  have hshift : shift H d = shift (h.raise d).rep (((m + k : ℤ) : ℝ) * p.r) := by
    conv_lhs => rw [← rep_actual_shift hp H]
    change shift (shift h.rep ((m : ℝ) * p.r)) d = _
    rw [N25_2Pin.shift_shift, add_comm, ← N25_2Pin.shift_shift, ← rep_raise_shift hp d h,
      N25_2Pin.shift_shift]
    congr 1
    push_cast
    ring
  have hred : reduceField p.r (shift H d) = h.raise d := (modField_raise_reduce (N21_2.seed_r_pos hp) d H).symm
  have hrep : shift (h.raise d).rep ((⌊shift H d (unitTest ⊤) / p.r⌋ : ℤ) * p.r) =
      shift (h.raise d).rep (((m + k : ℤ) : ℝ) * p.r) := by
    have hrep' := rep_actual_shift hp (shift H d)
    rw [hred] at hrep'
    exact hrep'.trans hshift
  have he := congrArg (fun g : PlaneField => g (unitTest ⊤)) hrep
  simp only [N21_2.shift_apply, N21_2.mass_unitTest, mul_one] at he
  have hr := (N21_2.seed_r_pos hp).ne'
  rw [N21_2.shift_apply, N21_2.mass_unitTest, mul_one]
  exact_mod_cast mul_right_cancel₀ hr (add_left_cancel he)

/-- Both actual selected log lines of a conic pair are the canonical-section line readouts,
translated by their common initial deck and the relative canonical offset. -/
theorem ae_canonical_pair_readout {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (L : WPField p.r → ℝ → ℂ)
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e) :
    ∀ᵐ ω ∂P,
      let H := moveField ⊤ 0 (θ 0 * p.σ) (h ω)
      let y := reduceField p.r H
      let m := ⌊H (unitTest ⊤) / p.r⌋
      let d := (θ 1 - θ 0) * p.σ
      let k := angleOffset p d y
      (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos = deck m ∘ L y ∧
      (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos = deck m ∘ (deck k ∘ L (y.raise d)) ∧
      (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos = deck m ∘ (deck 1 ∘ L y) := by
  let H := fun ω => moveField ⊤ 0 (θ 0 * p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  let d := (θ 1 - θ 0) * p.σ
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hQ := ae_planeVersion_of_property hp hF hreg
  have hreg0 : ∀ᵐ ω ∂P, (F (Y ω)).generated ∧ LogProps (F (Y ω)) := by
    refine ae_of_ae_map hY.1 (p := fun y => (F y).generated ∧ LogProps (F y)) ?_
    rwa [hY.2]
  have hreg1 : ∀ᵐ ω ∂P, (F ((Y ω).raise d)).generated ∧ LogProps (F ((Y ω).raise d)) := by
    have hQr : ∀ᵐ y ∂wpField p.r, (F (y.raise d)).generated ∧ LogProps (F (y.raise d)) := by
      refine ae_of_ae_map (measurable_modField_raise (N21_2.seed_r_pos hp) d).aemeasurable
        (p := fun y => (F y).generated ∧ LogProps (F y)) ?_
      rwa [wpField_map_raise hp d]
    refine ae_of_ae_map hY.1 (p := fun y => (F (y.raise d)).generated ∧ LogProps (F (y.raise d))) ?_
    rwa [hY.2]
  filter_upwards [hreg0, hreg1, ae_sample_from_planeVersion (hg.2.2.2.1 0) hF,
    ae_sample_from_planeVersion (hg.2.2.2.1 1) hF] with ω h0 h1 ha hb
  obtain ⟨i, hi, hγ0⟩ := ha
  obtain ⟨j, hj, hγ1⟩ := hb
  have hred : reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω)) = (Y ω).raise d :=
    reduced_plane_angle_eq hp (h ω) (θ 0) (θ 1)
  have hshift : moveField ⊤ 0 (θ 1 * p.σ) (h ω) = shift (H ω) d := by
    dsimp only [H, d]
    rw [moveField_plane_zero, moveField_plane_zero, N25_2Pin.shift_shift]
    congr 1
    ring
  let m := ⌊H ω (unitTest ⊤) / p.r⌋
  let k := angleOffset p d (Y ω)
  have hi' := hread (H ω) h0.1 h0.2.ne i hi
  have hj' := hread (moveField ⊤ 0 (θ 1 * p.σ) (h ω))
    (hred.symm ▸ h1.1) (hred.symm ▸ h1.2.ne) j hj
  rw [hred, hshift, floor_shift_eq hp] at hj'
  change deck i ∘ (F (Y ω)).tipLog = deck m ∘ L (Y ω) at hi'
  change deck j ∘ (F ((Y ω).raise d)).tipLog = deck (m + k) ∘ L ((Y ω).raise d) at hj'
  rw [hred] at hγ1
  change (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos = deck m ∘ L (Y ω) ∧
    (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos = deck m ∘ (deck k ∘ L ((Y ω).raise d)) ∧
    (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos = deck m ∘ (deck 1 ∘ L (Y ω))
  rw [hγ0, hγ1, logLine_pos h0.2.toTipProps i 0 ⊤ rfl p (θ 0),
    logLine_pos h1.2.toTipProps j 0 ⊤ rfl p (θ 1), logLine_pos h0.2.toTipProps i 1 ⊤ rfl p (θ 0)]
  simp only [add_zero, hi', hj']
  refine ⟨True.intro, ?_, ?_⟩
  · funext t
    simp [Function.comp_def, deck_deck, add_comm]
  · funext t
    have hiEq := congrFun hi' t
    change deck i ((F (Y ω)).tipLog t) = deck m (L (Y ω) t) at hiEq
    change deck (i + 1) ((F (Y ω)).tipLog t) = deck m (deck 1 (L (Y ω) t))
    rw [← deck_deck, hiEq, deck_deck, deck_deck, add_comm m 1]

end IGBlueprint.Lib.N29_2
