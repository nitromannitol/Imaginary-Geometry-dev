import IGBlueprint.Lib.N40_4FinFbe

/-!
# Node 40.4: the graph statement in one fibre of the own record

`fib_held`: in a fibre of the entry history and of the own record, the crossing of the held ray after the last change, read in the chart
of the own state, is the field graph of the turned word.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N29_8Fin (Run Obs runPath hcurve pth ckt)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N29_8Fib (cod cod_meas fib_obs)
open IGBlueprint.Lib.N42_4Fin (sta ins Fair)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i : ℕ} {T : ℕ → OwnTest} {σ : ℕ → ℝ} {b : Eh} {c : SwitchState}

/-- What is known in the fibre. -/
structure Fbo (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (T : ℕ → OwnTest) (n i : ℕ) (b : Eh) (σ : ℕ → ℝ) (c : SwitchState)
    (D : ℚ → PlaneField → PlaneField) (κ : Measure PlaneField) : Prop where
  gp : ∀ᵐ h ∂κ, Gp u p d l T n i b σ c h
  fair : ∀ᵐ g ∂κ.map (l.field p 0), Fair p.q (ins u T n) g
  own : Ofb p.q (ins u T n) i (κ.map (l.field p 0)) c
  mD : ∀ q, AEMeasurable (D q) κ
  mc : ∀ q : ℚ, AEMeasurable (codL (cut u (n + i)) p q) κ
  green : ∀ q : ℚ, (∀ j < i, σ j < q) → Erl (n + i) q b →
    GreenGiven κ (readSigma κ fun h => (codL (cut u (n + i)) p q h, h - D q h)) (D q) (fun _ => 0) (offH (cut u (n + i)) p d q)
  harm : ∀ q : ℚ, ∀ᵐ h ∂κ, HarmonicDist (h - D q h) (offH (cut u (n + i)) p d q h)
  side : ∀ q : ℚ, ∀ᵐ h ∂κ, Sides (cut u (n + i)) p q d (D q) h
  ofd : ∀ q : ℚ, ∀ᵐ h ∂κ, ∃ a b, Ofd (cut u (n + i)) p q d h a b

/-- The good samples of the fibre. -/
structure Gs (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (T : ℕ → OwnTest) (n i : ℕ) (b : Eh) (σ : ℕ → ℝ) (c : SwitchState)
    (D : ℚ → PlaneField → PlaneField) (h : PlaneField) : Prop where
  gp : Gp u p d l T n i b σ c h
  harm : ∀ q : ℚ, HarmonicDist (h - D q h) (offH (cut u (n + i)) p d q h)
  side : ∀ q : ℚ, Sides (cut u (n + i)) p q d (D q) h
  ofd : ∀ q : ℚ, ∃ a b, Ofd (cut u (n + i)) p q d h a b

variable {D : ℚ → PlaneField → PlaneField} {κ : Measure PlaneField}

theorem Fbo.gs (F : Fbo u p d l T n i b σ c D κ) : ∀ᵐ h ∂κ, Gs u p d l T n i b σ c D h := by
  filter_upwards [F.gp, ae_all_iff.2 F.harm, ae_all_iff.2 F.side, ae_all_iff.2 F.ofd] with h a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- The held ray is measurable, and all samples can be taken good. -/
theorem Fbo.pick [IsProbabilityMeasure κ] (F : Fbo u p d l T n i b σ c D κ) :
    ∃ (θ : PlaneField → PlaneField), Measurable θ ∧ (∀ᵐ x ∂κ, θ x = x) ∧ (∀ x, Gs u p d l T n i b σ c D (θ x)) ∧
      Measurable fun x => hr u p (n + i) (θ x) := by
  classical
  have hr1 : AEMeasurable (hr u p (n + i)) κ := by
    refine aem_ray (fun m => ?_) (F.gp.mono fun h H => H.gd.nic.good _)
    have := F.mc (m : ℚ)
    rw [Rat.cast_natCast] at this
    exact this
  have h1 := F.gs.and hr1.ae_eq_mk
  obtain ⟨M, hM, hMm, hMc⟩ := h1.exists_measurable_mem
  obtain ⟨x₀, hx₀⟩ := (Filter.Eventually.exists hM : ∃ x, x ∈ M)
  have hθ : Measurable fun x => if x ∈ M then x else x₀ := Measurable.ite hMm measurable_id measurable_const
  have hmem : ∀ x, (if x ∈ M then x else x₀) ∈ M := fun x => by
    by_cases hx : x ∈ M
    · rwa [if_pos hx]
    · rwa [if_neg hx]
  refine ⟨fun x => if x ∈ M then x else x₀, hθ, ?_, fun x => (hMc _ (hmem x)).1, ?_⟩
  · filter_upwards [hM] with x hx using if_pos hx
  · have e : (fun x => hr u p (n + i) (if x ∈ M then x else x₀)) = fun x => hr1.mk _ (if x ∈ M then x else x₀) :=
      funext fun x => (hMc _ (hmem x)).2
    rw [e]
    exact hr1.measurable_mk.comp hθ

end IGBlueprint.Lib.N40_4Fin
