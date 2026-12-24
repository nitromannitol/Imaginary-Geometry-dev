import IGBlueprint.S29Three
import IGBlueprint.S28Graph
import IGBlueprint.Lib.N29_11Towers
import IGBlueprint.Lib.N28_4FinCanon

/-!
# Theorem 1.9 of Imaginary Geometry IV: equal starts

Two samples of one flow line (same start, same angle, same field) on the whole plane are
almost surely equal.  `coalesce` cannot be used for this: it asks for a least pair of equal
tails, and two equal curves have none.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- `coalesce` is false for two copies of one line. -/
theorem not_coalesce_self (k θ : ℝ) (z : ℂ) (X : Ray) : ¬ coalesce k θ z z X X := by
  rintro ⟨-, -, -, -, -, hmin, -⟩
  obtain ⟨⟨hp, -, -⟩, hlow⟩ := hmin
  set c := Ray.limitPath ⊤ z X
  set t := (c.merger c).1 with ht
  have hmem : (t / 2, t / 2) ∈ c.tailPairs c :=
    ⟨⟨by linarith [hp.1], by linarith [hp.1, hp.2]⟩,
      ⟨by linarith [hp.1], by linarith [hp.1, hp.2]⟩, rfl⟩
  have h2 : t ≤ t / 2 := (hlow hmem).1
  linarith [hp.1]

/-- Two samples from one start with one angle agree, on the whole plane. -/
theorem theorem_1_9_same_start (b : Background) (k : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hf : SameField b k P z θ h γ) (hU : b.U = ⊤) (hθ : θ 0 = θ 1) (hz : z 0 = z 1) :
    ∀ᵐ x ∂P, γ x 0 = γ x 1 := by
  obtain ⟨hflow, hfits, -, hh, hsamp⟩ := hf
  have hb := IGBlueprint.Lib.N29_11.flow_plane hflow hfits hU
  subst hb
  have hp : (Seed.flow k 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hflow
  obtain ⟨-, -, -, ⟨F, hF⟩, -⟩ := IGBlueprint.n28_3 k 0 0 hflow (by
    have := IGBlueprint.Lib.N28_4.chi_pos28 hflow
    linarith)
  obtain ⟨S, -, -, hS⟩ := IGBlueprint.Lib.N28_4Fin.exists_sample hp hF (z 0) (θ 0)
  have h1 : RaySample (.plane (Seed.flow k 0 0).r) (Seed.flow k 0 0) P (z 0) (θ 0) h
      (fun x => γ x 1) := by
    have h1 := hsamp 1
    rwa [← hz, ← hθ] at h1
  filter_upwards [IGBlueprint.Lib.N28_4Fin.sample_eq hF hS hh (hsamp 0),
    IGBlueprint.Lib.N28_4Fin.sample_eq hF hS hh h1] with x a c
  exact a.trans c.symm

end IGBlueprint.PrintedIV
