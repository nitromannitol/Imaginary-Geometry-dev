import IGBlueprint.Lib.Stm29_12
import IGBlueprint.S29OffData
import IGBlueprint.Lib.N29_12FinThree
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N29_2Closed

/-!
# Node 29.12: the continuation from a regular seed away from a cone

`n29_12_of`: the exact frozen statement from the exact frozen 28.2. The first conclusion is
`part_one`; the second is `self_allowed`; the third is `conic_self` and `conic_count`. The bound
which is proved for the crossings is `⌈period / r⌉`, which is less than the frozen one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N25_1Fin

/-- The frozen 27.3, proved. -/
theorem frozen27_3 : Frozen27_3 := N27_3Final.n27_3_of fun _ h => N27_5Closed.shrinkingTrials h

/-- The frozen 27.5, proved. -/
theorem frozen27_5 : N28_4Fin.Frozen27_5 := N27_5Closed.n27_5

/-- One sample ray is regular. -/
theorem ae_rg_one {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hs : RaySample b p P z θ h γ) : ∀ᵐ x ∂P, Rg p (around b.U z) (γ x) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
        (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hE := exitLaws_of N22_1Fin.n22_1_of hp
      (N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz)
    exact rg_proper hE hs'
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hfull := (entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp).full
    rw [← he.2] at hfull
    filter_upwards [hal, ae_of_ae_map he.1 hfull] with x ⟨j, _, hj⟩ hx
    rw [hj, around_top hU]
    exact rg_plane hx j

/-- **Node 29.12** from the frozen 28.2. -/
theorem n29_12_of (h28_2 : type_of% @IGBlueprint.n28_2) : IGBlueprint.Lib.Stm.n29_12 := by
  intro b p u v hp hk hb h₀ hw
  have h28 : Frozen28_2 := h28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have h273 : Frozen27_3 := frozen27_3
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @h27 h28
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hS using fun α => exists_smp hp hk hΦ α
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  set φ := v / (sd p.q).σ with hφ
  have h1 := part_one h273 h27 h28 hp hk hb v hw
  have hfl : ∀ᵐ h ∂b.law, Continuous (offGraph b p u v h).u ∧
      range (offGraph b p u v h).pos ⊆ points b.U ∧
      ∀ t > 0, Fl hf hG F φ (Complex.exp u) p h (offGraph b p u v h).u t := by
    filter_upwards [h1.2, ae_gh h273 h27 h28 hp hf hb hG hF φ (Complex.exp u)] with h h2 h3
    exact ⟨h2.1.1.1, h2.1.1.2.2.1.trans sdiff_subset,
      fun t ht => fl_of_cont (div_mul_cancel₀ v hσ) h3 h2.1 ht⟩
  refine ⟨h1, ?_, ?_⟩
  · filter_upwards [hfl, ae_carry_fld hp hb
      (ae_pln h273 h27 h28 h29 hp hf hG hF hΦ hS φ 0 (Complex.exp u))] with h ⟨a1, a2, a3⟩ a4
    have h2 := self_allowed hp a1 a2 a3 a4
    exact ⟨h2, allowed_empty hp h2⟩
  · intro Ω _ P h θ γ hP hh hs
    have h2 : ∀ᵐ x ∂P, Continuous (offGraph b p u v (h x)).u ∧
        range (offGraph b p u v (h x)).pos ⊆ points b.U ∧
        ∀ t > 0, Fl hf hG F φ (Complex.exp u) p (h x) (offGraph b p u v (h x)).u t := by
      have h3 := hfl
      rw [← hh.2] at h3
      exact ae_of_ae_map hh.1 h3
    filter_upwards [h2, ae_rg_one hp hb hs,
      ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk hb hs,
      ae_carry hp hk hΦ hb (ae_pln h273 h27 h28 h29 hp hf hG hF hΦ hS φ θ (Complex.exp u)) hh hs]
      with x ⟨a1, a2, a3⟩ a4 a5 a6
    refine ⟨conic_self a6 a4 a5 h₀, (conic_count hp a6 a4 a5 h₀ hb.2.1 a1 a2 a3).trans ?_⟩
    exact_mod_cast Nat.le_add_left _ _

end IGBlueprint.Lib.N29_12Fin
