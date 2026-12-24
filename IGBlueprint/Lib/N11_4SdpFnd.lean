import IGBlueprint.Lib.N11_4SdpSet

/-!
# Node 11.4, the departure of a walk: one strand, all copies

`FoundD`: the data of the departure for one strand. `part_of_found`: they give the clause of `DepPart` for all copies. `wall_found`: the
data at an end without a box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve}

/-- The data of the departure for one strand; `ρ ε` is the depth of match which gives closeness `ε`. -/
structure FoundD (Q : DepData) (Φ : Strand A) (M : ℝ) (ρ : ℝ → ℝ) : Prop where
  holds : DepHolds Q Φ M
  near : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ρ ε ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → DepNear Q Φ R ε

theorem part_of_found {i : Bool} {k : ℝ} {p : Profile} {L : ℝ} {J₀ J₁ : Junction} {s : Side} {M Dm : ℝ}
    {ρ : ℝ → ℝ} (hM : 0 < M)
    (h : ∀ (C : Copy A) (D D₀ D₁ : ℝ), (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK Dm →
      ∃ Q, FoundD Q (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A) M ρ) :
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → DepData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → DepHolds (Q C D) Φ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → DepNear (Q C D) Φ R ε := by
  have key : ∀ (C : Copy A) (D : ℝ), ∃ Q : DepData, ∀ D₀ D₁, (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK Dm →
      FoundD Q (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A) M ρ := by
    intro C D
    by_cases hX : ∃ D₀ D₁, (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK Dm
    swap
    · exact ⟨⟨0, 0, fun _ => 0, univ, inferInstance, inferInstance, measurable_const, MeasurableSet.univ⟩, fun D₀ D₁ h => (hX ⟨D₀, D₁, h⟩).elim⟩
    obtain ⟨D₀, D₁, hΦ⟩ := hX
    obtain ⟨Q, hQ⟩ := h C D D₀ D₁ hΦ
    refine ⟨Q, fun D₀' D₁' h' => ?_⟩
    obtain rfl : D₀ = D₀' := by
      have h := hΦ.tied₀.deep.symm.trans h'.tied₀.deep
      change J₀.deep D₀ = J₀.deep D₀' at h
      unfold Junction.deep at h
      linarith
    obtain rfl : D₁ = D₁' := by
      have h := hΦ.tied₁.deep.symm.trans h'.tied₁.deep
      change J₁.deep D₁ = J₁.deep D₁' at h
      unfold Junction.deep at h
      linarith
    exact hQ
  choose Q hQ using key
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ h => (hQ C D D₀ D₁ h).holds, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (ρ ε)] with R hR C D D₀ D₁ Φ hΦ hc
  exact (hQ C D D₀ D₁ hΦ).near ε hε R hR hc

/-- What `CarryStep` gives for one strand. -/
structure Carried (Φ : Strand A) (n : ℕ) (B : ℝ) (R : Kernel (Curve × Curve) Curve) (G : Set (Curve × Curve)) : Prop where
  prob : IsMarkovKernel R
  meas : MeasurableSet G
  ae : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G ∧ Φ.run x y = R (x, y)
  pass : ∀ q ∈ G, q.1 ∈ Φ.mids false → ∃ w φ V, Carry Φ n B (R q) q.1 q.2 w φ V

/-- A longer middle is a middle. -/
theorem mids_sub (H : Geo Φ) : Φ.mids true ⊆ Φ.mids false :=
  fun _ hz => ⟨hz.1, fun e => (((H.val e).1 (Φ.C.i e)).2.2.2.2.2.2 rfl).2.2.2 _ (hz.2 e)⟩

/-- **The departure at an end without a box.** -/
theorem wall_found (hL : LineStep) (hk : ordinary Φ.k) (H : Geo Φ) (hD : 40 * Φ.L < Φ.D) (hcl : Φ.p.clearEnds (Φ.D - 40 * Φ.L))
    (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) {n : ℕ} {B : ℝ} {R : Kernel (Curve × Curve) Curve} {G : Set (Curve × Curve)} (K : Carried Φ n B R G) :
    ∃ Q, FoundD Q Φ 1 fun _ => 40 * Φ.L := by
  have := K.prob
  have dE : ∀ z, (wallData Φ H (goodV Φ G) (meas_goodV H K.meas)).E z = Measure.dirac (outV Φ z.1) := fun z =>
    Kernel.deterministic_apply ((meas_outV Φ).comp measurable_fst) z
  have dβ : ∀ z, (wallData Φ H (goodV Φ G) (meas_goodV H K.meas)).β z = Measure.dirac (crossV Φ z) := fun z =>
    Kernel.deterministic_apply (meas_crossV H) z
  refine ⟨wallData Φ H (goodV Φ G) (meas_goodV H K.meas), ⟨fun z => by simp [wallData], fun z => by rw [dE]; simp, fun x hx => ?_, fun x hx => ?_,
    fun x _ => Eventually.of_forall fun y => Eventually.of_forall fun q => by rw [dE]; simp⟩, fun ε hε S hS _ v hv v' hv' he hm => ?_⟩
  · filter_upwards [K.ae x hx, pre_good H x] with y h1 h2
    exact mem_goodV H hD hx h2.1 h2.2 h1.1
  · filter_upwards [K.ae x hx] with y h1
    obtain ⟨w, φ, V, k⟩ := K.pass _ h1.1 hx
    have hP : IsProbabilityMeasure (Φ.run x y) := h1.2 ▸ inferInstance
    rw [wall_law hL hk H hcl hb (h1.2 ▸ k) hP, wall_ref]
  · obtain ⟨r, r', hm⟩ := hm
    refine ⟨?_, fun q => ?_, Eventually.of_forall fun u => ?_⟩
    · rw [← view_good hv, ← view_good hv'] at hm ⊢
      rw [dβ, dβ, wall_match H hb hv.2.1 hv'.2.1 hS hm]
    · rw [dE, dE]
      unfold outV
      rw [he]
    · show |(0:ℝ) - 0| ≤ ε
      simpa using hε.le

end IGBlueprint.Lib.N11_4Sdp
