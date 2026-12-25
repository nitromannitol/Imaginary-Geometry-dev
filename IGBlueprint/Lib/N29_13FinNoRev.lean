import IGBlueprint.Lib.N29_13FinNoSelfDefs
import IGBlueprint.Lib.N29_13FinSlf

/-!
# Node 29.13: the path does not run backward along itself

`run_con`: the contact rule of the path with itself at two times over one point, for every number of turns between them.
`noRev`: in both cases of the rule a common arc in opposite directions is excluded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N37_1Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay}

/-- **The contact rule of the path with itself.** -/
theorem run_con (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) :
    ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
      ∀ (i : ℤ) (s t : ℝ), z s = deck i (z t) →
        Con p.q ((φ + j * p.r / p.σ - angUp p (φ + j * p.r / p.σ) i) * chi p.q) (ex z) (ex z) s t := by
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  have h1 : ∀ᵐ H ∂plaw p, ∀ j i : ℤ, ∀ L : Lab, L.ok ⊤ → ∃ g,
      Two hk hG F (φ + j * p.r / p.σ) (angUp p (φ + j * p.r / p.σ) i) w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
      ae_lift hk hp (fits_conic hp) (ae_two frozen27_3 frozen27_5 h28 hk hG hF _ _ w)
  filter_upwards [h1] with H h1 j u₀ z hz i s t hst
  have h3 := con_of_fl (h1 j i) (hz.fl s) (Fl.deck (hz.fl t) i) hst
  rwa [ex_deck] at h3

/-- Two times over one point differ by a number of turns. -/
theorem exists_deck {z : ℝ → ℂ} {s t : ℝ} (h : ex z s = ex z t) : ∃ i : ℤ, z s = deck i (z t) := by
  obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨i, hi.trans ?_⟩
  simp only [deck, fullTurn]; push_cast; ring

/-- **No common arc in opposite directions.** -/
theorem noRev (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) :
    ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
      ∀ s t, ¬ Co (ex z) (neg (ex z)) s (-t) := by
  filter_upwards [run_con hk hG φ w hp hF] with H h j u₀ z hz s t hco
  have h2 : ex z s = ex z t := by
    obtain ⟨u, hu, σ, h0, hσ⟩ := hco
    have h3 := hσ.pos s ⟨le_rfl, le_of_lt hu⟩
    rw [h0] at h3
    simpa [neg] using h3.symm
  obtain ⟨i, hi⟩ := exists_deck h2
  have h4 := h j u₀ z hz i s t hi
  by_cases h5 : ∃ n : ℤ, (φ + j * p.r / p.σ - angUp p (φ + j * p.r / p.σ) i) * chi p.q = n * period p.q
  · exact (h4.1 h5).norev hco
  · exact (h4.2 h5).rev hco

end IGBlueprint.Lib.N29_13Fin
