import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.S22
import IGBlueprint.S29Off
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N30_2Around

/-!
# The line from the singularity does not cross itself

The line from `z` of the field with a singularity at `z` in `ℍ` (IG IV, Theorem 1.9, for the data of
`PrintedR4A`). It is `n29_12` for the window `ℍ - z`, with the start moved to `0` and the angle moved
into the mean.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin

namespace IGBlueprint.PrintedIV

/-- **The line from the singularity does not cross itself.** -/
theorem singular_ray_no_self_crossing {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k α β θ' : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (_hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ' h γ) :
    ∀ᵐ ω ∂P, (Passage.fromRay (around hWin z) 0 (γ ω) (Seed.flow k α β) θ').selfCrossings = ∅ := by
  set p := Seed.flow k α β with hpd
  set m := mirrorMean b α β z with hmd
  set V := around hWin z with hVd
  set c := θ' * p.σ with hcd
  set m' : ℂ → ℝ := fun w => m (w + z) + c with hm'd
  have hp : p.good := (n28_3 k α β hk hα).1
  have hVt : hWin ≠ ⊤ := IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  obtain ⟨hzH, hγm, hrest⟩ := hγ
  have hlawp : HasLawOn P (fun x => (γ x, moveField V z c (h x)))
      (maximal p V (fun w => m (w + z) + c)) := (ite_eq_right hVt).mp hrest
  have hdata : properData V m' :=
    IGBlueprint.Lib.N30_2Around.properData_around c IGBlueprint.Lib.N6_4Fin.greenian_hWin hVt
      (InteractingSLE.convex_H.isConnected ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩)
      (harmonic_mirrorMean hb α β hz) hzH
  have E := exitLaws_of (@IGBlueprint.n22_1) hp hdata
  -- the moved field and its law
  have hsnd : HasLawOn P (fun x => moveField V z c (h x)) (gffLaw V m') := by
    refine ⟨measurable_snd.comp_aemeasurable hlawp.1, ?_⟩
    rw [← maximal_snd E, ← hlawp.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlawp.1]
    rfl
  have hV1 : V ≠ ⊤ := hdata.2.2.2.1
  set b' : Background := .proper V m' with hb'd
  have hbl : b'.law = gffLaw V m' := ite_eq_right hV1
  have h0 : (0 : ℂ) ∈ points V := hdata.2.2.1
  obtain ⟨u, hu⟩ : ∃ u : ℂ, Complex.exp u ∈ points V := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 V.isOpen 0 h0
    have hx : ((r / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (half_pos hr).ne'
    refine ⟨Complex.log ((r / 2 : ℝ) : ℂ), ?_⟩
    rw [Complex.exp_log hx]
    refine hsub ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hsample : RaySample b' p P 0 0 (fun x => moveField V z c (h x)) γ := by
    refine ⟨h0, hγm, ?_⟩
    refine (ite_eq_right hV1).mpr ?_
    have key : ∀ W : Window, W = V →
        ∀ g : Ω → Fld V, HasLawOn P (fun x => (γ x, g x)) (maximal p V m') →
          HasLawOn P (fun x => (γ x, moveField W 0 (0 * p.σ) (g x)))
            (maximal p W (fun w => m' (w + 0) + 0 * p.σ)) := by
      intro W hW g hg
      subst hW
      simpa only [zero_mul, add_zero, IGBlueprint.Lib.N27_5.moveField_zero_window] using hg
    exact key _ (IGBlueprint.Lib.N27_5.around_zero V) _ hlawp
  obtain ⟨-, -, hnode⟩ :=
    n29_12 b' p u 0 hp hk.2 (IGBlueprint.Lib.N29_8Prop.properFits hdata) h0 hu
  have h1 := hnode P (fun x => moveField V z c (h x)) 0 γ inferInstance
    (by rw [hbl]; exact hsnd) hsample
  filter_upwards [h1] with ω hω
  exact hω.1

end IGBlueprint.PrintedIV
