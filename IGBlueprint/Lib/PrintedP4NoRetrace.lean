import IGBlueprint.Lib.PrintedP4Shared
import IGBlueprint.Lib.PrintedIV17Sep
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N23_1Fin
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_4Fin
import IGBlueprint.Lib.N43_1Fin

/-!
Theorem 1.9 of Imaginary Geometry IV: no flow line retraces a stretch of its own past.

For a line started inside the domain, every time at which it is alive has, arbitrarily soon before it, an
interval of fresh times: points which are not limits of the earlier and later path outside a neighborhood.
So no stretch of the line is covered by its own past. A line from the real line is simple.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.P4K4 IGBlueprint.Lib.N28_2Fin

namespace IGBlueprint.PrintedIV.Domain

/-- A passage whose position is injective retraces nothing. -/
theorem noRetrace_of_injOn {a : Passage} (h : InjOn a.pos a.I) : NoRetrace a := by
  intro s₁ s₂ h12 hsub hcov
  obtain ⟨w, ⟨hwI, hw⟩, he⟩ := hcov ⟨s₁, left_mem_Icc.2 h12.le, rfl⟩
  exact (ne_of_lt (mem_Iio.1 hw)) (h hwI (hsub (left_mem_Icc.2 h12.le)) he)

/-- **A flow line, or a line of another good seed with `q < 4`, started inside the domain retraces no
stretch of its past.** -/
theorem noRetrace_ray {b : Background} {p : Seed} (hp : p.good) (hq : p.q < 4) (hb : b.fits p)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : ℂ) (θ : ℝ) (j : ℤ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, NoRetrace (Passage.fromRay b.U z (γ x) p θ j) := by
  filter_upwards [ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    hp hq hb hs] with x hf
  intro s₁ s₂ h12 hsub hcov
  obtain ⟨r, u, h1r, hru, hu2, hfr⟩ :=
    hf.exists_fresh (p := p) (θ := θ) (j := j) (hsub ⟨h12.le, le_rfl⟩) h12
  obtain ⟨-, -, hN⟩ := hfr.2.2 r ⟨le_rfl, hru.le⟩
  obtain ⟨w, ⟨hwI, hw⟩, he⟩ := hcov ⟨r, ⟨h1r.le, hru.le.trans hu2.le⟩, rfl⟩
  refine hN (Ioi s₁) (Ioi_mem_nhds h1r) (subset_closure ⟨w, ⟨⟨hwI, ?_⟩, fun hw' => ?_⟩, he⟩)
  · exact mem_Iic.2 ((mem_Iio.1 hw).le.trans h1r.le)
  · exact lt_asymm (mem_Iio.1 hw) (mem_Ioi.1 hw')

/-- **Theorem 1.9, no retracing, in the half-plane**: a flow line, started inside or on the real line. -/
theorem theorem_1_9_no_retrace_halfPlane {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hlaw : HasLawOn P h b.law) (s : Start) (θ : ℝ) (A : Ω → Passage) (hA : IsLine k b P h s θ A) :
    ∀ᵐ ω ∂P, NoRetrace (A ω) := by
  cases s with
  | inner z =>
    obtain ⟨γ, hγ, rfl⟩ := hA
    exact noRetrace_ray (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
      (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb)
      P z θ 0 h γ hγ
  | bdry x =>
    filter_upwards [ae_boundary_line_fresh P k hk b hb h hlaw x θ A hA] with ω ha
    exact noRetrace_of_injOn (ha.2.2.1.mono (ha.1 ▸ Ioo_subset_Ico_self))

end IGBlueprint.PrintedIV.Domain
