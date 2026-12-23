import IGBlueprint.Lib.N72_0FinJro
import IGBlueprint.Lib.N40_4FinCts
import IGBlueprint.Lib.N31_7FinMa

/-!
# Node 72.0: the two lines of the disk meet near the source for `K < 8`

`lines_meet`: this is so for the plane (40.4), for every shift of the field by a multiple of the period; and the field of the disk near the source, modulo the
period, is dominated by the field of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N27_3K8 (Ob)

variable {K : ℝ} {p : Seed}

/-- The two lines meet arbitrarily close to the source. -/
def Meets {O : Window} (c : Side → Fld O → RayPath) (V : Window) (φ : Fld O) : Prop :=
  ∀ R : ℝ, ∃ v ∈ LSet (c .left) V φ ∩ LSet (c .right) V φ, v.re < R

theorem lines_meet (hp : p.sector K) (hK : K < 8) {V O : Window} (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O) (hO₂ : Ob (.plane p.r) 0 V O)
    (hOc : insideCompactly O dWin) (hV : closure (points V) ⊆ Metric.ball 0 1)
    {c : Side → Fld O → RayPath} (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    {m : ℂ → ℝ} (hm : properData dWin m) : ∀ᵐ φ ∂gffLaw dWin m, Meets c V (restrictField O φ) := by
  have hr := N21_2.seed_r_pos hp.2.2.1
  have hP : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  have hΛ : IsProbabilityMeasure (gffLaw dWin m) := N25_2.isProbabilityMeasure_gffLaw hm.1.2 (N24_3Fin.harm_loc hm.2.2.2.2)
  have hne : (points O).Nonempty := ⟨0, (hO 0).mem⟩
  have hstd := std_mod hr
  have hstdO : StandardBorelSpace (ModField O p.r) := by
    have := LQGMetric.standardBorelSpace_distOn O
    have : Fact (points O).Nonempty := ⟨hne⟩
    exact std_of_code (c := fun g : ModField O p.r => (g.rep : Fld O)) (N21_2Fin.measurable_rep hr) (N21_2Fin.measurable_reduce _) (N21_2Fin.reduce_rep hr)
  have hneO : Nonempty (ModField O p.r) := ⟨reduceField p.r 0⟩
  have hneW : Nonempty (WPField p.r) := ⟨reduceField p.r 0⟩
  -- the plane
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ k : ℤ, Meets c V (restrictField O (shift x.rep (k * p.r))) := by
    filter_upwards [plane_line hp (hO 0) hO hO₂ hV (hc .left) (hl .left), plane_line hp (hO 0) hO hO₂ hV (hc .right) (hl .right),
      N40_4Fin.contactStep K p hp, N40_4Fin.ae_fine_origin hp (π/2), N40_4Fin.ae_fine_origin hp (3*π/2)] with x x1 x2 x3 x4 x5 k R
    obtain ⟨R₁, h1⟩ := x1 k
    obtain ⟨R₂, h2⟩ := x2 k
    obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := (x3.2 hK).1 (min R (min R₁ R₂))
    rw [N40_4Fin.wl_eq x4] at hz1
    rw [N40_4Fin.wl_eq x5] at hz2
    have hre : (deck k z).re = z.re := by simp [deck, fullTurn]
    have e1 : Side.θ .left + π = 3*π/2 := by show -(-1:ℝ) * π / 2 + π = _; ring
    have e2 : Side.θ .right + π = π/2 := by show -(1:ℝ) * π / 2 + π = _; ring
    rw [e1] at h1
    rw [e2] at h2
    refine ⟨deck k z, ⟨(h1 _ ?_).2 ⟨z, hz2, rfl⟩, (h2 _ ?_).2 ⟨z, hz1, rfl⟩⟩, ?_⟩
    · rw [hre]; exact hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · rw [hre]; exact hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    · rw [hre]; exact hz.trans_le (min_le_left _ _)
  -- to the disk
  have h2 := N31_7Fin.law_part hr hne hm.1 hm.2.2.2.2 hOc
  have hF : Measurable fun g : DiskField => reduceField p.r (restrictField O g) := (N21_2Fin.measurable_reduce p.r).comp (N25_2.measurable_restrictField (hO 0).le)
  have h3 := N27_3K8.exists_same (P := gffLaw dWin m) (Λ := wpField p.r) (F := fun g => reduceField p.r (restrictField O g)) hF.aemeasurable
    (R := fun f => f.part O) ((N21_2Fin.measurable_reduce p.r).comp ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))) h2 h1
  filter_upwards [h3] with φ ⟨x, x1, x2⟩
  obtain ⟨k, hk⟩ := N25_2Pin.reduce_eq_iff.1 x2
  have h4 := x1 k
  have h5 : restrictField O (shift x.rep (k * p.r)) = restrictField O φ := by
    rw [N29_12Fin.restrict_shift le_top, hk]
  rwa [h5] at h4

end IGBlueprint.Lib.N72_0Fin.Vis
