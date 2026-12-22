import IGBlueprint.Lib.N27_1SimpleLink
import IGBlueprint.Lib.N4_5I

/-! Node 27.1 (board draft, igc-c2): **(e2) and (e3) from simple decoded geometries, a.s.**

Every stopped coordinate of a law with exit marginals has geometry up to its exit time
(`ExitPrescription`: admissibleTo at the exit, whose first half is geometricTo). So under the wall
law the regularity input of `SimpleLink.fresh_of_simple_geometry` is almost sure. Then freshness
at every live time, and with shrinking decoded trace differences landing, follow from simplicity
of all decoded geometries. That is a condition on the decoded prefix sequence alone, of the
kind the chordal side gives (Lib measurableSet_simple). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace SimpleLink

/-- Almost surely every stopped coordinate of a law with exit marginals has geometry up to its
exit time. -/
theorem ae_geometricTo_of_exitLaws {U : Window} {J : Measure (MaxPair U)} {p : Seed}
    {m : ℂ → ℝ} {V : ℕ → Window}
    (hlaw : ∀ i, HasLawOn J (fun x => (x.1 i, x.2)) (exitJoint p m (V i) U))
    (hspec : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U)) :
    ∀ᵐ x ∂J, ∀ i, (x.1 i).geometricTo ((x.1 i).exitTime (V i)) := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ z ∂exitJoint p m (V i) U, z.1.geometricTo (z.1.exitTime (V i)) := by
    filter_upwards [(hspec i).2.1] with z hz
    exact hz.2.1.1
  rw [← (hlaw i).2] at h
  exact ae_of_ae_map (hlaw i).1
    (p := fun z : ExitPair U => z.1.geometricTo (z.1.exitTime (V i))) h

/-- **(e2) under the wall law from simple decoded geometries alone.** -/
theorem ae_fresh_of_simple_geometry (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m), ∀ s : ℝ,
      Ray.live (around hWin Complex.I) y.1 s →
      (∀ i, (Ray.geometry hWin Complex.I y.1 i).Simple) →
      Ray.fresh hWin Complex.I y.1 s := by
  have hp := flow_good' hk
  have hU := properData_aroundI m
  have hex := exhausts_exhauster h22 hp hU
  obtain ⟨-, hcons, hlaw⟩ := maximal_spec h22 hp hU
  have hgeo := ae_geometricTo_of_exitLaws hlaw fun i => exitJoint_spec h22 hp hU (hex.1 i).1
  filter_upwards [hcons, hgeo] with y hc hg s hs hsimp
  obtain ⟨hmono, hstep⟩ := mono_step_of_consistent hex hc
  exact fresh_of_simple_geometry hmono hstep hs hg hsimp

/-- **(e2) + (e3) under the wall law.** Almost surely, if all decoded geometries are simple, then
at a live time `s` shrinking decoded trace differences around `w` give landing at `w`. -/
theorem ae_lands_of_simple_geometry (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m), ∀ (s : ℝ) (w : Sph),
      Ray.live (around hWin Complex.I) y.1 s →
      (∀ i, (Ray.geometry hWin Complex.I y.1 i).Simple) →
      (∀ ε > 0, ∃ i, s < Ray.endTime (around hWin Complex.I) y.1 i ∧ ∀ j,
        (Ray.geometry hWin Complex.I y.1 j).finiteTrace \
          (Ray.geometry hWin Complex.I y.1 i).finiteTrace ⊆ {q | sdist (pt q) w < ε}) →
      Ray.lands hWin Complex.I y.1 w := by
  filter_upwards [ae_fresh_of_simple_geometry h22 hk m, ae_lands_of_decoded h22 hk m]
    with y hf hl s w hs hsimp htr
  exact hl s w (hf s hs hsimp) htr

/-- The event that every decoded state curve is simple, on state sequences with a turn. -/
def allSimple : Set (ℕ → Curve × ℤ) := {ζ | ∀ n, (ζ n).1.Simple}

/-- `allSimple` is Borel: a countable intersection of coordinate preimages of the Borel set of
simple curves (Lib `N4_5I.measurableSet_simple`). -/
theorem measurableSet_allSimple : MeasurableSet allSimple := by
  have h : allSimple = ⋂ n, (fun ζ : ℕ → Curve × ℤ => (ζ n).1) ⁻¹' {c : Curve | c.Simple} := by
    ext ζ
    simp [allSimple]
  rw [h]
  refine MeasurableSet.iInter fun n => ?_
  have hf : Measurable fun ζ : ℕ → Curve × ℤ => (ζ n).1 :=
    measurable_fst.comp (measurable_pi_apply n)
  exact hf N4_5I.measurableSet_simple

/-- **(e2) on the state event.** If the curve coordinate of the ray-side state sequence is the
decoded geometry, then almost surely on `X ⁻¹' allSimple` the ray is fresh at every live time. -/
theorem ae_fresh_of_allSimple (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ)
    {X : MaxPair (around hWin Complex.I) → ℕ → Curve × ℤ}
    (hX : ∀ y n, (X y n).1 = Ray.geometry hWin Complex.I y.1 n) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m), X y ∈ allSimple →
      ∀ s : ℝ, Ray.live (around hWin Complex.I) y.1 s → Ray.fresh hWin Complex.I y.1 s := by
  filter_upwards [ae_fresh_of_simple_geometry h22 hk m] with y hf hB s hs
  refine hf s hs fun i => ?_
  rw [← hX y i]
  exact hB i

end SimpleLink

end IGBlueprint.Lib.N27_1
