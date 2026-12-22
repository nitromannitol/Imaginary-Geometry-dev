import IGBlueprint.Lib.N23_1FinStop

/-! Node 23.1. The whole-plane, chordal and radial parts are proved outright.
The compact-exit part follows from the existence part of node 22.1 and one
fact which the statement of node 22.1 does not contain: the path of the
proper-domain coupling, stopped at a compact exit, is absolutely continuous
with respect to the whole-plane path stopped at the same exit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint

/-- **Everything in node 23.1 except its compact-exit part**, with no open input. -/
theorem n23_1_without_exits (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip :=
  ⟨ae_ordinary_rayLaw hp hq,N23_1.chordal_clause hp hq,fun _ _ hg _ hy hyw =>
    N23_1.ae_radial_circle_polar ⟨hp.1,hq⟩ hp.2 hg hy hyw⟩

/-- A stopped ray which is geometric up to its exit has a continuous path. -/
theorem continuous_path_of_stopped {e : PlaneRay} {V : Window} (hs : e.stoppedAt V)
    (hg : e.geometricTo (e.exitTime V)) : Continuous e.η := by
  have h : e.η = e.η ∘ min (e.exitTime V) := congrArg PlaneRay.η hs.2.2.symm
  rw [h]
  exact hg.2.2.1.comp_continuous (continuous_const.min continuous_id) fun t => mem_Iic.2 (min_le_left _ _)

/-- **The exit part for any coupling in the proper domain** whose stopped
path is absolutely continuous with respect to the stopped whole-plane path. -/
theorem ae_ordinary_of_prescription {p : Seed} (hp : p.good) (hq : p.q < 4) {U V : Window} {m : ℂ → ℝ}
    (hV : exitWindow V U) {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hac : J.map (fun x => x.1.η) ≪ p.rayLaw.map fun e => (e.exitRay V).η) :
    ∀ᵐ x ∂J, x.1.ordinaryTo (x.1.exitTime V) := by
  have hm : Measurable fun x : ExitPair U => x.1.η :=
    (measurable_pi_iff.2 N24_5.measurable_rayη).comp measurable_fst
  exact ae_ordinary_of_absolutelyContinuous hp hq hV.1 hm.aemeasurable
    (hJ.2.1.mono fun x hx => continuous_path_of_stopped hx.1 hx.2.1.1) hac

/-- **Node 23.1 from node 22.1 and the absolute continuity of the stopped
path.** The first hypothesis is the frozen statement of node 22.1. The
second is not part of any frozen statement; it is the positive exit tilt
found inside the proof of node 22.1. -/
theorem n23_1_of_ac
    (h22 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
      (∀ V, exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
      (∃ V, Exhausts U V) ∧
      (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
      (PlaneGraph p → ProperGraph p U m))
    (hac : ∀ (p : Seed) (U V : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m → exitWindow V U →
      (exitJoint p m V U).map (fun x => x.1.η) ≪ p.rayLaw.map fun e => (e.exitRay V).η) :
    ∀ p : Seed, p.good → p.q < 4 →
      (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
      (∀ U V m, properData U m → exitWindow V U →
        ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
      (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
        let L := chordal p.q (.one s x p.ρ)
        (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
        ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
      ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
        ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip := by
  intro p hp hq
  obtain ⟨h1,h3,h4⟩ := n23_1_without_exits p hp hq
  refine ⟨h1,fun U V m hU hV => ?_,h3,h4⟩
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec ((h22 p U m hp hU).1 V hV).1.exists
  exact ae_ordinary_of_prescription hp hq hV hJ (hac p U V m hp hq hU hV)

end IGBlueprint.Lib.N23_1Fin
