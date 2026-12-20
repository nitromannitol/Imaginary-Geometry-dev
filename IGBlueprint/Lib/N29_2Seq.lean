import IGBlueprint.Lib.N24_5E
import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N24_5H
import IGBlueprint.RayFamilies

/-!
# The stopped sequence of a plane ray is Borel on rays with continuous coordinates

On the measurable set `Good` of rays with continuous `U`, `X`, `η`:

* `measurableSet_hits`: "the path meets the closed set `K` during `[a, b]`" is measurable
  (a countable dense set of times and the compactness of `[a, b]`);
* `measurable_exitTime`: the exit time of every window is measurable;
* `measurable_exitRay`: the ray stopped at the exit time is measurable (the coordinates are
  continuous in time and measurable in the ray, hence jointly measurable);
* `measurable_sequence`: the stopped sequence is measurable;
* `aemeasurable_sequence`: under any law carried by `Good`, in particular the ray law of a good
  seed, the stopped sequence is almost surely measurable.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology

namespace IGBlueprint.Lib.N29_2Seq

open IGBlueprint IGBlueprint.Lib.N24_5

/-- **The stopped sequence is measurable on `Good`.** -/
theorem measurable_sequence : Measurable fun e : Good => e.1.sequence :=
  measurable_pi_iff.2 fun i => measurable_exitRay (exhauster ⊤ i)

open scoped Classical in
/-- **Under any law carried by `Good` the stopped sequence is almost surely measurable.** -/
theorem aemeasurable_sequence {μ : Measure PlaneRay} (h : ∀ᵐ e ∂μ, e ∈ Good) :
    AEMeasurable (fun e : PlaneRay => e.sequence) μ := by
  set g : PlaneRay → Ray := fun e => if e ∈ Good then e.sequence else default
  have hg : Measurable g := by
    refine measurable_of_restrict_of_restrict_compl measurableSet_good ?_ ?_
    · have : Good.domRestrict g = fun e : Good => e.1.sequence := by
        funext e; simp only [domRestrict_apply, g, if_pos e.2]
      rw [this]; exact measurable_sequence
    · have : (Goodᶜ).domRestrict g = fun _ => default := by
        funext e; simp only [domRestrict_apply, g, if_neg e.2]
      rw [this]; exact measurable_const
  exact ⟨g, hg, h.mono fun e he => by simp only [g, if_pos he]⟩

theorem measurableSet_contUη :
    MeasurableSet {e : PlaneRay | Continuous e.U ∧ Continuous e.η} := by
  classical
  have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_obs)))
  have e : {e : PlaneRay | Continuous e.U ∧ Continuous e.η} =
      (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) ⁻¹' {true} := by
    ext a; simp
  rw [e]
  exact h1 (measurableSet_singleton true)

/-- **Rays of the ray law of a good seed have continuous coordinates**: `U` and `η` from the
canonical rays of the entrance law (21.2), `X` from the hypothesis. -/
theorem ae_good (p : Seed) (hp : p.good) (hX : ∀ᵐ e ∂p.rayLaw, Continuous e.X) :
    ∀ᵐ e ∂p.rayLaw, e ∈ Good := by
  have hc : ∀ᵐ e ∂p.rayLaw, Continuous e.U ∧ Continuous e.η := by
    rw [← map_fst_entrance hp, ae_map_iff measurable_fst.aemeasurable measurableSet_contUη]
    filter_upwards [(isEntrance hp).2.2.1] with y hy
    have hg : y.1.generated := fun T => (hy.2 T).1
    exact ⟨continuous_U_of_generated hg, continuous_η_of_generated hg⟩
  filter_upwards [hc, hX] with e he hx
  exact ⟨he.1, he.2, hx⟩

end IGBlueprint.Lib.N29_2Seq
