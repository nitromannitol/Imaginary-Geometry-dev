import IGBlueprint.Lib.N39_4FinAff
import IGBlueprint.Lib.N39_4FinRay

/-!
# Node 39.4: the readings in another scale

`scl`: if the ray of `z` is read up to the time `T` in a window `cw s` of `U`, then in the coordinate `w = (v - x) / r` it is read up to
the time `T - log r`, and the trace is the image. The proof compares with the plane, where the rays have the symmetry.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N39_2Fin (fl2 pf)

variable {U : Window} {x z : ℂ} {r : ℝ} {F : WPField (sd 2).r → PlaneRay}

theorem pf_union {θ T : ℝ} {g : PlaneField} (hn : Nice (ray F θ z g)) :
    (pf F (fun _ => θ) T z g).union = insert z (ln F θ z g '' Iic T) :=
  (union_const _).trans (N39_2Fin.trace_front (hn.full.can.2 T).1 z)

/-- **The ray of the plane in another scale.** -/
theorem ln_scl (hF : PlaneVersion (sd 2) F) (θ : ℝ) (hr : 0 < r) : ∀ᵐ g ∂plaw (sd 2), ∀ t,
    aff x r (ln F θ ((z - x) / r) (trP x (Real.log r) g) t) = ln F θ z g (t + Real.log r) := by
  have hr' := N21_2.seed_r_pos (good fl2)
  have hp : MeasurePreserving (fun g : PlaneField => (nf (sd 2).r x 0 g).rep) (plaw (sd 2)) (plaw (sd 2)) :=
    ⟨(N21_2.measurable_rep hr').comp (measurable_nf _ _ _), law_rep_nf (good fl2) x 0⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (ln_dil fl2 hF θ (Real.log r) ((z - x) / r))] with g hg t
  have h1 := hg t
  rw [Real.exp_log hr] at h1
  unfold aff trP
  rw [h1, ln_move fl2]
  congr 1
  exact aff_inv hr z

theorem scl (hU : properMean U 0) (hr : 0 < r) (n : ℤ) (θ T : ℝ) (s : Finset (ℕ × ℕ))
    (hs : insideCompactly (cw s) U) : ∀ᵐ h ∂gffLaw U 0, ∀ Y, rdg θ T (cw s) z h = some Y →
      ∃ Y', rdg θ (T - Real.log r) (zoom x r (cw s)) ((z - x) / r) (pw U x r (n * (sd 2).r) h) = some Y' ∧
        Y'.union = (fun v => (v - x) / r) '' Y.union := by
  have hF := (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 fl2).2.1
  obtain ⟨F, hF⟩ := hF
  have hW : cw s ≤ U := fun w hw => hs.2 (subset_closure hw)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hne : (points (cw s)).Nonempty
  swap
  · refine .of_forall fun h Y hY => ?_
    have h1 := (obs_spec θ T).off z ⟨cw s, restrictField (cw s) h⟩ fun h => hne ⟨_, h⟩
    exact absurd (h1.symm.trans hY) (Option.some_ne_none _).symm
  have hp := trP_law x (Real.log r)
  have hQ : ∀ᵐ g ∂plaw (sd 2), ∀ Y, obs θ T (z, ⟨cw s, restrictField (cw s) g⟩) = some Y →
      ∃ Y', obs θ (T - Real.log r) ((z - x) / r, ⟨zoom x r (cw s), restrictField (zoom x r (cw s)) (trP x (Real.log r) g)⟩) = some Y' ∧
        Y'.union = (fun v => (v - x) / r) '' Y.union := by
    filter_upwards [(obs_spec θ T).plane F hF z (cw s), hp.quasiMeasurePreserving.ae ((obs_spec θ (T - Real.log r)).plane F hF ((z - x) / r) (zoom x r (cw s))),
      ln_scl (x := x) (z := z) hF θ hr, ae_ray fl2 hF θ z, hp.quasiMeasurePreserving.ae (ae_ray fl2 hF θ ((z - x) / r))] with g h1 h2 h3 h4 h5 Y hY
    rw [h1] at hY
    split_ifs at hY with h6
    have h7 := Option.some_injective _ hY
    subst h7
    have e : (pf F (fun _ => θ) (T - Real.log r) ((z - x) / r) (trP x (Real.log r) g)).union =
        (fun v => (v - x) / r) '' (pf F (fun _ => θ) T z g).union := by
      rw [pf_union h5, pf_union h4, image_insert_eq, image_image]
      congr 1
      ext w
      have key : ∀ t, ln F θ ((z - x) / r) (trP x (Real.log r) g) t = (ln F θ z g (t + Real.log r) - x) / r := fun t => by
        rw [← h3 t]; unfold aff; field_simp; ring
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t + Real.log r, by have : t ≤ T - Real.log r := ht; exact mem_Iic.2 (by linarith), (key t).symm⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t - Real.log r, by have : t ≤ T := ht; exact mem_Iic.2 (by linarith), ?_⟩
        rw [key, sub_add_cancel]
    refine ⟨_, h2.trans (ite_eq_left ?_), e⟩
    rw [e]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_zoom.2 (by rw [aff_inv hr]; exact h6 hv)
  filter_upwards [N29_12Fin.ae_seen fl2 hQ hU.1] with h h1 Y hY
  obtain ⟨g, hg, j, hj⟩ := h1 s hs hne
  have e1 : obs θ T (z, ⟨cw s, restrictField (cw s) h⟩) = obs θ T (z, ⟨cw s, restrictField (cw s) g⟩) :=
    (obs_spec θ T).mod z _ _ _ (N21_2Fin.reduce_eq_iff.2 ⟨j, hj⟩)
  obtain ⟨Y', h2, h3⟩ := hg Y (e1.symm.trans hY)
  refine ⟨Y', Eq.trans ?_ h2, h3⟩
  refine (obs_spec θ (T - Real.log r)).mod _ _ _ _ ?_
  obtain ⟨m, hm⟩ := trP_eq x (Real.log r) g (zoom x r (cw s))
  rw [hm, Real.exp_log hr, pull_restrict hr hW, reduce_shift_int, ← pw_res hr le_top, hj, pull_shift hr, reduce_shift_int, ← zero_add ((n : ℝ) * _),
    pull_const hr, reduce_shift_int]

end IGBlueprint.Lib.N39_4Fin
