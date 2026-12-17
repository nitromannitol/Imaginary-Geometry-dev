import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N6_2Core
import IGBlueprint.Lib.N6_2Parts
import IGBlueprint.Lib.BesselHit
import IGBlueprint.Lib.N2_6
import IGBlueprint.Lib.N2_6Core

/-!
# Node 6.2: assembly and transfer to the stage law

* `ae_life_pos`: for a ready word the lifetime is positive almost surely (the maximality clause
  `threshold_of_eq_zero` of the integrated path, against `¬ ThresholdCondition` at the seed).
* `ae_eta_zero`: the trace starts at `0`.
* `ae_noReturn_before`: no return of the trace to `0` before the lifetime (node 2.8,
  `IGBlueprint.n2_8`, used as its theorem: the trace is injective before the lifetime).
* `noReturn_of_after`: `N6_2Core.NoReturn` from the remaining case at or after the lifetime.
* `contactOnRay_of_swallows`: `N6_2Core.ContactOnRay` from a swallowing of a ray point at each
  contact (node 2.8: a swallowing is a new record on the ray).
* `earlyContact_of_runs`: `N6_2Core.EarlyContact` from contacts at arbitrarily small times on every
  run (the rational-time description `BesselHit.zeroBeforeQ` of a zero of the gap, and `life > 0`).
* `n6_2_of_runs`: the conclusion of node 6.2 from these three inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_2Assembly

open IGBlueprint

attribute [local instance] IGBlueprint.Lib.PathMeasurable.sph_borel

variable {k : ℝ} {w : Word}

/-! ## Life, start, and no return before the lifetime -/

theorem ae_life_pos (hk : ordinary k) (hw : w.ready) : ∀ᵐ a ∂stageLaw k w, 0 < a.life := by
  refine N6_2Parts.ae_stageLaw_of (N6_2Parts.stageLaw_exists hk hw) (S := {a : Stage | 0 < a.life})
    (measurableSet_lt measurable_const PathMeasurable.measurable_life) fun e X hR => ?_
  obtain ⟨-, ⟨F, B, hP, hE⟩, -⟩ := hR
  filter_upwards [hE.2.2.2.2] with ω hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hp
  exact pos_iff_ne_zero.2 fun hz => hw.2 (h0 hz)

theorem ae_eta_zero (hk : ordinary k) (hw : w.ready) : ∀ᵐ a ∂stageLaw k w, a.η 0 = 0 :=
  N6_2Parts.ae_stageLaw_of (N6_2Parts.stageLaw_exists hk hw) (S := {a : Stage | a.η 0 = 0})
    (PathMeasurable.measurable_eta_at 0 (measurableSet_singleton 0)) fun _ _ hR =>
      hR.2.2.mono fun _ h => h.2.1.1

/-- **No return before the lifetime** (node 2.8: the trace is injective before the lifetime). -/
theorem ae_noReturn_before (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, ∀ v : ℝ≥0, 0 < v → (v : ℝ≥0∞) < a.life → a.η v ≠ 0 := by
  filter_upwards [N2_8Four.n2_8_of_transfer k w hk hw (N2_8Transfer.simpleTransfer hk hw),
    ae_life_pos hk hw, ae_eta_zero hk hw] with a hs hl h0 v hv hvl he
  have h0l : ((0 : ℝ≥0) : ℝ≥0∞) < a.life := by simpa using hl
  have := hs.1 (show (v : ℝ≥0∞) < a.life from hvl) h0l (he.trans h0.symm)
  exact hv.ne' this

/-- `NoReturn` from the case at or after the lifetime. -/
theorem noReturn_of_after (hk : ordinary k) (hw : w.ready)
    (hafter : ∀ᵐ a ∂stageLaw k w, ∀ v : ℝ≥0, a.life ≤ (v : ℝ≥0∞) → 0 < v → a.η v ≠ 0) :
    N6_2Core.NoReturn k w := by
  filter_upwards [ae_noReturn_before hk hw, hafter] with a h1 h2 v hv
  rcases lt_or_ge (v : ℝ≥0∞) a.life with h | h
  · exact h1 v hv h
  · exact h2 v h hv

/-! ## Contact geometry from node 2.8 -/

/-- `ContactOnRay` from a swallowing of a ray point at each contact (node 2.8: a swallowing of a
point of the ray is a new record on that ray). -/
theorem contactOnRay_of_swallows (hk : ordinary k) (hw : w.ready) (s : Side)
    (hsw : ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → a.V s 0 t = a.W t →
      ∃ x ∈ s.ray, a.toDrive.swallows x t) :
    N6_2Core.ContactOnRay k w s := by
  filter_upwards [N2_8Four.n2_8_of_transfer k w hk hw (N2_8Transfer.simpleTransfer hk hw), hsw]
    with a hs h t ht htl hc
  obtain ⟨x, hx, hxs⟩ := h t ht htl hc
  obtain ⟨hrec, -⟩ := hs.2.2 s x hx t hxs
  exact ⟨hrec.1, hrec.2.1⟩

/-! ## Early contacts: transfer from the runs to the stage law -/

/-- The absolute gap between the innermost force process of side `s` and the driver. -/
def gapZ (s : Side) : Stage → ℝ≥0 → ℝ := fun a t => |a.V s 0 t - a.W t|

theorem measurable_gapZ (s : Side) (t : ℝ≥0) : Measurable fun a : Stage => gapZ s a t := by
  have hD : Measurable fun a : Stage => a.toDrive := measurable_fst.comp N2_6.measurable_stageObs
  have hO := N2_6.measurable_driveObs.comp hD
  have hW : Measurable fun a : Stage => a.W t := (measurable_pi_apply t).comp (measurable_fst.comp hO)
  have hV : Measurable fun a : Stage => a.V s 0 t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp
      ((measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp hO))))
  exact (hV.sub hW).abs

/-- Zeros of the gap in every interval `(0, 1/(j+1))`, through rational times. -/
def EarlySet (s : Side) : Set Stage :=
  ⋂ j : ℕ, BesselHit.zeroBeforeQ (gapZ s) (1 / ((j : ℝ) + 1))

theorem measurableSet_earlySet (s : Side) : MeasurableSet (EarlySet s) :=
  MeasurableSet.iInter fun _ => BesselHit.measurableSet_zeroBeforeQ (measurable_gapZ s) _

/-- **Transfer of early contacts.** If on every run the innermost force process of side `s` meets
the driver at arbitrarily small positive times, then `N6_2Core.EarlyContact` holds (the contact
times are then also before the positive lifetime). -/
theorem earlyContact_of_runs (hk : ordinary k) (hw : w.ready) (s : Side)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
        (X ω).V s 0 t = (X ω).W t) :
    N6_2Core.EarlyContact k w s := by
  have hS : ∀ᵐ a ∂stageLaw k w, a ∈ EarlySet s :=
    N6_2Parts.ae_stageLaw_of (N6_2Parts.stageLaw_exists hk hw) (measurableSet_earlySet s)
      fun e X hR => by
        filter_upwards [h e X hR, hR.2.2] with ω hω hfr
        refine mem_iInter.2 fun j => BesselHit.mem_zeroBeforeQ_of
          (continuous_abs.comp ((hfr.1.2.1 s 0).sub hfr.1.1)) ?_
        obtain ⟨t, ht, htδ, hc⟩ := hω (1 / ((j : ℝ) + 1)) (by positivity)
        refine ⟨t, ht, htδ, ?_⟩
        show |(X ω).V s 0 t - (X ω).W t| = 0
        rw [hc, sub_self, abs_zero]
  filter_upwards [hS, N2_6.ae_good (N2_6.isStageLaw_stageLaw hk.1 hw.1), ae_life_pos hk hw]
    with a ha hg hl δ hδ
  have hcont : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := by
    classical
    exact of_decide_eq_true hg.1
  have hc : Continuous (gapZ s a) := continuous_abs.comp ((hcont.2 s 0).sub hcont.1)
  have hz : ∀ j : ℕ, a ∈ BesselHit.zeroBefore (gapZ s) (1 / ((j : ℝ) + 1)) := fun j =>
    BesselHit.mem_zeroBefore_of (by positivity) hc (fun t => abs_nonneg _) (mem_iInter.1 ha j)
  have hfin : ∀ j : ℕ, (1 / ((j : ℝ) + 1) < δ) →
      (∀ t : ℝ≥0, (t : ℝ) < 1 / ((j : ℝ) + 1) → (t : ℝ≥0∞) < a.life) →
      ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ (t : ℝ≥0∞) < a.life ∧ a.V s 0 t = a.W t := by
    intro j hjδ hjl
    obtain ⟨t, ht, htj, hzt⟩ := hz j
    have h0 : a.V s 0 t - a.W t = 0 := abs_eq_zero.1 hzt
    exact ⟨t, ht, htj.trans hjδ, hjl t htj, sub_eq_zero.1 h0⟩
  by_cases hlt : a.life = ⊤
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    exact hfin j hj fun t _ => by rw [hlt]; exact ENNReal.coe_lt_top
  · have hL : 0 < a.life.toReal := ENNReal.toReal_pos hl.ne' hlt
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hδ hL)
    refine hfin j (hj.trans_le (min_le_left _ _)) fun t ht => ?_
    rw [← ENNReal.coe_toNNReal hlt, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      ENNReal.coe_toNNReal_eq_toReal]
    exact ht.trans (hj.trans_le (min_le_right _ _))

/-! ## Assembly -/

/-- **Node 6.2 from three inputs**: no return at or after the lifetime, a swallowing of a ray point
at each contact, and contacts at arbitrarily small times on every run. -/
theorem n6_2_of_runs (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (hafter : ∀ᵐ a ∂stageLaw k w, ∀ v : ℝ≥0, a.life ≤ (v : ℝ≥0∞) → 0 < v → a.η v ≠ 0)
    (hsw : ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → a.V s 0 t = a.W t →
      ∃ x ∈ s.ray, a.toDrive.swallows x t)
    (hrun : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
        (X ω).V s 0 t = (X ω).W t) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  N6_2Core.n6_2_of_contact k w s hk hw (noReturn_of_after hk hw hafter)
    (earlyContact_of_runs hk hw s hrun) (contactOnRay_of_swallows hk hw s hsw)

end IGBlueprint.Lib.N6_2Assembly
