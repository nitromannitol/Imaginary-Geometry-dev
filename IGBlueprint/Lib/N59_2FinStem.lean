import IGBlueprint.Lib.N59_2FinCurve
import IGBlueprint.Lib.N59_2FinCovB
import IGBlueprint.Lib.N59_2FinTransfer
import IGBlueprint.Lib.N59_2FinFar
import IGBlueprint.Lib.N74_1Full

/-!
# Node 59.2: stems in the open half-plane and their deck translates

`Stem A`: a simple curve from `0`, otherwise in the open half-plane. Then the exterior is the
complement of the trace, the tip is exposed and has a fresh chart, and the deck translates are stems.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.HalfPlaneSep

theorem LocalRead.congr {F F' : ℂ → ℂ} {L L' : ℂ → ℝ} {q ε χ : ℝ} {h : HField} {b : Side → ℝ}
    (hB : LocalRead F L q ε χ h b) (hF : ∀ z ∈ ball (q : ℂ) ε ∩ H, F' z = F z)
    (hL : ∀ z ∈ ball (q : ℂ) ε ∩ H, L' z = L z) : LocalRead F' L' q ε χ h b := by
  have h1 := transfer_aux hB (germ_id q (ε + 1)) (ε := ε) (by linarith) (by linarith)
    (fun z hz => hz) 0 (F' := F') (L' := L') (fun z hz => hF z hz)
    (fun z hz => by rw [deriv_id, hL z hz]; simp)
  simpa using h1

theorem start_im {A : Curve} (h : A.start = pt 0) : (value A.start).im = 0 := by
  rw [h, value_pt]; simp

variable {A : Curve}

/-- The readings of `RealReadings` in terms of `LocalRead`. -/
theorem readsAtTip_iff (h : A.trace ⊆ closure half \ {pole}) (h0 : (value A.start).im = 0) {k : ℝ}
    {P : SphereMap} {α : ℂ → ℝ} {hh : HField} {b : Side → ℝ} :
    A.readsAtTip k P α hh b ↔ A.freshChart A.driver ∧ ∃ ε > 0,
      LocalRead (fun z => localCoord P (hf A z)) (fun z => α (hf A z) + A.hydroArg z) A.driver ε
        (chi k) hh b := by
  have hy := hydroAt_of h h0
  have e : ∀ z ∈ H, localCoord (P ∘ A.hydroChart) z = localCoord P (hf A z) := fun z hz => by
    show value (P (A.hydroChart (pt z))) = value (P (pt (hf A z)))
    rw [hydroChart_pt hy (H_sub hz)]
  constructor
  · rintro ⟨h1, ε, hε, h2⟩
    refine ⟨h1, ε, hε, ?_⟩
    have h3 : LocalRead (localCoord (P ∘ A.hydroChart)) (fun z => α (hf A z) + A.hydroArg z) A.driver ε
      (chi k) hh b := h2
    exact h3.congr (fun z hz => (e z hz.2).symm) fun _ _ => rfl
  · rintro ⟨h1, ε, hε, h2⟩
    refine ⟨h1, ε, hε, ?_⟩
    have h3 : LocalRead (localCoord (P ∘ A.hydroChart)) (fun z => α (hf A z) + A.hydroArg z) A.driver ε
      (chi k) hh b := h2.congr (fun z hz => e z hz.2) fun _ _ => rfl
    exact h3

theorem exposed_of_simple (hs : A.Simple) (h : A.trace ⊆ closure half \ {pole}) (hf : A.finish ∈ half) :
    A.exposedTip := by
  have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_uh
  have h11 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine ⟨h, hf, ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨ht, ht'⟩
      exact hs ht h11 ht'
    · intro ht
      rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨h11, rfl⟩
  · obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 (hho.preimage (continuous_run A)) 1 hf
    set t := max (1/2) (1 - η/2)
    have ht : t ∈ Ioo (0:ℝ) 1 := ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
    refine ⟨t, ht, N4_5B.simple_part hs ht.1.le ht.2 le_rfl, ?_, ?_⟩
    · rw [N15_1.trace_part A ht.1.le ht.2.le le_rfl]
      rintro _ ⟨r, hr, rfl⟩
      refine h1 ?_
      have h2 : 1 - η/2 ≤ r := (le_max_right _ _).trans hr.1
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.2]
    · rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', h2⟩
      have := hs ⟨hr'.1, hr'.2.trans ht.2.le⟩ ⟨ht.1.le.trans hr.1.le, hr.2⟩ h2
      linarith [hr.1, hr'.2]

/-- Large points are in the exterior. -/
theorem big_ext (h : A.trace ⊆ closure half \ {pole}) : Big (ext A) := by
  have hS := isCompact_slit h
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball (0:ℂ)
  refine ⟨max R 1, fun z hz hz' => ?_⟩
  exact mem_H_diff_fillH_of_le_norm hS.isClosed (R := max R 1) (by positivity)
    (hR.trans (ball_subset_ball (le_max_left _ _))) hz hz'

theorem ext_sub (h : A.trace ⊆ closure half \ {pole}) : ext A ⊆ H \ A.finiteTrace :=
  H_diff_fillH_subset_H_diff (isCompact_slit h).isClosed

structure Stem (A : Curve) : Prop where
  simple : A.Simple
  start : A.start = pt 0
  sub : ∀ x ∈ A.trace, x = pt 0 ∨ x ∈ half
  fin : A.finish ∈ half

theorem Stem.trace_sub (hA : Stem A) : A.trace ⊆ closure half \ {pole} := by
  intro x hx
  rcases hA.sub x hx with rfl | h
  · refine ⟨?_, fun h => OnePoint.coe_ne_infty _ h⟩
    exact pt_mem_closure (by simp)
  · refine ⟨subset_closure h, ?_⟩
    rintro rfl
    obtain ⟨w, -, hw⟩ := h
    exact OnePoint.coe_ne_infty _ hw

theorem Stem.start_im (hA : Stem A) : (value A.start).im = 0 := N59_2Fin.start_im hA.start

theorem Stem.exposed (hA : Stem A) : A.exposedTip := exposed_of_simple hA.simple hA.trace_sub hA.fin

theorem Stem.of {u : ℂ} (h : A.liftedStem u) (ho : A.openTrace ⊆ half) : Stem A := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨h1, h2, ?_, h3.2.1⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h4 | h4
  · rw [← h4]; exact Or.inl h2
  rcases ht.2.eq_or_lt with h5 | h5
  · rw [h5]; exact Or.inr h3.2.1
  · exact Or.inr (ho ⟨t, ⟨h4, h5⟩, rfl⟩)

theorem Stem.im_pos (hA : Stem A) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < (value (A.run t)).im := by
  have hm : A.run t ∈ A.trace := run_mem A ht.1.le ht.2
  rcases hA.sub _ hm with h | h
  · exact absurd (hA.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hA.start.symm)) ht.1.ne'
  · obtain ⟨w, hw, hw'⟩ := h
    rw [← hw']; exact hw

/-- **The exterior of a stem is the complement of its trace.** -/
theorem Stem.ext_eq (hA : Stem A) : ext A = H \ A.finiteTrace := by
  have h := hA.trace_sub
  have hS := isCompact_slit h
  refine (ext_sub h).antisymm ?_
  have hp := pole_notMem h
  have hI : value '' (A.run '' Icc 0 1) = A.finiteTrace := (preimage_pt hp).symm
  have hv : ∀ t ∈ Icc (0:ℝ) 1, pt (value (A.run t)) = A.run t := fun t ht =>
    pt_value (run_ne_pole h t)
  have hconn := InteractingSLE.YuanCharacterisation.isConnected_H_diff_image (T := 1)
    (ζ := fun t => value (A.run t)) one_pos
    (fun t ht => ((continuousAt_value' (run_ne_pole h t)).comp
      (continuous_run A).continuousAt).continuousWithinAt)
    (fun t ht t' ht' e => hA.simple ht ht' (by rw [← hv t ht, ← hv t' ht']; exact congrArg pt e))
    hA.start_im (fun t ht => hA.im_pos ht)
  rw [← image_image, hI] at hconn
  refine subset_H_diff_fillH_of_not_isBounded hS.isClosed hconn.isPreconnected ?_ Subset.rfl
  intro hb
  exact not_isBounded_H_diff_fillH hS.isClosed hS.isBounded (hb.subset (ext_sub h))

theorem Stem.tip_closure (hA : Stem A) : value A.finish ∈ closure (ext A) := by
  have h := hA.trace_sub
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hU : IsOpen (ball (value A.finish) ε ∩ H) := isOpen_ball.inter isOpen_uh
  have hs : pt '' (ball (value A.finish) ε ∩ H) ⊆ A.trace := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra hw'
    have : w ∈ ext A := by rw [hA.ext_eq]; exact ⟨hw.2, hw'⟩
    have := hcon w this
    have h1 := mem_ball'.1 hw.1
    linarith
  have h2 : pt '' (ball (value A.finish) ε ∩ H) ⊆ interior A.trace :=
    interior_maximal hs (OnePoint.isOpenEmbedding_coe.isOpenMap _ hU)
  rw [N74_1Full.interior_trace hA.simple] at h2
  exact h2 ⟨value A.finish, ⟨mem_ball_self hε, tip_mem hA.exposed⟩, rfl⟩

theorem driver_fresh {A : Curve} (h : ∃ x, A.freshChart x) : A.freshChart A.driver :=
  Classical.epsilon_spec h

theorem Stem.fresh (hA : Stem A) : A.freshChart A.driver :=
  driver_fresh (freshChart_of hA.exposed hA.start_im hA.tip_closure)

theorem Stem.chart (hA : Stem A) :
    Chart (ext A) (value A.finish) A.driver (hf A) (A.halfCut.g 1) A.hydroArg :=
  chart_of_curve hA.trace_sub hA.start_im hA.fresh

/-! ## Deck translates -/

theorem shift_inj (n : ℤ) : Function.Injective (coverShift n) :=
  Function.LeftInverse.injective (coverShift_neg n)

theorem shift_H (n : ℤ) {w : ℂ} (hw : 0 < w.im) : coverShift n (pt w) = pt (sh n w) :=
  shift_eq n (den_ne n hw)

theorem shift_neg' (n : ℤ) (x : Sph) : coverShift n (coverShift (-n) x) = x := by
  have := coverShift_neg (-n) x
  rwa [neg_neg] at this

theorem map_shift_trace (A : Curve) (n : ℤ) : (A.map (coverShift n)).trace = coverShift n '' A.trace :=
  N6_3Fin.map_trace_of (continuous_coverShift n) A

theorem map_shift_finish (A : Curve) (n : ℤ) :
    (A.map (coverShift n)).finish = coverShift n A.finish :=
  (map_facts' (isCompact_Icc.image (continuous_run A)) (c := A) Subset.rfl
    (continuous_coverShift n).continuousOn).2.1

theorem Stem.map (hA : Stem A) (n : ℤ) : Stem (A.map (coverShift n)) := by
  have hh : ∀ x ∈ half, coverShift n x ∈ half := by
    rintro _ ⟨w, hw, rfl⟩
    rw [shift_H n hw]
    exact ⟨_, sh_mem n hw, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact simple_map' (isCompact_Icc.image (continuous_run A)) hA.simple Subset.rfl
      (continuous_coverShift n).continuousOn (shift_inj n).injOn
  · rw [N6_3Fin.map_start_of (continuous_coverShift n), hA.start, coverShift_zero]
  · rw [map_shift_trace]
    rintro _ ⟨x, hx, rfl⟩
    rcases hA.sub x hx with rfl | h
    · exact Or.inl (coverShift_zero n)
    · exact Or.inr (hh x h)
  · rw [map_shift_finish]; exact hh _ hA.fin

end IGBlueprint.Lib.N59_2Fin
