import IGBlueprint.Lib.N11_4ShaWal
import IGBlueprint.Lib.N11_4SsaPth
import IGBlueprint.Lib.N12_1FinCur

/-! # Node 11.4, the rule of a walk: the points of the flank and the times of the flank as a curve

`fh Φ y`: the flank as a path from the first end to the far end. `par`: the point `fp r` of the flank is the one at the time `g r`, with `g` strictly
increasing from `[0, ∞)` onto `[0, 1)`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before turn_zero oth)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap}

/-- The flank from the first end to the far end. -/
def fh (Φ : Strand A) (y : Curve) : ℝ → Sph := if Φ.i then (alongRay Φ.s).run else fun u => y.run (1 - u)

theorem fh_up (hi : Φ.i = true) (y : Curve) : fh Φ y = (alongRay Φ.s).run := by unfold fh; rw [ite_eq_left hi]
theorem fh_down (hi : Φ.i = false) (y : Curve) : fh Φ y = fun u => y.run (1 - u) := by unfold fh; rw [hi]; rfl

theorem ray_half (s : Side) : halfChord (alongRay s) := by
  exact ⟨(N7_3Fin.last_alongRay s).walk.start, (N7_3Fin.last_alongRay s).fin, (N7_3Fin.last_alongRay s).walk.sub⟩

/-- The flank is a simple curve from the first end to the far end. -/
structure Flk (Φ : Strand A) (y : Curve) (H : ℝ → Sph) : Prop where
  cont : ContinuousOn H I
  inj : InjOn H I
  zero : H 0 = tip Φ.a
  one : H 1 = tip Φ.b
  img : H '' I = wal Φ y

theorem flk (hy : Before Φ y) : Flk Φ y (fh Φ y) := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · have h := ray_half Φ.s
    rw [fh_up hi]
    refine ⟨N11_3Fin.run_cont _, N7_3Fin.alongRay_simple _, ?_, ?_, ?_⟩
    · unfold Strand.a; rw [hi]; exact h.1
    · unfold Strand.b; rw [hi]; exact h.2.1
    · unfold wal; rw [N11_4Sdo.flk_up hi]; rfl
  · obtain ⟨hs, h, -⟩ := hy hi
    rw [fh_down hi]
    refine ⟨N11_4Sdj.flip_cont (N11_3Fin.run_cont _), N11_4Sdj.flip_inj hs, ?_, ?_, ?_⟩
    · unfold Strand.a; rw [hi, sub_zero]; exact h.2.1
    · unfold Strand.b; rw [hi, sub_self]; exact h.1
    · unfold wal; rw [N11_4Sdo.flk_down hi]
      ext q
      exact ⟨fun ⟨u, hu, e⟩ => ⟨1 - u, N11_4Rdn.flip_mem hu, e⟩, fun ⟨u, hu, e⟩ => ⟨1 - u, N11_4Rdn.flip_mem hu, by
        show y.run (1 - (1 - u)) = q; rw [sub_sub_cancel]; exact e⟩⟩

/-- **The points of the flank in the order of the flank.** -/
theorem par (hy : Before Φ y) (hx : Middle x) (B : BedOf Φ x y w φ) : ∃ g : ℝ → ℝ, StrictMonoOn g (Ici 0) ∧
    (∀ r, 0 ≤ r → g r ∈ Ico (0 : ℝ) 1 ∧ fh Φ y (g r) = fp (sd Φ) φ r) ∧ ∀ u ∈ Ico (0 : ℝ) 1, ∃ r, 0 ≤ r ∧ g r = u := by
  obtain ⟨cr, hs, h0, h1, hw⟩ := flk hy
  have L := lane_of hx B
  have ic := N11_4Sdj.inv_cont cr hs
  have mem : ∀ r, 0 ≤ r → fp (sd Φ) φ r ∈ fh Φ y '' I := fun r hr => by
    have := wal_mem hx B hr; rwa [← hw] at this
  set g : ℝ → ℝ := fun r => Function.invFunOn (fh Φ y) I (fp (sd Φ) φ r) with hg
  have gI : ∀ r, 0 ≤ r → g r ∈ I := fun r hr => Function.invFunOn_mem (mem r hr)
  have ge : ∀ r, 0 ≤ r → fh Φ y (g r) = fp (sd Φ) φ r := fun r hr => Function.invFunOn_eq (mem r hr)
  have cf := N11_4Sha.fp_cont hx B
  have cg : ContinuousOn g (Ici 0) := ic.comp cf.continuousOn fun r hr => mem r hr
  have fi : ∀ r r', fp (sd Φ) φ r = fp (sd Φ) φ r' → r = r' := fun r r' e =>
    mul_left_cancel₀ (N7_3Fin.sign_ne (sd Φ)) (N7_3Fin.realPt_inj (L.inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) e))
  have gi : InjOn g (Ici 0) := fun r hr r' hr' e => fi _ _ (by rw [← ge r hr, ← ge r' hr', e])
  have f0 : fp (sd Φ) φ 0 = tip Φ.a := by
    unfold fp; rw [mul_zero, N7_3Fin.realPt_zero, L.base]; exact turn_zero _
  have g0 : g 0 = 0 := hs (gI 0 le_rfl) ⟨le_rfl, zero_le_one⟩ (by rw [ge 0 le_rfl, f0, h0])
  have sm : StrictMonoOn g (Ici 0) := fun r hr r' hr' hlt => by
    have hr0 : (0 : ℝ) ≤ r := hr
    have := ContinuousOn.strictMonoOn_of_injOn_Icc (a := (0:ℝ)) (b := r') hr' (by rw [g0]; exact (gI _ hr').1) (cg.mono Icc_subset_Ici_self)
      (gi.mono Icc_subset_Ici_self)
    exact this ⟨hr0, hlt.le⟩ ⟨hr', le_rfl⟩ hlt
  have g1 : ∀ r, 0 ≤ r → g r < 1 := fun r hr => by
    have h2 : (0:ℝ) ≤ r + 1 := by linarith
    exact (sm hr h2 (by linarith)).trans_le (gI _ h2).2
  have lim : Tendsto g atTop (𝓝 1) := by
    have h2 : Tendsto (fun r : ℝ => fp (sd Φ) φ r) atTop (𝓝 (tip Φ.b)) := by
      have h3 := (L.chart.2 pole N17_2Chart.pole_mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨N12_1Fin.real_far (sd Φ), Eventually.of_forall fun r => N7_3Fin.realPt_mem _⟩)
      rwa [L.goal, turn_zero] at h3
    have hb : tip Φ.b ∈ fh Φ y '' I := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
    have h3 := (ic _ hb).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, (eventually_ge_atTop 0).mono fun r hr => mem r hr⟩)
    have h4 : Function.invFunOn (fh Φ y) I (tip Φ.b) = 1 :=
      hs (Function.invFunOn_mem hb) ⟨zero_le_one, le_rfl⟩ ((Function.invFunOn_eq hb).trans h1.symm)
    rwa [h4] at h3
  refine ⟨g, sm, fun r hr => ⟨⟨(gI r hr).1, g1 r hr⟩, ge r hr⟩, fun u hu => ?_⟩
  obtain ⟨R, hR, hR'⟩ := ((lim.eventually (lt_mem_nhds hu.2)).and (eventually_ge_atTop 0)).exists
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hR' (cg.mono Icc_subset_Ici_self) ⟨by rw [g0]; exact hu.1, hR.le⟩
  exact ⟨r, hr.1, e⟩

end IGBlueprint.Lib.N11_4Shg
