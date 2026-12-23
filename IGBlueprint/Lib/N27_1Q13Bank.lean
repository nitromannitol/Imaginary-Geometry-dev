import IGBlueprint.Lib.N27_1Q13Side
import IGBlueprint.Lib.N27_1Q13Map

/-!
# Node 27.1, piece Q13: the integer of a visit read in the bank chart

`bank_turn`: at a real point `x` of the bank chart the receiver has an integer `m` after the time `T x`, and the
lifts of the divided differences between the points of the half disc and `x` read the same integer, with one
turn more on the right side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q13

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Flattening (halfArg)
open IGBlueprint.Lib.N27_1Fin (Bank shd)

section Clock

variable {d : Side} {e : PlaneRay} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {q s r : ℝ} {φ : ℂ → ℂ} {A : ℂ → ℂ → ℝ}
  {T : ℝ → ℝ} {x y : ℝ}

theorem T_lt (hB : Bank d e F L q s r φ A T) (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) :
    T x < T y ↔ y ∈ after d x := by
  have h := hB.mono
  cases d
  · exact StrictMonoOn.lt_iff_lt h hx hy
  · exact StrictAntiOn.lt_iff_gt h hx hy

/-- The arc of the bank is a neighbourhood of each of its times. -/
theorem T_nhds (hB : Bank d e F L q s r φ A T) (hx : x ∈ Ioo (-r) r) : T '' Ioo (-r) r ∈ 𝓝 (T x) := by
  have h1 : (x - r) / 2 ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have h2 : (x + r) / 2 ∈ Ioo (-r) r := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have l1 : (x - r) / 2 < x := by linarith [hx.1]
  have l2 : x < (x + r) / 2 := by linarith [hx.2]
  have hsub : uIcc ((x - r) / 2) ((x + r) / 2) ⊆ Ioo (-r) r := ordConnected_Ioo.uIcc_subset h1 h2
  refine mem_of_superset ?_ ((intermediate_value_uIcc (hB.tcont.mono hsub)).trans (image_mono hsub))
  have h3 := T_lt hB h1 hx
  have h4 := T_lt hB hx h2
  have h5 := T_lt hB hx h1
  have h6 := T_lt hB h2 hx
  cases d
  · rw [uIcc_of_le ((h3.2 l1).trans (h4.2 l2)).le]
    exact Icc_mem_nhds (h3.2 l1) (h4.2 l2)
  · rw [uIcc_of_ge ((h6.2 l2).trans (h5.2 l1)).le]
    exact Icc_mem_nhds (h6.2 l2) (h5.2 l1)

end Clock

variable {d : Side} {e : PlaneRay} {f : Flattening} {z : ℂ} {q s r : ℝ} {φ : ℂ → ℂ} {A : ℂ → ℂ → ℝ}
  {T : ℝ → ℝ} {x : ℝ}

/-- **The integer of a visit in the bank chart.** -/
theorem bank_turn (hf : PairLift univ f.F f.L)
    (hB : Bank d e ((Homeomorph.addRight z).trans f.F) (fun a b => f.L (a + z) (b + z)) q s r φ A T)
    (hx : x ∈ Ioo (-r) r) :
    ∃ m : ℤ, (∀ᶠ u in 𝓝[>] (T x), logSecants univ e.tipLog (T x) u + expTurn (e.tipLog (T x)) (e.tipLog u) +
        f.L (e.η (T x) + z) (e.η u + z) = fullTurn * m) ∧
      ∀ w ∈ halfDisk r, A w x + f.L (φ w + z) (φ x + z) + ((x : ℂ) - w).arg +
        ((d.select (0 : ℤ) 1 : ℤ) : ℝ) * fullTurn =
          halfArg d (-(f.F (φ w + z) - f.F (φ x + z))) + fullTurn * m := by
  have hxs : (x : ℂ) ∈ shd r := ofReal_mem_shd hx
  have hφ : ∀ w ∈ shd r, w ≠ x → φ x + z ≠ φ w + z := fun w hw hne he =>
    hne (hB.inj hw hxs (add_right_cancel he).symm)
  have hreal : ∀ y ∈ Ioo (-r) r, (f.F (φ y + z)).im = 0 := hB.real
  have hinc : ∀ y ∈ Ioo (-r) r, y ∈ after d x → (f.F (φ x + z)).re < (f.F (φ y + z)).re := fun y hy hyx => by
    have h1 := hB.incr ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((T_lt hB hx hy).2 hyx)
    rw [(hB.time x hx).2, (hB.time y hy).2]
    exact h1
  obtain ⟨m, h1, h2⟩ := side_turn (d := d) (S := fun w => f.F (φ w + z))
    (Θ := fun w => A x w + f.L (φ x + z) (φ w + z)) hx
    (f.F.continuous.comp_continuousOn (hB.cont.add continuousOn_const))
    (by
      refine ContinuousOn.add ?_ ?_
      · exact hB.acont.comp (f := fun w : ℂ => ((x : ℂ), w)) (by fun_prop)
          fun w hw => ⟨hxs, hw.1, fun h => absurd h.symm hw.2⟩
      · exact hf.1.comp (f := fun w : ℂ => (φ x + z, φ w + z))
          (continuousOn_const.prodMk ((hB.cont.mono sdiff_subset).add continuousOn_const))
          fun w hw => ⟨trivial, trivial, hφ w hw.1 hw.2⟩)
    (fun w hw hne => by
      have e1 := hφ w hw hne
      have h1 := N27_2.arg_mul (hB.aarg x hxs w hw hne.symm) (hf.2 _ trivial _ trivial e1).1
      have e2 : φ w + z - (φ x + z) ≠ 0 := sub_ne_zero.2 e1.symm
      have e3 : φ w - φ x ≠ 0 := by rwa [add_sub_add_right_eq_sub] at e2
      have e4 : (φ w - φ x) / (w - x) * ((f.F (φ w + z) - f.F (φ x + z)) / (φ w + z - (φ x + z))) =
          (f.F (φ w + z) - f.F (φ x + z)) / (w - x) := by
        rw [add_sub_add_right_eq_sub]
        have : w - x ≠ 0 := sub_ne_zero.2 hne
        field_simp
      rwa [e4] at h1)
    hreal hinc hB.side
  refine ⟨m, ?_, fun w hw => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (T_nhds hB hx), self_mem_nhdsWithin] with u hu hu'
    obtain ⟨y, hy, rfl⟩ := hu
    have h3 := h1 y hy ((T_lt hB hx hy).1 hu')
    rw [hB.arc x hx y hy hu', ← (hB.time x hx).2, ← (hB.time y hy).2]
    linarith
  · have h3 := h2 w hw
    have hwi : 0 < w.im := hw.1
    have hne : w ≠ x := fun he => by rw [he, Complex.ofReal_im] at hwi; exact lt_irrefl _ hwi
    have hw' := half_shd hw
    rw [hB.asymm w hw' x hxs, (hf.2 _ trivial _ trivial (hφ w hw' hne)).2.symm]
    exact h3

end IGBlueprint.Lib.N27_1Q13
