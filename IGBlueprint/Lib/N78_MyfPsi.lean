import IGBlueprint.Lib.N78_MueCmp
import IGBlueprint.Lib.N78_MhdMis

/-!
# Node 78.1, `HeldSideStep`: a chart of half disks which is real on the real segment

`up_mono`: it increases on the segment. `up_onto`: its values fill a half neighbourhood of the image of 0.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint
open IGBlueprint.Lib.N27_6Fin (mem_clHalf clHalf_sub)

/-- A chart of the half disk of radius `r` into `H`, continuous up to the edge and real on the segment. -/
structure Up (r : ℝ) (ψ : ℂ → ℂ) : Prop where
  pos : 0 < r
  cont : ContinuousOn ψ (closure (halfDisk r))
  diff : DifferentiableOn ℂ ψ (halfDisk r)
  inj : InjOn ψ (halfDisk r)
  maps : MapsTo ψ (halfDisk r) H
  real : ∀ x ∈ Icc (-r) r, (ψ (x : ℝ)).im = 0

variable {r : ℝ} {ψ : ℂ → ℂ}

namespace Up
variable (h : Up r ψ)
include h

theorem at_real {x : ℝ} (hx : x ∈ Icc (-r) r) : ψ (x : ℝ) = ((ψ (x : ℝ)).re : ℂ) :=
  Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact h.real x hx)

theorem conformal : InteractingSLE.R16.IsRealBoundaryConformal ψ 0 r := by
  have e : H ∩ ball ((0 : ℝ) : ℂ) r = halfDisk r := by rw [Complex.ofReal_zero]; rfl
  refine ⟨e ▸ h.diff, h.cont.mono fun z hz => mem_clHalf hz.1 (by simpa using hz.2), fun z hz h1 => ?_, e ▸ h.maps, e ▸ h.inj⟩
  have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1)
  have h3 : ‖z‖ < r := by simpa using hz
  rw [h2]; exact h.real z.re (abs_le.1 ((Complex.abs_re_le_norm z).trans h3.le))

omit h in
theorem refl_up {z : ℂ} (hz : 0 ≤ z.im) : QuantumZipper.CA.schwarzReflect ψ z = ψ z := by
  unfold QuantumZipper.CA.schwarzReflect; exact ite_eq_left hz

/-- **It increases on the segment.** -/
theorem mono : StrictMonoOn (fun x : ℝ => (ψ (x : ℝ)).re) (Ioo (-r) r) := by
  have hc := h.conformal
  have mb : ∀ {x : ℝ}, x ∈ Ioo (-r) r → (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := fun {x} hx => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, sub_zero]; exact abs_lt.2 hx
  have hd : ∀ x ∈ Ioo (-r) r, HasDerivAt (fun x : ℝ => (ψ (x : ℝ)).re) (deriv (QuantumZipper.CA.schwarzReflect ψ) (x : ℂ)).re x := fun x hx => by
    have h1 := (hc.differentiableOn_schwarzReflect.differentiableAt (isOpen_ball.mem_nhds (mb hx))).hasDerivAt
    refine h1.real_of_complex.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show (ψ (y : ℂ)).re = (QuantumZipper.CA.schwarzReflect ψ (y : ℂ)).re
    rw [refl_up (by simp)]
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]; exact (hc.deriv_schwarzReflect_pos (mb hx)).2

/-- **It fills a half neighbourhood of the image of 0.** -/
theorem onto : ∀ᶠ w in 𝓝 (ψ 0), (0 < w.im → ∃ z ∈ halfDisk r, ψ z = w) ∧ (w.im = 0 → ∃ x ∈ Ioo (-r) r, ψ ((x : ℝ) : ℂ) = w) := by
  have hc := h.conformal
  set G := QuantumZipper.CA.schwarzReflect ψ with hG
  have hb0 : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := mem_ball_self h.pos
  have hst : HasStrictDerivAt G (deriv G ((0 : ℝ) : ℂ)) ((0 : ℝ) : ℂ) :=
    (hc.differentiableOn_schwarzReflect.analyticAt (isOpen_ball.mem_nhds hb0)).hasStrictDerivAt
  have hd0 : deriv G ((0 : ℝ) : ℂ) ≠ 0 := fun e => by
    have := (hc.deriv_schwarzReflect_pos (y := 0) hb0).2
    rw [← hG, e] at this; simp at this
  have hm := hst.map_nhds_eq hd0
  have e0 : G ((0 : ℝ) : ℂ) = ψ 0 := by rw [hG, refl_up (by simp), Complex.ofReal_zero]
  have h1 : G '' ball ((0 : ℝ) : ℂ) r ∈ 𝓝 (ψ 0) := by
    rw [← e0, ← hm]; exact image_mem_map (isOpen_ball.mem_nhds hb0)
  filter_upwards [h1] with w hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hz' : ‖z‖ < r := by simpa using hz
  have up : 0 < z.im → 0 < (G z).im := fun hi => by
    rw [hG, refl_up hi.le]; exact h.maps ⟨hi, by simpa using hz'⟩
  have low : z.im < 0 → (G z).im < 0 := fun hi => by
    have e1 : G z = (starRingEnd ℂ) (ψ ((starRingEnd ℂ) z)) := by
      rw [hG]; unfold QuantumZipper.CA.schwarzReflect; exact ite_eq_right (not_le.2 hi)
    have h2 : (starRingEnd ℂ) z ∈ halfDisk r := ⟨by show 0 < ((starRingEnd ℂ) z).im; rw [Complex.conj_im]; linarith, by
      rw [mem_ball_zero_iff, Complex.norm_conj]; exact hz'⟩
    have h3 : 0 < (ψ ((starRingEnd ℂ) z)).im := h.maps h2
    rw [e1, Complex.conj_im]; linarith
  have zer : z.im = 0 → (G z).im = 0 ∧ ∃ x ∈ Ioo (-r) r, ψ ((x : ℝ) : ℂ) = G z := fun hi => by
    have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hi)
    have h3 : z.re ∈ Ioo (-r) r := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz')
    have h4 : G z = ψ ((z.re : ℝ) : ℂ) := by rw [← h2]; exact refl_up hi.ge
    exact ⟨by rw [h4]; exact h.real _ (Ioo_subset_Icc_self h3), z.re, h3, h4.symm⟩
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have := low hi
    exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
  · exact ⟨fun h => absurd h (zer hi).1.not_gt, fun _ => (zer hi).2⟩
  · exact ⟨fun _ => ⟨z, ⟨hi, by simpa using hz'⟩, (refl_up hi.le).symm⟩, fun h => absurd h (up hi).ne'⟩

theorem tends : Tendsto ψ (𝓝[H] (0 : ℂ)) (𝓝[H] (ψ 0)) := by
  have h0 : (0 : ℂ) ∈ closure (halfDisk r) := mem_clHalf (by simp) (by simpa using h.pos)
  have hn : halfDisk r ∈ 𝓝[H] (0 : ℂ) := by
    have : ball (0 : ℂ) r ∈ 𝓝[H] (0 : ℂ) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ h.pos)
    filter_upwards [this, self_mem_nhdsWithin] with z h1 h2 using ⟨h2, h1⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hn] with z hz using h.maps hz⟩
  refine (h.cont 0 h0).tendsto.mono_left ?_
  exact nhdsWithin_le_iff.2 (mem_of_superset hn subset_closure)

end Up

end IGBlueprint.Lib.N78_Myf
