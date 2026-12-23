import IGBlueprint.Lib.N37_4FinTipOwF
import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N28_2P3Joint

/-!
# Node 37.4: the choice of the branches, and what depends on the past

`rdAt_of_one`: the reading in a chart does not depend on the branches of the logarithm and of the angle.
`Fit.past`: whether an index fits is known at its time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib

variable {p : Seed} {N : Nest} {χ Λ Λ' : ℂ → ℂ} {α α' : ℂ → ℝ} {U : Window}

theorem Brs.re_eq (h : Brs χ Λ α) (h' : Brs χ Λ' α') {z : ℂ} (hz : z ∈ H) : (Λ' z).re = (Λ z).re := by
  have h1 := congrArg norm ((h.exp z hz).trans (h'.exp z hz).symm)
  rw [Complex.norm_exp, Complex.norm_exp] at h1
  exact (Real.exp_injective h1).symm

/-- Two choices of the branches change the field by a constant. -/
theorem Brs.diff (h : Brs χ Λ α) (h' : Brs χ Λ' α') : ∃ κ : ℝ, ∀ z ∈ H, brn p Λ' α' z = brn p Λ α z + κ := by
  have hc : IsPreconnected H := N27_1Fin.convex_H.isPreconnected
  have hne : (H : Set ℂ).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const hc hne h'.lift.1 h.lift.1 h'.lift.2 h.lift.2
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const (f := fun z => (Λ' z).im) (g := fun z => (Λ z).im) (B := χ) hc hne
    (Complex.continuous_im.comp_continuousOn h'.log.continuousOn) (Complex.continuous_im.comp_continuousOn h.log.continuousOn)
    (fun z hz => N27_1Fin.argOf_im (h'.exp z hz)) fun z hz => N27_1Fin.argOf_im (h.exp z hz)
  refine ⟨-p.A * (fullTurn * m) - p.σ * (fullTurn * n), fun z hz => ?_⟩
  unfold brn
  rw [hn z hz, h.re_eq h' hz, show (Λ' z).im = (Λ z).im + fullTurn * m from hm z hz]
  ring

theorem Brs.cont (h : Brs χ Λ α) : ContinuousOn (brn p Λ α) H :=
  ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h.log.continuousOn)).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h.log.continuousOn))).sub (continuousOn_const.mul h.lift.1)

/-- **The field does not depend on the branches.** -/
theorem fldIn_eq (hN : N.valid) (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) (hm : MapsTo χ H (points U)) (h : Brs χ Λ α) (h' : Brs χ Λ' α')
    {k : Fld U} (hV : fldIn p N χ Λ α k ∈ Vn p.q N.middle.inside) : fldIn p N χ Λ' α' k = fldIn p N χ Λ α k := by
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨κ, hκ⟩ := h.diff (p := p) h'
  unfold fldIn at hV ⊢
  rw [← pin_shift' (rim_cap hN.2.1) hV κ]
  congr 1
  rw [← N28_2P3.pullAdd_const (hd.mono hM) (hi.mono hM) (hm.mono_left hM) (h.cont.mono hM) κ k]
  exact N4_6FieldRead.pullAdd_congr_on k (fun z _ => rfl) fun z hz => hκ z (hM hz)

theorem rdAt_of_one (hN : N.valid) (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) (hm : MapsTo χ H (points U)) (h : Brs χ Λ α) {k : Fld U} {c : Curve}
    (hV : fldIn p N χ Λ α k ∈ Vn p.q N.middle.inside) (hc : rdr p.q N (fldIn p N χ Λ α k) = c) : RdAt p N χ k c := fun Λ' α' h' => by
  rw [fldIn_eq hN hd hi hm h h' hV]
  exact ⟨hV, hc⟩

/-! ### The past -/

variable {i : Chx} {ρ : ℝ} {e e' : PlaneRay} {V : Set ℂ}

theorem Chx.o_past (h : e.absolute i.s = e'.absolute i.s) : i.o ρ e = i.o ρ e' := N28_2P3.opn_past h _ _ _

theorem trace_past {s : ℝ} (h : e.absolute s = e'.absolute s) : e.trace s = e'.trace s := N27_3Fin.trace_of_past h

theorem Chx.χ_past (h : e.absolute i.s = e'.absolute i.s) : i.χ ρ e = i.χ ρ e' := funext fun z => by
  unfold Chx.χ; rw [Chx.o_past h, trace_past h]

theorem Fit.past (h : e.absolute i.s = e'.absolute i.s) (hf : Fit ρ e V i) : Fit ρ e' V i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  rw [Chx.o_past h] at h1 h2 h3
  rw [Chx.χ_past h] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem absolute_abs (e : PlaneRay) (s : ℝ) : (e.absolute s).absolute s = e.absolute s := N28_2P3.absolute_twice e s

/-- The chart has its values off the past. -/
theorem Fit.χ_ext (hi : i.Ok) (hf : Fit ρ e V i) (hK : N24_3Fin.Hull (e.trace i.s)) {z : ℂ} (hz : z ∈ H) : i.χ ρ e z ∈ N24_3Fin.ext (e.trace i.s) :=
  hK.F_mem (N27_3Fin.f_punc Fit.z_pos (hf.g_hp hi hz))

/-- The chart has no zero. -/
theorem Fit.χ_ne (hi : i.Ok) (hf : Fit ρ e V i) (hK : N24_3Fin.Hull (e.trace i.s)) {z : ℂ} (hz : z ∈ H) : i.χ ρ e z ≠ 0 := fun h0 =>
  N24_3Fin.Hull.ext_disjoint (hf.χ_ext hi hK hz) (h0 ▸ hK.zero)

end IGBlueprint.Lib.N37_4Fin
