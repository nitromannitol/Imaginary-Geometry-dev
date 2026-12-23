import IGBlueprint.Lib.N63_6FinDefs
import IGBlueprint.Lib.N62_4SymmetricDisk

/-!
# Node 63.6: symmetric charts of the disk

`Sym.conjT`, `Sym.conjL`: a chart and its logarithm commute with conjugation. `Sym.real`, `Sym.mono`: on the diameter the chart is
real and strictly increasing, and the logarithm is real.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib

variable {L θ : ℂ → ℂ}

theorem conj_ball {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : conj z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hz

theorem real_ball {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : (x:ℂ) ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx

theorem Sym.conjT (S : Sym L θ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : θ (conj z) = conj (θ z) := by
  have h1 := Complex.hasSum_taylorSeries_on_ball (c := (0:ℂ)) (r := 1) S.thol hz
  have h2 := Complex.hasSum_taylorSeries_on_ball (c := (0:ℂ)) (r := 1) S.thol (conj_ball hz)
  have h3 := h1.map (starRingEnd ℂ).toAddMonoidHom continuous_conj
  refine h2.unique (h3.congr_fun ?_)
  intro n
  have h4 : conj (iteratedDeriv n θ 0) = iteratedDeriv n θ 0 := conj_eq_iff_im.2 (S.treal n)
  show _ = conj _
  simp [h4]

theorem Sym.deriv_at (S : Sym L θ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : HasDerivAt L (exp (θ z)) z := by
  rw [S.texp z hz]
  exact (S.hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

theorem Sym.conjL (S : Sym L θ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : L (conj z) = conj (L z) := by
  have hd : ∀ w ∈ ball (0:ℂ) 1, HasDerivAt (conj ∘ L ∘ conj) (exp (θ w)) w := fun w hw => by
    have h := (S.deriv_at (conj_ball hw)).conj_conj
    rwa [conj_conj, S.conjT hw, ← exp_conj, conj_conj] at h
  have h := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected S.hol
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (S.deriv_at hw).deriv.trans (hd w hw).deriv.symm) (mem_ball_self one_pos) (by simp [S.zero])
  have h2 := h (conj_ball hz)
  simpa using h2

theorem Sym.realT (S : Sym L θ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : (θ x).im = 0 := by
  have h := S.conjT (real_ball hx)
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.1 h.symm

theorem Sym.real (S : Sym L θ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : L x = ((L x).re : ℂ) := by
  have h := S.conjL (real_ball hx)
  rw [conj_ofReal] at h
  exact Complex.ext rfl (by simp [conj_eq_iff_im.1 h.symm])

theorem Sym.mono (S : Sym L θ) : StrictMonoOn (fun x : ℝ => (L x).re) (Ioo (-1) 1) := by
  have hD : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (fun x : ℝ => (L x).re) (exp (θ x)).re x := fun x hx =>
    (S.deriv_at (real_ball hx)).real_of_complex
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hD x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  have hx' := interior_subset hx
  rw [(hD x hx').deriv]
  have he : θ x = ((θ x).re : ℂ) := Complex.ext rfl (by simp [S.realT hx'])
  rw [he, ← ofReal_exp, ofReal_re]
  exact Real.exp_pos _

theorem Sym.zero_re (S : Sym L θ) : (L ((0:ℝ):ℂ)).re = 0 := by simp [S.zero]

theorem Sym.up (S : Sym L θ) {u : ℂ} (hu : u ∈ ball (0:ℂ) 1) (h0 : 0 ≤ u.im) : 0 ≤ (L u).im := by
  rcases h0.eq_or_lt with h | h
  · have e : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
    have hx : u.re ∈ Ioo (-1:ℝ) 1 := abs_lt.1 ((abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hu))
    rw [e, S.real hx]; simp
  · exact le_of_lt (S.maps ⟨h, hu⟩)

end IGBlueprint.Lib.N63_6Fin
