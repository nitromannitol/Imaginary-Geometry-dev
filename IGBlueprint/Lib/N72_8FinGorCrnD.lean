import IGBlueprint.Lib.N72_8FinGorLkA

/-!
# Node 72.8, `GoCorner`: the extension of a map which is given only near a real point

`ext_loc`: `exists_ext` for a map `ξ` which is given on a half disc at `y` only, conformal there, continuous up to the line and real on it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (wall_core plate_id)

/-- A map of the plane on the sphere. -/
def lft (ξ : ℂ → ℂ) : SphereMap := fun q => pt (ξ (value q))

theorem lft_coord (ξ : ℂ → ℂ) : localCoord (lft ξ) = ξ := rfl

variable {ξ : ℂ → ℂ} {α : ℂ → ℝ} {y r : ℝ}

/-- **The extension exists.** -/
theorem ext_loc (hr : 0 < r) (hd : DifferentiableOn ℂ ξ (ball (y : ℂ) r ∩ H)) (hi : InjOn ξ (ball (y : ℂ) r ∩ H)) (hm : MapsTo ξ (ball (y : ℂ) r ∩ H) H)
    (ha : Lift (ball (y : ℂ) r ∩ H) ξ α) (hc : ∀ w ∈ ball (y : ℂ) r, 0 ≤ w.im → ContinuousWithinAt ξ {z | 0 ≤ z.im} w)
    (hre : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) r → (ξ x).im = 0) : ∃ ρ φ n, ρ ≤ r ∧ Ext (lft ξ) α y ρ φ n := by
  have him : ∀ z : ℂ, ((y : ℂ) + z).im = z.im := fun z => by simp
  have hbl : ∀ {z : ℂ} {s : ℝ}, z ∈ ball ((0 : ℝ) : ℂ) s ↔ (y : ℂ) + z ∈ ball (y : ℂ) s := fun {z s} => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, Complex.ofReal_zero, sub_zero]
  have hup : ∀ z ∈ halfDisk r, (y : ℂ) + z ∈ ball (y : ℂ) r ∩ H := fun z hz => by
    rw [half_eq] at hz
    refine ⟨hbl.1 hz.1, ?_⟩
    show (0 : ℝ) < ((y : ℂ) + z).im
    rw [him]; exact hz.2
  have hxr : ∀ x ∈ Ioo (-r) r, ((x : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := fun x hx => by
    rw [N59_2Fin.ofReal_mem_ball, sub_zero, abs_lt]; exact hx
  obtain ⟨G, δ, n, hδ, hδr, hG, hGl, hGd, hGF, key⟩ := wall_core (Ξ := fun z => ξ (y + z)) (α := fun z => α (y + z)) plate_id hr
    (fun z hz => (hc _ (hbl.1 (by rw [base_ball] at hz; exact hz.1)) (by rw [him]; exact hz.1)).comp (by fun_prop) fun w hw => by show 0 ≤ ((y : ℂ) + w).im; rw [him]; exact hw.1)
    (hd.comp (by fun_prop) hup) (fun z hz w hw e => add_left_cancel (hi (hup z hz) (hup w hw) e))
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hm (hup z hz), rfl⟩)
    (fun x hx => by
      rintro ⟨z, hz, e⟩
      have h1 : 0 < z.im := hz
      have h2 := hre (y + x) (by push_cast; exact hbl.1 (hxr x hx))
      rw [show z = ξ ((y : ℂ) + (x : ℝ)) from e, ← Complex.ofReal_add, h2] at h1; exact lt_irrefl _ h1)
    ⟨ha.1.comp (by fun_prop) hup, fun z hz => by
      have e : deriv (fun z => ξ (y + z)) z = deriv (ξ) (y + z) := deriv_comp_const_add (ξ) (y : ℂ) z
      rw [e]; exact ha.2 _ (hup z hz)⟩
  obtain ⟨Ψ, s, ρ', hs, hsδ, gg⟩ := N59_2Fin.exists_germ hδ hG hGl hGd
  have hsh : ∀ {w : ℂ}, w ∈ ball (y : ℂ) s → w - y ∈ ball ((0 : ℝ) : ℂ) s := fun {w} hw => hbl.2 (by rwa [add_sub_cancel])
  have hsd : ball ((0 : ℝ) : ℂ) s ⊆ ball ((0 : ℝ) : ℂ) δ := ball_subset_ball hsδ
  have hdf : DifferentiableOn ℂ (fun w => G (w - y)) (ball (y : ℂ) s) := hG.diff.comp (by fun_prop) fun z hz => hsd (hsh hz)
  have himm : ∀ z : ℂ, (z - y).im = z.im := fun z => by simp
  have heq : ∀ w ∈ ball (y : ℂ) s, 0 ≤ w.im → G (w - y) = ξ w := fun w hw h => by
    have := hGF _ (show w - y ∈ base δ by rw [base_ball]; exact ⟨hsd (hsh hw), by show 0 ≤ (w - y).im; rw [himm]; exact h⟩)
    rw [show G (w - y) = ξ (y + (w - y)) from this, add_sub_cancel]
  have hhd : ∀ w ∈ ball (y : ℂ) s, w ∈ H → w - y ∈ halfDisk δ := fun w hw h => by
    rw [half_eq]; exact ⟨hsd (hsh hw), by show (0 : ℝ) < (w - y).im; rw [himm]; exact h⟩
  have hrl : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) s → (G ((x : ℂ) - y)).im = 0 := fun x hx => by
    rw [← Complex.ofReal_sub]; exact hG.real _ (by rw [Complex.ofReal_sub]; exact hsd (hsh hx))
  have hbi : ∀ x ∈ Ioo (y - s) (y + s), ((x : ℝ) : ℂ) ∈ ball (y : ℂ) s := fun x hx => by
    rw [N59_2Fin.ofReal_mem_ball, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hdG : ∀ w ∈ ball (y : ℂ) s, HasDerivAt (fun w => G (w - y)) (deriv G (w - y)) w := fun w hw =>
    HasDerivAt.comp_sub_const w (y : ℂ) (hG.diff.differentiableAt (isOpen_ball.mem_nhds (hsd (hsh hw)))).hasDerivAt
  refine ⟨s, fun w => G (w - y), n, hsδ.trans hδr, hs, hdf, fun z hz w hw e => sub_left_injective (gg.injG (hsh hz) (hsh hw) e), symm_of hs hdf hrl,
    fun w hw h => ?_, ?_, heq, ⟨ha.1.mono (inter_subset_inter_left _ (ball_subset_ball (hsδ.trans hδr))), fun z hz => ?_⟩, fun x hx => ?_⟩
  · rw [heq w hw (le_of_lt h)]; exact hm ⟨ball_subset_ball (hsδ.trans hδr) hw, h⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => ?_) fun x hx => ?_
    · exact (Complex.continuous_re.continuousAt.comp ((hdG x (hbi x hx)).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    · rw [interior_Ioo] at hx
      rw [((hdG x (hbi x hx)).real_of_complex).deriv]
      exact hGd _ (hsd (hsh (hbi x hx)))
  · have h1 : (fun w => G (w - y)) =ᶠ[𝓝 z] ξ := by
      filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hz] with w hw using heq w hw.1 (le_of_lt hw.2)
    rw [h1.deriv_eq]; exact ha.2 z ⟨ball_subset_ball (hsδ.trans hδr) hz.1, hz.2⟩
  · have h1 : ContinuousAt (fun w : ℂ => Complex.arg (deriv G (w - y)) + n * (2 * π)) (x : ℂ) := by
      refine ContinuousAt.add ?_ continuousAt_const
      exact ContinuousAt.comp (g := fun z => Complex.arg (deriv G z)) (f := fun w : ℂ => w - y)
        ((N59_2Fin.continuousOn_arg_deriv hG hGd).continuousAt (isOpen_ball.mem_nhds (hsd (hsh hx)))) (by fun_prop)
    have h2 : Complex.arg (deriv G ((x : ℂ) - y)) = 0 := by
      rw [← Complex.ofReal_sub]; exact N59_2Fin.arg_deriv_real hG hGd _ (by rw [Complex.ofReal_sub]; exact hsd (hsh hx))
    have h3 := h1.tendsto
    rw [h2, zero_add] at h3
    refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)] with w hw hw'
    have := key _ (hhd w hw' hw)
    rw [add_sub_cancel] at this
    rw [this]; ring

end IGBlueprint.Lib.N72_8Fin
