import IGBlueprint.Lib.N72_6FinCarInv

/-!
# Node 72.8, `LookStep`: the extension of the chart over the line

`Ext f a y ρ φ n`: near the real point `y` the chart `f` of a domain in the half-plane is the restriction of a real conformal map `φ`; the turn `a` has the limit
`2 π n` at each real point. `exists_ext`: it exists when the chart is real on the line near `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (wall_core plate_id)

variable {f : SphereMap} {a : ℂ → ℝ} {y ρ : ℝ} {φ : ℂ → ℂ} {n : ℤ}

/-- **The chart near the real point `y`.** -/
structure Ext (f : SphereMap) (a : ℂ → ℝ) (y ρ : ℝ) (φ : ℂ → ℂ) (n : ℤ) : Prop where
  pos : 0 < ρ
  diff : DifferentiableOn ℂ φ (ball (y : ℂ) ρ)
  inj : InjOn φ (ball (y : ℂ) ρ)
  cj : ∀ w ∈ ball (y : ℂ) ρ, φ (conj w) = conj (φ w)
  up : ∀ w ∈ ball (y : ℂ) ρ, w ∈ H → φ w ∈ H
  mono : StrictMonoOn (fun w : ℝ => (φ w).re) (Ioo (y - ρ) (y + ρ))
  eq : ∀ w ∈ ball (y : ℂ) ρ, 0 ≤ w.im → φ w = localCoord f w
  lift : Lift (ball (y : ℂ) ρ ∩ H) φ a
  lim : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) ρ → Tendsto a (𝓝[H] (x : ℂ)) (𝓝 (n * (2 * π)))

theorem Ext.small (h : Ext f a y ρ φ n) {ρ' : ℝ} (h0 : 0 < ρ') (h1 : ρ' ≤ ρ) : Ext f a y ρ' φ n := by
  have hs : ball (y : ℂ) ρ' ⊆ ball (y : ℂ) ρ := ball_subset_ball h1
  exact ⟨h0, h.diff.mono hs, h.inj.mono hs, fun w hw => h.cj w (hs hw), fun w hw => h.up w (hs hw), h.mono.mono (Ioo_subset_Ioo (by linarith) (by linarith)),
    fun w hw => h.eq w (hs hw), ⟨h.lift.1.mono (inter_subset_inter_left _ hs), fun z hz => h.lift.2 z ⟨hs hz.1, hz.2⟩⟩, fun x hx => h.lim x (hs hx)⟩

theorem conj_ball {w : ℂ} (hw : w ∈ ball (y : ℂ) ρ) : conj w ∈ ball (y : ℂ) ρ := by
  rw [mem_ball, dist_eq_norm] at hw ⊢
  rwa [show conj w - (y : ℂ) = conj (w - y) by simp, Complex.norm_conj]

/-- A map which is real on the line is symmetric. -/
theorem symm_of {g : ℂ → ℂ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ g (ball (y : ℂ) ρ)) (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) ρ → (g x).im = 0) :
    ∀ w ∈ ball (y : ℂ) ρ, g (conj w) = conj (g w) := by
  have h1 : DifferentiableOn ℂ (fun w => conj (g (conj w))) (ball (y : ℂ) ρ) := fun w hw => by
    have h := (hd.differentiableAt (isOpen_ball.mem_nhds (conj_ball hw))).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have h2 : ∃ᶠ z in 𝓝[≠] (y : ℂ), g z = conj (g (conj z)) := by
    have t : Tendsto (fun s : ℝ => ((y + s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => ((y + s : ℝ) : ℂ) := by fun_prop
        have := this.tendsto 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs h
        have h1 : y + s = y := Complex.ofReal_injective h
        have h2 : (0 : ℝ) < s := hs
        linarith
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [(t.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds (y : ℂ) hρ)] with s hs
    rw [Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.2 (hr _ hs)).symm
  have h3 := (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (h1.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hρ) h2
  intro w hw
  have h4 := h3 (conj_ball hw)
  rw [h4]; simp

/-- **The extension exists.** -/
theorem exists_ext (hd : DifferentiableOn ℂ (localCoord f) H) (hi : InjOn (localCoord f) H) (hm : MapsTo (localCoord f) H H) (ha : Lift H (localCoord f) a)
    {r : ℝ} (hr : 0 < r) (hc : ∀ w ∈ ball (y : ℂ) r, 0 ≤ w.im → ContinuousWithinAt (localCoord f) {z | 0 ≤ z.im} w)
    (hre : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) r → (localCoord f x).im = 0) : ∃ ρ φ n, ρ ≤ r ∧ Ext f a y ρ φ n := by
  have him : ∀ z : ℂ, ((y : ℂ) + z).im = z.im := fun z => by simp
  have hup : ∀ z ∈ halfDisk r, (y : ℂ) + z ∈ H := fun z hz => by
    show (0 : ℝ) < ((y : ℂ) + z).im
    rw [him]; exact hz.1
  have hbl : ∀ {z : ℂ} {s : ℝ}, z ∈ ball ((0 : ℝ) : ℂ) s ↔ (y : ℂ) + z ∈ ball (y : ℂ) s := fun {z s} => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, Complex.ofReal_zero, sub_zero]
  have hxr : ∀ x ∈ Ioo (-r) r, ((x : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := fun x hx => by
    rw [N59_2Fin.ofReal_mem_ball, sub_zero, abs_lt]; exact hx
  obtain ⟨G, δ, n, hδ, hδr, hG, hGl, hGd, hGF, key⟩ := wall_core (Ξ := fun z => localCoord f (y + z)) (α := fun z => a (y + z)) plate_id hr
    (fun z hz => (hc _ (hbl.1 (by rw [base_ball] at hz; exact hz.1)) (by rw [him]; exact hz.1)).comp (by fun_prop) fun w hw => by show 0 ≤ ((y : ℂ) + w).im; rw [him]; exact hw.1)
    (hd.comp (by fun_prop) hup) (fun z hz w hw e => add_left_cancel (hi (hup z hz) (hup w hw) e))
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hm (hup z hz), rfl⟩)
    (fun x hx => by
      rintro ⟨z, hz, e⟩
      have h1 : 0 < z.im := hz
      have h2 := hre (y + x) (by push_cast; exact hbl.1 (hxr x hx))
      rw [show z = localCoord f ((y : ℂ) + (x : ℝ)) from e, ← Complex.ofReal_add, h2] at h1; exact lt_irrefl _ h1)
    ⟨ha.1.comp (by fun_prop) hup, fun z hz => by
      have e : deriv (fun z => localCoord f (y + z)) z = deriv (localCoord f) (y + z) := deriv_comp_const_add (localCoord f) (y : ℂ) z
      rw [e]; exact ha.2 _ (hup z hz)⟩
  obtain ⟨Ψ, s, ρ', hs, hsδ, gg⟩ := N59_2Fin.exists_germ hδ hG hGl hGd
  have hsh : ∀ {w : ℂ}, w ∈ ball (y : ℂ) s → w - y ∈ ball ((0 : ℝ) : ℂ) s := fun {w} hw => hbl.2 (by rwa [add_sub_cancel])
  have hsd : ball ((0 : ℝ) : ℂ) s ⊆ ball ((0 : ℝ) : ℂ) δ := ball_subset_ball hsδ
  have hdf : DifferentiableOn ℂ (fun w => G (w - y)) (ball (y : ℂ) s) := hG.diff.comp (by fun_prop) fun z hz => hsd (hsh hz)
  have himm : ∀ z : ℂ, (z - y).im = z.im := fun z => by simp
  have heq : ∀ w ∈ ball (y : ℂ) s, 0 ≤ w.im → G (w - y) = localCoord f w := fun w hw h => by
    have := hGF _ (show w - y ∈ base δ by rw [base_ball]; exact ⟨hsd (hsh hw), by show 0 ≤ (w - y).im; rw [himm]; exact h⟩)
    rw [show G (w - y) = localCoord f (y + (w - y)) from this, add_sub_cancel]
  have hhd : ∀ w ∈ ball (y : ℂ) s, w ∈ H → w - y ∈ halfDisk δ := fun w hw h => by
    rw [half_eq]; exact ⟨hsd (hsh hw), by show (0 : ℝ) < (w - y).im; rw [himm]; exact h⟩
  have hrl : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) s → (G ((x : ℂ) - y)).im = 0 := fun x hx => by
    rw [← Complex.ofReal_sub]; exact hG.real _ (by rw [Complex.ofReal_sub]; exact hsd (hsh hx))
  have hbi : ∀ x ∈ Ioo (y - s) (y + s), ((x : ℝ) : ℂ) ∈ ball (y : ℂ) s := fun x hx => by
    rw [N59_2Fin.ofReal_mem_ball, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hdG : ∀ w ∈ ball (y : ℂ) s, HasDerivAt (fun w => G (w - y)) (deriv G (w - y)) w := fun w hw =>
    HasDerivAt.comp_sub_const w (y : ℂ) (hG.diff.differentiableAt (isOpen_ball.mem_nhds (hsd (hsh hw)))).hasDerivAt
  refine ⟨s, fun w => G (w - y), n, hsδ.trans hδr, hs, hdf, fun z hz w hw e => sub_left_injective (gg.injG (hsh hz) (hsh hw) e), symm_of hs hdf hrl,
    fun w hw h => ?_, ?_, heq, ⟨ha.1.mono inter_subset_right, fun z hz => ?_⟩, fun x hx => ?_⟩
  · rw [heq w hw (le_of_lt h)]; exact hm h
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => ?_) fun x hx => ?_
    · exact (Complex.continuous_re.continuousAt.comp ((hdG x (hbi x hx)).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    · rw [interior_Ioo] at hx
      rw [((hdG x (hbi x hx)).real_of_complex).deriv]
      exact hGd _ (hsd (hsh (hbi x hx)))
  · have h1 : (fun w => G (w - y)) =ᶠ[𝓝 z] localCoord f := by
      filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hz] with w hw using heq w hw.1 (le_of_lt hw.2)
    rw [h1.deriv_eq]; exact ha.2 z hz.2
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
