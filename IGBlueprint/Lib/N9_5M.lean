import IGBlueprint.Lib.N9_5
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 9.5: measurability of the two path maps

`Mup h = graphPath k wUp (coordField hWin fromH a σ h)` and
`Mdown h = changeEnds (graphPath k wDown (coordField hWin (-fromH) a σ h))` of `S09Tilt`.

* `push_unique`: the pushed test of `PullAdd` is unique when `f' ≠ 0` on the target window.
* `measurable_pullAdd`: if every field has a `PullAdd` witness, then `pullAdd` is measurable.
  Indeed `pullAdd h φ = h ψ_φ + ∫ g φ` with `ψ_φ` independent of `h`.
* `deriv_fH_ne`, `deriv_negfH_ne`: the strip coordinate `fromH` (restated as `fH`) and its
  negative have nonvanishing derivative on `H`.
* `measurable_up`, `measurable_down`: the two path maps (also after a fixed shift) are measurable,
  given a measurable graph map of the coupling (`∃ G, FieldGraph k w G`) and the existence of the
  `PullAdd` witnesses. `changeEnds` is measurable by `N17_2Rev.measurable_changeEnds`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N9_5

open IGBlueprint

/-- `fromH` of `S09Tilt` (same body). -/
def fH (z : ℂ) := 2 * Complex.I / (Real.pi : ℂ) * Complex.log (-Complex.I * z)

section Pull

variable {U V : Window}

/-- The pushed test of `PullAdd` is unique. -/
theorem push_unique {f : ℂ → ℂ} (hf : ∀ z ∈ points V, deriv f z ≠ 0) (φ : Test V)
    {ψ ψ' : Test U} (hs : tsupport ψ ⊆ f '' points V) (hs' : tsupport ψ' ⊆ f '' points V)
    (h : ∀ z ∈ points V, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z)
    (h' : ∀ z ∈ points V, ψ' (f z) * ‖deriv f z‖ ^ 2 = φ z) : ψ = ψ' := by
  refine TestFunction.ext fun y => ?_
  by_cases hy : y ∈ f '' points V
  · obtain ⟨z, hz, rfl⟩ := hy
    have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hf z hz))
    exact mul_right_cancel₀ hn ((h z hz).trans (h' z hz).symm)
  · rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hs hm)),
      image_eq_zero_of_notMem_tsupport (fun hm => hy (hs' hm))]

/-- **`pullAdd` is measurable** once every field has a witness. -/
theorem measurable_pullAdd {f : ℂ → ℂ} {g : ℂ → ℝ} (hf : ∀ z ∈ points V, deriv f z ≠ 0)
    (hex : ∀ h : Fld U, ∃ k : Fld V, PullAdd f g h k) :
    Measurable (pullAdd V f g : Fld U → Fld V) := by
  rw [N25_2.measurable_fld_iff]
  intro φ
  obtain ⟨k0, hk0⟩ := hex 0
  obtain ⟨ψ, hψs, hψ, -⟩ := hk0 φ
  have key : ∀ h : Fld U, pullAdd V f g h φ = h ψ + ∫ z, g z * φ z := by
    intro h
    have hspec : PullAdd f g h (pullAdd V f g h) := Classical.epsilon_spec (hex h)
    obtain ⟨ψ', hψ's, hψ', hk⟩ := hspec φ
    rw [hk, push_unique hf φ hψ's hψs hψ' hψ]
  have e : (fun h : Fld U => pullAdd V f g h φ) = fun h => h ψ + ∫ z, g z * φ z := funext key
  rw [e]
  exact (N25_2.measurable_eval ψ).add_const _

theorem measurable_add_fld (G : Fld U) : Measurable fun h : Fld U => h + G := by
  rw [N25_2.measurable_fld_iff]
  intro φ
  have e : (fun h : Fld U => (h + G) φ) = fun h => h φ + G φ := by
    funext h
    simp only [ContinuousLinearMap.add_apply]
  rw [e]
  exact (N25_2.measurable_eval φ).add_const _

end Pull

/-! ### The strip coordinate -/

theorem hasDerivAt_fH {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt fH (2 * Complex.I / (Real.pi : ℂ) * ((-Complex.I * 1) / (-Complex.I * z))) z := by
  have hs : -Complex.I * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simpa using hz
  exact (((hasDerivAt_id z).const_mul (-Complex.I)).clog hs).const_mul _

theorem deriv_fH_ne {z : ℂ} (hz : 0 < z.im) : deriv fH z ≠ 0 := by
  rw [(hasDerivAt_fH hz).deriv]
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  refine mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hI) hpi) (div_ne_zero ?_ ?_)
  · simpa using hI
  · exact mul_ne_zero (neg_ne_zero.2 hI) hz0

theorem deriv_negfH_ne {z : ℂ} (hz : 0 < z.im) : deriv (fun w => -fH w) z ≠ 0 := by
  have h : HasDerivAt (fun w => -fH w) (-(2 * Complex.I / (Real.pi : ℂ) *
      ((-Complex.I * 1) / (-Complex.I * z)))) z := (hasDerivAt_fH hz).neg
  rw [h.deriv, neg_ne_zero, ← (hasDerivAt_fH hz).deriv]
  exact deriv_fH_ne hz

theorem fH_crit : ∀ z ∈ points hWin, deriv fH z ≠ 0 := fun _ hz => deriv_fH_ne hz

theorem negfH_crit : ∀ z ∈ points hWin, deriv (fun w => -fH w) z ≠ 0 :=
  fun _ hz => deriv_negfH_ne hz

/-! ### The two path maps -/

/-- The upward path map (after the shift by `G`) is measurable. -/
theorem measurable_up (k : ℝ) (w : Word) (G : Fld strip) (hG : ∃ M, FieldGraph k w M)
    (hex : ∀ h : Fld strip, ∃ kk : HField,
      PullAdd fH (fun z => -chi k * (Real.pi / 2 - z.arg)) h kk) :
    Measurable fun h : Fld strip =>
      graphPath k w (coordField hWin fH (fun z => Real.pi / 2 - z.arg) (chi k) (h + G)) := by
  have h1 : Measurable (graphPath k w) := (Classical.epsilon_spec hG).1
  have h2 := measurable_pullAdd (U := strip) (V := hWin) fH_crit hex
  exact h1.comp (h2.comp (measurable_add_fld G))

/-- The downward path map (after the shift by `G`) is measurable. -/
theorem measurable_down (k : ℝ) (w : Word) (G : Fld strip) (hG : ∃ M, FieldGraph k w M)
    (hex : ∀ h : Fld strip, ∃ kk : HField,
      PullAdd (fun z => -fH z) (fun z => -chi k * (Real.pi / 2 - z.arg)) h kk) :
    Measurable fun h : Fld strip =>
      changeEnds (graphPath k w (coordField hWin (fun z => -fH z)
        (fun z => Real.pi / 2 - z.arg) (chi k) (h + G))) := by
  have h1 : Measurable (graphPath k w) := (Classical.epsilon_spec hG).1
  have h2 := measurable_pullAdd (U := strip) (V := hWin) negfH_crit hex
  exact N17_2Rev.measurable_changeEnds.comp (h1.comp (h2.comp (measurable_add_fld G)))

end IGBlueprint.Lib.N9_5
