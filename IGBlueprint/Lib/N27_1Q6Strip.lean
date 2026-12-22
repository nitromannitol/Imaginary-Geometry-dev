import IGBlueprint.Lib.N27_1Q6High
import IGBlueprint.Lib.N27_1Q6Ext
import IGBlueprint.Lib.N24_3FinCont

/-!
# Node 27.1, piece Q6: the lifted logarithm of the image chart, for a small hull

`strip_id`: when the exterior chart of the hull `K` stays in the domain of `f` on a tall strip, the
log chart of the image of `K` at `Lam f a h K ζ` is the log chart of `K` at `ζ` plus the logarithm
`G` of `f z / z`, with no extra full turn. The turn is read at a high point of the strip where the
argument of the derivative of the lift vanishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q6

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin (Lg cor turnArg argOf_turnArg turnArg_eq exists_turnPair phys_eq E_mem_punc
  continuousOn_turnArg Lg_diff isOpen_H argOf_diff argOf_im)
open IGBlueprint.Lib.N21_3 (puncDisc)

theorem strip_id {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ}
    (cl : Collar U C O h) {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (hGe : ∀ z ∈ U, z * Complex.exp (G z) = f z) {Y : ℝ} (hY : h ≤ Y) (hU : ∀ ζ ∈ S Y, F K (E ζ) ∈ U)
    {y : ℝ} (hy0 : 0 < y) (hyY : y < Y) (hy : ∀ ζ : ℂ, ζ.im = y → ‖E ζ‖ ≤ 1 / 40 ∧
      ‖J (f '' K) (f (F K (E ζ)))‖ ≤ 1 / 40 ∧ |a (f (F K (E ζ))) + (G (F K (E ζ))).im| < π)
    {ζ : ℂ} (hζ : ζ ∈ S h) :
    Lg (capOf (f '' K)) (mapOf (f '' K)) (Lam f a h K ζ) = Lg (capOf K) (mapOf K) ζ + G (F K (E ζ)) := by
  have hK' : Hull (f '' K) := c.hull hK (cl.KU hKC)
  have h0 := cl.pos
  have hsub : S h ⊆ S Y := fun z hz => ⟨hz.1, hz.2.trans_le hY⟩
  have hSH : S Y ⊆ H := fun z hz => hz.1
  have hSo := isOpen_S Y
  have l := Lam_spec c cl hK hKC (a := a)
  set gt := Lam f a h K
  have hP : ∀ ζ ∈ S Y, E ζ ∈ (puncDisc : Set ℂ) := fun ζ hζ => E_mem_punc (hSH hζ)
  have hext : ∀ ζ ∈ S Y, f (F K (E ζ)) ∈ N24_3Fin.ext (f '' K) := fun ζ hζ =>
    (c.ext_iff hK (cl.KU hKC) (hU ζ hζ)).2 (hK.F_mem (hP ζ hζ))
  have hPd : DifferentiableOn ℂ (fun ζ => F K (E ζ)) (S Y) :=
    hK.F_diff.comp E_diff.differentiableOn hP
  have hfPd : DifferentiableOn ℂ (fun ζ => f (F K (E ζ))) (S Y) := c.fd.comp hPd hU
  -- the lift on the tall strip
  obtain ⟨L₁, hL₁d, hL₁e, hL₁⟩ := log_extend (φ := fun ζ => J (f '' K) (f (F K (E ζ))))
    (ℓ := fun ζ => gt ζ * Complex.I) hSo (convex_S Y) (convex_S h) (S_nonempty h0) hsub
    (hK'.J_diff.comp hfPd hext) (fun ζ hζ => (mem_punc.1 (hK'.J_mem (hext ζ hζ))).2)
    ((l.diff.mono S_sub_T).continuousOn.mul continuousOn_const) fun ζ hζ => l.exp ζ hζ
  let G₂ : ℂ → ℂ := fun ζ => -Complex.I * L₁ ζ
  have hG₂d : DifferentiableOn ℂ G₂ (S Y) := hL₁d.const_mul _
  have hG₂e : ∀ ζ ∈ S Y, E (G₂ ζ) = J (f '' K) (f (F K (E ζ))) := fun ζ hζ => by
    rw [← hL₁e ζ hζ]
    show Complex.exp (-Complex.I * L₁ ζ * Complex.I) = _
    congr 1
    linear_combination (-L₁ ζ) * Complex.I_mul_I
  have hG₂ : EqOn G₂ gt (S h) := fun ζ hζ => by
    show -Complex.I * L₁ ζ = _
    rw [hL₁ hζ]
    linear_combination (-gt ζ) * Complex.I_mul_I
  have hG₂H : ∀ ζ ∈ S Y, G₂ ζ ∈ H := fun ζ hζ => by
    have h1 := (mem_punc.1 (hK'.J_mem (hext ζ hζ))).1
    rw [← hG₂e ζ hζ, norm_E, Real.exp_lt_one_iff] at h1
    show 0 < (G₂ ζ).im
    linarith
  have hcomp : ∀ ζ ∈ S Y, F (f '' K) (E (G₂ ζ)) = f (F K (E ζ)) := fun ζ hζ => by
    rw [hG₂e ζ hζ, hK'.F_J (hext ζ hζ)]
  -- its derivative
  have hchain : ∀ ζ ∈ S Y, deriv (fun w => F (f '' K) (E w)) (G₂ ζ) * deriv G₂ ζ =
      deriv f (F K (E ζ)) * deriv (fun w => F K (E w)) ζ := fun ζ hζ => by
    have h1 : HasDerivAt (fun w => F (f '' K) (E w)) (deriv (fun w => F (f '' K) (E w)) (G₂ ζ)) (G₂ ζ) :=
      ((hK'.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds (E_mem_punc (hG₂H ζ hζ)))).comp _
        (E_diff _)).hasDerivAt
    have h2 := h1.comp ζ (hG₂d.differentiableAt (hSo.mem_nhds hζ)).hasDerivAt
    have h3 := (c.fderiv (hU ζ hζ)).comp ζ (hPd.differentiableAt (hSo.mem_nhds hζ)).hasDerivAt
    exact h2.unique (h3.congr_of_eventuallyEq (eventuallyEq_of_mem (hSo.mem_nhds hζ) hcomp))
  have hargR : ∀ ζ ∈ S Y, ArgOf (-a (f (F K (E ζ))) + turnArg K ζ)
      (deriv f (F K (E ζ)) * deriv (fun w => F K (E w)) ζ) := fun ζ hζ =>
    N27_2.arg_mul (c.symm.arg _ (hU ζ hζ)) (argOf_turnArg hK (hSH hζ))
  have hd0 : ∀ ζ ∈ S Y, deriv G₂ ζ ≠ 0 := fun ζ hζ h1 => (hargR ζ hζ).1 (by
    rw [← hchain ζ hζ, h1, mul_zero])
  obtain ⟨A, hAd, hAe, hAr, hAκ⟩ := l.branch
  obtain ⟨A₂, hA₂d, hA₂e, hA₂⟩ := log_extend (φ := deriv G₂) (ℓ := A) hSo (convex_S Y) (convex_S h)
    (S_nonempty h0) hsub (hG₂d.deriv hSo) hd0 (hAd.mono S_sub_T).continuousOn fun ζ hζ => by
      rw [hAe ζ (S_sub_T hζ)]
      exact ((hG₂.eventuallyEq_of_mem ((isOpen_S h).mem_nhds hζ)).deriv_eq).symm
  have hcast : ((2 * π : ℝ) : ℂ) = 2 * π := by push_cast; rfl
  have hAper : ∀ ζ ∈ T h, A (ζ + 2 * π) = A ζ := by
    have hT : ∀ ζ ∈ T h, ζ + 2 * π ∈ T h := fun ζ hζ => by rw [← hcast]; exact add_mem_T hζ _
    have hexp : ∀ ζ ∈ T h, Complex.exp (A (ζ + 2 * π)) = Complex.exp (A ζ) := fun ζ hζ => by
      rw [hAe _ (hT ζ hζ), hAe ζ hζ]
      have h1 := (l.diff.differentiableAt ((isOpen_T h).mem_nhds (hT ζ hζ))).hasDerivAt.comp_add_const ζ (2 * π)
      have h2 := (l.diff.differentiableAt ((isOpen_T h).mem_nhds hζ)).hasDerivAt.add_const (2 * π : ℂ)
      exact h1.unique (h2.congr_of_eventuallyEq
        (eventuallyEq_of_mem ((isOpen_T h).mem_nhds hζ) fun z hz => l.per z hz))
    have h00 : (0 : ℂ) ∈ T h := by simpa using ofReal_mem_T h0 0
    refine eqOn_of_exp (convex_T h).isPreconnected (hAd.continuousOn.comp (by fun_prop) hT) hAd.continuousOn
      hexp h00 ?_
    have h1 := hexp 0 h00
    have h2 : (A (0 + 2 * π)).im = 0 := by
      have := hAr (2 * π); rwa [hcast, ← zero_add (2 * (π : ℂ))] at this
    have h3 : (A 0).im = 0 := by simpa using hAr 0
    refine Complex.ext ?_ (h2.trans h3.symm)
    have h4 := congrArg norm h1
    rw [Complex.norm_exp, Complex.norm_exp] at h4
    exact Real.exp_injective h4
  -- the argument relation on the tall strip
  have hPc : ContinuousOn (fun ζ => F K (E ζ)) (S Y) := hPd.continuousOn
  have hτ : ∀ ζ ∈ S Y, turnArg (f '' K) (G₂ ζ) + (A₂ ζ).im - (-a (f (F K (E ζ))) + turnArg K ζ) = 0 := by
    obtain ⟨x, hx⟩ := S_nonempty h0
    intro ζ hζ
    refine (connected_turn_constant (convex_S Y).isPreconnected
      (d := fun ζ => turnArg (f '' K) (G₂ ζ) + (A₂ ζ).im - (-a (f (F K (E ζ))) + turnArg K ζ)) ?_
      (fun ζ hζ => argOf_diff ?_ (hargR ζ hζ)) hζ (hsub hx)).trans ?_
    · exact (((continuousOn_turnArg hK').comp hG₂d.continuousOn hG₂H).add
        (Complex.continuous_im.comp_continuousOn hA₂d.continuousOn)).sub
        ((c.acont.comp hfPd.continuousOn fun ζ hζ => c.fmem (hU ζ hζ)).neg.add
          ((continuousOn_turnArg hK).mono hSH))
    · rw [← hchain ζ hζ]
      exact N27_2.arg_mul (argOf_turnArg hK' (hG₂H ζ hζ)) (argOf_im (hA₂e ζ hζ))
    · have h1 := hAκ x hx
      rw [hA₂ hx, hG₂ hx]
      unfold turnArg
      have h2 := hcomp x (hsub hx)
      rw [hG₂ hx] at h2
      rw [h2]
      unfold kap at h1
      rw [Complex.sub_re] at h1
      linarith
  -- a high point at which the derivative has argument zero
  obtain ⟨x, hx⟩ := exists_im_zero h0 hY hAd hAr hAper hA₂d hA₂ hy0 hyY
  set w : ℂ := x + y * Complex.I with hw
  have hwim : w.im = y := by simp [hw]
  have hwY : w ∈ S Y := ⟨by rw [hwim]; exact hy0, by rw [hwim]; exact hyY⟩
  obtain ⟨h1, h2, h3⟩ := hy w hwim
  rw [← hG₂e w hwY] at h2
  obtain ⟨M, hMc, hMa, hMn⟩ := exists_turnPair hK.spec hK.zero
  obtain ⟨M', hMc', hMa', hMn'⟩ := exists_turnPair hK'.spec hK'.zero
  have e1 := turnArg_eq hK hMc hMa hMn (hSH hwY)
  have e2 := turnArg_eq hK' hMc' hMa' hMn' (hG₂H w hwY)
  have m1 := diag_mem hK hMn h1
  have m2 := diag_mem hK' hMn' h2
  have h4 := hτ w hwY
  rw [hx, e1, e2] at h4
  -- the two logarithms on the tall strip
  have hexp : ∀ ζ ∈ S Y, Complex.exp (Lg (capOf (f '' K)) (mapOf (f '' K)) (G₂ ζ)) =
      Complex.exp (Lg (capOf K) (mapOf K) ζ + G (F K (E ζ))) := fun ζ hζ => by
    rw [phys_eq hK' (hG₂H ζ hζ), Complex.exp_add, phys_eq hK (hSH hζ), hcomp ζ hζ, hGe _ (hU ζ hζ)]
  have hwe : Lg (capOf (f '' K)) (mapOf (f '' K)) (G₂ w) = Lg (capOf K) (mapOf K) w + G (F K (E w)) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp w hwY)
    have h5 := congrArg Complex.im hn
    have h6 : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by simp
    rw [Complex.add_im, Complex.add_im, h6] at h5
    have h7 := abs_lt.1 h3
    have h8 : |(n : ℝ) * (2 * π)| < 2 * π := by
      rw [abs_lt]
      constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, h7.1, h7.2]
    have h2π : (0 : ℝ) < 2 * π := by positivity
    rw [abs_mul, abs_of_pos h2π] at h8
    have h9 : |(n : ℝ)| < 1 := by
      by_contra h10
      exact absurd h8 (not_lt.2 (le_mul_of_one_le_left h2π.le (not_lt.1 h10)))
    have h10 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h9)
    rw [hn, h10]; simp
  have hfin := eqOn_of_exp (convex_S Y).isPreconnected
    ((Lg_diff hK'.spec hK'.zero).continuousOn.comp hG₂d.continuousOn hG₂H)
    (((Lg_diff hK.spec hK.zero).continuousOn.mono hSH).add (hG.continuousOn.comp hPc hU)) hexp hwY hwe (hsub hζ)
  rw [← hG₂ hζ]
  exact hfin

end IGBlueprint.Lib.N27_1Q6
