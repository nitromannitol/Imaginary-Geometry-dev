import IGBlueprint.Lib.N79_1CmnInnEdg
import IGBlueprint.Lib.N79_GrownArms

/-!
# Node 79.1, `ShiftStep`: the argument of a difference quotient

`quot g z w` is the difference quotient of `g`, on the diagonal the derivative. For an injective holomorphic function of a convex domain
it has no zero, so a continuous argument of `g'` extends to a continuous argument of `quot g` on pairs (`exists_pair`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1CmnShi

/-- the difference quotient -/
def quot (g : ℂ → ℂ) (z w : ℂ) : ℂ := ∫ v in (0 : ℝ)..1, deriv g (z + v * (w - z))

variable {Ω : Set ℂ} {g : ℂ → ℂ}

theorem seg_mem (hc : Convex ℝ Ω) {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    z + v * (w - z) ∈ Ω := by
  have h := hc.add_smul_sub_mem hz hw hv
  simpa [Complex.real_smul] using h

theorem quot_mul (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hg : DifferentiableOn ℂ g Ω) {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    quot g z w * (w - z) = g w - g z := by
  have hd : ContinuousOn (deriv g) Ω := (hg.deriv ho).continuousOn
  have h1 : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => g (z + v * (w - z))) (deriv g (z + v * (w - z)) * (w - z)) v := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have h2 := (hg.differentiableAt (ho.mem_nhds (seg_mem hc hz hw hv))).hasDerivAt
    have h3 : HasDerivAt (fun v : ℝ => z + (v : ℂ) * (w - z)) (w - z) v := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const (w - z)).const_add z
    exact HasDerivAt.comp v h2 h3
  have hcont : ContinuousOn (fun v : ℝ => deriv g (z + v * (w - z)) * (w - z)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hd.comp (by fun_prop) fun v hv => seg_mem hc hz hw hv).mul continuousOn_const
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hcont.intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at h4
  simpa [quot] using h4

theorem quot_diag (z : ℂ) : quot g z z = deriv g z := by simp [quot]

theorem quot_ne (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hg : DifferentiableOn ℂ g Ω) (hi : InjOn g Ω) {z w : ℂ} (hz : z ∈ Ω)
    (hw : w ∈ Ω) : quot g z w ≠ 0 := by
  by_cases h : z = w
  · rw [← h, quot_diag]; exact QuantumZipper.CA.deriv_ne_zero_of_injOn ho hg hi hz
  · intro h0
    have h1 := quot_mul ho hc hg hz hw
    rw [h0, zero_mul] at h1
    exact h (hi hz hw (sub_eq_zero.1 h1.symm).symm)

theorem quot_cont (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hg : DifferentiableOn ℂ g Ω) :
    ContinuousOn (fun x : ℂ × ℂ => quot g x.1 x.2) (Ω ×ˢ Ω) := by
  have hd : ContinuousOn (deriv g) Ω := (hg.deriv ho).continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  let f : ↥(Ω ×ˢ Ω) → ℝ → ℂ := fun x v => deriv g (x.1.1 + (projIcc (0 : ℝ) 1 zero_le_one v : ℝ) * (x.1.2 - x.1.1))
  have hf : Continuous (Function.uncurry f) := by
    refine hd.comp_continuous (f := fun y : ↥(Ω ×ˢ Ω) × ℝ => y.1.1.1 + (projIcc (0 : ℝ) 1 zero_le_one y.2 : ℝ) * (y.1.1.2 - y.1.1.1)) ?_ fun y => ?_
    · have h1 : Continuous fun y : ↥(Ω ×ˢ Ω) × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one y.2 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      have h2 : Continuous fun y : ↥(Ω ×ˢ Ω) × ℝ => (y.1.1 : ℂ × ℂ) := continuous_subtype_val.comp continuous_fst
      exact h2.fst.add (h1.mul (h2.snd.sub h2.fst))
    · exact seg_mem hc y.1.2.1 y.1.2.2 (projIcc (0 : ℝ) 1 zero_le_one y.2).2
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf 0 1
  refine h.congr fun x => ?_
  show _ = quot g x.1.1 x.1.2
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  show deriv g _ = deriv g _
  rw [projIcc_of_mem zero_le_one hv]

/-- **A continuous argument of the derivative extends to the difference quotients.** -/
theorem exists_pair (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hg : DifferentiableOn ℂ g Ω) (hi : InjOn g Ω) {b : ℂ → ℝ}
    (hb : ContinuousOn b Ω) (hba : ∀ z ∈ Ω, ArgOf (b z) (deriv g z)) :
    ∃ Λ : ℂ × ℂ → ℝ, ContinuousOn Λ (Ω ×ˢ Ω) ∧ (∀ z ∈ Ω, ∀ w ∈ Ω, ArgOf (Λ (z, w)) (quot g z w)) ∧ ∀ z ∈ Ω, Λ (z, z) = b z := by
  have hsc : IsSimplyConnected (Ω ×ˢ Ω) := by
    have : ContractibleSpace ↥(Ω ×ˢ Ω) := (hc.prod hc).contractibleSpace (hne.prod hne)
    show SimplyConnectedSpace ↥(Ω ×ˢ Ω)
    infer_instance
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc (ho.prod ho) (quot_cont ho hc hg) (by
    rintro ⟨x, hx, h0⟩; exact quot_ne ho hc hg hi hx.1 hx.2 h0)
  have hLa : ∀ z ∈ Ω, ∀ w ∈ Ω, ArgOf (L (z, w)).im (quot g z w) := fun z hz w hw => by
    have h1 : Complex.exp (L (z, w)) = quot g z w := hLe ⟨hz, hw⟩
    rw [← h1]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add, Complex.re_add_im]
  obtain ⟨z₀, h₀⟩ := hne
  have hdiff : ∀ z ∈ Ω, ∃ n : ℤ, b z - (L (z, z)).im = n * (2 * π) := fun z hz => by
    have h1 := hLa z hz z hz
    have h2 := hba z hz
    rw [quot_diag] at h1
    have h3 : cis (b z) = cis (L (z, z)).im := by
      have h4 := h2.2.symm.trans h1.2
      exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 h2.1) h4
    obtain ⟨n, hn⟩ := N79_Arms.cis_eq_turns h3
    exact ⟨n, by linarith⟩
  have hdc : ContinuousOn (fun z => b z - (L (z, z)).im) Ω :=
    hb.sub (Complex.continuous_im.comp_continuousOn (hL.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => ⟨hz, hz⟩))
  obtain ⟨n, hn⟩ := hdiff z₀ h₀
  refine ⟨fun x => (L x).im + n * (2 * π), (Complex.continuous_im.comp_continuousOn hL).add continuousOn_const, fun z hz w hw => ?_,
    fun z hz => ?_⟩
  · have h1 := hLa z hz w hw
    refine ⟨h1.1, ?_⟩
    rw [N79_Arms.cis_turns]; exact h1.2
  · have h1 := N79_Arms.const_turns hc.isPreconnected hdc hdiff hz h₀
    simp only at h1 ⊢
    linarith

/-- **The argument at one full turn.** If the derivative has almost the argument `b₀` along one translate by `τ`, and `g` turns `τ` into `τ'`,
then the argument of all the difference quotients `(g (w + τ) - g w) / τ` is `b₀`. -/
theorem turn_value (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hg : DifferentiableOn ℂ g Ω) {b : ℂ → ℝ}
    (hba : ∀ z ∈ Ω, ArgOf (b z) (deriv g z)) {Λ : ℂ × ℂ → ℝ} (hΛ : ContinuousOn Λ (Ω ×ˢ Ω))
    (hΛa : ∀ z ∈ Ω, ∀ w ∈ Ω, ArgOf (Λ (z, w)) (quot g z w)) (hΛb : ∀ z ∈ Ω, Λ (z, z) = b z) {τ τ' : ℂ} (hτ : τ ≠ 0)
    (hs : ∀ w ∈ Ω, w + τ ∈ Ω) (hp : ∀ w ∈ Ω, g (w + τ) = g w + τ') {b₀ : ℝ} (h0 : ArgOf b₀ (τ' / τ))
    (hn : ∃ w ∈ Ω, ∀ v ∈ Icc (0 : ℝ) 1, |b (w + v * τ) - b₀| < 1) : ∀ w ∈ Ω, Λ (w, w + τ) = b₀ := by
  have hq : ∀ w ∈ Ω, quot g w (w + τ) = τ' / τ := fun w hw => by
    have h1 := quot_mul ho hc hg hw (hs w hw)
    rw [hp w hw, add_sub_cancel_left, add_sub_cancel_left] at h1
    rw [eq_div_iff hτ]; exact h1
  have hturn : ∀ w ∈ Ω, ∃ n : ℤ, Λ (w, w + τ) - b₀ = n * (2 * π) := fun w hw =>
    N79_2.argOf_sub (hq w hw ▸ hΛa w hw _ (hs w hw)) h0
  have hcont : ContinuousOn (fun w => Λ (w, w + τ) - b₀) Ω :=
    (hΛ.comp (continuousOn_id.prodMk (continuousOn_id.add continuousOn_const)) fun w hw => ⟨hw, hs w hw⟩).sub continuousOn_const
  obtain ⟨w, hw, hnear⟩ := hn
  suffices h : Λ (w, w + τ) - b₀ = 0 by
    intro w' hw'
    have := N79_Arms.const_turns hc.isPreconnected hcont hturn hw' hw
    linarith
  have hseg : ∀ v ∈ Icc (0 : ℝ) 1, w + v * τ ∈ Ω := fun v hv => by
    have := seg_mem hc hw (hs w hw) hv
    rwa [add_sub_cancel_left] at this
  -- the difference quotients stay in one half plane
  have hcos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < Real.cos (Λ (w, w + s * τ) - b₀) := by
    intro s hsI
    have hre : ∀ {x : ℝ} {z : ℂ}, ArgOf x z → (z * cis (-b₀)).re = ‖z‖ * Real.cos (x - b₀) := fun {x z} h => by
      have e : z * cis (-b₀) = (‖z‖ : ℂ) * cis (x - b₀) := by
        conv_lhs => rw [h.2]
        rw [mul_assoc]; congr 1
        unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e, Complex.re_ofReal_mul]; congr 1
      exact Complex.exp_ofReal_mul_I_re _
    have hmem : ∀ v ∈ Icc (0 : ℝ) 1, w + v * (w + s * τ - w) = w + ((v * s : ℝ) : ℂ) * τ ∧ v * s ∈ Icc (0 : ℝ) 1 := fun v hv =>
      ⟨by push_cast; ring, mul_nonneg hv.1 hsI.1, by nlinarith [hv.1, hv.2, hsI.1, hsI.2]⟩
    have hA := hΛa w hw _ (hseg s hsI)
    have h1 : 0 < (quot g w (w + s * τ) * cis (-b₀)).re := by
      have hd : ContinuousOn (fun v : ℝ => deriv g (w + v * (w + s * τ - w)) * cis (-b₀)) (Icc 0 1) :=
        (((hg.deriv ho).continuousOn.comp (by fun_prop) fun v hv => by
          show w + v * (w + s * τ - w) ∈ Ω
          rw [(hmem v hv).1]; exact hseg _ (hmem v hv).2)).mul continuousOn_const
      have hi : IntervalIntegrable (fun v : ℝ => deriv g (w + v * (w + s * τ - w)) * cis (-b₀)) volume 0 1 :=
        ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
      have e : (quot g w (w + s * τ) * cis (-b₀)).re = ∫ v in (0 : ℝ)..1, (deriv g (w + v * (w + s * τ - w)) * cis (-b₀)).re := by
        unfold quot
        rw [← intervalIntegral.integral_mul_const]
        exact (Complex.reCLM.intervalIntegral_comp_comm hi).symm
      rw [e]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun v hv => ?_) zero_lt_one
      · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact Complex.continuous_re.comp_continuousOn hd)
      · obtain ⟨m1, m2⟩ := hmem v (Ioo_subset_Icc_self hv)
        rw [m1, hre (hba _ (hseg _ m2))]
        refine mul_pos (norm_pos_iff.2 (hba _ (hseg _ m2)).1) (Real.cos_pos_of_mem_Ioo ?_)
        have h2 := abs_lt.1 (hnear _ m2)
        have h3 := Real.pi_gt_three
        exact ⟨by linarith, by linarith⟩
    rw [hre hA] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (norm_pos_iff.2 hA.1)
  have hfc : ContinuousOn (fun s : ℝ => |Λ (w, w + s * τ) - b₀|) (Icc 0 1) :=
    ((hΛ.comp (f := fun s : ℝ => (w, w + (s : ℂ) * τ)) (by fun_prop) fun s hs' => ⟨hw, hseg s hs'⟩).sub continuousOn_const).abs
  have hf0 : |Λ (w, w + ((0 : ℝ) : ℂ) * τ) - b₀| < 1 := by
    have h2 := hnear 0 ⟨le_rfl, zero_le_one⟩
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2 ⊢
    rwa [hΛb w hw]
  have hlt : |Λ (w, w + ((1 : ℝ) : ℂ) * τ) - b₀| < π / 2 := by
    by_contra hge
    have h3 := Real.pi_gt_three
    obtain ⟨s, hsI, hs2⟩ := intermediate_value_Icc zero_le_one hfc ⟨by show |_| ≤ π / 2; linarith, not_lt.1 hge⟩
    have h4 := hcos s hsI
    rw [← Real.cos_abs] at h4
    simp only at hs2
    rw [hs2, Real.cos_pi_div_two] at h4
    exact lt_irrefl _ h4
  rw [Complex.ofReal_one, one_mul] at hlt
  obtain ⟨n, hn⟩ := hturn w hw
  rw [hn] at hlt ⊢
  have h5 : |(n : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    nlinarith [Real.pi_pos]
  have h6 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  rw [h6]; simp

end IGBlueprint.Lib.N79_1CmnShi
