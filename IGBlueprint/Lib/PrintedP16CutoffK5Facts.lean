import IGBlueprint.Lib.PrintedP16CutoffK5Bounds

/-!
# Components cut off by the path: the normalized chart map and its slope

Used for `K5`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

/-- The set of angles which are not known to be good at time `t`. -/
def badSet (e : PlaneRay) (F : ℂ → ℂ) (S t : ℝ) : Set ℝ :=
  {u ∈ Ico 0 fullTurn | cis u ∉ good e F S t}

theorem good_open {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) {Z : ℂ}
    (hZ : Z ∈ good e F S t) : ∃ r > 0, ∀ Z' ∈ circle ∩ ball Z r, Z' ∈ good e F S t := by
  obtain ⟨-, N, G, hN, hZN, hG, hE, hG1, hoff⟩ := hZ
  have hcl : IsClosed (rest e t S) := (k2 e F S t h ht).1.isClosed
  have hopen : IsOpen (N ∩ G ⁻¹' (rest e t S)ᶜ) :=
    hG.continuousOn.isOpen_inter_preimage hN hcl.isOpen_compl
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hopen Z ⟨hZN, hoff⟩
  exact ⟨r, hr, fun Z' hZ' => ⟨hZ'.1, N, G, hN, (hsub hZ'.2).1, hG, hE, hG1, (hsub hZ'.2).2⟩⟩

theorem measurableSet_badSet {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    MeasurableSet (badSet e F S t) := by
  have hopen : IsOpen {u : ℝ | cis u ∈ good e F S t} := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨r, hr, hsub⟩ := good_open h ht hu
    filter_upwards [continuous_cis.continuousAt.preimage_mem_nhds (ball_mem_nhds (cis u) hr)]
      with v hv
    exact hsub _ ⟨cis_on_circle v, hv⟩
  exact measurableSet_Ico.inter hopen.measurableSet.compl

theorem good_lim {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) {Z : ℂ}
    (hZ : Z ∈ good e F S t) : ∃ y : ℂ, ‖y‖ = 1 ∧ Tendsto (hmap e F t) (𝓝[D] Z) (𝓝 y) := by
  obtain ⟨hZc, N, G, hN, hZN, hG, hE, hG1, -⟩ := hZ
  obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut ht
  have hGZ : ‖G Z‖ = 1 := mem_sphere_zero_iff_norm.1 (hG1 Z ⟨hZN, hZc⟩)
  refine ⟨aut o a (G Z), aut_one ho ha hGZ, ?_⟩
  have h1 := (aut_differentiableAt (o := o) ha hGZ.le).continuousAt.tendsto.comp
    (tendsto_ext hN hG hE hZN)
  refine h1.congr fun x => ?_
  simp only [hmap, hna, Function.comp]

/-- The facts on the normalized chart map which are used below. -/
theorem hmap_facts {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    DifferentiableOn ℂ (hmap e F t) D ∧ InjOn (hmap e F t) D ∧ (∀ x ∈ D, ‖hmap e F t x‖ < 1) ∧
      hmap e F t 0 = 0 ∧ ∃ α : ℝ, 0 < α ∧ deriv (hmap e F t) 0 = α := by
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have hdiff := h.psi_diff ht
  have hinj := h.psi_inj ht
  have hd : deriv (psi e F t) 0 ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hdiff hinj h0
  set a := psi e F t 0 with ha_def
  set d := deriv (psi e F t) 0 with hd_def
  set o : ℂ := conj d / (‖d‖ : ℂ) with ho_def
  have ha : ‖a‖ < 1 := (h.psi_mem ht h0).1.1
  have ho : ‖o‖ = 1 := by
    rw [ho_def, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 hd)
  have heq : hmap e F t = fun x => aut o a (psi e F t x) := rfl
  have hmem : ∀ x ∈ D, ‖psi e F t x‖ < 1 := fun x hx => (h.psi_mem ht hx).1.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [heq]
    exact (aut_differentiableAt ha (hmem x hx).le).comp_differentiableWithinAt x (hdiff x hx)
  · intro x hx y hy hxy
    rw [heq] at hxy
    exact hinj hx hy (aut_injOn ho ha (mem_closedBall_zero_iff.2 (hmem x hx).le)
      (mem_closedBall_zero_iff.2 (hmem y hy).le) hxy)
  · intro x hx
    exact aut_lt ho ha (hmem x hx)
  · rw [heq]
    show aut o a a = 0
    simp [aut]
  · have hden : 1 - conj a * a ≠ 0 := aut_den ha ha.le
    have hreal : (1 : ℂ) - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      push_cast
      ring
    have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hn : (‖d‖ : ℂ) ≠ 0 := by simpa using hd
    have haut : HasDerivAt (aut o a) (o * (1 / (1 - conj a * a))) a := by
      have h1 : HasDerivAt (fun y => y - a) 1 a := (hasDerivAt_id a).sub_const a
      have h2 : HasDerivAt (fun y => 1 - conj a * y) (-(conj a)) a := by
        simpa using ((hasDerivAt_id a).const_mul (conj a)).const_sub 1
      have h3 := (h1.div h2 hden).const_mul o
      refine h3.congr_deriv ?_
      rw [sub_self, zero_mul, sub_zero, one_mul, sq, div_mul_cancel_left₀ hden, one_div]
    have hpsi : HasDerivAt (psi e F t) d 0 :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hcomp := (ha_def ▸ haut : HasDerivAt (aut o a) (o * (1 / (1 - conj a * a)))
      (psi e F t 0)).comp 0 hpsi
    refine ⟨‖d‖ / (1 - ‖a‖ ^ 2), div_pos (norm_pos_iff.2 hd) hpos, ?_⟩
    rw [heq]
    refine hcomp.deriv.trans ?_
    have hod : o * d = (‖d‖ : ℂ) := by
      rw [ho_def, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hn, mul_one]
    rw [hreal, Complex.ofReal_div, ← hod]
    ring

/-- What the quarter theorem and the Schwarz lemma say on `f = h x / x`. -/
theorem slope_facts {h : ℂ → ℂ} {α : ℝ} (hd : DifferentiableOn ℂ h D) (hi : InjOn h D)
    (h1 : ∀ x ∈ D, ‖h x‖ < 1) (h0 : h 0 = 0) (hα : 0 < α) (hα' : deriv h 0 = α) :
    DifferentiableOn ℂ (dslope h 0) D ∧ (∀ x ∈ D, ‖dslope h 0 x‖ ≤ 1) ∧
      (∀ x ∈ D, dslope h 0 x ≠ 0) ∧ dslope h 0 0 = α ∧ (∀ x, x * dslope h 0 x = h x) ∧
      ∀ x ∈ D, 1 / 2 ≤ ‖x‖ → α / 8 ≤ ‖dslope h 0 x‖ := by
  have hD0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have hmul : ∀ x, x * dslope h 0 x = h x := fun x => by
    have := sub_smul_dslope h 0 x
    rwa [sub_zero, smul_eq_mul, h0, sub_zero] at this
  have hf0 : dslope h 0 0 = α := by rw [dslope_same, hα']
  have hfd : DifferentiableOn ℂ (dslope h 0) D :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hD0)).2 hd
  refine ⟨hfd, fun x hx => ?_, fun x hx hfx => ?_, hf0, hmul, fun x hx hx2 => ?_⟩
  · have hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) 1) := fun w hw => by
      rw [h0, mem_closedBall_zero_iff]
      exact (h1 w hw).le
    have := Complex.norm_dslope_le_div_of_mapsTo_ball (c := 0) (R₁ := 1) (R₂ := 1) hd hmaps hx
    rwa [div_one] at this
  · rcases eq_or_ne x 0 with rfl | hx0
    · rw [hf0, Complex.ofReal_eq_zero] at hfx
      exact hα.ne' hfx
    · have : h x = h 0 := by rw [← hmul x, hfx, mul_zero, h0]
      exact hx0 (hi hx hD0 this)
  · have hsmall : ball (0 : ℂ) (1 / 2) ⊆ D := ball_subset_ball (by norm_num)
    have hkoebe := IGBlueprint.Lib.KoebeScaling.ball_subset_image_quarter_disk
      (f := h) (a := 0) (r := 1 / 2) (by norm_num) (hd.mono hsmall) (hi.mono hsmall)
    rw [h0, hα', Complex.norm_real, Real.norm_of_nonneg hα.le] at hkoebe
    have hlow : α / 8 ≤ ‖h x‖ := by
      by_contra hcon
      have : h x ∈ ball (0 : ℂ) (1 / 2 * α / 4) := by
        rw [mem_ball_zero_iff]
        linarith [not_le.1 hcon]
      obtain ⟨w, hw, hwx⟩ := hkoebe this
      have := hi (hsmall hw) hx hwx
      rw [this, mem_ball_zero_iff] at hw
      linarith
    refine hlow.trans ?_
    rw [← hmul x, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_D.1 hx).le

/-! ### `K5` -/

end IGBlueprint.PrintedIV.Cutoff
