import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.RingGrowth
import IGBlueprint.Lib.RingGrowthGrow
import IGBlueprint.Lib.RingGrowthCont
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N27_1PrefixState

/-! Taken over from the other group (`80.1/Root80C, first part.lean`, commit 2e96c945), texts and names unchanged. -/

/-! 80.1, C1 (strict prefix gives a smaller modulus) and C2 (the modulus is Lipschitz in capacity time). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QClock

open IGBlueprint IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- C1. A longer stub has a smaller modulus. -/
def Mono (M : OuterObservation) : Prop :=
  ∀ I J : AnnularCut, I.marked → J.marked → I.outer = M → J.outer = M →
    I.stub.StrictPrefix J.stub → J.modulus < I.modulus

/-- C2. The modulus is Lipschitz in capacity time on compact time intervals. -/
def Lip (M : OuterObservation) : Prop :=
  ∀ (C : ℝ → AnnularCut) (a b : ℝ),
    (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
    (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
    ∃ A > 0, ∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).modulus-(C u).modulus ≤ A*(u-t)

/-! ### Circle means -/

theorem norm_cm {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖circleMap 0 ρ θ‖ = ρ := by
  rw [norm_circleMap_zero, abs_of_nonneg hρ]

theorem cm_mem {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ∈ Ioo r 1) (θ : ℝ) : circleMap 0 ρ θ ∈ Ann r 1 := by
  show r < ‖circleMap 0 ρ θ‖ ∧ ‖circleMap 0 ρ θ‖ < 1
  rw [norm_cm (hr.le.trans hρ.1.le)]
  exact hρ

theorem cm_cont {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ∈ Ioo r 1) {E : Type} [TopologicalSpace E] {F : ℂ → E}
    (hF : ContinuousOn F (Ann r 1)) : Continuous fun θ => F (circleMap 0 ρ θ) :=
  hF.comp_continuous (continuous_circleMap 0 ρ) (cm_mem hr hρ)

theorem circ_le {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ∈ Ioo r 1) {a b : ℂ → ℝ} (ha : ContinuousOn a (Ann r 1))
    (hb : ContinuousOn b (Ann r 1)) (h : ∀ z ∈ Ann r 1, ‖z‖ = ρ → a z ≤ b z) :
    ∫ θ in (0 : ℝ)..2 * π, a (circleMap 0 ρ θ) ≤ ∫ θ in (0 : ℝ)..2 * π, b (circleMap 0 ρ θ) :=
  intervalIntegral.integral_mono_on Real.two_pi_pos.le ((cm_cont hr hρ ha).intervalIntegrable _ _)
    ((cm_cont hr hρ hb).intervalIntegrable _ _)
    fun θ _ => h _ (cm_mem hr hρ θ) (norm_cm (hr.le.trans hρ.1.le) θ)

/-- The circle mean of a holomorphic function on a ring does not depend on the radius. -/
theorem circ_const {r : ℝ} (hr : 0 < r) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (Ann r 1)) {a b : ℝ}
    (ha : a ∈ Ioo r 1) (hb : b ∈ Ioo r 1) :
    ∫ θ in (0 : ℝ)..2 * π, Q (circleMap 0 a θ) = ∫ θ in (0 : ℝ)..2 * π, Q (circleMap 0 b θ) := by
  wlog hab : a ≤ b
  · exact (this hr hQ hb ha (le_of_not_ge hab)).symm
  have hU : IsOpen (Ann r 1) := isOpen_ann r 1
  have hcircle : ∀ ρ ∈ Ioo r 1, (∮ z in C(0, ρ), (z - 0)⁻¹ • Q z) =
      Complex.I * ∫ θ in (0 : ℝ)..2 * π, Q (circleMap 0 ρ θ) := by
    intro ρ hρ
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h0 : circleMap 0 ρ θ ≠ 0 := norm_pos_iff.1 (hr.trans (cm_mem hr hρ θ).1)
    simp only [deriv_circleMap, sub_zero, smul_eq_mul]
    field_simp
  have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ Ann r 1 := fun z hz =>
    ⟨ha.1.trans_le (not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)),
      (mem_closedBall_zero_iff.1 hz.1).trans_lt hb.2⟩
  have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (hr.trans ha.1) hab (s := ∅) (c := 0) (f := Q) countable_empty (hQ.continuousOn.mono hsub)
    (fun z hz => hQ.differentiableAt
      (hU.mem_nhds (hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩)))
  rw [hcircle a ha, hcircle b hb] at h
  exact (mul_left_cancel₀ Complex.I_ne_zero h).symm

/-! ### Logarithms on the strip over a ring -/

def Strip (r : ℝ) : Set ℂ := {w | Real.log r < w.re ∧ w.re < 0}

theorem isOpen_Strip (r : ℝ) : IsOpen (Strip r) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem convex_Strip (r : ℝ) : Convex ℝ (Strip r) :=
  (convex_halfSpace_re_gt (Real.log r)).inter (convex_halfSpace_re_lt 0)

theorem exp_Strip {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ Strip r) : exp w ∈ Ann r 1 := by
  refine ⟨?_, ?_⟩
  · rw [norm_exp]
    exact (Real.log_lt_iff_lt_exp hr).1 hw.1
  · rw [norm_exp]
    exact Real.exp_lt_one_iff.2 hw.2

theorem log_Strip {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Ann r 1) : log z ∈ Strip r := by
  have h0 : 0 < ‖z‖ := hr.trans hz.1
  refine ⟨?_, ?_⟩
  · rw [log_re]
    exact Real.log_lt_log hr hz.1
  · rw [log_re]
    exact Real.log_neg h0 hz.2

theorem shift_Strip {r : ℝ} {w : ℂ} (hw : w ∈ Strip r) (n : ℤ) : w + n * (2 * π * I) ∈ Strip r := by
  have h : (w + n * (2 * π * I)).re = w.re := by simp
  exact ⟨h ▸ hw.1, h ▸ hw.2⟩

/-- A continuous logarithm which jumps by integers is constant on a connected set. -/
theorem const_of_exp_one {S : Set ℂ} (hS : IsPreconnected S) {D : ℂ → ℂ} (hD : ContinuousOn D S)
    (h1 : ∀ w ∈ S, exp (D w) = 1) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : D a = D b := by
  have hint : ∀ w ∈ S, ∃ n : ℤ, D w = n * (2 * π * I) := fun w hw => exp_eq_one_iff.1 (h1 w hw)
  set g : ℂ → ℝ := fun w => (D w).im / (2 * π) with hg
  have hgc : ContinuousOn g S := (continuous_im.comp_continuousOn hD).div_const _
  have hgv : ∀ w ∈ S, ∀ n : ℤ, D w = n * (2 * π * I) → g w = n := by
    intro w _ n hn
    have h2 : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    simp only [hg, hn]
    rw [div_eq_iff h2]
    simp
  have no : ∀ x ∈ S, ∀ y ∈ S, ∀ m n : ℤ, g x = m → g y = n → ¬ m < n := by
    intro x hx y hy m n hm hn hmn
    have h2 := (hS.image g hgc).ordConnected.out (mem_image_of_mem g hx) (mem_image_of_mem g hy)
    have h3 : (m : ℝ) + 1 / 2 ∈ Icc (g x) (g y) := by
      rw [hm, hn]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      constructor <;> linarith
    obtain ⟨w, hw, e⟩ := h2 h3
    obtain ⟨k, hk⟩ := hint w hw
    rw [hgv w hw k hk] at e
    have h4 : (2 * k : ℤ) = 2 * m + 1 := by
      have : (2 : ℝ) * k = 2 * m + 1 := by rw [e]; ring
      exact_mod_cast this
    omega
  obtain ⟨m, hm⟩ := hint a ha
  obtain ⟨n, hn⟩ := hint b hb
  have h5 : m = n := le_antisymm (not_lt.1 (no b hb a ha n m (hgv b hb n hn) (hgv a ha m hm)))
    (not_lt.1 (no a ha b hb m n (hgv a ha m hm) (hgv b hb n hn)))
  rw [hm, hn, h5]

/-- A continuous logarithm of a nonvanishing function of a ring, on the strip, with its winding number. -/
theorem strip_lift {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {h : ℂ → ℂ} (hc : ContinuousOn h (Ann r 1))
    (h0 : ∀ z ∈ Ann r 1, h z ≠ 0) : ∃ Λ : ℂ → ℂ, ∃ k : ℤ, ContinuousOn Λ (Strip r) ∧
      (∀ w ∈ Strip r, exp (Λ w) = h (exp w)) ∧
      ∀ w ∈ Strip r, ∀ n : ℤ, Λ (w + n * (2 * π * I)) = Λ w + n * (k * (2 * π * I)) := by
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  have hne : (Strip r).Nonempty := ⟨((Real.log r / 2 : ℝ) : ℂ), by
    constructor <;> rw [ofReal_re] <;> linarith⟩
  haveI : ContractibleSpace (Strip r) := (convex_Strip r).contractibleSpace hne
  haveI : LocallyPathConnectedSpace (Strip r) := (isOpen_Strip r).locallyPathConnectedSpace
  obtain ⟨a0, ha0⟩ := hne
  have hcont : Continuous fun w : Strip r => h (exp (w : ℂ)) :=
    hc.comp_continuous (continuous_exp.comp continuous_subtype_val) fun w => exp_Strip hr w.2
  let f : C(Strip r, {z : ℂ // z ≠ 0}) :=
    ⟨fun w => ⟨h (exp (w : ℂ)), h0 _ (exp_Strip hr w.2)⟩, hcont.subtype_mk _⟩
  have he0 : (⟨_, (log (h (exp a0))).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f ⟨a0, ha0⟩ :=
    Subtype.ext (exp_log (h0 _ (exp_Strip hr ha0)))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨a0, ha0⟩ _ he0
  set Λ : ℂ → ℂ := fun w => if hw : w ∈ Strip r then F ⟨w, hw⟩ else 0 with hΛ
  have hΛF : ∀ w (hw : w ∈ Strip r), Λ w = F ⟨w, hw⟩ := fun w hw => by simp only [hΛ, dif_pos hw]
  have hΛc : ContinuousOn Λ (Strip r) := by
    rw [continuousOn_iff_continuous_restrict]
    have : (Strip r).domRestrict Λ = fun w => F w := by
      funext w
      exact hΛF w.1 w.2
    rw [this]
    exact F.continuous
  have hexp : ∀ w ∈ Strip r, exp (Λ w) = h (exp w) := by
    intro w hw
    rw [hΛF w hw]
    exact congrArg Subtype.val (congrFun hF ⟨w, hw⟩)
  have h1 : ∀ w ∈ Strip r, w + 2 * π * I ∈ Strip r := fun w hw => by simpa using shift_Strip hw 1
  set Δ : ℂ → ℂ := fun w => Λ (w + 2 * π * I) - Λ w with hΔ
  have hΔc : ContinuousOn Δ (Strip r) :=
    (hΛc.comp (continuous_add_const _).continuousOn h1).sub hΛc
  have hΔ1 : ∀ w ∈ Strip r, exp (Δ w) = 1 := by
    intro w hw
    rw [hΔ, exp_sub, hexp _ (h1 w hw), hexp w hw, exp_periodic w, div_self (h0 _ (exp_Strip hr hw))]
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (hΔ1 a0 ha0)
  have hstep : ∀ w ∈ Strip r, Λ (w + 2 * π * I) = Λ w + k * (2 * π * I) := by
    intro w hw
    have := const_of_exp_one (convex_Strip r).isPreconnected hΔc hΔ1 hw ha0
    rw [hk] at this
    rw [← this, hΔ]
    ring
  refine ⟨Λ, k, hΛc, hexp, fun w hw n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hw' := shift_Strip hw (n : ℤ)
    have e : w + (((n : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) = w + ((n : ℤ) : ℂ) * (2 * π * I) + 2 * π * I := by
      push_cast; ring
    rw [e, hstep _ hw', ih]
    push_cast; ring
  | pred n ih =>
    have hw' := shift_Strip hw (-(n : ℤ) - 1)
    have e : w + ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I) =
        w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I := by
      push_cast; ring
    have := hstep _ hw'
    rw [← e, ih] at this
    have e2 := eq_sub_of_add_eq this.symm
    rw [e2]
    push_cast; ring

/-- The mean of `log ‖h‖` on a circle is the winding number times `log ρ`, when `‖h‖ → 1` at the outer circle. -/
theorem ring_mean {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (Ann r 1))
    (h0 : ∀ z ∈ Ann r 1, h z ≠ 0) (h1 : ∀ z ∈ Ann r 1, ‖h z‖ < 1)
    (hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ Ann r 1, ρ < ‖z‖ → 1 - ε < ‖h z‖)
    {Λ : ℂ → ℂ} {k : ℤ} (hΛc : ContinuousOn Λ (Strip r)) (hexp : ∀ w ∈ Strip r, exp (Λ w) = h (exp w))
    (hper : ∀ w ∈ Strip r, ∀ n : ℤ, Λ (w + n * (2 * π * I)) = Λ w + n * (k * (2 * π * I))) :
    ∀ ρ ∈ Ioo r 1, ∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 ρ θ)‖ = 2 * π * (k * Real.log ρ) := by
  have hU : IsOpen (Ann r 1) := isOpen_ann r 1
  have hΛd : ∀ w0 ∈ Strip r, DifferentiableAt ℂ Λ w0 := by
    intro w0 hw0
    have hne : ∀ w ∈ Strip r, h (exp w) ≠ 0 := fun w hw => h0 _ (exp_Strip hr hw)
    set g : ℂ → ℂ := fun w => Λ w0 + log (h (exp w) / h (exp w0)) with hg
    have hgd : DifferentiableAt ℂ g w0 := by
      refine (differentiableAt_const _).add (DifferentiableAt.clog ?_ ?_)
      · exact ((hd.differentiableAt (hU.mem_nhds (exp_Strip hr hw0))).comp w0 differentiableAt_exp).div_const _
      · rw [div_self (hne w0 hw0)]
        exact one_mem_slitPlane
    refine hgd.congr_of_eventuallyEq ?_
    have hca : ContinuousAt Λ w0 := hΛc.continuousAt ((isOpen_Strip r).mem_nhds hw0)
    have hev : ∀ᶠ w in 𝓝 w0, ‖Λ w - Λ w0‖ < π := by
      have := (hca.sub continuousAt_const).norm.tendsto (x := w0) (f := fun w => ‖Λ w - Λ w0‖)
      rw [sub_self, norm_zero] at this
      exact this.eventually_lt_const Real.pi_pos
    filter_upwards [hev, (isOpen_Strip r).mem_nhds hw0] with w hw hS
    have him : |(Λ w - Λ w0).im| < π := (abs_im_le_norm _).trans_lt hw
    rw [hg]
    simp only []
    rw [← hexp w hS, ← hexp w0 hw0, ← exp_sub, log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le]
    ring
  set Q : ℂ → ℂ := fun z => Λ (log z) - k * log z with hQ
  have hQd : DifferentiableOn ℂ Q (Ann r 1) := by
    intro z0 hz0
    have hz00 : z0 ≠ 0 := norm_pos_iff.1 (hr.trans hz0.1)
    set ℓ : ℂ → ℂ := fun z => log (z / z0) + log z0 with hℓ
    have hℓ0 : ℓ z0 = log z0 := by simp [hℓ, div_self hz00]
    have hℓd : DifferentiableAt ℂ ℓ z0 := by
      refine (DifferentiableAt.clog (differentiableAt_id.div_const z0) ?_).add_const _
      show z0 / z0 ∈ slitPlane
      rw [div_self hz00]
      exact one_mem_slitPlane
    have hℓS : ℓ z0 ∈ Strip r := hℓ0 ▸ log_Strip hr hz0
    have hgd : DifferentiableAt ℂ (fun z => Λ (ℓ z) - k * ℓ z) z0 :=
      ((hΛd _ hℓS).comp z0 hℓd).sub (hℓd.const_mul _)
    refine (hgd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hz0, hℓd.continuousAt.preimage_mem_nhds ((isOpen_Strip r).mem_nhds hℓS)] with z hz hS
    have hz' : z ≠ 0 := norm_pos_iff.1 (hr.trans hz.1)
    have hel : exp (log z) = exp (ℓ z) := by
      rw [hℓ]
      simp only []
      rw [exp_add, exp_log hz', exp_log (div_ne_zero hz' hz00), exp_log hz00, div_mul_cancel₀ _ hz00]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hel
    show Λ (log z) - k * log z = Λ (ℓ z) - k * ℓ z
    rw [hn, hper _ hS n]
    ring
  have hQre : ∀ z ∈ Ann r 1, (Q z).re = Real.log ‖h z‖ - k * Real.log ‖z‖ := by
    intro z hz
    have hz' : z ≠ 0 := norm_pos_iff.1 (hr.trans hz.1)
    have e1 : exp (Λ (log z)) = h z := by rw [hexp _ (log_Strip hr hz), exp_log hz']
    have e2 : (Λ (log z)).re = Real.log ‖h z‖ := by rw [← e1, norm_exp, Real.log_exp]
    have e3 : ((k : ℂ) * log z).re = k * Real.log ‖z‖ := by simp [mul_re, log_re]
    simp only [hQ, sub_re, e2, e3]
  have hlc : ContinuousOn (fun z => Real.log ‖h z‖) (Ann r 1) :=
    hd.continuousOn.norm.log fun z hz => (norm_pos_iff.2 (h0 z hz)).ne'
  have hQint : ∀ ρ ∈ Ioo r 1, (∫ θ in (0 : ℝ)..2 * π, Q (circleMap 0 ρ θ)).re =
      (∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 ρ θ)‖) - 2 * π * (k * Real.log ρ) := by
    intro ρ hρ
    have h2 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := 2 * π)
      (f := fun θ => Q (circleMap 0 ρ θ)) ((cm_cont hr hρ hQd.continuousOn).intervalIntegrable _ _)
    simp only [reCLM_apply] at h2
    rw [← h2]
    have h3 : ∀ θ : ℝ, (Q (circleMap 0 ρ θ)).re = Real.log ‖h (circleMap 0 ρ θ)‖ - k * Real.log ρ := by
      intro θ
      rw [hQre _ (cm_mem hr hρ θ), norm_cm (hr.le.trans hρ.1.le)]
    simp only [h3]
    rw [intervalIntegral.integral_sub ((cm_cont hr hρ hlc).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  intro ρ hρ
  set c := (∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 ρ θ)‖) - 2 * π * (k * Real.log ρ) with hc
  suffices c = 0 by
    rw [hc, sub_eq_zero] at this
    exact this
  have hall : ∀ σ ∈ Ioo r 1,
      (∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 σ θ)‖) - 2 * π * (k * Real.log σ) = c := by
    intro σ hσ
    rw [← hQint σ hσ, circ_const hr hQd hσ hρ, hQint ρ hρ]
  have hsmall : ∀ δ > 0, |c| ≤ 2 * π * δ + 2 * π * (|(k : ℝ)| * δ) := by
    intro δ hδ
    have hε : 0 < 1 - Real.exp (-δ) := by
      have := Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ)
      linarith
    obtain ⟨ρ1, hρ1, h2⟩ := hout _ hε
    set σ := (max (max r ρ1) (Real.exp (-δ)) + 1) / 2 with hσ
    have hm : max (max r ρ1) (Real.exp (-δ)) < 1 :=
      max_lt (max_lt (hρ.1.trans hρ.2) hρ1) (Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ))
    have hmσ : max (max r ρ1) (Real.exp (-δ)) < σ := by rw [hσ]; linarith
    have hσ1 : σ < 1 := by rw [hσ]; linarith
    have hσI : σ ∈ Ioo r 1 := ⟨(le_max_left r ρ1).trans_lt ((le_max_left _ _).trans_lt hmσ), hσ1⟩
    have hlogσ : |Real.log σ| ≤ δ := by
      have h3 : -δ < Real.log σ := by
        rw [Real.lt_log_iff_exp_lt (hr.trans hσI.1)]
        exact (le_max_right _ _).trans_lt hmσ
      have h4 := Real.log_neg (hr.trans hσI.1) hσ1
      rw [abs_le]
      constructor <;> linarith
    have hI : |∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 σ θ)‖| ≤ 2 * π * δ := by
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := δ)
        (f := fun θ => Real.log ‖h (circleMap 0 σ θ)‖) (fun θ _ => ?_)
      · rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at h3
        linarith
      · have hz := cm_mem hr hσI θ
        have h5 : Real.exp (-δ) < ‖h (circleMap 0 σ θ)‖ := by
          have := h2 _ hz (by
            rw [norm_cm (hr.le.trans hσI.1.le)]
            exact (le_max_right r ρ1).trans_lt ((le_max_left _ _).trans_lt hmσ))
          linarith
        have h6 : -δ < Real.log ‖h (circleMap 0 σ θ)‖ := by
          rw [Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h5)]
          exact h5
        have h7 := Real.log_neg ((Real.exp_pos _).trans h5) (h1 _ hz)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    rw [← hall σ hσI]
    refine (abs_sub _ _).trans (add_le_add hI ?_)
    rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogσ (abs_nonneg _)) Real.two_pi_pos.le
  by_contra hcne
  have hcpos : 0 < |c| := abs_pos.2 hcne
  set K := 2 * π * (1 + |(k : ℝ)|) with hK
  have hKpos : 0 < K := mul_pos Real.two_pi_pos (by positivity)
  have h8 := hsmall (|c| / (2 * K)) (by positivity)
  have h9 : 2 * π * (|c| / (2 * K)) + 2 * π * (|(k : ℝ)| * (|c| / (2 * K))) = K * (|c| / (2 * K)) := by
    rw [hK]; ring
  have h10 : K * (|c| / (2 * K)) = |c| / 2 := by field_simp
  rw [h9, h10] at h8
  linarith

/-- A map of rings, outer circle to outer circle, with a right inverse near the outer circle, has degree one. -/
theorem deg_one {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 0 < R) (hR1 : R < 1) {h q : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (Ann r 1)) (h0 : ∀ z ∈ Ann r 1, h z ≠ 0) (h1 : ∀ z ∈ Ann r 1, ‖h z‖ < 1)
    (hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ Ann r 1, ρ < ‖z‖ → 1 - ε < ‖h z‖)
    (qc : ContinuousOn q (Ann R 1)) (qm : MapsTo q (Ann R 1) (Ann r 1)) (hq : ∀ w ∈ Ann R 1, h (q w) = w) :
    ∀ ρ ∈ Ioo r 1, ∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 ρ θ)‖ = 2 * π * Real.log ρ := by
  obtain ⟨Λ, k, hΛc, hexp, hper⟩ := strip_lift hr hr1 hd.continuousOn h0
  have q0 : ∀ z ∈ Ann R 1, q z ≠ 0 := fun z hz => norm_pos_iff.1 (hr.trans (qm hz).1)
  obtain ⟨M, k', hMc, hMexp, hMper⟩ := strip_lift hR hR1 qc q0
  have hmean := ring_mean hr hd h0 h1 hout hΛc hexp hper
  have hMS : ∀ v ∈ Strip R, M v ∈ Strip r := by
    intro v hv
    have h2 := qm (exp_Strip hR hv)
    rw [← hMexp v hv] at h2
    refine ⟨?_, ?_⟩
    · have := h2.1
      rw [norm_exp] at this
      exact (Real.log_lt_iff_lt_exp hr).2 this
    · have := h2.2
      rw [norm_exp] at this
      exact Real.exp_lt_one_iff.1 this
  set Δ : ℂ → ℂ := fun v => Λ (M v) - v with hΔ
  have hΔc : ContinuousOn Δ (Strip R) := (hΛc.comp hMc hMS).sub continuousOn_id
  have hΔ1 : ∀ v ∈ Strip R, exp (Δ v) = 1 := by
    intro v hv
    rw [hΔ, exp_sub, hexp _ (hMS v hv), hMexp v hv, hq _ (exp_Strip hR hv), div_self (exp_ne_zero v)]
  have hlogR : Real.log R < 0 := Real.log_neg hR hR1
  set v0 : ℂ := ((Real.log R / 2 : ℝ) : ℂ) with hv0
  have hv0S : v0 ∈ Strip R := by
    constructor <;> rw [hv0, ofReal_re] <;> linarith
  have hv1S : v0 + 2 * π * I ∈ Strip R := by simpa using shift_Strip hv0S 1
  have hkk : k' * k = 1 := by
    have h2 := const_of_exp_one (convex_Strip R).isPreconnected hΔc hΔ1 hv1S hv0S
    have h3 : M (v0 + 2 * π * I) = M v0 + (k' : ℂ) * (2 * π * I) := by
      simpa using hMper v0 hv0S 1
    have h4 : Λ (M v0 + (k' : ℂ) * (2 * π * I)) = Λ (M v0) + (k' : ℂ) * ((k : ℂ) * (2 * π * I)) :=
      hper _ (hMS v0 hv0S) k'
    simp only [hΔ] at h2
    rw [h3, h4] at h2
    have h5 : ((k' : ℂ) * k) * (2 * π * I) = 1 * (2 * π * I) := by linear_combination h2
    have h6 := mul_right_cancel₀ two_pi_I_ne_zero h5
    exact_mod_cast h6
  intro ρ hρ
  have hk0 : 0 ≤ k := by
    have h2 := hmean ρ hρ
    have h3 : ∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 ρ θ)‖ ≤ 0 := by
      have := circ_le hr hρ (a := fun z => Real.log ‖h z‖) (b := fun _ => (0 : ℝ))
        (hd.continuousOn.norm.log fun z hz => (norm_pos_iff.2 (h0 z hz)).ne') continuousOn_const
        (fun z hz _ => Real.log_nonpos (norm_nonneg _) (h1 z hz).le)
      simpa using this
    rw [h2] at h3
    have hl : Real.log ρ < 0 := Real.log_neg (hr.trans hρ.1) hρ.2
    have h4 : (k : ℝ) * Real.log ρ ≤ 0 := by
      by_contra h5
      exact absurd h3 (not_le.2 (mul_pos Real.two_pi_pos (not_le.1 h5)))
    have h6 : (0 : ℝ) ≤ k := by
      by_contra h7
      exact absurd h4 (not_le.2 (mul_pos_of_neg_of_neg (not_le.1 h7) hl))
    exact_mod_cast h6
  have hk1 : k = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hkk with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h2
    · omega
  rw [hmean ρ hρ, hk1]
  simp

/-- Harnack at the centre of the disc. -/
theorem harnack {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball 0 1)) {d : ℝ} (hd : 0 < d) (hL0 : L 0 = ((-d : ℝ) : ℂ))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0) {ρ0 : ℝ} (hρ1 : ρ0 < 1) {ζ : ℂ} (hζ : ‖ζ‖ ≤ ρ0) :
    -(L ζ).re ≤ (1 + ρ0) / (1 - ρ0) * d := by
  have hρ0 : 0 ≤ ρ0 := (norm_nonneg _).trans hζ
  have hζ1 : ‖ζ‖ < 1 := hζ.trans_lt hρ1
  set w : ℂ → ℂ := fun z => -L z with hw
  have hwre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (w z).re := fun z hz => by
    simp only [hw, neg_re]; linarith [hre z hz]
  have hne : ∀ z ∈ ball (0 : ℂ) 1, w z + d ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    rw [add_re, ofReal_re, zero_re] at this
    linarith [hwre z hz]
  set q : ℂ → ℂ := fun z => (w z - d) / (w z + d) with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) := (hL.neg.sub_const _).div (hL.neg.add_const _) hne
  have hqm : MapsTo q (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, hq]
    simp only []
    rw [norm_div, div_le_one (norm_pos_iff.2 (hne z hz)), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    have h2 := mul_nonneg hd.le (hwre z hz)
    simp only [sub_re, add_re, sub_im, add_im, ofReal_re, ofReal_im, sub_zero, add_zero]
    nlinarith
  have hq0 : q 0 = 0 := by
    have : w 0 = d := by simp [hw, hL0]
    simp [hq, this]
  have h3 : ‖q ζ‖ ≤ ‖ζ‖ := Complex.norm_le_norm_of_mapsTo_ball hqd hqm hq0 hζ1
  have hζb : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hζ1
  have h4 : w ζ * (1 - q ζ) = d * (1 + q ζ) := by
    have h5 := hne ζ hζb
    simp only [hq]
    field_simp
    ring
  have h6 : ‖w ζ‖ * (1 - ρ0) ≤ d * (1 + ρ0) := by
    have h7 : 1 - ρ0 ≤ ‖1 - q ζ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (q ζ)
      rw [norm_one] at this
      linarith
    have h8 : ‖1 + q ζ‖ ≤ 1 + ρ0 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; linarith
    have h9 := congrArg norm h4
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at h9
    calc ‖w ζ‖ * (1 - ρ0) ≤ ‖w ζ‖ * ‖1 - q ζ‖ := mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
      _ = d * ‖1 + q ζ‖ := h9
      _ ≤ d * (1 + ρ0) := mul_le_mul_of_nonneg_left h8 hd.le
  have h10 : -(L ζ).re ≤ ‖w ζ‖ := by
    have := re_le_norm (w ζ)
    simpa [hw] using this
  refine h10.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-! ### The drop of the modulus -/

/-- The modulus drop between two nested hulls, from a Green function of each and the relation between them. -/
theorem drop {D : ℂ → ℂ} (hDd : DifferentiableOn ℂ D (ball 0 1)) {Kt Ku : Set ℂ} {mt mu : ℝ} {f g : ℂ → ℂ}
    (hf : RingMap Kt mt f) (hg : RingMap Ku mu g) (hsub : Kt ⊆ Ku) (hKu : IsCompact Ku) (hKu1 : Ku ⊆ ball 0 1)
    {Vt Vu : Set ℂ} (hVt : ∀ x ∈ ball (0 : ℂ) 1, x ∉ Kt → D x ∈ Vt) (hVu : ∀ x ∈ ball (0 : ℂ) 1, x ∉ Ku → D x ∈ Vu)
    (hDVu : ∀ x ∈ ball (0 : ℂ) 1, D x ∈ Vu → x ∉ Ku)
    {Jt Ju : ℂ → ℂ} (hJtd : DifferentiableOn ℂ Jt Vt) (hJud : DifferentiableOn ℂ Ju Vu)
    (hJt1 : ∀ w ∈ Vt, ‖Jt w‖ ≤ 1) (hJu1 : ∀ w ∈ Vu, ‖Ju w‖ < 1) (hJu0 : ∀ w ∈ Vu, Ju w ≠ 0)
    (hcl : ∀ ρ < 1, IsClosed {w | w ∈ Vu ∧ ‖Ju w‖ ≤ ρ})
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball 0 1)) {d : ℝ} (hd : 0 < d) (hL0 : L 0 = ((-d : ℝ) : ℂ))
    (hLre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0) (hJ : ∀ w ∈ Vu, Jt w = Ju w * exp (L (Ju w)))
    {σ ρ0 : ℝ} (hσ : σ < 1) (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 < 1)
    (hfar : ∀ x ∈ ball (0 : ℂ) 1, σ ≤ ‖x‖ → D x ∈ Vt → ‖Jt (D x)‖ ≤ ρ0)
    (hfaru : ∀ x ∈ ball (0 : ℂ) 1, σ ≤ ‖x‖ → D x ∈ Vu → ‖Ju (D x)‖ ≤ ρ0)
    {N : ℕ} (hN : ρ0 ^ N ≤ Real.exp (-mt)) : mt - mu ≤ N * ((1 + ρ0) / (1 - ρ0) * d) := by
  set r := Real.exp (-mu) with hr_def
  set s := Real.exp (-mt) with hs_def
  have hr : 0 < r := Real.exp_pos _
  have hs : 0 < s := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr_def, Real.exp_lt_one_iff]; linarith [hg.pos]
  have hs1 : s < 1 := by rw [hs_def, Real.exp_lt_one_iff]; linarith [hf.pos]
  set φ := Function.invFunOn f (Ann s 1) with hφ
  have hφd : DifferentiableOn ℂ φ (ball 0 1 \ Kt) := differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij
  have hgm : MapsTo g (Ann r 1) (ball 0 1 \ Kt) := fun z hz =>
    ⟨(hg.bij.mapsTo hz).1, fun h => (hg.bij.mapsTo hz).2 (hsub h)⟩
  set h : ℂ → ℂ := φ ∘ g with hh
  have hhd : DifferentiableOn ℂ h (Ann r 1) := hφd.comp hg.diff hgm
  have hhm : MapsTo h (Ann r 1) (Ann s 1) := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hgm hz)
  have hfh : ∀ z ∈ Ann r 1, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hgm hz)
  have hhout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ Ann r 1, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r0, hr0, h2⟩ := inv_out hf hε
    obtain ⟨ρ, hρ, h3⟩ := hg.out (1 - r0) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => h2 _ (hgm hz) ?_⟩
    have := h3 z hz hzρ
    linarith
  -- the Green function bounds the harmonic function of the ring
  have hfV : ∀ w ∈ Ann s 1, D (f w) ∈ Vt := fun w hw => hVt _ (hf.bij.mapsTo hw).1 (hf.bij.mapsTo hw).2
  have hJf : DifferentiableOn ℂ (fun w => Jt (D (f w))) (Ann s 1) :=
    hJtd.comp (hDd.comp hf.diff fun w hw => (hf.bij.mapsTo hw).1) hfV
  have hmax : ∀ w ∈ Ann s 1, ‖w * Jt (D (f w)) ^ N‖ ≤ s := by
    refine ann_le (Φ := fun w => w * Jt (D (f w)) ^ N) hs.le (differentiableOn_id.mul (hJf.pow N)) ?_ ?_
    · intro ε hε
      refine ⟨s + ε, by linarith, fun w hw hwa => ?_⟩
      rw [norm_mul, norm_pow]
      calc ‖w‖ * ‖Jt (D (f w))‖ ^ N ≤ ‖w‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hJt1 _ (hfV w hw))) (norm_nonneg _)
        _ ≤ s + ε := by rw [mul_one]; exact hwa.le
    · intro ε hε
      obtain ⟨ρ, hρ, h2⟩ := hf.out (1 - σ) (by linarith)
      refine ⟨ρ, hρ, fun w hw hwρ => ?_⟩
      have h3 : σ ≤ ‖f w‖ := by
        have := h2 w hw hwρ
        linarith
      rw [norm_mul, norm_pow]
      calc ‖w‖ * ‖Jt (D (f w))‖ ^ N ≤ 1 * ρ0 ^ N :=
            mul_le_mul hw.2.le (pow_le_pow_left₀ (norm_nonneg _)
              (hfar _ (hf.bij.mapsTo hw).1 h3 (hfV w hw)) N) (pow_nonneg (norm_nonneg _) N) zero_le_one
        _ ≤ s + ε := by rw [one_mul]; linarith
  -- the pieces on the ring of the longer stub
  have hpV : ∀ z ∈ Ann r 1, D (g z) ∈ Vu := fun z hz => hVu _ (hg.bij.mapsTo hz).1 (hg.bij.mapsTo hz).2
  have hDg : DifferentiableOn ℂ (fun z => D (g z)) (Ann r 1) :=
    hDd.comp hg.diff fun z hz => (hg.bij.mapsTo hz).1
  set a : ℂ → ℂ := fun z => Ju (D (g z)) with ha
  have had : DifferentiableOn ℂ a (Ann r 1) := hJud.comp hDg hpV
  have ham : MapsTo a (Ann r 1) (ball 0 1) := fun z hz => mem_ball_zero_iff.2 (hJu1 _ (hpV z hz))
  have ha0 : ∀ z ∈ Ann r 1, 0 < ‖a z‖ := fun z hz => norm_pos_iff.2 (hJu0 _ (hpV z hz))
  set H : ℂ → ℂ := fun z => L (a z) with hH
  have hHd : DifferentiableOn ℂ H (Ann r 1) := hL.comp had ham
  have hh0 : ∀ z ∈ Ann r 1, 0 < ‖h z‖ := fun z hz => hs.trans (hhm hz).1
  have hpt : ∀ z ∈ Ann r 1, Real.log ‖h z‖ + mt ≤ N * (-Real.log ‖a z‖ + -(H z).re) := by
    intro z hz
    have h2 := hmax _ (hhm hz)
    have e1 : Jt (D (f (h z))) = a z * exp (H z) := by
      rw [hfh z hz]
      exact hJ _ (hpV z hz)
    rw [e1, norm_mul, norm_pow, norm_mul, norm_exp] at h2
    have h3 : 0 < ‖h z‖ * (‖a z‖ * Real.exp (H z).re) ^ N :=
      mul_pos (hh0 z hz) (pow_pos (mul_pos (ha0 z hz) (Real.exp_pos _)) _)
    have h4 := Real.log_le_log h3 h2
    rw [Real.log_mul (hh0 z hz).ne' (pow_pos (mul_pos (ha0 z hz) (Real.exp_pos _)) _).ne', Real.log_pow,
      Real.log_mul (ha0 z hz).ne' (Real.exp_pos _).ne', Real.log_exp, hs_def, Real.log_exp] at h4
    linarith
  -- degree one
  have hdeg : ∀ ρ ∈ Ioo r 1, ∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 ρ θ)‖ = 2 * π * Real.log ρ := by
    obtain ⟨σu, hσu1, hσu⟩ : ∃ σu < 1, ∀ x ∈ Ku, ‖x‖ ≤ σu := by
      rcases Ku.eq_empty_or_nonempty with he | hne
      · exact ⟨0, one_pos, by rw [he]; exact fun _ h => h.elim⟩
      · obtain ⟨x, hx, hmx⟩ := hKu.exists_isMaxOn hne continuous_norm.continuousOn
        exact ⟨‖x‖, mem_ball_zero_iff.1 (hKu1 hx), fun y hy => hmx hy⟩
    obtain ⟨ρ1, hρ1', h2⟩ := hf.out (1 - σu) (by linarith)
    set R := max (max ρ1 s) (1 / 2) with hR
    have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hR1 : R < 1 := max_lt (max_lt hρ1' hs1) (by norm_num)
    have hRs : Ann R 1 ⊆ Ann s 1 := fun w hw =>
      ⟨((le_max_right ρ1 s).trans (le_max_left _ _)).trans_lt hw.1, hw.2⟩
    have hfu : MapsTo f (Ann R 1) (ball 0 1 \ Ku) := by
      intro w hw
      refine ⟨(hf.bij.mapsTo (hRs hw)).1, fun hK => ?_⟩
      have h3 := h2 w (hRs hw) (((le_max_left ρ1 s).trans (le_max_left _ _)).trans_lt hw.1)
      linarith [hσu _ hK]
    set q : ℂ → ℂ := Function.invFunOn g (Ann r 1) ∘ f with hq
    have hqc : ContinuousOn q (Ann R 1) :=
      (differentiableOn_inv (isOpen_ann _ _) hg.diff hg.bij).continuousOn.comp
        (hf.diff.continuousOn.mono hRs) hfu
    have hqm : MapsTo q (Ann R 1) (Ann r 1) := fun w hw => hg.bij.surjOn.mapsTo_invFunOn (hfu hw)
    have hhq : ∀ w ∈ Ann R 1, h (q w) = w := by
      intro w hw
      show φ (g (Function.invFunOn g (Ann r 1) (f w))) = w
      rw [hg.bij.surjOn.rightInvOn_invFunOn (hfu hw)]
      exact hf.bij.injOn.leftInvOn_invFunOn (hRs hw)
    exact deg_one hr hr1 hR0 hR1 hhd (fun z hz => norm_pos_iff.1 (hh0 z hz)) (fun z hz => (hhm hz).2) hhout
      hqc hqm hhq
  -- the Green function of the longer stub vanishes at the inner circle
  have hinner : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ ρ1 > r, ∀ z ∈ Ann r 1, ‖z‖ < ρ1 → 1 - ε < ‖a z‖ := by
    intro ε hε
    set ρ := (r + 1) / 2 with hρ
    have hρI : ρ ∈ Ioo r 1 := by constructor <;> rw [hρ] <;> linarith
    obtain ⟨r', hr', h2⟩ := hg.back ρ hρI.2
    set r'' := max r' 0 with hr''
    have hr''1 : r'' < 1 := max_lt hr' one_pos
    have hcb : closedBall (0 : ℂ) r'' ⊆ ball 0 1 := closedBall_subset_ball hr''1
    set S := closedBall (0 : ℂ) r'' ∩ D ⁻¹' {w | w ∈ Vu ∧ ‖Ju w‖ ≤ 1 - ε} with hS
    have hSc : IsCompact S := by
      refine (isCompact_closedBall (0 : ℂ) r'').of_isClosed_subset ?_ inter_subset_left
      exact (hDd.continuousOn.mono hcb).preimage_isClosed_of_isClosed isClosed_closedBall
        (hcl _ (by linarith [hε.1]))
    have hSK : S ⊆ ball 0 1 \ Ku := fun x hx => ⟨hcb hx.1, hDVu x (hcb hx.1) hx.2.1⟩
    set T := Function.invFunOn g (Ann r 1) '' S with hT
    have hTc : IsCompact T := hSc.image_of_continuousOn
      ((differentiableOn_inv (isOpen_ann _ _) hg.diff hg.bij).continuousOn.mono hSK)
    have hTA : T ⊆ Ann r 1 := image_subset_iff.2 fun x hx => hg.bij.surjOn.mapsTo_invFunOn (hSK hx)
    have hmem : ∀ z ∈ Ann r 1, ‖z‖ ≤ ρ → ‖a z‖ ≤ 1 - ε → z ∈ T := by
      intro z hz hzρ haz
      have h3 : ‖g z‖ ≤ r' := by
        by_contra h4
        exact absurd (h2 z hz (not_le.1 h4)) (not_lt.2 hzρ)
      refine ⟨g z, ⟨mem_closedBall_zero_iff.2 (h3.trans (le_max_left _ _)), hpV z hz, haz⟩, ?_⟩
      exact hg.bij.injOn.leftInvOn_invFunOn hz
    obtain ⟨μ, hμ, h5⟩ : ∃ μ > r, ∀ z ∈ T, μ ≤ ‖z‖ := by
      rcases T.eq_empty_or_nonempty with he | hne
      · exact ⟨1, hr1, by rw [he]; exact fun _ h => h.elim⟩
      · obtain ⟨x, hx, hmx⟩ := hTc.exists_isMinOn hne continuous_norm.continuousOn
        exact ⟨‖x‖, (hTA hx).1, fun y hy => hmx hy⟩
    refine ⟨min μ ρ, lt_min hμ hρI.1, fun z hz hzm => ?_⟩
    by_contra h6
    have h7 := h5 z (hmem z hz (hzm.le.trans (min_le_right _ _)) (not_lt.1 h6))
    exact absurd (hzm.trans_le (min_le_left _ _)) (not_lt.2 h7)
  -- the mean of the harmonic part
  set C := (1 + ρ0) / (1 - ρ0) * d with hC
  have hHc : ContinuousOn (fun z => -(H z).re) (Ann r 1) :=
    (continuous_re.comp_continuousOn hHd.continuousOn).neg
  have hHre : ∀ ρ ∈ Ioo r 1, ∫ θ in (0 : ℝ)..2 * π, -(H (circleMap 0 ρ θ)).re =
      -(∫ θ in (0 : ℝ)..2 * π, H (circleMap 0 ρ θ)).re := by
    intro ρ hρ
    have h2 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := 2 * π)
      (f := fun θ => H (circleMap 0 ρ θ)) ((cm_cont hr hρ hHd.continuousOn).intervalIntegrable _ _)
    simp only [reCLM_apply] at h2
    rw [intervalIntegral.integral_neg, h2]
  have hHmean : ∀ ρ ∈ Ioo r 1, ∫ θ in (0 : ℝ)..2 * π, -(H (circleMap 0 ρ θ)).re ≤ 2 * π * C := by
    intro ρ hρ
    obtain ⟨ρ1, hρ1', h2⟩ := hg.out (1 - σ) (by linarith)
    set τ' := (max r ρ1 + 1) / 2 with hτ
    have hm : max r ρ1 < 1 := max_lt hr1 hρ1'
    have hmτ : max r ρ1 < τ' := by rw [hτ]; linarith
    have hτI : τ' ∈ Ioo r 1 := ⟨(le_max_left _ _).trans_lt hmτ, by rw [hτ]; linarith⟩
    rw [hHre ρ hρ, circ_const hr hHd hρ hτI, ← hHre τ' hτI]
    have h3 := circ_le hr hτI (a := fun z => -(H z).re) (b := fun _ => C) hHc continuousOn_const (by
      intro z hz hzτ
      have h4 : σ ≤ ‖g z‖ := by
        have := h2 z hz (hzτ ▸ (le_max_right _ _).trans_lt hmτ)
        linarith
      exact harnack hL hd hL0 hLre hρ1 (hfaru _ (hg.bij.mapsTo hz).1 h4 (hpV z hz)))
    simpa using h3
  -- conclusion
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set η := δ / (N + 1) with hη
  have hη0 : 0 < η := div_pos hδ (by positivity)
  set ε := 1 - Real.exp (-η) with hε
  have hεI : ε ∈ Ioo (0 : ℝ) 1 := by
    have h1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hη0)
    have h2 := Real.exp_pos (-η)
    constructor <;> rw [hε] <;> linarith
  obtain ⟨ρ1, hρ1', h2⟩ := hinner ε hεI
  set ρ := (r + min ρ1 1) / 2 with hρ
  have hm : r < min ρ1 1 := lt_min hρ1' hr1
  have hρI : ρ ∈ Ioo r 1 := by
    have := min_le_right ρ1 1
    constructor <;> rw [hρ] <;> linarith
  have hρρ1 : ρ < ρ1 := by
    have := min_le_left ρ1 1
    rw [hρ]; linarith
  have hac : ContinuousOn (fun z => -Real.log ‖a z‖) (Ann r 1) :=
    (had.continuousOn.norm.log fun z hz => (ha0 z hz).ne').neg
  have hlc : ContinuousOn (fun z => Real.log ‖h z‖) (Ann r 1) :=
    hhd.continuousOn.norm.log fun z hz => (hh0 z hz).ne'
  have hA : ∫ θ in (0 : ℝ)..2 * π, -Real.log ‖a (circleMap 0 ρ θ)‖ ≤ 2 * π * η := by
    have h3 := circ_le hr hρI (a := fun z => -Real.log ‖a z‖) (b := fun _ => η) hac continuousOn_const (by
      intro z hz hzρ
      have h4 := h2 z hz (hzρ ▸ hρρ1)
      have h5 : Real.exp (-η) < ‖a z‖ := by rw [hε] at h4; linarith
      have h6 : -η < Real.log ‖a z‖ := by
        rw [Real.lt_log_iff_exp_lt (ha0 z hz)]
        exact h5
      linarith)
    simpa using h3
  have hsum : ∫ θ in (0 : ℝ)..2 * π, (Real.log ‖h (circleMap 0 ρ θ)‖ + mt) ≤
      ∫ θ in (0 : ℝ)..2 * π, (N : ℝ) * (-Real.log ‖a (circleMap 0 ρ θ)‖ + -(H (circleMap 0 ρ θ)).re) :=
    circ_le hr hρI (a := fun z => Real.log ‖h z‖ + mt) (b := fun z => (N : ℝ) * (-Real.log ‖a z‖ + -(H z).re))
      (hlc.add continuousOn_const) (continuousOn_const.mul (hac.add hHc)) (fun z hz _ => hpt z hz)
  rw [intervalIntegral.integral_add ((cm_cont hr hρI hlc).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((cm_cont hr hρI hac).intervalIntegrable _ _)
      ((cm_cont hr hρI hHc).intervalIntegrable _ _), hdeg ρ hρI, sub_zero, smul_eq_mul] at hsum
  have h7 : 2 * π * (Real.log ρ + mt) ≤ 2 * π * (N * (η + C)) := by
    have h8 := mul_le_mul_of_nonneg_left (add_le_add hA (hHmean ρ hρI)) (Nat.cast_nonneg (α := ℝ) N)
    calc 2 * π * (Real.log ρ + mt) = 2 * π * Real.log ρ + 2 * π * mt := by ring
      _ ≤ _ := hsum
      _ ≤ N * (2 * π * η + 2 * π * C) := h8
      _ = 2 * π * (N * (η + C)) := by ring
  have h9 := le_of_mul_le_mul_left h7 Real.two_pi_pos
  have h10 : -mu ≤ Real.log ρ := by
    have := Real.log_le_log hr hρI.1.le
    rwa [hr_def, Real.log_exp] at this
  have h11 : (N : ℝ) * η ≤ δ := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_add] at h9
  linarith

end IGBlueprint.QClock
