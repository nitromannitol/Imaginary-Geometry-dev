import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N17_2
import InteractingSLE.Foundations.Topology.Jordan.Complex

/-!
# 79.1: the inner edge of a strip read in the strip of an earlier cut

`Φ` reads the strip of a longer cut in the strip of a shorter one (`Q ∘ Φ = P`). Then one height of the inner edge only is read at
the tip of the line (`height_unique`), no interval of the inner edge is read at one point (`not_const_on_edge`), and a generated ray
does not run an arc twice (`no_retrace`).
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Lib.N79_1RingEdge

open Set Filter Topology Complex Metric
open scoped Real Classical

/-- One full turn. -/
def τ : ℂ := 2 * π * I

def strip (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m}

lemma isOpen_strip (m : ℝ) : IsOpen (strip m) := isOpen_Ioo.preimage continuous_re

lemma convex_strip (m : ℝ) : Convex ℝ (strip m) := (convex_Ioo (0 : ℝ) m).linear_preimage reLm

lemma add_int_re (w : ℂ) (n : ℤ) : (w + n * τ).re = w.re := by simp [τ]

lemma add_int_im (w : ℂ) (n : ℤ) : (w + n * τ).im = w.im + n * (2 * π) := by simp [τ]

lemma add_int_mem {m : ℝ} {w : ℂ} (hw : w ∈ strip m) (n : ℤ) : w + n * τ ∈ strip m := by
  show (w + n * τ).re ∈ Ioo 0 m
  rw [add_int_re]; exact hw

lemma tau_ne : τ ≠ 0 := by
  simp [τ, Real.pi_ne_zero, I_ne_zero]

/-- A continuous logarithm on a convex open set. -/
theorem exists_log {S : Set ℂ} (hS : Convex ℝ S) (hSo : IsOpen S) (hne : S.Nonempty) {f : ℂ → ℂ} (hf : ContinuousOn f S)
    (h0 : ∀ z ∈ S, f z ≠ 0) : ∃ L : ℂ → ℂ, ContinuousOn L S ∧ ∀ z ∈ S, exp (L z) = f z := by
  haveI : ContractibleSpace S := hS.contractibleSpace hne
  haveI : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hne
  let g : C(S, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, h0 x x.2⟩, (hf.domRestrict).subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g ⟨a, ha⟩ (log (f a))
    (Subtype.ext (exp_log (h0 a ha)))
  refine ⟨fun z => if h : z ∈ S then F ⟨z, h⟩ else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext x
    simp [domRestrict]
  · simp only [dif_pos hz]
    exact congrArg Subtype.val (congrFun hF ⟨z, hz⟩)

/-- **The image of a circle by a disk chart at `0` carries no logarithm.** -/
theorem no_log_loop {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {S : Set ℂ} (hS : ∀ θ : ℝ, f (r * exp (θ * I)) ∈ S) :
    ¬ ∃ L : ℂ → ℂ, ContinuousOn L S ∧ ∀ z ∈ S, exp (L z) = z := by
  rintro ⟨L, hL, hLe⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hgd : DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
  have hg0 : ∀ w ∈ ball (0 : ℂ) 1, dslope f 0 w ≠ 0 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi h00
    · rw [dslope_of_ne _ hw0, slope_def_field, h0, sub_zero, sub_zero]
      exact div_ne_zero (fun h => hw0 (hi hw h00 (h.trans h0.symm))) hw0
  obtain ⟨G, hGc, hGe⟩ := exists_log (convex_ball (0 : ℂ) 1) isOpen_ball ⟨0, h00⟩ hgd.continuousOn hg0
  have hm : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ ball (0 : ℂ) 1 := by
    intro θ
    rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hr1
  have hfac : ∀ w : ℂ, f w = w * dslope f 0 w := by
    intro w
    have := sub_smul_dslope f 0 w
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hc : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
  let h : ℝ → ℂ := fun θ => L (f (r * exp (θ * I))) - G (r * exp (θ * I)) - Real.log r - θ * I
  have hhc : Continuous h := by
    have h1 : Continuous fun θ : ℝ => L (f (r * exp (θ * I))) :=
      hL.comp_continuous (hd.continuousOn.comp_continuous hc hm) hS
    have h2 : Continuous fun θ : ℝ => G (r * exp (θ * I)) := hGc.comp_continuous hc hm
    exact ((h1.sub h2).sub continuous_const).sub (by fun_prop)
  have hexp : ∀ θ, exp (h θ) = 1 := by
    intro θ
    simp only [h, exp_sub]
    rw [hLe _ (hS θ), hGe _ (hm θ), ← ofReal_exp, Real.exp_log hr, hfac (r * exp (θ * I))]
    have h1 := hg0 _ (hm θ)
    have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  have hint : ∀ θ, ∃ n : ℤ, h θ = n * τ := fun θ => exp_eq_one_iff.1 (hexp θ)
  have hper : (r : ℂ) * exp ((2 * π : ℝ) * I) = r * exp ((0 : ℝ) * I) := by
    push_cast
    rw [zero_mul, exp_zero, exp_two_pi_mul_I]
  have hend : h (2 * π) = h 0 - τ := by
    simp only [h, hper, τ]
    push_cast
    ring
  have hgc : Continuous fun θ => (h θ).im / (2 * π) := (continuous_im.comp hhc).div_const _
  have hval : ∀ θ (n : ℤ), h θ = n * τ → (h θ).im / (2 * π) = n := by
    intro θ n e
    rw [e]
    simp [τ, Real.pi_ne_zero]
  obtain ⟨n, hn⟩ := hint 0
  have h2 : (n : ℝ) - 1 / 2 ∈ Icc ((h (2 * π)).im / (2 * π)) ((h 0).im / (2 * π)) := by
    rw [hval (2 * π) (n - 1) (by rw [hend, hn]; push_cast; ring), hval 0 n hn]
    push_cast
    constructor <;> linarith
  obtain ⟨c, -, hc'⟩ := intermediate_value_Icc' (by positivity) hgc.continuousOn h2
  obtain ⟨k, hk⟩ := hint c
  have hc'' : (h c).im / (2 * π) = (n : ℝ) - 1 / 2 := hc'
  rw [hval c k hk] at hc''
  have h3 : (2 : ℤ) * k = 2 * n - 1 := by
    have : (2 : ℝ) * k = 2 * n - 1 := by rw [hc'']; ring
    exact_mod_cast this
  omega

/-- **Boundary uniqueness.** A bounded holomorphic function on a box at the imaginary axis with the limit `a` at every point of the
side on the axis is `a` near a point of the box. -/
theorem const_of_edge {Φ : ℂ → ℂ} {a : ℂ} {y0 δ0 M : ℝ} (hδ : 0 < δ0)
    (hd : DifferentiableOn ℂ Φ (Ioo 0 δ0 ×ℂ Ioo (y0 - δ0) (y0 + δ0)))
    (hb : ∀ w ∈ Ioo 0 δ0 ×ℂ Ioo (y0 - δ0) (y0 + δ0), ‖Φ w‖ ≤ M)
    (hl : ∀ y ∈ Ioo (y0 - δ0) (y0 + δ0),
      Tendsto Φ (𝓝[Ioo 0 δ0 ×ℂ Ioo (y0 - δ0) (y0 + δ0)] (y * I)) (𝓝 a)) :
    ∃ p ∈ Ioo 0 δ0 ×ℂ Ioo (y0 - δ0) (y0 + δ0), ∀ᶠ w in 𝓝 p, Φ w = a := by
  set U : Set ℂ := Ioo 0 δ0 ×ℂ Ioo (y0 - δ0) (y0 + δ0) with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  set δ : ℝ := δ0 / 3 with hδd
  have hδ' : 0 < δ := by positivity
  set p : ℂ := ⟨δ, y0⟩ with hp
  let F : ℂ → ℂ := fun w => Φ w - a
  let rot : ℂ → ℂ → ℂ := fun c z => p + c * (z - p)
  set Q : Set ℂ := Ioo 0 (2 * δ) ×ℂ Ioo (y0 - δ) (y0 + δ) with hQ
  have hQo : IsOpen Q := isOpen_Ioo.reProdIm isOpen_Ioo
  have hcl : closure Q = Icc 0 (2 * δ) ×ℂ Icc (y0 - δ) (y0 + δ) := by
    rw [hQ, closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith)]
  have hQU : Q ⊆ U := by
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
  have hsq : ∀ c : ℂ, (c = 1 ∨ c = I ∨ c = -1 ∨ c = -I) →
      MapsTo (rot c) Q Q ∧ MapsTo (rot c) (closure Q) (closure Q) := by
    intro c hc
    constructor
    · rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      rcases hc with rfl | rfl | rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp [rot, hp] <;> linarith
    · intro z hz
      rw [hcl] at hz ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      rcases hc with rfl | rfl | rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp [rot, hp] <;> linarith
  set H : ℂ → ℂ := fun z => F (rot 1 z) * F (rot I z) * F (rot (-1) z) * F (rot (-I) z) with hH
  set G : ℂ → ℂ := Q.indicator H with hG
  set C : ℝ := max (M + ‖a‖) 0 with hC
  have hFb : ∀ w ∈ Q, ‖F w‖ ≤ C := fun w hw =>
    (norm_sub_le _ _).trans ((add_le_add (hb w (hQU hw)) le_rfl).trans (le_max_left _ _))
  have hbd : ∀ z ∈ closure Q \ Q, ∃ c : ℂ, (c = 1 ∨ c = I ∨ c = -1 ∨ c = -I) ∧ (rot c z).re = 0 := by
    rintro z ⟨hz, hzQ⟩
    rw [hcl] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    by_cases e1 : z.re = 0
    · exact ⟨1, Or.inl rfl, by simp [rot, e1]⟩
    by_cases e2 : z.re = 2 * δ
    · exact ⟨-1, Or.inr (Or.inr (Or.inl rfl)), by simp [rot, hp, e2]; ring⟩
    by_cases e3 : z.im = y0 + δ
    · exact ⟨I, Or.inr (Or.inl rfl), by simp [rot, hp, e3]⟩
    by_cases e4 : z.im = y0 - δ
    · exact ⟨-I, Or.inr (Or.inr (Or.inr rfl)), by simp [rot, hp, e4]⟩
    exact absurd ⟨⟨lt_of_le_of_ne h1 (Ne.symm e1), lt_of_le_of_ne h2 e2⟩, lt_of_le_of_ne h3 (Ne.symm e4),
      lt_of_le_of_ne h4 e3⟩ hzQ
  have hrc : ∀ c : ℂ, Continuous (rot c) := fun c => by
    show Continuous fun z => p + c * (z - p)
    fun_prop
  have hHd : DifferentiableOn ℂ H Q := by
    have h1 : ∀ c : ℂ, (c = 1 ∨ c = I ∨ c = -1 ∨ c = -I) → DifferentiableOn ℂ (fun z => F (rot c z)) Q := by
      intro c hc
      have hr : Differentiable ℂ (rot c) := by
        show Differentiable ℂ fun z => p + c * (z - p)
        fun_prop
      exact (hd.sub_const a).comp hr.differentiableOn ((hsq c hc).1.mono_right hQU)
    exact (((h1 1 (Or.inl rfl)).mul (h1 I (Or.inr (Or.inl rfl)))).mul (h1 (-1) (Or.inr (Or.inr (Or.inl rfl))))).mul
      (h1 (-I) (Or.inr (Or.inr (Or.inr rfl))))
  have hGH : EqOn G H Q := fun z hz => indicator_of_mem hz _
  have hGc : ContinuousOn G (closure Q) := by
    intro z hz
    by_cases hzQ : z ∈ Q
    · have : G =ᶠ[𝓝 z] H := eventually_of_mem (hQo.mem_nhds hzQ) hGH
      exact ((hHd.differentiableAt (hQo.mem_nhds hzQ)).continuousAt.congr this.symm).continuousWithinAt
    obtain ⟨c, hc, hre⟩ := hbd z ⟨hz, hzQ⟩
    have hG0 : G z = 0 := indicator_of_notMem hzQ _
    have him : (rot c z).im ∈ Icc (y0 - δ) (y0 + δ) := by
      have := (hsq c hc).2 hz
      rw [hcl] at this
      exact this.2
    have hy : (rot c z).im ∈ Ioo (y0 - δ0) (y0 + δ0) := ⟨by linarith [him.1], by linarith [him.2]⟩
    have hrz : rot c z = (rot c z).im * I := by
      apply Complex.ext <;> simp [hre]
    have ht : Tendsto (fun w => F (rot c w)) (𝓝[Q] z) (𝓝 0) := by
      have h1 : Tendsto (rot c) (𝓝[Q] z) (𝓝[U] ((rot c z).im * I)) := by
        rw [← hrz]
        exact tendsto_nhdsWithin_iff.2 ⟨((hrc c).tendsto z).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun w hw => hQU ((hsq c hc).1 hw)⟩
      have h2 := ((hl _ hy).comp h1).sub_const a
      rwa [sub_self] at h2
    have hbound : ∀ w ∈ Q, ‖H w‖ ≤ ‖F (rot c w)‖ * C ^ 3 := by
      intro w hw
      have h1 := hFb _ ((hsq 1 (Or.inl rfl)).1 hw)
      have h2 := hFb _ ((hsq I (Or.inr (Or.inl rfl))).1 hw)
      have h3 := hFb _ ((hsq (-1) (Or.inr (Or.inr (Or.inl rfl)))).1 hw)
      have h4 := hFb _ ((hsq (-I) (Or.inr (Or.inr (Or.inr rfl)))).1 hw)
      have hC0 : 0 ≤ C := le_max_right _ _
      simp only [hH, norm_mul]
      rcases hc with rfl | rfl | rfl | rfl
      · calc _ ≤ ‖F (rot 1 w)‖ * C * C * C := by gcongr
          _ = _ := by ring
      · calc _ ≤ C * ‖F (rot I w)‖ * C * C := by gcongr
          _ = _ := by ring
      · calc _ ≤ C * C * ‖F (rot (-1) w)‖ * C := by gcongr
          _ = _ := by ring
      · calc _ ≤ C * C * C * ‖F (rot (-I) w)‖ := by gcongr
          _ = _ := by ring
    have hsplit : closure Q = Q ∪ (closure Q \ Q) := (union_sdiff_cancel subset_closure).symm
    rw [ContinuousWithinAt, hG0, hsplit, nhdsWithin_union, tendsto_sup]
    constructor
    · have h1 : Tendsto H (𝓝[Q] z) (𝓝 0) := by
        refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
        simpa using ht.norm.mul_const (C ^ 3)
      exact h1.congr' (eventually_nhdsWithin_of_forall fun w hw => (hGH hw).symm)
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
      exact (indicator_of_notMem hw.2 _).symm
  have hG0 : ∀ z ∈ Q, H z = 0 := by
    intro z hz
    have h1 : ‖G z‖ ≤ 0 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Q) ?_ ⟨hHd.congr hGH, hGc⟩ ?_ (subset_closure hz)
      · exact (Metric.isBounded_Ioo 0 (2 * δ)).reProdIm (Metric.isBounded_Ioo (y0 - δ) (y0 + δ))
      · intro w hw
        rw [hQo.frontier_eq] at hw
        rw [hG, indicator_of_notMem hw.2, norm_zero]
    rw [← hGH hz]
    exact norm_le_zero_iff.1 h1
  have hpQ : p ∈ Q := ⟨⟨hδ', by show δ < 2 * δ; linarith⟩, by show y0 - δ < y0; linarith, by show y0 < y0 + δ; linarith⟩
  have hrp : ∀ c, rot c p = p := fun c => by simp [rot]
  have han : AnalyticOnNhd ℂ F U := (hd.sub_const a).analyticOnNhd hUo
  have hanr : ∀ c : ℂ, AnalyticAt ℂ (fun z => F (rot c z)) p := by
    intro c
    have h1 : AnalyticAt ℂ (rot c) p := by
      show AnalyticAt ℂ (fun z => p + c * (z - p)) p
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    exact (han _ (by rw [hrp]; exact hQU hpQ)).comp h1
  have hex : ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 p, F (rot c z) = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ c : ℂ, c ≠ 0 → ∀ᶠ z in 𝓝[≠] p, F (rot c z) ≠ 0 := fun c hc =>
      (hanr c).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => hcon c hc (h.mono fun x hx => not_not.2 hx)
    have h2 : ∀ᶠ z in 𝓝[≠] p, H z ≠ 0 := by
      filter_upwards [h1 1 one_ne_zero, h1 I I_ne_zero, h1 (-1) (neg_ne_zero.2 one_ne_zero),
        h1 (-I) (neg_ne_zero.2 I_ne_zero)] with z z1 z2 z3 z4
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero z1 z2) z3) z4
    have h3 : ∀ᶠ z in 𝓝[≠] p, H z = 0 := nhdsWithin_le_nhds (eventually_of_mem (hQo.mem_nhds hpQ) hG0)
    obtain ⟨z, z1, z2⟩ := (h2.and h3).exists
    exact z1 z2
  obtain ⟨c, hc, hz⟩ := hex
  refine ⟨p, hQU hpQ, ?_⟩
  have h1 : Tendsto (rot c⁻¹) (𝓝 p) (𝓝 p) := by
    have := (hrc c⁻¹).tendsto p
    rwa [hrp] at this
  filter_upwards [h1.eventually hz] with w hw
  have h2 : rot c (rot c⁻¹ w) = w := by
    simp only [rot, add_sub_cancel_left, mul_inv_cancel_left₀ hc]
    ring
  rw [h2] at hw
  exact sub_eq_zero.1 hw

def ring (m : ℝ) : Set ℂ := {z | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1}

/-- The annulus is connected. -/
lemma isPreconnected_annulus {a b : ℝ} (ha : 0 ≤ a) : IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have e : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = (fun x : ℝ × ℝ => (x.1 : ℂ) * exp (x.2 * I)) '' (Ioo a b ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, arg z), ⟨⟨h1, h2⟩, trivial⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have h0 : 0 ≤ r := ha.trans hr.1.le
      have : ‖(r : ℂ) * exp (t * I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
      exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))

/-- **The inner circle of the ring goes to the hole.** `g` maps the ring onto the disk image `D '' ball` with the compact
set `K` removed, and some points near the outer circle go near the outer boundary. -/
theorem inner_to_hole {m : ℝ} (hm : 0 < m) {g : ℂ → Sph} {D : ℂ → ℂ} {K : Set ℂ}
    (hD : ContinuousOn D (ball 0 1)) (hDi : InjOn D (ball 0 1)) (hDo : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (D '' s))
    (hK : IsCompact K) (hKs : K ⊆ D '' ball 0 1) (hKn : K.Nonempty)
    (hg : ContinuousOn g (closure (ring m))) (hgi : InjOn g (ring m)) (hgim : g '' ring m = pt '' (D '' ball 0 1 \ K))
    (hgo : ∀ s ⊆ ring m, IsOpen s → IsOpen (g '' s))
    (hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ ring m, r < ‖z‖ ∧ g z ∈ pt '' (D '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}))
    {z : ℂ} (hz : ‖z‖ = Real.exp (-m)) : ∃ x ∈ K, g z = pt x ∧ x ∈ closure (D '' ball 0 1 \ K) := by
  have he0 : 0 < Real.exp (-m) := Real.exp_pos _
  have he1 : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hro : IsOpen (ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hrc : ∀ w : ℂ, Real.exp (-m) ≤ ‖w‖ → ‖w‖ ≤ 1 → w ∈ closure (ring m) := by
    intro w h1 h2
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h1
      linarith
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hc : ‖w‖ ∈ closure (Ioo (Real.exp (-m)) 1) := by rw [closure_Ioo he1.ne]; exact ⟨h1, h2⟩
    have hf : ContinuousAt (fun r : ℝ => ((r / ‖w‖ : ℝ) : ℂ) * w) ‖w‖ := Continuous.continuousAt (by fun_prop)
    have h3 := mem_closure_image hf hc
    have e : ((‖w‖ / ‖w‖ : ℝ) : ℂ) * w = w := by rw [div_self hn.ne', ofReal_one, one_mul]
    rw [e] at h3
    refine closure_mono ?_ h3
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := he0.le.trans hr.1.le
    have : ‖((r / ‖w‖ : ℝ) : ℂ) * w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
  have hrcl : closure (ring m) ⊆ closedBall 0 1 :=
    closure_minimal (fun w hw => mem_closedBall_zero_iff.2 hw.2.le) isClosed_closedBall
  have hbdry : ∀ w ∈ closure (ring m), w ∉ ring m → g w ∉ g '' ring m := by
    rintro w hw hwn ⟨v, hv, e⟩
    have hne : w ≠ v := fun h => hwn (h ▸ hv)
    obtain ⟨U, V, hU, hV, hwU, hvV, hUV⟩ := t2_separation hne
    have h1 : g '' (V ∩ ring m) ∈ 𝓝 (g w) := by
      refine (hgo _ inter_subset_right (hV.inter hro)).mem_nhds ?_
      exact e ▸ mem_image_of_mem g ⟨hvV, hv⟩
    have h2 : ∀ᶠ u in 𝓝[ring m] w, g u ∈ g '' (V ∩ ring m) :=
      ((hg w hw).mono_left (nhdsWithin_mono w subset_closure)).eventually h1
    have hne' : (𝓝[ring m] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
    have h3 : ∀ᶠ u in 𝓝[ring m] w, u ∈ U ∧ u ∈ ring m :=
      Filter.Eventually.and (nhdsWithin_le_nhds (hU.mem_nhds hwU)) self_mem_nhdsWithin
    obtain ⟨u, ⟨u', hu', e'⟩, uU, ur⟩ := (h2.and h3).exists
    have := hgi hu'.2 ur e'
    exact disjoint_left.1 hUV uU (this ▸ hu'.1)
  have hDb : ∀ r : ℝ, r ≤ 1 → ball (0 : ℂ) r ⊆ ball 0 1 := fun r hr => ball_subset_ball hr
  obtain ⟨r0, hr0, hKr⟩ : ∃ r0 < (1 : ℝ), K ⊆ D '' ball 0 r0 := by
    let U : Iio (1 : ℝ) → Set ℂ := fun r => D '' ball 0 r.1
    have hUo : ∀ r, IsOpen (U r) := fun r => hDo _ (hDb _ r.2.le) isOpen_ball
    have hcov : K ⊆ ⋃ r, U r := by
      intro x hx
      obtain ⟨ζ, hζ, rfl⟩ := hKs hx
      rw [mem_ball_zero_iff] at hζ
      have h1 : (‖ζ‖ + 1) / 2 < 1 := by linarith
      refine mem_iUnion.2 ⟨⟨_, h1⟩, ζ, ?_, rfl⟩
      rw [mem_ball_zero_iff]; show ‖ζ‖ < (‖ζ‖ + 1) / 2; linarith
    have hdir : Directed (· ⊆ ·) U := by
      intro a b
      exact ⟨max a b, image_mono (ball_subset_ball (le_max_left a b)),
        image_mono (ball_subset_ball (le_max_right a b))⟩
    haveI : Nonempty (Iio (1 : ℝ)) := ⟨⟨0, mem_Iio.2 one_pos⟩⟩
    obtain ⟨r, hr⟩ := hK.elim_directed_cover U hUo hcov hdir
    exact ⟨r.1, r.2, hr⟩
  set ρ : ℝ := (max r0 0 + 1) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith [le_max_right r0 0]
  have hρ1 : ρ < 1 := by rw [hρ]; linarith [max_lt hr0 one_pos]
  have hr0ρ : r0 < ρ := by rw [hρ]; linarith [le_max_left r0 0, max_lt hr0 one_pos]
  have hρb : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hKρ : K ⊆ D '' ball 0 ρ := hKr.trans (image_mono (ball_subset_ball hr0ρ.le))
  have hsph : sphere (0 : ℂ) ρ ⊆ ball 0 1 := sphere_subset_closedBall.trans hρb
  set C := D '' sphere (0 : ℂ) ρ with hC
  have hCc : IsCompact C := (isCompact_sphere 0 ρ).image_of_continuousOn (hD.mono hsph)
  have hCR : C ⊆ D '' ball 0 1 \ K := by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨mem_image_of_mem D (hsph hζ), fun hx => ?_⟩
    obtain ⟨ξ, hξ, e⟩ := hKr hx
    have := hDi (hDb r0 hr0.le hξ) (hsph hζ) e
    rw [this, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ] at hξ
    linarith
  set E := closure (ring m) ∩ g ⁻¹' (pt '' C) with hE
  have hEc : IsCompact E := by
    have h1 : IsClosed E :=
      hg.preimage_isClosed_of_isClosed isClosed_closure (hCc.image OnePoint.continuous_coe).isClosed
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset h1 (inter_subset_left.trans hrcl)
  have hEr : E ⊆ ring m := by
    rintro w ⟨hw, hwC⟩
    by_contra hwn
    refine hbdry w hw hwn ?_
    rw [hgim]
    exact image_mono hCR hwC
  have hElo : ∃ a ∈ Ioo (Real.exp (-m)) 1, ∀ w ∈ E, a ≤ ‖w‖ := by
    rcases E.eq_empty_or_nonempty with h0 | hne
    · refine ⟨(Real.exp (-m) + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp [h0]
    obtain ⟨w, hw, hmin⟩ := hEc.exists_isMinOn hne continuous_norm.continuousOn
    exact ⟨‖w‖, hEr hw, fun v hv => hmin hv⟩
  have hEhi : ∃ b < (1 : ℝ), ∀ w ∈ E, ‖w‖ ≤ b := by
    rcases E.eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, one_pos, by simp [h0]⟩
    obtain ⟨w, hw, hmax⟩ := hEc.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖w‖, (hEr hw).2, fun v hv => hmax hv⟩
  obtain ⟨a, ha, haE⟩ := hElo
  obtain ⟨b, hb, hbE⟩ := hEhi
  set N := {w : ℂ | Real.exp (-m) < ‖w‖ ∧ ‖w‖ < a} with hN
  set M := {w : ℂ | max b (Real.exp (-m)) < ‖w‖ ∧ ‖w‖ < 1} with hM
  set W1 : Set Sph := pt '' (D '' ball 0 ρ \ K) with hW1
  set W2 : Set Sph := pt '' (D '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) with hW2
  have hptm : IsOpenMap (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap
  have hW1o : IsOpen W1 := hptm _ ((hDo _ (hDb ρ hρ1.le) isOpen_ball).sdiff hK.isClosed)
  have hW2o : IsOpen W2 := hptm _ (hDo _ (fun ζ hζ => mem_ball_zero_iff.2 hζ.2)
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)))
  have hW12 : Disjoint W1 W2 := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, ⟨⟨ζ, hζ, rfl⟩, -⟩, rfl⟩ ⟨y, ⟨ξ, hξ, rfl⟩, e⟩
    have := hDi (show ξ ∈ ball (0 : ℂ) 1 from mem_ball_zero_iff.2 hξ.2) (hDb ρ hρ1.le hζ) (OnePoint.coe_injective e)
    rw [mem_ball_zero_iff, ← this] at hζ
    linarith [hξ.1]
  have hside : ∀ S ⊆ ring m, IsPreconnected S → (∀ w ∈ S, w ∉ E) → g '' S ⊆ W1 ∨ g '' S ⊆ W2 := by
    intro S hS hSc hSE
    refine (hSc.image g (hg.mono (hS.trans subset_closure))).subset_or_subset hW1o hW2o hW12 ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : g w ∈ g '' ring m := mem_image_of_mem g (hS hw)
    rw [hgim] at h1
    obtain ⟨x, ⟨⟨ζ, hζ, hx⟩, hxK⟩, e⟩ := h1
    rcases lt_trichotomy ‖ζ‖ ρ with h2 | h2 | h2
    · exact Or.inl ⟨x, ⟨⟨ζ, mem_ball_zero_iff.2 h2, hx⟩, hxK⟩, e⟩
    · refine absurd ?_ (hSE w hw)
      exact ⟨subset_closure (hS hw), x, ⟨ζ, mem_sphere_zero_iff_norm.2 h2, hx⟩, e⟩
    · exact Or.inr ⟨x, ⟨ζ, ⟨h2, mem_ball_zero_iff.1 hζ⟩, hx⟩, e⟩
  have hNr : N ⊆ ring m := fun w hw => ⟨hw.1, hw.2.trans ha.2⟩
  have hMr : M ⊆ ring m := fun w hw => ⟨(le_max_right _ _).trans_lt hw.1, hw.2⟩
  have hM2 : g '' M ⊆ W2 := by
    refine (hside M hMr (isPreconnected_annulus (he0.le.trans (le_max_right _ _))) fun w hw hwE =>
      absurd (hbE w hwE) (not_le.2 ((le_max_left _ _).trans_lt hw.1))).resolve_left fun h1 => ?_
    obtain ⟨w, hw, hbw, hwW⟩ := hout ρ hρ1 (max b (Real.exp (-m))) (max_lt hb he1)
    exact disjoint_left.1 hW12 (h1 (mem_image_of_mem g ⟨hbw, hw.2⟩)) hwW
  have hN1 : g '' N ⊆ W1 := by
    refine (hside N hNr (isPreconnected_annulus he0.le) fun w hw hwE =>
      absurd (haE w hwE) (not_le.2 hw.2)).resolve_right fun h1 => ?_
    set A := {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ max b (Real.exp (-m))} with hA
    have hAr : A ⊆ ring m := fun w hw =>
      ⟨ha.1.trans_le hw.1, hw.2.trans_lt (max_lt hb he1)⟩
    have hAc : IsCompact A := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun w hw =>
        mem_closedBall_zero_iff.2 (hAr hw).2.le
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hgA : IsClosed (pt ⁻¹' (g '' A)) :=
      (hAc.image_of_continuousOn (hg.mono (hAr.trans subset_closure))).isClosed.preimage OnePoint.continuous_coe
    have hDc : IsCompact (D '' closedBall 0 ρ) := (isCompact_closedBall 0 ρ).image_of_continuousOn (hD.mono hρb)
    have heq : D '' closedBall 0 ρ \ K = D '' closedBall 0 ρ ∩ pt ⁻¹' (g '' A) := by
      apply Subset.antisymm
      · rintro x ⟨⟨ζ, hζ, hx⟩, hxK⟩
        refine ⟨⟨ζ, hζ, hx⟩, ?_⟩
        have h2 : pt x ∈ g '' ring m := by
          rw [hgim]
          exact mem_image_of_mem pt ⟨⟨ζ, hρb hζ, hx⟩, hxK⟩
        obtain ⟨w, hw, e⟩ := h2
        have hnot : pt x ∉ W2 := by
          rintro ⟨y, ⟨ξ, hξ, rfl⟩, e'⟩
          have h3 := hDi (show ξ ∈ ball (0 : ℂ) 1 from mem_ball_zero_iff.2 hξ.2) (hρb hζ)
            ((OnePoint.coe_injective e').trans hx.symm)
          rw [mem_closedBall_zero_iff, ← h3] at hζ
          linarith [hξ.1]
        refine ⟨w, ⟨?_, ?_⟩, e⟩
        · by_contra h4
          exact hnot (e ▸ h1 (mem_image_of_mem g ⟨hw.1, not_le.1 h4⟩))
        · by_contra h4
          exact hnot (e ▸ hM2 (mem_image_of_mem g ⟨not_le.1 h4, hw.2⟩))
      · rintro x ⟨hx, w, hw, e⟩
        refine ⟨hx, ?_⟩
        have h2 : g w ∈ g '' ring m := mem_image_of_mem g (hAr hw)
        rw [hgim] at h2
        obtain ⟨y, hy, e'⟩ := h2
        rw [show y = x from OnePoint.coe_injective (e'.trans e)] at hy
        exact hy.2
    have hcl : IsClosed (D '' closedBall 0 ρ \ K) := heq ▸ hDc.isClosed.inter hgA
    have hpc : IsPreconnected (D '' closedBall 0 ρ) :=
      (convex_closedBall (0 : ℂ) ρ).isPreconnected.image _ (hD.mono hρb)
    obtain ⟨x, hx⟩ := hKn
    have hDK : (D '' ball 0 ρ) ⊆ D '' closedBall 0 ρ := image_mono ball_subset_closedBall
    obtain ⟨y, hy⟩ : (C : Set ℂ).Nonempty := (NormedSpace.sphere_nonempty.2 hρ0.le).image D
    have hyb : y ∈ D '' closedBall 0 ρ := image_mono sphere_subset_closedBall hy
    obtain ⟨u, -, hu⟩ := isPreconnected_closed_iff.1 hpc _ _ hcl hK.isClosed
      (fun w hw => (em (w ∈ K)).elim Or.inr fun h => Or.inl ⟨hw, h⟩)
      ⟨y, hyb, hyb, (hCR hy).2⟩ ⟨x, hDK (hKρ hx), hx⟩
    exact hu.1.2 hu.2
  have hzc : z ∈ closure N := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hz
      linarith
    have hc : ‖z‖ ∈ closure (Ioo (Real.exp (-m)) a) := by
      rw [closure_Ioo ha.1.ne, hz]; exact ⟨le_rfl, ha.1.le⟩
    have hf : ContinuousAt (fun r : ℝ => ((r / ‖z‖ : ℝ) : ℂ) * z) ‖z‖ := Continuous.continuousAt (by fun_prop)
    have h3 := mem_closure_image hf hc
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have e : ((‖z‖ / ‖z‖ : ℝ) : ℂ) * z = z := by rw [div_self hn.ne', ofReal_one, one_mul]
    rw [e] at h3
    refine closure_mono ?_ h3
    rintro _ ⟨r, hr, rfl⟩
    have hr0' : 0 ≤ r := he0.le.trans hr.1.le
    have : ‖((r / ‖z‖ : ℝ) : ℂ) * z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
  have hzr : z ∈ closure (ring m) := hrc z hz.ge (hz ▸ he1.le)
  have hzn : z ∉ ring m := fun h => by have := h.1; rw [hz] at this; exact lt_irrefl _ this
  have hgz : g z ∈ closure (g '' N) :=
    ((hg z hzr).mono (hNr.trans subset_closure)).mem_closure_image hzc
  have hDc : IsCompact (pt '' (D '' closedBall 0 ρ)) :=
    ((isCompact_closedBall 0 ρ).image_of_continuousOn (hD.mono hρb)).image OnePoint.continuous_coe
  have h1 : g z ∈ pt '' (D '' closedBall 0 ρ) :=
    closure_minimal (hN1.trans (image_mono (sdiff_subset.trans (image_mono ball_subset_closedBall)))) hDc.isClosed hgz
  obtain ⟨x, hx, e⟩ := h1
  refine ⟨x, ?_, e.symm, ?_⟩
  · by_contra hxK
    refine hbdry z hzr hzn ?_
    rw [hgim, ← e]
    exact mem_image_of_mem pt ⟨image_mono hρb hx, hxK⟩
  · have h2 : pt x ∈ closure (pt '' (D '' ball 0 1 \ K)) := by
      rw [e]
      refine closure_mono ?_ hgz
      exact hN1.trans (image_mono (sdiff_subset_sdiff_left (image_mono (ball_subset_ball hρ1.le))))
    have h3 := OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image (D '' ball (0 : ℂ) 1 \ K)
    rw [h3]
    exact h2

/-- `Φ` reads the strip of the longer cut in the strip of the shorter one. -/
structure Read (mI mJ : ℝ) (Q P Φ : ℂ → ℂ) : Prop where
  posI : 0 < mI
  posJ : 0 < mJ
  diffQ : DifferentiableOn ℂ Q (strip mI)
  diffP : DifferentiableOn ℂ P (strip mJ)
  eqQ : ∀ w ∈ strip mI, ∀ w' ∈ strip mI, (Q w = Q w' ↔ ∃ n : ℤ, w' = w + n * τ)
  eqP : ∀ w ∈ strip mJ, ∀ w' ∈ strip mJ, (P w = P w' ↔ ∃ n : ℤ, w' = w + n * τ)
  cont : ContinuousOn Φ (strip mJ)
  maps : MapsTo Φ (strip mJ) (strip mI)
  comm : ∀ w ∈ strip mJ, Q (Φ w) = P w
  ne0 : ∀ w ∈ strip mI, Q w ≠ 0
  nolog : ¬ ∃ L : ℂ → ℂ, ContinuousOn L (P '' strip mJ) ∧ ∀ z ∈ P '' strip mJ, exp (L z) = z

namespace Read

variable {mI mJ : ℝ} {Q P Φ : ℂ → ℂ}

lemma ne_J (h : Read mI mJ Q P Φ) : (strip mJ).Nonempty :=
  ⟨(mJ / 2 : ℝ), by
    show ((mJ / 2 : ℝ) : ℂ).re ∈ Ioo 0 mJ
    rw [ofReal_re]; exact ⟨by linarith [h.posJ], by linarith [h.posJ]⟩⟩

/-- A holomorphic function which is injective modulo full turns is an open map at every point. -/
lemma nhds_le_map {m : ℝ} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (strip m))
    (hi : ∀ w ∈ strip m, ∀ w' ∈ strip m, (f w = f w' ↔ ∃ n : ℤ, w' = w + n * τ)) {w : ℂ} (hw : w ∈ strip m) :
    𝓝 (f w) ≤ map f (𝓝 w) := by
  have hon : AnalyticOnNhd ℂ f (strip m) := hd.analyticOnNhd (isOpen_strip m)
  refine (hon w hw).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
  have h1 : ∀ᶠ z in 𝓝[≠] w, z ∈ strip m ∧ f z = f w ∧ dist z w < 1 :=
    nhdsWithin_le_nhds <| Filter.Eventually.and ((isOpen_strip m).mem_nhds hw) (hc.and (Metric.ball_mem_nhds w one_pos))
  obtain ⟨z, ⟨z1, z2, z3⟩, z4⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨n, hn⟩ := (hi w hw z z1).1 z2.symm
  have h2 : (n : ℝ) * (2 * π) = z.im - w.im := by
    rw [hn, add_int_im]; ring
  have h3 : |z.im - w.im| < 1 := by
    have := (abs_im_le_norm (z - w)).trans_lt (by rwa [dist_eq_norm] at z3)
    rwa [sub_im] at this
  have h4 : n = 0 := by
    by_contra h4
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    rw [← h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
    nlinarith [Real.pi_gt_three]
  exact z4 (by rw [hn, h4]; simp)

/-- One turn of the strip of the longer cut is a fixed number of turns of the other one, not zero. -/
theorem shift (h : Read mI mJ Q P Φ) : ∃ k : ℤ, k ≠ 0 ∧ ∀ w ∈ strip mJ, ∀ n : ℤ, Φ (w + n * τ) = Φ w + n * k * τ := by
  have hS : IsPreconnected (strip mJ) := (convex_strip mJ).isPreconnected
  have h1 : ∀ w ∈ strip mJ, ∃ k : ℤ, Φ (w + τ) = Φ w + k * τ := by
    intro w hw
    have hw' : w + τ ∈ strip mJ := by simpa using add_int_mem hw 1
    refine (h.eqQ _ (h.maps hw) _ (h.maps hw')).1 ?_
    rw [h.comm w hw, h.comm _ hw']
    exact (h.eqP w hw _ hw').2 ⟨1, by simp⟩
  let g : ℂ → ℝ := fun w => (Φ (w + τ) - Φ w).im / (2 * π)
  have hg : ∀ w (k : ℤ), Φ (w + τ) = Φ w + k * τ → g w = k := by
    intro w k e
    simp only [g, e, add_sub_cancel_left]
    simp [τ, Real.pi_ne_zero]
  have hgc : ContinuousOn g (strip mJ) := by
    have h2 : ContinuousOn (fun w => Φ (w + τ)) (strip mJ) :=
      h.cont.comp (continuous_id.add continuous_const).continuousOn fun w hw => by simpa using add_int_mem hw 1
    exact (continuous_im.comp_continuousOn (h2.sub h.cont)).div_const _
  obtain ⟨w0, hw0⟩ := h.ne_J
  obtain ⟨k, hk⟩ := h1 w0 hw0
  have hconst : ∀ w ∈ strip mJ, Φ (w + τ) = Φ w + k * τ := by
    intro w hw
    obtain ⟨k', hk'⟩ := h1 w hw
    have : k' = k := by
      by_contra hne
      have half : ∀ a ∈ strip mJ, ∀ b ∈ strip mJ, ∀ i j : ℤ, g a = i → g b = j → i < j → False := by
        intro a ha b hb i j ei ej hij
        have h3 : (i : ℝ) + 1 / 2 ∈ Icc (g a) (g b) := by
          rw [ei, ej]
          have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
          constructor <;> linarith
        obtain ⟨c, hc, e⟩ := hS.intermediate_value ha hb hgc h3
        obtain ⟨n, hn⟩ := h1 c hc
        rw [hg c n hn] at e
        have : (2 : ℤ) * n = 2 * i + 1 := by
          have : (2 : ℝ) * n = 2 * i + 1 := by rw [e]; ring
          exact_mod_cast this
        omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact half w hw w0 hw0 k' k (hg w k' hk') (hg w0 k hk) hlt
      · exact half w0 hw0 w hw k k' (hg w0 k hk) (hg w k' hk') hlt
    rwa [this] at hk'
  have hn : ∀ w ∈ strip mJ, ∀ n : ℤ, Φ (w + n * τ) = Φ w + n * k * τ := by
    intro w hw n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have e : w + ((i + 1 : ℤ) : ℂ) * τ = w + (i : ℤ) * τ + τ := by push_cast; ring
      rw [e, hconst _ (add_int_mem hw i), ih]
      push_cast
      ring
    | pred i ih =>
      have e : w + ((-i : ℤ) : ℂ) * τ = w + ((-i - 1 : ℤ) : ℂ) * τ + τ := by push_cast; ring
      rw [e, hconst _ (add_int_mem hw _)] at ih
      push_cast at ih ⊢
      linear_combination ih
  refine ⟨k, fun hk0 => ?_, hn⟩
  subst hk0
  obtain ⟨L, hLc, hLe⟩ := exists_log (convex_strip mI) (isOpen_strip mI) (h.ne_J.image Φ |>.mono h.maps.image_subset)
    h.diffQ.continuousOn h.ne0
  have hper : ∀ w ∈ strip mJ, ∀ w' ∈ strip mJ, P w = P w' → Φ w' = Φ w := by
    intro w hw w' hw' e
    obtain ⟨n, rfl⟩ := (h.eqP w hw w' hw').1 e
    rw [hn w hw n]
    simp
  have hex : ∀ z ∈ P '' strip mJ, ∃ w, w ∈ strip mJ ∧ P w = z := fun z hz => hz
  let Λ : ℂ → ℂ := fun z => L (Φ (Classical.epsilon fun w => w ∈ strip mJ ∧ P w = z))
  have hΛ : ∀ w ∈ strip mJ, Λ (P w) = L (Φ w) := by
    intro w hw
    have h2 := Classical.epsilon_spec (hex _ (mem_image_of_mem P hw))
    exact congrArg L (hper _ hw _ h2.1 h2.2.symm)
  refine h.nolog ⟨Λ, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Tendsto.mono_left ?_ (nhds_le_map h.diffP h.eqP hw)
    rw [tendsto_map'_iff, hΛ w hw]
    have h3 : ContinuousAt (fun z => L (Φ z)) w :=
      (hLc.continuousAt ((isOpen_strip mI).mem_nhds (h.maps hw))).comp (h.cont.continuousAt ((isOpen_strip mJ).mem_nhds hw))
    refine h3.tendsto.congr' ?_
    exact eventually_of_mem ((isOpen_strip mJ).mem_nhds hw) fun z hz => (hΛ z hz).symm
  · rintro _ ⟨w, hw, rfl⟩
    rw [hΛ w hw, hLe _ (h.maps hw), h.comm w hw]

theorem injOn (h : Read mI mJ Q P Φ) : InjOn Φ (strip mJ) := by
  obtain ⟨k, hk, hs⟩ := h.shift
  intro w hw w' hw' e
  have h1 : P w = P w' := by rw [← h.comm w hw, ← h.comm w' hw', e]
  obtain ⟨n, rfl⟩ := (h.eqP w hw w' hw').1 h1
  rw [hs w hw n] at e
  have h2 : (n : ℂ) * k * τ = 0 := by linear_combination -e
  have h3 : n = 0 := by
    simpa [hk, tau_ne] using h2
  simp [h3]

theorem differentiableOn (h : Read mI mJ Q P Φ) : DifferentiableOn ℂ Φ (strip mJ) := by
  intro w hw
  set z := Φ w with hz
  have hzm : z ∈ strip mI := h.maps hw
  have han : AnalyticAt ℂ Q z := h.diffQ.analyticOnNhd (isOpen_strip mI) z hzm
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 (isOpen_strip mI) z hzm
  set s := min r 1 with hs
  have hs0 : 0 < s := lt_min hr one_pos
  have hsS : ball z s ⊆ strip mI := (ball_subset_ball (min_le_left _ _)).trans hrS
  have hinj : InjOn Q (ball z s) := by
    intro a ha b hb e
    obtain ⟨n, hn⟩ := (h.eqQ a (hsS ha) b (hsS hb)).1 e
    have h2 : (n : ℝ) * (2 * π) = (b - a).im := by
      rw [sub_im, hn, add_int_im]; ring
    have h3 : |(b - a).im| < 2 := by
      have h4 : dist b a < 2 := by
        have := dist_triangle_right b a z
        have h5 : s ≤ 1 := min_le_right _ _
        linarith [mem_ball.1 ha, mem_ball.1 hb]
      exact (abs_im_le_norm _).trans_lt (by rwa [dist_eq_norm] at h4)
    have h6 : n = 0 := by
      by_contra h6
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h6
      rw [← h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
      nlinarith [Real.pi_gt_three]
    rw [hn, h6]; simp
  have hd : deriv Q z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (h.diffQ.mono hsS) hinj (mem_ball_self hs0)
  have hstr : HasStrictDerivAt Q (deriv Q z) z := han.hasStrictDerivAt
  set R := hstr.localInverse Q (deriv Q z) z hd with hR
  have hRd : DifferentiableAt ℂ R (Q z) := (hstr.to_localInverse hd).hasDerivAt.differentiableAt
  have hleft : ∀ᶠ x in 𝓝 z, R (Q x) = x := (hstr.hasStrictFDerivAt_equiv hd).eventually_left_inverse
  have hev : Φ =ᶠ[𝓝 w] fun x => R (P x) := by
    have h1 : ∀ᶠ x in 𝓝 w, R (Q (Φ x)) = Φ x :=
      (h.cont.continuousAt ((isOpen_strip mJ).mem_nhds hw)).eventually hleft
    filter_upwards [h1, (isOpen_strip mJ).mem_nhds hw] with x hx hxS
    rw [← h.comm x hxS, hx]
  have hPd : DifferentiableAt ℂ P w := h.diffP.differentiableAt ((isOpen_strip mJ).mem_nhds hw)
  have hRd' : DifferentiableAt ℂ R (P w) := by rwa [← h.comm w hw]
  exact ((hRd'.comp w hPd).congr_of_eventuallyEq hev).differentiableWithinAt

/-- No interval of the inner edge is read at one point. -/
theorem not_const_near (h : Read mI mJ Q P Φ) {p : ℂ} (hp : p ∈ strip mJ) {a : ℂ} : ¬ ∀ᶠ w in 𝓝 p, Φ w = a := by
  intro hc
  have h1 : ∀ᶠ w in 𝓝[≠] p, w ∈ strip mJ ∧ Φ w = a :=
    nhdsWithin_le_nhds <| Filter.Eventually.and ((isOpen_strip mJ).mem_nhds hp) hc
  obtain ⟨w, ⟨w1, w2⟩, w3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact w3 (h.injOn w1 hp (w2.trans hc.self_of_nhds.symm))

/-- **The tip of the line is read at one height of the inner edge.** `α` runs the new piece of the line in the old strip, from the
inner edge to the tip `α 1`; `T` is the trace of the new stub. -/
theorem height_unique (h : Read mI mJ Q P Φ) (contQ : ContinuousOn Q {w | w.re ∈ Ico 0 mI})
    (contP : ∀ y : ℝ, Tendsto P (𝓝[strip mJ] (y * I)) (𝓝 (P (y * I))))
    {T : Set ℂ} (hPT : ∀ y : ℝ, P (y * I) ∈ T) (hTP : ∀ w ∈ strip mJ, P w ∉ T)
    {α : ℝ → ℂ} (αc : ContinuousOn α (Icc 0 1)) (αi : InjOn α (Icc 0 1)) (α0 : (α 0).re = 0)
    (αre : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ∈ Ico 0 mI)
    (cover : ∀ z ∈ strip mI, Q z ∈ T → ∃ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, z = α u + n * τ)
    (avoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, α u + n * τ ∉ Φ '' strip mJ)
    {y y' : ℝ} (hy : Tendsto Φ (𝓝[strip mJ] (y * I)) (𝓝 (α 1)))
    (hy' : Tendsto Φ (𝓝[strip mJ] (y' * I)) (𝓝 (α 1))) : y = y' := by
  by_contra hne
  wlog hlt : y < y' generalizing y y' with H
  · exact H hy' hy (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  set a := α 1 with ha
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have haΦ : a ∉ Φ '' strip mJ := by simpa using avoid 1 h01 0
  set ε : ℝ := mJ / 2 with hε
  have hε0 : 0 < ε := by have := h.posJ; positivity
  have hεm : ε < mJ := by have := h.posJ; rw [hε]; linarith
  set L : ℝ := y' - y with hL
  have hL0 : 0 < L := sub_pos.2 hlt
  set σ : ℝ → ℂ := fun t => ⟨ε * Real.sin (π * t), y + t * L⟩ with hσ
  have hσc : Continuous σ := by
    have e : σ = fun t => ((ε * Real.sin (π * t) : ℝ) : ℂ) + ((y + t * L : ℝ) : ℂ) * I := by
      funext t
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hσS : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∈ strip mJ := fun t ht =>
    ⟨mul_pos hε0 (hsin t ht), (mul_le_of_le_one_right hε0.le (Real.sin_le_one _)).trans_lt hεm⟩
  set u : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then Φ (σ t) else a with hu
  have huin : ∀ t ∈ Ioo (0 : ℝ) 1, u t = Φ (σ t) := fun t ht => if_pos ht
  have huout : ∀ t ∉ Ioo (0 : ℝ) 1, u t = a := fun t ht => if_neg ht
  have hend : ∀ (t0 yv : ℝ), t0 ∉ Ioo (0 : ℝ) 1 → σ t0 = yv * I →
      Tendsto Φ (𝓝[strip mJ] (yv * I)) (𝓝 a) → ContinuousWithinAt u (Icc 0 1) t0 := by
    intro t0 yv ht0 hσ0 ht
    have h1 : Tendsto u (𝓝[Icc 0 1 ∩ Ioo 0 1] t0) (𝓝 a) := by
      have h2 : Tendsto σ (𝓝[Icc 0 1 ∩ Ioo 0 1] t0) (𝓝[strip mJ] (yv * I)) := by
        rw [← hσ0]
        exact tendsto_nhdsWithin_iff.2 ⟨(hσc.tendsto t0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht => hσS t ht.2⟩
      exact (ht.comp h2).congr' (eventually_nhdsWithin_of_forall fun t ht => (huin t ht.2).symm)
    have h3 : Tendsto u (𝓝[Icc 0 1 \ Ioo 0 1] t0) (𝓝 a) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (huout t ht.2).symm)
    rw [ContinuousWithinAt, huout t0 ht0, ← inter_union_sdiff (Icc (0 : ℝ) 1) (Ioo 0 1), nhdsWithin_union, tendsto_sup]
    exact ⟨h1, h3⟩
  have huc : ContinuousOn u (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      refine hend 0 y (by simp) ?_ hy
      apply Complex.ext <;> simp [hσ]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      refine hend 1 y' (by simp) ?_ hy'
      apply Complex.ext <;> simp [hσ, hL]
    have htm : t ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    have h2 : u =ᶠ[𝓝 t] fun s => Φ (σ s) := eventually_of_mem (isOpen_Ioo.mem_nhds htm) huin
    have h3 : ContinuousAt (fun s => Φ (σ s)) t :=
      (h.cont.continuousAt ((isOpen_strip mJ).mem_nhds (hσS t htm))).comp hσc.continuousAt
    exact (h3.congr h2.symm).continuousWithinAt
  have hinjσ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, Φ (σ s) = Φ (σ t) → s = t := by
    intro s hs t ht e
    have h1 := congrArg Complex.im (h.injOn (hσS s hs) (hσS t ht) e)
    simp only [hσ] at h1
    exact mul_right_cancel₀ hL0.ne' (add_left_cancel h1)
  have hui : InjOn u (Ico 0 1) := by
    intro s hs t ht e
    have key : ∀ x ∈ Ico (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → x = 0 := fun x hx hn => by
      by_contra h0
      exact hn ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2⟩
    by_cases hsI : s ∈ Ioo (0 : ℝ) 1 <;> by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · rw [huin s hsI, huin t htI] at e
      exact hinjσ s hsI t htI e
    · rw [huin s hsI, huout t htI] at e
      exact absurd ⟨_, hσS s hsI, e⟩ haΦ
    · rw [huout s hsI, huin t htI] at e
      exact absurd ⟨_, hσS t htI, e.symm⟩ haΦ
    · rw [key s hs hsI, key t ht htI]
  have hu01 : u 0 = u 1 := by
    rw [huout 0 (by simp), huout 1 (by simp)]
  set Γ := u '' Icc 0 1 with hΓ
  have hJ := IGBlueprint.Lib.N74_1Jordan.jordan_of_loop huc hui hu01
  obtain ⟨x1, hx1, x0, hx0, hb1, hb0, -, hcompl, hf1, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hJ
  set C1 := connectedComponentIn Γᶜ x1 with hC1
  set C0 := connectedComponentIn Γᶜ x0 with hC0
  have haΓ : a ∈ Γ := ⟨0, ⟨le_rfl, zero_le_one⟩, huout 0 (by simp)⟩
  have hΓΦ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ (σ t) ∈ Γ := fun t ht => ⟨t, Ioo_subset_Icc_self ht, huin t ht⟩
  have hΓc : ∀ z ∈ Γ, z = a ∨ ∃ t ∈ Ioo (0 : ℝ) 1, z = Φ (σ t) := by
    rintro z ⟨t, -, rfl⟩
    by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · exact Or.inr ⟨t, htI, huin t htI⟩
    · exact Or.inl (huout t htI)
  have hC1o : IsOpen C1 := hJ.elim fun _ _ => by
    have hΓcl : IsClosed Γ := (isCompact_Icc.image_of_continuousOn huc).isClosed
    exact hΓcl.isOpen_compl.connectedComponentIn
  have hC1Γ : ∀ z ∈ C1, z ∉ Γ := fun z hz => connectedComponentIn_subset Γᶜ x1 hz
  have hin : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Γᶜ → ∀ z ∈ S, z ∈ C1 → S ⊆ C1 := by
    intro S hS hSΓ z hzS hz
    rw [hC1, connectedComponentIn_eq hz]
    exact hS.subset_connectedComponentIn hzS hSΓ
  have hunb : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Γᶜ → ¬ Bornology.IsBounded S → ∀ z ∈ S, z ∉ C1 := by
    intro S hS hSΓ hb z hzS hz
    exact hb (hb1.subset (hin S hS hSΓ z hzS hz))
  -- the two sides of the crosscut
  set D1 : Set ℂ := (fun x : ℝ × ℝ => (⟨x.1 * (ε * Real.sin (π * x.2)), y + x.2 * L⟩ : ℂ)) '' (Ioo 0 1 ×ˢ Ioo 0 1) with hD1
  set D2 : Set ℂ := {w | w ∈ strip mJ ∧ (w.im ∈ Ioo y y' → ε * Real.sin (π * ((w.im - y) / L)) < w.re)} with hD2
  have hD1c : IsPreconnected D1 := by
    refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    have e : (fun x : ℝ × ℝ => (⟨x.1 * (ε * Real.sin (π * x.2)), y + x.2 * L⟩ : ℂ)) =
        fun x => ((x.1 * (ε * Real.sin (π * x.2)) : ℝ) : ℂ) + ((y + x.2 * L : ℝ) : ℂ) * I := by
      funext x
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hD1m : ∀ w, w ∈ D1 ↔ w.im ∈ Ioo y y' ∧ 0 < w.re ∧ w.re < ε * Real.sin (π * ((w.im - y) / L)) := by
    intro w
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      have e : (y + t * L - y) / L = t := by field_simp; ring
      have hp := mul_pos hε0 (hsin t ht)
      dsimp only
      rw [e]
      refine ⟨⟨?_, ?_⟩, mul_pos hs.1 hp, ?_⟩
      · nlinarith [mul_pos ht.1 hL0]
      · have : t * L < 1 * L := mul_lt_mul_of_pos_right ht.2 hL0
        rw [hL] at this ⊢
        linarith
      · calc s * (ε * Real.sin (π * t)) < 1 * (ε * Real.sin (π * t)) := mul_lt_mul_of_pos_right hs.2 hp
          _ = _ := one_mul _
    · rintro ⟨him, hre, hlt'⟩
      set t := (w.im - y) / L with ht
      have htI : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos (by linarith [him.1]) hL0, (div_lt_one hL0).2 ?_⟩
        rw [hL]; linarith [him.2]
      have hp := mul_pos hε0 (hsin t htI)
      refine ⟨(w.re / (ε * Real.sin (π * t)), t), ⟨⟨div_pos hre hp, (div_lt_one hp).2 hlt'⟩, htI⟩, ?_⟩
      apply Complex.ext
      · show w.re / (ε * Real.sin (π * t)) * (ε * Real.sin (π * t)) = w.re
        rw [div_mul_cancel₀ _ hp.ne']
      · show y + t * L = w.im
        rw [ht, div_mul_cancel₀ _ hL0.ne']; ring
  have hD1S : D1 ⊆ strip mJ := by
    intro w hw
    obtain ⟨-, h1, h2⟩ := (hD1m w).1 hw
    exact ⟨h1, h2.trans ((mul_le_of_le_one_right hε0.le (Real.sin_le_one _)).trans_lt hεm)⟩
  have hsplit : ∀ w ∈ strip mJ, w ∈ D1 ∨ w ∈ D2 ∨ ∃ t ∈ Ioo (0 : ℝ) 1, w = σ t := by
    intro w hw
    by_cases h2 : w ∈ D2
    · exact Or.inr (Or.inl h2)
    have h3 : w.im ∈ Ioo y y' ∧ w.re ≤ ε * Real.sin (π * ((w.im - y) / L)) := by
      by_contra h3
      exact h2 ⟨hw, fun him => not_le.1 fun hle => h3 ⟨him, hle⟩⟩
    rcases h3.2.lt_or_eq with h4 | h4
    · exact Or.inl ((hD1m w).2 ⟨h3.1, hw.1, h4⟩)
    refine Or.inr (Or.inr ⟨(w.im - y) / L, ⟨div_pos (by linarith [h3.1.1]) hL0, (div_lt_one hL0).2 ?_⟩, ?_⟩)
    · rw [hL]; linarith [h3.1.2]
    apply Complex.ext
    · exact h4
    · show w.im = y + (w.im - y) / L * L
      rw [div_mul_cancel₀ _ hL0.ne']; ring
  have hout : ∀ w ∈ strip mJ, (∀ t ∈ Ioo (0 : ℝ) 1, w ≠ σ t) → Φ w ∉ Γ := by
    intro w hw hne' hz
    rcases hΓc _ hz with e | ⟨t, ht, e⟩
    · exact haΦ ⟨w, hw, e⟩
    · exact hne' t ht (h.injOn hw (hσS t ht) e)
  have hD1σ : ∀ w ∈ D1, ∀ t ∈ Ioo (0 : ℝ) 1, w ≠ σ t := by
    rintro w hw t ht rfl
    have h1 := ((hD1m _).1 hw).2.2
    have e : (y + t * L - y) / L = t := by field_simp; ring
    simp only [hσ, e] at h1
    exact lt_irrefl _ h1
  have hD2σ : ∀ w ∈ D2, ∀ t ∈ Ioo (0 : ℝ) 1, w ≠ σ t := by
    rintro w hw t ht rfl
    have e : (y + t * L - y) / L = t := by field_simp; ring
    have him : (σ t).im ∈ Ioo y y' := by
      refine ⟨by show y < y + t * L; nlinarith [mul_pos ht.1 hL0], ?_⟩
      show y + t * L < y'
      have : t * L < 1 * L := mul_lt_mul_of_pos_right ht.2 hL0
      rw [hL] at this ⊢
      linarith
    have h1 := hw.2 him
    simp only [hσ, e] at h1
    exact lt_irrefl _ h1
  -- the far side is unbounded
  set E : Set ℂ := {w | w.re ∈ Ioo ε mJ} with hE
  have hEc : IsPreconnected E := ((convex_Ioo ε mJ).linear_preimage reLm).isPreconnected
  have hED : E ⊆ D2 := by
    intro w hw
    exact ⟨⟨hε0.trans hw.1, hw.2⟩, fun _ => (mul_le_of_le_one_right hε0.le (Real.sin_le_one _)).trans_lt hw.1⟩
  set w0 : ℂ := (((ε + mJ) / 2 : ℝ) : ℂ) with hw0
  have hw0E : w0 ∈ E := by
    show w0.re ∈ Ioo ε mJ
    rw [hw0, ofReal_re]
    exact ⟨by linarith, by linarith⟩
  have hD2c : IsPreconnected D2 := by
    refine isPreconnected_of_forall w0 fun w hw => ?_
    set b : ℝ := max w.re ((ε + mJ) / 2) with hb
    set S : Set ℂ := (fun x : ℝ => (⟨x, w.im⟩ : ℂ)) '' Icc w.re b with hS
    have hbm : b < mJ := max_lt hw.1.2 (by linarith)
    have hSD : S ⊆ D2 := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨hw.1.1.trans_le hx.1, hx.2.trans_lt hbm⟩, fun him => (hw.2 him).trans_le hx.1⟩
    have hbE : (⟨b, w.im⟩ : ℂ) ∈ E :=
      ⟨lt_of_lt_of_le (by linarith : ε < (ε + mJ) / 2) (le_max_right _ _), hbm⟩
    have hSc : IsPreconnected S := by
      refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
      have e : (fun x : ℝ => (⟨x, w.im⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I := by
        funext x
        exact Complex.mk_eq_add_mul_I _ _
      rw [e]
      fun_prop
    refine ⟨E ∪ S, union_subset hED hSD, Or.inl hw0E, Or.inr ⟨w.re, ⟨le_rfl, le_max_left _ _⟩, rfl⟩, ?_⟩
    exact hEc.union _ hbE ⟨b, ⟨le_max_left _ _, le_rfl⟩, rfl⟩ hSc
  obtain ⟨k, hk, hs⟩ := h.shift
  have hΦD2 : ∀ w ∈ D2, Φ w ∉ C1 := by
    intro w hw
    refine hunb (Φ '' D2) (hD2c.image Φ (h.cont.mono fun z hz => hz.1)) ?_ ?_ _ (mem_image_of_mem Φ hw)
    · rintro _ ⟨z, hz, rfl⟩
      exact hout z hz.1 (hD2σ z hz)
    · intro hb
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      have hw0S : w0 ∈ strip mJ := (hED hw0E).1
      obtain ⟨n, hn⟩ := exists_nat_gt (M + ‖Φ w0‖)
      have hm : w0 + (n : ℤ) * τ ∈ D2 := hED (show (w0 + (n : ℤ) * τ).re ∈ Ioo ε mJ by rw [add_int_re]; exact hw0E)
      have h1 := hM _ (mem_image_of_mem Φ hm)
      rw [hs w0 hw0S] at h1
      have h2 : ‖(((n : ℤ) : ℂ) * (k : ℂ) * τ)‖ ≤ M + ‖Φ w0‖ := by
        have := norm_sub_le (Φ w0 + ((n : ℤ) : ℂ) * (k : ℂ) * τ) (Φ w0)
        rw [add_sub_cancel_left] at this
        linarith
      have h3 : (n : ℝ) ≤ ‖(((n : ℤ) : ℂ) * (k : ℂ) * τ)‖ := by
        have h4 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
          rw [Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs hk
        have h5 : (1 : ℝ) ≤ ‖τ‖ := by
          have e : ‖τ‖ = 2 * π := by
            simp [τ, abs_of_pos Real.pi_pos]
          rw [e]; linarith [Real.pi_gt_three]
        rw [norm_mul, norm_mul, Int.cast_natCast, Complex.norm_natCast]
        calc (n : ℝ) = n * 1 * 1 := by ring
          _ ≤ n * ‖(k : ℂ)‖ * ‖τ‖ := by gcongr
      linarith
  have hΦD1 : Φ '' D1 ⊆ C1 := by
    have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1 : Φ (σ (1 / 2)) ∈ closure C1 := by
      have : Φ (σ (1 / 2)) ∈ frontier C1 := by rw [hf1]; exact hΓΦ _ h12
      exact frontier_subset_closure this
    have h2 : Φ '' strip mJ ∈ 𝓝 (Φ (σ (1 / 2))) := by
      have hw := hσS _ h12
      have h3 : 𝓝 (Φ (σ (1 / 2))) ≤ map Φ (𝓝 (σ (1 / 2))) := by
        have han : AnalyticAt ℂ Φ (σ (1 / 2)) := h.differentiableOn.analyticOnNhd (isOpen_strip mJ) _ hw
        exact han.eventually_constant_or_nhds_le_map_nhds.resolve_left (h.not_const_near hw)
      exact h3 (image_mem_map ((isOpen_strip mJ).mem_nhds hw))
    obtain ⟨z, ⟨w, hw, e⟩, hz⟩ := mem_closure_iff_nhds.1 h1 _ h2
    have hw1 : w ∈ D1 := by
      rcases hsplit w hw with h4 | h4 | ⟨t, ht, rfl⟩
      · exact h4
      · exact absurd (e ▸ hz) (hΦD2 w h4)
      · exact absurd (e ▸ hΓΦ t ht) (hC1Γ z hz)
    refine hin _ (hD1c.image Φ (h.cont.mono hD1S)) ?_ _ (mem_image_of_mem Φ hw1) (e ▸ hz)
    rintro _ ⟨v, hv, rfl⟩
    exact hout v (hD1S hv) (hD1σ v hv)
  -- the inside of the crosscut meets no lift of the line
  have hΓre : ∀ z ∈ Γ, 0 ≤ z.re ∧ z.re < mI := by
    intro z hz
    rcases hΓc z hz with rfl | ⟨t, ht, rfl⟩
    · exact ⟨(αre 1 h01).1, (αre 1 h01).2⟩
    · have := h.maps (hσS t ht)
      exact ⟨this.1.le, this.2⟩
  have hC1re : ∀ z ∈ C1, 0 < z.re ∧ z.re < mI := by
    have hL' : ∀ z : ℂ, z.re < 0 → z ∉ C1 := by
      intro z hz
      refine hunb {w | w.re < 0} ((convex_Iio (0 : ℝ)).linear_preimage reLm).isPreconnected
        (fun w hw hwΓ => absurd hw (not_lt.2 (hΓre w hwΓ).1)) (fun hb => ?_) z hz
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      have h1 := hM ((-(|M| + 1) : ℝ) : ℂ) (show ((-(|M| + 1) : ℝ) : ℂ).re < 0 by
        rw [ofReal_re]; linarith [abs_nonneg M])
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self M]
    have hR' : ∀ z : ℂ, mI < z.re → z ∉ C1 := by
      intro z hz
      refine hunb {w | mI < w.re} ((convex_Ioi mI).linear_preimage reLm).isPreconnected
        (fun w (hw : mI < w.re) hwΓ => absurd hw (not_lt.2 (hΓre w hwΓ).2.le)) (fun hb => ?_) z hz
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      have h1 := hM ((mI + |M| + 1 : ℝ) : ℂ) (show mI < ((mI + |M| + 1 : ℝ) : ℂ).re by
        rw [ofReal_re]; linarith [abs_nonneg M])
      rw [Complex.norm_real, Real.norm_of_nonneg (by have := h.posI; positivity)] at h1
      linarith [le_abs_self M, h.posI]
    intro z hz
    have hn : C1 ∈ 𝓝 z := hC1o.mem_nhds hz
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hn
    have hmv : ∀ s : ℝ, |s| < r → (z + s) ∈ C1 := fun s hs => hrS (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]; exact hs)
    have hr2 : |r / 2| < r := by rw [abs_of_pos (by positivity)]; linarith
    constructor
    · by_contra h1
      refine hL' _ ?_ (hmv (-(r / 2)) (by rwa [abs_neg]))
      rw [add_re, ofReal_re]; linarith
    · by_contra h1
      refine hR' _ ?_ (hmv (r / 2) hr2)
      rw [add_re, ofReal_re]; linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn αc).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hbound : ∀ n : ℤ, ∀ s ∈ Icc (0 : ℝ) 1, α s + n * τ = a → n.natAbs ≤ N := by
    intro n s hs e
    have h1 : ‖(n : ℂ) * τ‖ ≤ B + B := by
      have e' : (n : ℂ) * τ = a - α s := by rw [← e]; ring
      rw [e']
      exact (norm_sub_le _ _).trans (add_le_add (hB _ (mem_image_of_mem α h01)) (hB _ (mem_image_of_mem α hs)))
    have h2 : ‖(n : ℂ) * τ‖ = |(n : ℝ)| * (2 * π) := by
      rw [norm_mul, Complex.norm_intCast]
      simp [τ, abs_of_pos Real.pi_pos]
    have h3 : (n.natAbs : ℝ) ≤ N := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
    exact_mod_cast h3
  have hline : ∀ (n : ℤ), ∀ v ∈ Icc (0 : ℝ) 1, α v + n * τ ≠ a → α v + n * τ ∉ Γ := by
    intro n v hv hne' hz
    rcases hΓc _ hz with e | ⟨t, ht, e⟩
    · exact hne' e
    · exact avoid v hv n ⟨σ t, hσS t ht, e.symm⟩
  have hshiftc : ∀ (n : ℤ) (c d : ℝ), 0 ≤ c → d ≤ 1 → IsPreconnected ((fun v => α v + n * τ) '' Icc c d) := by
    intro n c d hc hd
    exact isPreconnected_Icc.image _ ((αc.mono (Icc_subset_Icc hc hd)).add continuousOn_const)
  have hrec : ∀ m : ℕ, ∀ n : ℤ, N + 1 - n.natAbs = m → ∀ t ∈ Icc (0 : ℝ) 1, α t + n * τ ≠ a → α t + n * τ ∉ C1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hm t ht hne' hC
      by_cases hex : ∃ s ∈ Icc 0 t, α s + n * τ = a
      · obtain ⟨s, hs, e⟩ := hex
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hst : s < t := lt_of_le_of_ne hs.2 fun hc => hne' (hc ▸ e)
        have hn0 : n ≠ 0 := by
          intro hn0
          rw [hn0] at e
          have : α s = α 1 := by simpa using e
          have := αi hs1 h01 this
          linarith [ht.2]
        have hsub : (fun v => α v + n * τ) '' Icc t 1 ⊆ C1 := by
          refine hin _ (hshiftc n t 1 ht.1 le_rfl) ?_ _ ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩ hC
          rintro _ ⟨v, hv, rfl⟩
          have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hv.1, hv.2⟩
          refine hline n v hv1 fun e' => ?_
          have := αi hv1 hs1 (add_right_cancel (e'.trans e.symm))
          linarith [hv.1]
        have h1 : α 1 + n * τ ∈ C1 := hsub ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩
        have h2 : α 1 + n * τ = α s + ((2 * n : ℤ) : ℂ) * τ := by
          rw [← ha, ← e]; push_cast; ring
        have hne2 : α s + ((2 * n : ℤ) : ℂ) * τ ≠ a := by
          rw [← h2, ← ha]
          intro h3
          have : (n : ℂ) * τ = 0 := by linear_combination h3
          simp [tau_ne, hn0] at this
        have hNn := hbound n s hs1 e
        refine ih (N + 1 - (2 * n).natAbs) ?_ (2 * n) rfl s hs1 hne2 (h2 ▸ h1)
        have : (2 * n).natAbs = 2 * n.natAbs := by rw [Int.natAbs_mul]; rfl
        have : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn0
        omega
      · have hsub : (fun v => α v + n * τ) '' Icc 0 t ⊆ C1 := by
          refine hin _ (hshiftc n 0 t le_rfl ht.2) ?_ _ ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩ hC
          rintro _ ⟨v, hv, rfl⟩
          exact hline n v ⟨hv.1, hv.2.trans ht.2⟩ fun e' => hex ⟨v, hv, e'⟩
        have h1 := (hC1re _ (hsub ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)).1
        rw [add_int_re, α0] at h1
        exact lt_irrefl _ h1
  have hC1T : ∀ z ∈ C1, Q z ∉ T := by
    intro z hz hQz
    obtain ⟨t, ht, n, rfl⟩ := cover z (hC1re z hz) hQz
    exact hrec _ n rfl t ht (fun e => hC1Γ _ hz (e ▸ haΓ)) hz
  -- hence the whole segment of the inner edge is read at the tip
  have hcl : closure C1 = C1 ∪ Γ := by rw [closure_eq_self_union_frontier, hf1]
  have hK : IsCompact (closure C1) := hb1.isCompact_closure
  have hlim : ∀ s ∈ Ioo y y', Tendsto Φ (𝓝[D1] (s * I)) (𝓝 a) := by
    intro s hs
    have hmem : ∀ᶠ w in 𝓝[D1] ((s : ℂ) * I), Φ w ∈ closure C1 :=
      eventually_nhdsWithin_of_forall fun w hw => subset_closure (hΦD1 (mem_image_of_mem Φ hw))
    refine hK.tendsto_nhds_of_unique_mapClusterPt hmem fun z hzK hz => ?_
    obtain ⟨F, hF, hFt⟩ := mapClusterPt_iff_ultrafilter.1 hz
    have hFD : ∀ᶠ w in (F : Filter ℂ), w ∈ D1 := hF self_mem_nhdsWithin
    have hQz : Q z = P (s * I) := by
      have hzS : z ∈ {w : ℂ | w.re ∈ Ico 0 mI} := by
        rw [hcl] at hzK
        rcases hzK with h1 | h1
        · exact ⟨(hC1re z h1).1.le, (hC1re z h1).2⟩
        · exact hΓre z h1
      have h2 : Tendsto Φ (F : Filter ℂ) (𝓝[{w : ℂ | w.re ∈ Ico 0 mI}] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hFt, ?_⟩
        filter_upwards [hFD] with w hw
        have := h.maps (hD1S hw)
        exact ⟨this.1.le, this.2⟩
      have h3 : Tendsto (fun w => Q (Φ w)) (F : Filter ℂ) (𝓝 (Q z)) := (contQ z hzS).tendsto.comp h2
      have h4 : Tendsto (fun w => Q (Φ w)) (F : Filter ℂ) (𝓝 (P (s * I))) := by
        have h5 : (F : Filter ℂ) ≤ 𝓝[strip mJ] ((s : ℂ) * I) := hF.trans (nhdsWithin_mono _ hD1S)
        refine ((contP s).mono_left h5).congr' ?_
        filter_upwards [hFD] with w hw
        exact (h.comm w (hD1S hw)).symm
      exact tendsto_nhds_unique h3 h4
    rw [hcl] at hzK
    rcases hzK with h1 | h1
    · exact absurd (hQz ▸ hPT s) (hC1T z h1)
    rcases hΓc z h1 with h2 | ⟨t, ht, h2⟩
    · exact h2
    have hw := hσS t ht
    rw [h2, h.comm _ hw] at hQz
    exact absurd (hQz ▸ hPT s) (hTP _ hw)
  -- contradiction with injectivity
  set m : ℝ := (y + y') / 2 with hm
  set O : Set ℂ := {w | w.im ∈ Ioo y y' ∧ w.re < ε * Real.sin (π * ((w.im - y) / L))} with hO
  have hOo : IsOpen O := by
    refine (isOpen_Ioo.preimage continuous_im).inter (isOpen_lt continuous_re ?_)
    fun_prop
  have hmO : (m : ℂ) * I ∈ O := by
    have him : ((m : ℂ) * I).im = m := by simp
    have hre : ((m : ℂ) * I).re = 0 := by simp
    have e : (m - y) / L = 1 / 2 := by rw [hm, hL]; rw [div_eq_iff (by linarith)]; ring
    refine ⟨by rw [him, hm]; exact ⟨by linarith, by linarith⟩, ?_⟩
    rw [him, hre, e, show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact hε0
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hOo _ hmO
  have hbox : Ioo 0 (r / 2) ×ℂ Ioo (m - r / 2) (m + r / 2) ⊆ D1 := by
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    have hw : w ∈ ball ((m : ℂ) * I) r := by
      rw [mem_ball, dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : (w - m * I).re = w.re := by simp
      have e2 : (w - m * I).im = w.im - m := by simp
      rw [e1, e2, abs_of_pos h1]
      have : |w.im - m| < r / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    exact (hD1m w).2 ⟨(hrO hw).1, h1, (hrO hw).2⟩
  have hmI : ∀ s ∈ Ioo (m - r / 2) (m + r / 2), s ∈ Ioo y y' := by
    intro s hs
    have hw : (s : ℂ) * I ∈ ball ((m : ℂ) * I) r := by
      rw [mem_ball, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa using (hrO hw).1
  obtain ⟨M, hM⟩ := hb1.exists_norm_le
  obtain ⟨p, hp, hpa⟩ := const_of_edge (Φ := Φ) (a := a) (y0 := m) (δ0 := r / 2) (M := M) (by positivity)
    (h.differentiableOn.mono (hbox.trans hD1S)) (fun w hw => hM _ (hΦD1 (mem_image_of_mem Φ (hbox hw))))
    (fun s hs => (hlim s (hmI s hs)).mono_left (nhdsWithin_mono _ hbox))
  exact h.not_const_near (hD1S (hbox hp)) hpa

/-- The reading of the inner edge is continuous on every interval where it exists. -/
theorem continuousOn_edge {c d : ℝ} {φ : ℝ → ℂ}
    (hl : ∀ y ∈ Icc c d, Tendsto Φ (𝓝[strip mJ] (y * I)) (𝓝 (φ y))) (h : Read mI mJ Q P Φ) : ContinuousOn φ (Icc c d) := by
  intro y hy
  have hcl : ∀ s : ℝ, (s : ℂ) * I ∈ closure (strip mJ) := by
    intro s
    have e : strip mJ = re ⁻¹' Ioo 0 mJ := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo h.posJ.ne]
    refine ⟨by simp, by simpa using h.posJ.le⟩
  rw [Metric.continuousWithinAt_iff]
  intro e he
  obtain ⟨r, hr, hb⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hl y hy) (e / 2) (half_pos he)
  refine ⟨r / 2, half_pos hr, fun {s} hs hsd => ?_⟩
  have hne : (𝓝[strip mJ] ((s : ℂ) * I)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl s)
  have h1 : ∀ᶠ w in 𝓝[strip mJ] ((s : ℂ) * I), dist (Φ w) (φ y) ≤ e / 2 := by
    have h2 : ∀ᶠ w in 𝓝[strip mJ] ((s : ℂ) * I), dist w ((s : ℂ) * I) < r / 2 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (half_pos hr))
    filter_upwards [h2, self_mem_nhdsWithin] with w hw hwS
    refine (hb hwS ?_).le
    have h3 : dist ((s : ℂ) * I) ((y : ℂ) * I) = dist s y := by
      rw [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← ofReal_sub, Complex.norm_real, dist_eq_norm]
    linarith [dist_triangle w ((s : ℂ) * I) ((y : ℂ) * I)]
  have h4 : dist (φ s) (φ y) ≤ e / 2 := le_of_tendsto ((hl s hs).dist tendsto_const_nhds) h1
  linarith

/-- The reading of the inner edge is constant on no interval. -/
theorem edge_not_const (h : Read mI mJ Q P Φ) {c d : ℝ} (hcd : c < d) {φ : ℝ → ℂ}
    (hl : ∀ y ∈ Icc c d, Tendsto Φ (𝓝[strip mJ] (y * I)) (𝓝 (φ y))) {b : ℂ} : ¬ ∀ y ∈ Icc c d, φ y = b := by
  intro hb
  set m : ℝ := (c + d) / 2 with hm
  have hmI : m ∈ Icc c d := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  obtain ⟨r, hr, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hl m hmI) 1 one_pos
  set δ : ℝ := min (min (r / 2) (mJ / 2)) ((d - c) / 4) with hδ
  have hδ0 : 0 < δ := by
    have := h.posJ
    refine lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδm : δ ≤ mJ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδd : δ ≤ (d - c) / 4 := min_le_right _ _
  have hbox : Ioo 0 δ ×ℂ Ioo (m - δ) (m + δ) ⊆ strip mJ := by
    rintro w ⟨⟨h1, h2⟩, -⟩
    exact ⟨h1, by linarith [h.posJ]⟩
  have hsI : ∀ s ∈ Ioo (m - δ) (m + δ), s ∈ Icc c d := fun s hs =>
    ⟨by rw [hm] at hs; linarith [hs.1], by rw [hm] at hs; linarith [hs.2]⟩
  have hbound : ∀ w ∈ Ioo 0 δ ×ℂ Ioo (m - δ) (m + δ), ‖Φ w‖ ≤ ‖φ m‖ + 1 := by
    intro w hw
    have h1 : dist w ((m : ℂ) * I) < r := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
      rw [dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : (w - m * I).re = w.re := by simp
      have e2 : (w - m * I).im = w.im - m := by simp
      rw [e1, e2, abs_of_pos h1]
      have : |w.im - m| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    have h2 := (hbd (hbox hw) h1).le
    rw [dist_eq_norm] at h2
    linarith [norm_sub_norm_le (Φ w) (φ m)]
  obtain ⟨p, hp, hpa⟩ := const_of_edge (Φ := Φ) (a := b) (y0 := m) (δ0 := δ) (M := ‖φ m‖ + 1) hδ0
    (h.differentiableOn.mono hbox) hbound (fun s hs => by
      have := hl s (hsI s hs)
      rw [hb s (hsI s hs)] at this
      exact this.mono_left (nhdsWithin_mono _ hbox))
  exact h.not_const_near (hbox hp) hpa

end Read

/-- **A generated ray runs no arc twice**: on a representative of its prefix, a later time which adds nothing to the trace reads
the same point. -/
theorem no_retrace {e : PlaneRay} (hg : e.generated) {t : ℝ} {j : RawCurve} (hj : Curve.ofRaw j = e.prefixTo t)
    {s1 s2 : unitInterval} (h : j '' Iic s2 = j '' Iic s1) : j s1 = j s2 := by
  have hgeo := hg t
  rw [IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo] at hj
  set q := IGBlueprint.Lib.N30_1PrefixParts.prefixRaw e.η 0 t hgeo.2.2.1 hgeo.1 with hq
  have hm : matchCost j q = 0 := IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq hj
  obtain ⟨u1, e1, i1⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hm s1
  obtain ⟨u2, e2, i2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hm s2
  have hi : q '' Iic u1 = q '' Iic u2 := by rw [← i1, ← i2, h]
  suffices u1 = u2 by rw [e1, e2, this]
  set K : ℝ → Set ℂ := fun σ => e.trace σ with hK
  have h0K : ∀ σ, (0 : ℂ) ∈ K σ := fun σ => mem_insert _ _
  have hmono : ∀ σ σ', σ ≤ σ' → K σ ⊆ K σ' := fun σ σ' h =>
    insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hq0 : ∀ v : unitInterval, (v : ℝ) ≤ 0 → q v = pt 0 := by
    intro v hv
    show pt (IGBlueprint.Lib.N30_1PrefixParts.prefixParam e.η 0 t v) = pt 0
    simp [IGBlueprint.Lib.N30_1PrefixParts.prefixParam, hv]
  have hq1 : ∀ v : unitInterval, 0 < (v : ℝ) → q v = pt (e.η (t + Real.log v)) := by
    intro v hv
    show pt (IGBlueprint.Lib.N30_1PrefixParts.prefixParam e.η 0 t v) = _
    simp [IGBlueprint.Lib.N30_1PrefixParts.prefixParam, not_le.2 hv]
  have himg : ∀ u : unitInterval, 0 < (u : ℝ) → q '' Iic u = pt '' K (t + Real.log u) := by
    intro u hu
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rcases le_or_gt (v : ℝ) 0 with h0 | h0
      · exact ⟨0, h0K _, (hq0 v h0).symm⟩
      · exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _
          (add_le_add le_rfl (Real.log_le_log h0 hv))), (hq1 v h0).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | ⟨σ, hσ, rfl⟩
      · exact ⟨0, unitInterval.nonneg', hq0 0 le_rfl⟩
      · have hle : Real.exp (σ - t) ≤ u := by
          rw [← Real.le_log_iff_exp_le hu]
          have : σ ≤ t + Real.log u := hσ
          linarith
        let v : unitInterval := ⟨Real.exp (σ - t), (Real.exp_pos _).le, hle.trans u.2.2⟩
        refine ⟨v, hle, ?_⟩
        rw [hq1 v (Real.exp_pos _)]
        show pt (e.η (t + Real.log (Real.exp (σ - t)))) = pt (e.η σ)
        rw [Real.log_exp, add_sub_cancel]
  have hdisk : ∀ σ ≤ t, IGBlueprint.reciprocalDisk (K σ) σ (e.inv σ) := fun σ hσ => (hgeo.2.2.2 σ hσ).2.1.1
  have key : ∀ a b : unitInterval, a < b → q '' Iic a = q '' Iic b → False := by
    intro a b hab h
    have hb : 0 < (b : ℝ) := a.2.1.trans_lt hab
    set s2 : ℝ := t + Real.log b with hs2
    have h2t : s2 ≤ t := by
      have := Real.log_nonpos b.2.1 b.2.2
      linarith
    obtain ⟨s1, h12, hKK⟩ : ∃ s1 < s2, K s1 = K s2 := by
      rcases a.2.1.lt_or_eq with ha | ha
      · refine ⟨t + Real.log a, add_lt_add_right (Real.log_lt_log ha hab) t, ?_⟩
        have h3 := (himg a ha).symm.trans (h.trans (himg b hb))
        exact (image_injective.2 OnePoint.coe_injective) h3
      · refine ⟨s2 - 1, by linarith, Subset.antisymm (hmono _ _ (by linarith)) ?_⟩
        intro z hz
        have h3 : pt z ∈ q '' Iic a := by rw [h, himg b hb]; exact mem_image_of_mem _ hz
        obtain ⟨v, hv, e3⟩ := h3
        have hv0 : (v : ℝ) ≤ 0 := by
          have : (v : ℝ) ≤ a := hv
          linarith
        rw [hq0 v hv0] at e3
        rw [← OnePoint.coe_injective e3]
        exact h0K _
    have d1 := hdisk s1 (h12.le.trans h2t)
    rw [hKK] at d1
    exact h12.ne (IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (h0K s2) d1 (hdisk s2 h2t))
  rcases lt_trichotomy u1 u2 with h' | h' | h'
  · exact (key u1 u2 h' hi).elim
  · exact h'
  · exact (key u2 u1 h' hi.symm).elim

end IGBlueprint.Lib.N79_1RingEdge
