import IGBlueprint.Lib.N67_1FinCon
import IGBlueprint.Lib.N67_1FinFld

/-!
# Node 67.1: a full turn with its sign

`turn_over`: a conformal map `G` of a domain in the half-plane is real near `p < q` with `G q < G p`. If a continuous argument of `G'` vanishes at `p`,
then it is `2π` at `q`. (The map `-1/(G - c)` with `c` between the two values keeps the order.) `lift_const`: near a real point the argument has the
same limit at all real points. `link_lift`: the argument of the coordinate change of a `Link`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh Collar)
open QuantumZipper (Hbar)

variable {G : ℂ → ℂ} {μ : ℂ → ℝ} {U W : Set ℂ} {p q δ : ℝ}

theorem ball_real {x w : ℝ} : (w : ℂ) ∈ ball (x : ℂ) δ ↔ |w - x| < δ := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **The argument near a real point.** -/
theorem lift_const (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hr : ∀ x : ℝ, (x : ℂ) ∈ U → (G x).im = 0 ∧ 0 < deriv G x) (hμ : Lift (U ∩ H) G μ)
    {x : ℝ} (hx : (x : ℂ) ∈ U) : ∃ n : ℤ, ∃ δ > 0, ball (x : ℂ) δ ⊆ U ∧ (∀ z ∈ ball (x : ℂ) δ ∩ H, μ z = Complex.arg (deriv G z) + n * (2 * π)) ∧
      ∀ w : ℝ, (w : ℂ) ∈ ball (x : ℂ) δ → Tendsto μ (𝓝[H] (w : ℂ)) (𝓝 (n * (2 * π))) := by
  have hd : DifferentiableOn ℂ (deriv G) U := hG.deriv hU
  have h1 : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ U ∧ 0 < (deriv G z).re := by
    refine (hU.eventually_mem hx).and ?_
    have h2 : ContinuousAt (fun z => (deriv G z).re) x := Complex.continuous_re.continuousAt.comp (hd.continuousOn.continuousAt (hU.mem_nhds hx))
    exact h2.eventually (lt_mem_nhds (Complex.lt_def.1 (hr x hx).2).1)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hbU : ball (x : ℂ) δ ⊆ U := fun z hz => (hb z hz).1
  have hc : ContinuousOn (fun z => Complex.arg (deriv G z)) (ball (x : ℂ) δ) := fun z hz =>
    ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hb z hz).2))).comp
      (hd.continuousOn.continuousAt (hU.mem_nhds (hbU hz)))).continuousWithinAt
  set D := ball (x : ℂ) δ ∩ H with hD
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hDU : D ⊆ U ∩ H := fun z hz => ⟨hbU hz.1, hz.2⟩
  have hz0 : (x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · show 0 < ((x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I).im
      simp [hδ]
  have hlift : ∀ z ∈ D, ArgOf (μ z) (deriv G z) ∧ ArgOf (Complex.arg (deriv G z)) (deriv G z) := fun z hz =>
    ⟨hμ.2 z (hDU hz), N59_2Fin.argOf_principal (hμ.2 z (hDU hz)).1⟩
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift _ hz0).1 (hlift _ hz0).2
  have key : ∀ z ∈ D, μ z = Complex.arg (deriv G z) + n * (2 * π) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const hDc (hμ.1.mono hDU) (hc.mono inter_subset_left) hlift hz hz0
    rw [hn] at h4
    linarith
  refine ⟨n, δ, hδ, hbU, key, fun w hw => ?_⟩
  have h2 := (hc.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
  have h3 := h2.add_const (n * (2 * π))
  obtain ⟨h4, h5⟩ := Complex.lt_def.1 (hr w (hbU hw)).2
  rw [Complex.arg_eq_zero_iff.2 ⟨h4.le, h5.symm⟩, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)] with z hz hz'
  exact (key z ⟨hz', hz⟩).symm

/-- A collar for `-1/(G - c)`. -/
theorem collar_inv (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hr : ∀ x : ℝ, (x : ℂ) ∈ U → (G x).im = 0 ∧ 0 < deriv G x) {x c : ℝ}
    (hx : (x : ℂ) ∈ U) (hc : (G x).re ≠ c) : ∃ δ > 0, ball (x : ℂ) δ ⊆ U ∧ Collar (fun z => -(G z - c)⁻¹) (fun z => -(G z - c)⁻¹) x δ := by
  have hGx := real_of (hr x hx).1
  have h0 : G x - c ≠ 0 := by rw [hGx, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hc)
  have hcx := (hG.differentiableAt (hU.mem_nhds hx)).continuousAt
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hU.eventually_mem hx).and ((hcx.sub continuousAt_const).eventually_ne h0))
  have hd : HasDerivAt (fun z => -(G z - c)⁻¹) (deriv G x / (G x - c) ^ 2) x := by
    have h1 := (((hG.differentiableAt (hU.mem_nhds hx)).hasDerivAt.sub_const (c : ℂ)).inv h0).neg
    rwa [neg_div, neg_neg] at h1
  have hsq : (G x - c) ^ 2 = (((G x).re - c) ^ 2 : ℝ) := by rw [hGx]; push_cast; rfl
  have hq : deriv G x / (G x - c) ^ 2 = (((deriv G x).re / ((G x).re - c) ^ 2 : ℝ) : ℂ) := by
    obtain ⟨-, h5⟩ := Complex.lt_def.1 (hr x hx).2
    rw [hsq, real_of h5.symm]; push_cast; rfl
  refine ⟨δ, hδ, fun z hz => (hb z hz).1, hδ, fun z hz => ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · exact (((hG.differentiableAt (hU.mem_nhds (hb z hz).1)).sub_const _).inv (hb z hz).2).neg.differentiableWithinAt
  · show (-(G x - c)⁻¹).im = 0
    rw [hGx, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_im]
  · rw [hd.deriv, hq, Complex.ofReal_im]
  · rw [hd.deriv, hq, Complex.ofReal_re]
    have : 0 < ((G x).re - c) ^ 2 := pow_pos_of_ne (sub_ne_zero.2 hc)
    exact div_pos (Complex.lt_def.1 (hr x hx).2).1 this
where
  pow_pos_of_ne {a : ℝ} (h : a ≠ 0) : 0 < a ^ 2 := by positivity

/-- **A full turn with its sign.** -/
theorem turn_over (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hi : InjOn G U) (hup : ∀ z ∈ U, z ∈ H → G z ∈ H)
    (hr : ∀ x : ℝ, (x : ℂ) ∈ U → (G x).im = 0 ∧ 0 < deriv G x) (hμ : Lift (U ∩ H) G μ) (hWo : IsOpen W) (hWc : IsPreconnected W) (hWH : W ⊆ H)
    (hWU : W ⊆ U) (hpq : p < q) (hp : (p : ℂ) ∈ U) (hq : (q : ℂ) ∈ U) (hδ : 0 < δ) (hpW : ball (p : ℂ) δ ∩ H ⊆ W) (hqW : ball (q : ℂ) δ ∩ H ⊆ W)
    (h0 : Tendsto μ (𝓝[H] (p : ℂ)) (𝓝 0)) (hord : (G q).re < (G p).re) : Tendsto μ (𝓝[H] (q : ℂ)) (𝓝 (2 * π)) := by
  set c : ℝ := ((G p).re + (G q).re) / 2 with hc
  obtain ⟨δ₁, hδ₁, -, C₁⟩ := collar_inv hU hG hr hp (c := c) (by intro h; linarith)
  obtain ⟨δ₂, hδ₂, -, C₂⟩ := collar_inv hU hG hr hq (c := c) (by intro h; linarith)
  have hsub : ∀ z ∈ W, G z - c ∈ H := fun z hz => by
    have h1 : 0 < (G z).im := hup z (hWU hz) (hWH hz)
    show 0 < (G z - c).im
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hGd : ∀ z ∈ W, DifferentiableAt ℂ G z := fun z hz => hG.differentiableAt (hU.mem_nhds (hWU hz))
  have hdW : ∀ z ∈ W, HasDerivAt (fun z => -(G z - c)⁻¹) (deriv G z / (G z - c) ^ 2) z := fun z hz => by
    have h1 := (((hGd z hz).hasDerivAt.sub_const (c : ℂ)).inv (h_ne (hsub z hz))).neg
    rwa [neg_div, neg_neg] at h1
  have hb : ContinuousOn (fun z => -2 * Complex.arg (1 * (G z - c)) + μ z) W := by
    have h1 := (arg_cont (y := 1) one_ne_zero).comp ((hG.continuousOn.mono hWU).sub continuousOn_const) hsub
    refine ContinuousOn.add (h1.congr fun z _ => ?_) (hμ.1.mono fun z hz => ⟨hWU hz, hWH hz⟩)
    show _ = -2 * Complex.arg (((1 : ℝ) : ℂ) * (G z - c))
    rw [Complex.ofReal_one]
  -- the limit of the argument at a real point
  have harg : ∀ x : ℝ, (x : ℂ) ∈ U → Tendsto (fun z => (1 : ℂ) * (G z - c)) (𝓝[H] (x : ℂ)) (𝓝[{z | 0 ≤ z.im}] (((G x).re - c : ℝ) : ℂ)) := fun x hx => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := ((hG.differentiableAt (hU.mem_nhds hx)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := H))).sub_const (c : ℂ)
      rw [real_of (hr x hx).1, ← Complex.ofReal_sub] at h1
      simpa only [one_mul] using h1
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hx)] with z hz hz'
      have h1 : 0 < (G z).im := hup z hz' hz
      show 0 ≤ ((1 : ℂ) * (G z - c)).im
      rw [one_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h1.le
  have hp0 : Tendsto (fun z => -2 * Complex.arg (1 * (G z - c)) + μ z) (𝓝[H] (p : ℂ)) (𝓝 0) := by
    have h1 : 0 < (G p).re - c := by rw [hc]; linarith
    have h2 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h1)).tendsto.comp ((harg p hp).mono_right nhdsWithin_le_nhds)
    rw [Complex.arg_ofReal_of_nonneg h1.le] at h2
    have := (h2.const_mul (-2 : ℝ)).add h0
    rwa [mul_zero, add_zero] at this
  have key := N59_2Fin.turn (f := fun z => -(G z - c)⁻¹) (b := fun z => -2 * Complex.arg (1 * (G z - c)) + μ z) (p := q) (q := p) hWo hWc hWH
    (fun z hz => (hdW z hz).differentiableAt.differentiableWithinAt)
    (fun z hz w hw h => hi (hWU hz) (hWU hw) (by simpa using h))
    (fun z hz => inv_up (hsub z hz)) (C₂.mono (lt_min hδ₂ hδ) (min_le_left _ _)) (C₁.mono (lt_min hδ₁ hδ) (min_le_left _ _))
    (fun z hz => hqW ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩) (fun z hz => hpW ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩) hb
    (fun z hz => by
      have a1 := argOf_sq (e := 1) one_pos one_ne_zero (h_ne (hsub z hz))
      have a2 := N4_5X.argOf_mul a1 (hμ.2 z ⟨hWU hz, hWH hz⟩)
      rw [(hdW z hz).deriv]
      have h3 : ((1 : ℝ) : ℂ) / (G z - c) ^ 2 * deriv G z = deriv G z / (G z - c) ^ 2 := by push_cast; ring
      rw [h3] at a2
      simpa only [Complex.ofReal_one] using a2) hp0 (by
      have e1 : (-(G p - c)⁻¹).re = -((G p).re - c)⁻¹ := by
        rw [real_of (hr p hp).1, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_re, Complex.ofReal_re]
      have e2 : (-(G q - c)⁻¹).re = -((G q).re - c)⁻¹ := by
        rw [real_of (hr q hq).1, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_re, Complex.ofReal_re]
      show 0 < (p - q) * ((-(G p - c)⁻¹).re - (-(G q - c)⁻¹).re)
      rw [e1, e2]
      have h1 : 0 < ((G p).re - c)⁻¹ := inv_pos.2 (by rw [hc]; linarith)
      have h2 : ((G q).re - c)⁻¹ < 0 := inv_lt_zero.2 (by rw [hc]; linarith)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith))
  have hπ : Tendsto (fun z => Complex.arg (1 * (G z - c))) (𝓝[H] (q : ℂ)) (𝓝 π) := by
    have h1 : (G q).re - c < 0 := by rw [hc]; linarith
    exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by rwa [Complex.ofReal_re]) (Complex.ofReal_im _)).comp (harg q hq)
  have := key.sub (hπ.const_mul (-2 : ℝ))
  refine (this.congr fun z => by ring).trans (by rw [show (0 : ℝ) - -2 * π = 2 * π by ring])

variable {fA fB P : ℂ → ℂ} {θA θB : ℂ → ℝ} {y : ℝ}

/-- The argument of the coordinate change of a link. -/
theorem link_lift (hy : y ≠ 0) (hA : Plate fA θA) (hB : Plate fB θB) (hU : IsOpen U) (hP : Link fA fB U P) :
    Lift (U ∩ H) P (turnOf y fA P θA θB) := by
  have ho : IsOpen (U ∩ H) := hU.inter isOpen_uh
  have hm : MapsTo P (U ∩ H) H := fun z hz => hP.up z hz.1 hz.2
  refine ⟨ContinuousOn.sub (ContinuousOn.add ?_ (hA.lift.1.mono inter_subset_right)) (hB.lift.1.comp (hP.diff.continuousOn.mono inter_subset_left) hm),
    fun z hz => ?_⟩
  · exact (arg_cont hy).comp (hA.hol.continuousOn.mono inter_subset_right) fun z hz => hA.up hz.2
  have hf0 := h_ne (hA.up hz.2)
  have hdz := hP.diff.differentiableAt (hU.mem_nhds hz.1)
  have hdA := hA.hol.differentiableAt (isOpen_uh.mem_nhds hz.2)
  have hdB := hB.hol.differentiableAt (isOpen_uh.mem_nhds (hm hz))
  have h1 : fB ∘ P =ᶠ[𝓝 z] fun w => -(fA w)⁻¹ := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact (hP.eq w hw.1 (H_sub hw.2)).2
  have h2 : deriv fB (P z) * deriv P z = deriv fA z / fA z ^ 2 := by
    have h3 : HasDerivAt (fun w => -(fA w)⁻¹) (-(-deriv fA z / fA z ^ 2)) z := (hdA.hasDerivAt.inv hf0).neg
    rw [← deriv_comp z hdB hdz, h1.deriv_eq, h3.deriv, neg_div, neg_neg]
  have a1 := argOf_sq (e := 1) one_pos hy hf0
  have a2 := N4_5X.argOf_mul a1 (hA.lift.2 z hz.2)
  have h3 : ((1 : ℝ) : ℂ) / fA z ^ 2 * deriv fA z = deriv fA z / fA z ^ 2 := by push_cast; ring
  rw [h3, ← h2] at a2
  have a3 := N5_3LiftDivide.argOf_quotient a2 (hB.lift.2 _ (hm hz))
  rwa [mul_div_cancel_left₀ _ (hB.lift.2 _ (hm hz)).1] at a3

/-- A link from a coordinate change at the tip. -/
theorem Cross.link {σ : Side} (h : Cross σ fA fB U P) (hU : IsOpen U) {δ : ℝ} (hb : ball (0 : ℂ) δ ⊆ U)
    (hd : ∀ z ∈ ball (0 : ℂ) δ, 0 < (deriv P z).re) : Link fA fB (ball 0 δ) P := by
  refine ⟨h.diff.mono hb, h.inj.mono hb, fun z hz => h.symm z (hb hz), fun z hz => h.up z (hb hz), fun x hx => ?_, fun z hz => h.eq z (hb hz)⟩
  have him : ∀ w : ℝ, (w : ℂ) ∈ U → (P w).im = 0 := fun w hw => by
    have := h.symm _ hw
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  refine ⟨him x (hb hx), Complex.lt_def.2 ⟨hd _ hx, ?_⟩⟩
  have h1 := (h.diff.differentiableAt (hU.mem_nhds (hb hx))).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (P t).im) (deriv P x).im x := by
    have h3 := h1.comp_ofReal
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h3)
  have h4 : (fun t : ℝ => (P t).im) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hU.mem_nhds (hb hx))] with t ht using him t ht
  exact ((h2.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_const x (0 : ℝ))).symm

/-- **The turn read off the heights.** The two fields differ by the exchange and by `n` whole turns, and they have the same height at `x`
and at the image of `x`. Then the argument of the coordinate change is `2πn` at `x`. -/
theorem link_read (hy : y ≠ 0) (hA : Plate fA θA) (hB : Plate fB θB) (hU : IsOpen U) (hP : Link fA fB U P) {k v ε ε' : ℝ} (hk : chi k ≠ 0)
    {gA gB : HField} {n : ℤ}
    (hg : gA = shift (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi k) gB) (2 * π * n * chi k)) {x : ℝ} (hx : (x : ℂ) ∈ U)
    (hε : 0 < ε) (hε' : 0 < ε') (RA : N59_2Fin.LocalRead fA θA x ε (chi k) gA fun _ => v)
    (RB : N59_2Fin.LocalRead fB θB (P x).re ε' (chi k) gB fun _ => v) : Tendsto (turnOf y fA P θA θB) (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n)) := by
  obtain ⟨m, δ, hδ, hbU, hkey, hlim⟩ := lift_const hU hP.diff hP.real (link_lift hy hA hB hU hP) hx
  have hre : ∃ δ' > 0, δ' ≤ δ ∧ ∀ z ∈ ball (x : ℂ) δ', 0 < (deriv P z).re := by
    have h2 : ContinuousAt (fun z => (deriv P z).re) x :=
      Complex.continuous_re.continuousAt.comp ((hP.diff.deriv hU).continuousOn.continuousAt (hU.mem_nhds hx))
    obtain ⟨δ', h3, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually (lt_mem_nhds (Complex.lt_def.1 (hP.real x hx).2).1))
    exact ⟨min δ δ', lt_min hδ h3, min_le_left _ _, fun z hz => h4 z (ball_subset_ball (min_le_right _ _) hz)⟩
  obtain ⟨δ', hδ', hle, hre⟩ := hre
  have hb' : ball (x : ℂ) δ' ⊆ U := (ball_subset_ball hle).trans hbU
  have hRH : N59_2Fin.RH P x δ' := ⟨hP.diff.mono hb', fun w hw => (hP.real w (hb' hw)).1⟩
  obtain ⟨Ψ, r, ρ, hr, -, hG⟩ := N59_2Fin.exists_germ hδ' hRH (fun z hz h => by
    have h1 := hP.up _ (hb' (ball_conj hz)) (show 0 < (conj z).im by rw [Complex.conj_im]; linarith)
    rw [hP.symm z (hb' hz)] at h1
    have h2 : 0 < (conj (P z)).im := h1
    rw [Complex.conj_im] at h2; linarith) hre
  obtain ⟨ε₁, hε₁, h1, h2, h3, h4⟩ := N59_2Fin.read_transfer (F' := fun z => -(fA z)⁻¹) (L' := fun z => -2 * Complex.arg (y * fA z) + θA z) RB hε' hG hr hδ m
    (fun z hz => (hP.eq z (hbU hz.1) (H_sub hz.2)).2.symm) fun z hz => by
      have := hkey z hz; unfold turnOf at this; linarith
  -- the same reading in the chart `fA`
  have hUp := N59_2Fin.points_half x ε₁
  have hUH : points (win (ball (x : ℂ) ε₁ ∩ H)) ⊆ H := by rw [hUp]; exact inter_subset_right
  have hd := hA.hol.mono hUH
  have hi := hA.inj.mono hUH
  have hm : MapsTo fA (points (win (ball (x : ℂ) ε₁ ∩ H))) (points hWin) := hA.up.mono_left hUH
  have hl : Lift (points (win (ball (x : ℂ) ε₁ ∩ H))) fA θA := ⟨hA.lift.1.mono hUH, fun z hz => hA.lift.2 z (hUH hz)⟩
  have e1 : coordField (win (ball (x : ℂ) ε₁ ∩ H)) fA θA (chi k) gA =
      shift (coordField (win (ball (x : ℂ) ε₁ ∩ H)) (fun z => -(fA z)⁻¹) (fun z => -2 * Complex.arg (y * fA z) + θA z) (chi k) gB) (2 * π * n * chi k) := by
    rw [hg]
    refine (N21_2.pullAdd_shift_window hd hi hm (continuousOn_const.mul hl.1) _ _).trans ?_
    congr 1
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi k) (f := fun ζ => -ζ⁻¹) (a := fun ζ => -2 * Complex.arg (y * ζ))
      inv_diff inv_inj inv_up (arg_cont hy) hd hi hm hl.1 (fun z _ => rfl) (fun z _ => rfl) gB
  have R : N59_2Fin.LocalRead fA θA x ε₁ (chi k) gA fun _ => v - chi k * (m * (2 * π)) + 2 * π * n * chi k :=
    ⟨hi, hm, hl, fun s => by rw [e1]; exact N62_8Fin.bv_shift (h4 s)⟩
  have h5 := N59_2Fin.read_unique hε hε₁ RA R .left
  have h6 : (m : ℝ) = n := by
    have h7 : chi k * (2 * π) * ((m : ℝ) - n) = 0 := by linarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact absurd h8 (mul_ne_zero hk (by positivity))
    · linarith
  have := hlim x (mem_ball_self hδ)
  rwa [h6, mul_comm] at this

end IGBlueprint.Lib.N67_1Fin
