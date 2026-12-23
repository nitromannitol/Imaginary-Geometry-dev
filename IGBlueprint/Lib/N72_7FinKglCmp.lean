import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_7FinFnrCmp

/-!
# Node 72.7, `GlueP`: the composition of the start with the map of the cover

`cmp_at`: `Fnr.cmp_of` on the side of the mark. The mark is at the tip, so the map of the cover is injective on the whole closed half-plane; the turn is `-2π` on the line on the right.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kgl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_nonneg em_pos em_bij)
open IGBlueprint.Lib.N72_7Fin.Fnr
open IGBlueprint.Lib.N72_7Fin.Fkr (FlankAt StartAt)
open QuantumZipper (H Hbar)

variable {p : ConeProfile} {δ ρ : ℝ} {u : DiskPair} {t : ℝ≥0} {g : HField} {m : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region} {κ : ℝ}

theorem pt_of (h : StartAt p δ ρ u g m e V O κ) {z : Sph} (hz : z ∈ closure half) : ∃ c : ℂ, m z = pt c ∧ 0 ≤ c.im ∧ ‖c‖ < δ := by
  obtain ⟨c, hc, e1⟩ := h.small ⟨z, hz, rfl⟩
  refine ⟨c, e1.symm, ?_, mem_ball_zero_iff.1 hc⟩
  have h1 : m z ∈ closure half := closure_mono h.sub (h.ext.2.image_closure ⟨z, hz, rfl⟩)
  rw [← e1] at h1
  exact N59_2Fin.closure_half_im h1

theorem mu_pos (h : StartAt p δ ρ u g m e V O κ) {y : ℝ} (hy : y ∈ Ioo 0 κ) : ∃ c : ℝ, m (realPt y) = realPt c ∧ 0 < c ∧ c < δ := by
  obtain ⟨μ, h1, h2⟩ := h.real
  have hκ := h.pos
  have i0 : (0 : ℝ) ∈ Icc (-κ) κ := ⟨by linarith, hκ.le⟩
  have iy : y ∈ Icc (-κ) κ := ⟨by linarith [hy.1], hy.2.le⟩
  have h3 : μ 0 = 0 := by
    have h4 := h2 0 i0
    have h5 : realPt 0 = pt 0 := by show pt _ = _; rw [Complex.ofReal_zero]
    rw [h5, h.zero] at h4
    have h6 := OnePoint.coe_injective h4
    exact_mod_cast h6.symm
  have h4 := h1 i0 iy hy.1
  rw [h3] at h4
  refine ⟨μ y, h2 y iy, h4, ?_⟩
  obtain ⟨c, c1, -, c3⟩ := pt_of h (z := realPt y) (N4_5.pt_mem_closure_half (by simp))
  have c4 : ((μ y : ℝ) : ℂ) = c := OnePoint.coe_injective ((h2 y iy).symm.trans c1)
  rw [← c4, Complex.norm_real, Real.norm_eq_abs] at c3
  exact (abs_lt.1 c3).2

/-- **The composed chart.** -/
theorem cmp_at (hK : 0 < p.K) (gA : AllGen u.1.W) {l : ℝ} (hF : FlankAt u.1 t l) (hδ : δ ≤ 1 / 2) (hx : δ ≤ l)
    (h : StartAt p δ ρ (aft p u t) g m e V O κ) :
    Extended (cmp u t m) half (cmp u t m '' half) ∧ InjOn (cmp u t m) (closure half) ∧ cmp u t m '' half ⊆ half ∧
      ∃ e' : ℂ → ℝ, Lift H (localCoord (cmp u t m ∘ exchange)) e' ∧ (∀ y ∈ Ioo 0 κ, Tendsto e' (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 (-(2 * π)))) ∧
        restrictField V (centeredOut (dual p.K) g) = restrictField V (rootField p (u.1.W 0) u.2 (localCoord (cmp u t m ∘ exchange)) e') := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  set G : ℂ → ℂ := fun z => (em u.1.W t z - u.1.W 0) / fullTurn with hG
  have hGc : ContinuousOn G Hbar := ((em_cont gA).sub continuousOn_const).div_const _
  have hGd : DifferentiableOn ℂ G H := ((em_diff gA).sub_const _).div_const _
  have hGi : InjOn G H := fun a ha b hb e1 => (em_bij gA).injOn ha hb (sub_left_injective ((div_left_inj' ft_ne).1 e1))
  have hsub : cmp u t m '' half ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc, e1⟩ := h.sub ⟨z, hz, rfl⟩
    show Et u.1 t (m z) ∈ half
    rw [← e1, Et_pt]; exact ⟨_, (et_im gA c).2 hc, rfl⟩
  have hstrip : ∀ z ∈ closure half, m z ∈ {z | ∃ ζ : ℂ, z = pt ζ ∧ 0 ≤ ζ.im} := fun z hz => by
    obtain ⟨c, c1, c2, -⟩ := pt_of h hz
    exact ⟨c, c1, c2⟩
  have hinj : InjOn (cmp u t m) (closure half) := fun a ha b hb e1 => h.inj ha hb (hF.inj (hstrip a ha) (hstrip b hb) e1)
  have hcont : ContinuousOn (cmp u t m) (closure half) := by
    have h1 : ContinuousOn (fun z => pt (G (value (m z)))) (closure half) := by
      refine OnePoint.continuous_coe.comp_continuousOn (hGc.comp (fun z hz => ?_) fun z hz => ?_)
      · obtain ⟨c, c1, -⟩ := pt_of h hz
        exact (N59_2Fin.continuousAt_value' (by rw [c1]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (h.ext.2 z hz)
      · obtain ⟨c, c1, c2, -⟩ := pt_of h hz
        show 0 ≤ (value (m z)).im
        rw [c1]; exact c2
    refine h1.congr fun z hz => ?_
    obtain ⟨c, c1, -⟩ := pt_of h hz
    show Et u.1 t (m z) = pt (G (value (m z)))
    rw [c1, Et_pt]; rfl
  have hR := N1_2.isRegion_half
  have hop : IsOpen (cmp u t m '' half) := by
    set E : Set ℂ := {c | pt c ∈ m '' half} with hE
    have hEo : IsOpen E := h.ext.1.2.1.1.preimage OnePoint.continuous_coe
    have hEH : E ⊆ H := fun c hc => by
      obtain ⟨w, hw, e1⟩ := h.sub hc
      rw [← OnePoint.coe_injective e1]; exact hw
    have e1 : cmp u t m '' half = pt '' (G '' E) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨c, c1, -⟩ := pt_of h (subset_closure hz)
        exact ⟨G c, ⟨c, ⟨z, hz, c1⟩, rfl⟩, by show _ = Et u.1 t (m z); rw [c1, Et_pt]⟩
      · rintro ⟨_, ⟨c, ⟨z, hz, c1⟩, rfl⟩, rfl⟩
        exact ⟨z, hz, by show Et u.1 t (m z) = _; rw [c1, Et_pt]⟩
    rw [e1]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (N24_3Fin.isOpen_image hEo (hGd.mono hEH) (hGi.mono hEH))
  have hzu : ∀ y ∈ H, m (exchange (pt y)) = pt (localCoord (m ∘ exchange) y) ∧ localCoord (m ∘ exchange) y ∈ H := fun y hy => zeta_up h.sub hy
  have hext : Extended (cmp u t m) half (cmp u t m '' half) := by
    refine ⟨⟨hR, ⟨hop, hR.2.image _ (hcont.mono subset_closure)⟩, (hinj.mono subset_closure).bijOn_image, hcont.mono subset_closure, fun z hz _ => ?_⟩, hcont⟩
    obtain ⟨c, hc, e1⟩ := h.sub ⟨pt z, hz, rfl⟩
    have e2 : localCoord m z = c := by show value (m (pt z)) = c; rw [← e1]; rfl
    have d1 := h.ext.1.2.2.2.2 z hz (by rw [← e1]; exact OnePoint.coe_ne_infty _)
    have d2 := hGd.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hc)
    rw [← e2] at d2
    refine (d2.comp z d1).congr_of_eventuallyEq ?_
    have hzH : z ∈ H := by obtain ⟨w, hw, e3⟩ := hz; rw [← OnePoint.coe_injective e3]; exact hw
    filter_upwards [N59_2Fin.isOpen_uh.mem_nhds hzH] with y hy
    obtain ⟨c', -, e3⟩ := h.sub ⟨pt y, ⟨y, hy, rfl⟩, rfl⟩
    show value (Et u.1 t (m (pt y))) = G (value (m (pt y)))
    rw [← e3, Et_pt]; rfl
  refine ⟨hext, hinj, hsub, ?_⟩
  set ζ := localCoord (m ∘ exchange) with hζ
  have z2 : DifferentiableOn ℂ ζ H := zeta_diff h.ext h.sub
  have z3 : MapsTo ζ H H := fun y hy => (hzu y hy).2
  have hval : ∀ y ∈ H, localCoord (cmp u t m ∘ exchange) y = G (ζ y) := fun y hy => by
    show value (Et u.1 t (m (exchange (pt y)))) = _
    rw [(hzu y hy).1, Et_pt]; rfl
  have hio : InjOn (fun y => om u.1.W t (ζ y)) H := fun y hy y' hy' h1 => by
    have h2 : Complex.exp (2 * π * Complex.I * ζ y) = Complex.exp (2 * π * Complex.I * ζ y') := mul_left_cancel₀ (show cis (u.1.W t) ≠ 0 from Complex.exp_ne_zero _) h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : ζ y = ζ y' + n := by
      refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
      linear_combination hn
    have hb : ∀ y ∈ H, ‖ζ y‖ < 1 / 2 := fun y hy => by
      obtain ⟨c, c1, -, c3⟩ := pt_of h (ex_cl (le_of_lt hy))
      rw [(hzu y hy).1] at c1
      rw [OnePoint.coe_injective c1]; exact c3.trans_le hδ
    have h4 : ‖(n : ℂ)‖ < 1 := by
      have := norm_sub_le (ζ y) (ζ y')
      rw [h3, add_sub_cancel_left, ← h3] at this
      linarith [hb y hy, hb y' hy']
    rw [Complex.norm_intCast] at h4
    have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [h5, Int.cast_zero, add_zero] at h3
    refine zeta_inj h.inj (le_of_lt hy) (le_of_lt hy') ?_
    rw [(hzu y hy).1, (hzu y' hy').1, h3]
  refine ⟨fun y => mm u.1.W t (ζ y) + e y, ⟨?_, fun y hy => ?_⟩, fun y hy => ?_, ?_⟩
  · exact ((mm_cont gA).comp z2.continuousOn z3).add h.turn.1
  · have k1 := (em_diff (T := t) gA).differentiableAt (N59_2Fin.isOpen_uh.mem_nhds (z3 hy))
    have k2 := z2.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hy)
    have k3 : HasDerivAt G (deriv (em u.1.W t) (ζ y) / fullTurn) (ζ y) := (k1.hasDerivAt.sub_const _).div_const _
    have k4 : deriv (localCoord (cmp u t m ∘ exchange)) y = deriv (em u.1.W t) (ζ y) / fullTurn * deriv ζ y := by
      rw [Filter.EventuallyEq.deriv_eq (f := G ∘ ζ) (by filter_upwards [N59_2Fin.isOpen_uh.mem_nhds hy] with w hw using hval w hw)]
      exact (k3.comp y k2.hasDerivAt).deriv
    rw [k4]
    refine amul ?_ (h.turn.2 y hy)
    have k5 := mm_arg (T := t) gA (z3 hy)
    refine ⟨div_ne_zero k5.1 ft_ne, ?_⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hft, Complex.ofReal_div, div_mul_eq_mul_div, ← k5.2]
  · obtain ⟨c, c1, c2, c3⟩ := mu_pos h hy
    obtain ⟨ν, n1, n2⟩ := hF.line
    have k1 : Tendsto (mm u.1.W t) (𝓝[H] (c : ℂ)) (𝓝 0) := by
      refine line_mm gA (l := 0) (r := l) (ν := fun θ => u.1.W 0 + fullTurn * ν θ) (fun a ha b hb hab => ?_) (fun θ hθ => ?_) ⟨c2, by linarith⟩
      · have := n1 ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab
        dsimp only; nlinarith
      · have h1 := (n2 θ ⟨hθ.1.le, hθ.2⟩).1
        rw [show realPt θ = pt (θ : ℂ) from rfl, Et_pt] at h1
        have h2 := OnePoint.coe_injective h1
        rw [div_eq_iff ft_ne, sub_eq_iff_eq_add] at h2
        rw [h2]; push_cast; ring
    have hy0 : -y⁻¹ ≠ 0 := by have := inv_pos.2 hy.1; linarith
    have k2 : Tendsto ζ (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝[H] (c : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using z3 hw⟩
      have e1 : exchange (pt ((-y⁻¹ : ℝ) : ℂ)) = realPt y := by
        rw [N33_1Fin.exchange_pt (by exact_mod_cast hy0)]
        show pt _ = pt _
        congr 1; push_cast; rw [inv_neg, neg_neg, inv_inv]
      have hex : ContinuousWithinAt (fun z : ℂ => m (exchange (pt z))) Hbar ((-y⁻¹ : ℝ) : ℂ) :=
        ContinuousWithinAt.comp (g := m) (f := fun z : ℂ => exchange (pt z)) (t := closure half) (h.ext.2 _ (ex_cl (z := ((-y⁻¹ : ℝ) : ℂ)) (by rw [Complex.ofReal_im])))
          (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).continuousWithinAt fun z hz => ex_cl hz
      have h3 : value (m (exchange (pt ((-y⁻¹ : ℝ) : ℂ)))) = c := by rw [e1, c1]; rfl
      have h4 : ContinuousWithinAt ζ Hbar ((-y⁻¹ : ℝ) : ℂ) :=
        ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => m (exchange (pt z))) (N59_2Fin.continuousAt_value' (by rw [e1, c1]; exact OnePoint.coe_ne_infty _)) hex
      have h5 := h4.tendsto.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => (hz.le : 0 ≤ z.im))
      rwa [show ζ ((-y⁻¹ : ℝ) : ℂ) = c from h3] at h5
    simpa using (k1.comp k2).add (h.flat y hy)
  · rw [h.field]
    refine congrArg _ ?_
    have h1 := cmp_field hK gA t z2 hio z3 h.turn.1
    have h2 : (aft p u t).1.W 0 = u.1.W t := by show u.1.W (t + 0) = _; rw [add_zero]
    rw [h2]
    refine h1.symm.trans ?_
    unfold rootField
    refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
    · dsimp only; rw [hval y hy]
    · dsimp only; rw [hval y hy]

end IGBlueprint.Lib.N72_7Fin.Kgl
