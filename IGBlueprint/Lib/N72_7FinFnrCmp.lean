import IGBlueprint.Lib.N72_7FinFnrPar
import IGBlueprint.Lib.N72_7FinFnrTrn
import IGBlueprint.Lib.N72_7FinFnrFld
import IGBlueprint.Lib.N72_7FinFnrWnd

/-!
# Node 72.7, `GlueStep`: the composition of the start with the map of the cover

`cmp_field`: the field in turns, seen after the time `t` in the chart `ζ`, is the field in turns in the chart `Et ∘ ζ`, with the turn `mm ∘ ζ` added. `cmp_of`: `φ = Et ∘ m` is a chart
of the half-plane into the half-plane, with a turn which is flat on the left line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_nonneg em_pos em_bij)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_5Fin (chi_dual')
open QuantumZipper (H Hbar)

theorem ft_ne : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; exact_mod_cast Real.two_pi_pos.ne'

/-- **The field in turns under the map of the cover.** -/
theorem cmp_field {p : ConeProfile} (hK : 0 < p.K) {u : DiskPair} (g : AllGen u.1.W) (t : ℝ≥0) {e : ℂ → ℝ} {ζ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ζ H)
    (h2 : InjOn (fun y => om u.1.W t (ζ y)) H) (h3 : MapsTo ζ H H) (he : ContinuousOn e H) :
    rootField p (u.1.W 0) u.2 (fun y => (em u.1.W t (ζ y) - u.1.W 0) / fullTurn) (fun y => mm u.1.W t (ζ y) + e y) =
      rootField p (u.1.W t) (u.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) t u.2) ζ e := by
  have g0 := g.gen0 t
  have q0 : points hWin = H := N72_5Fin.ptsH
  have q1 : points dWin = D := N33_1Fin.points_dWin
  have qi : InjOn (radialInv u.1.W t) (points dWin) := by rw [q1]; exact g0.2.2.1.injOn
  have qd : DifferentiableOn ℂ (radialInv u.1.W t) (points dWin) := by rw [q1]; exact g0.2.1
  have qm : MapsTo (radialInv u.1.W t) (points dWin) (points dWin) := by
    rw [q1]; intro z hz
    exact RadSew.radialDomain_subset_D (g0.2.2.1.mapsTo hz)
  set S := p.circular.strength p.K with hS
  set ρ : ℂ → ℝ := fun z => S * (lr u.1.W t z).im - chi p.K * (ld u.1.W t z).im + -p.b * (lr u.1.W t z).re with hρ
  have c1 := (lr_spec (T := t) g).1.continuousOn
  have c2 := (ld_spec (T := t) g).1.continuousOn
  have hρc : ContinuousOn ρ (points dWin) := by
    rw [q1]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1)).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1))
  have e1 : u.1.rechart S (chi p.K) (-p.b) t u.2 = pullAdd dWin (radialInv u.1.W t) ρ u.2 := rfl
  have hζ := h1.continuousOn
  have hcc : ContinuousOn (fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + S) * (u.1.W t + 2 * π * (ζ y).re) - p.b * (2 * π * (ζ y).im) - chi (dual p.K) * e y) H :=
    ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hζ))))).sub
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζ)))).sub (continuousOn_const.mul he)
  have hcom := N4_6FieldCompose.pullAdd_comp (W := hWin) qd qi qm hρc.neg (g := fun y => om u.1.W t (ζ y)) (by rw [q0]; exact om_diff.comp_differentiableOn h1) (by rw [q0]; exact h2)
    (by rw [q0, q1]; exact fun y hy => om_mem (h3 hy)) (b := fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + S) * (u.1.W t + 2 * π * (ζ y).re) - p.b * (2 * π * (ζ y).im) - chi (dual p.K) * e y)
    (by rw [q0]; exact hcc) (-u.2)
  unfold rootField
  rw [e1, pa_minus qd qi qm hρc]
  refine Eq.trans ?_ hcom.symm
  refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
  · rw [q0] at hy
    have hy' : (0 : ℝ) < (ζ y).im := h3 hy
    show _ = radialInv u.1.W t (om u.1.W t (ζ y))
    unfold om
    rw [← N72_3Fin.Lap.em_exp g hy'.le]
    unfold cis
    rw [← Complex.exp_add]; congr 1
    have h5 := N72_3Fin.Lap.two_pi_ne
    unfold fullTurn; push_cast; field_simp; ring
  · rw [q0] at hy
    have h4 : em u.1.W t (ζ y) = (u.1.W t + 2 * π * ζ y) - Complex.I * lr u.1.W t (om u.1.W t (ζ y)) := by
      have k := turn_em (T := t) g (h3 hy)
      have k0 : coverTurn (Fm u.1.W t (ζ y)) = Complex.I * em u.1.W t (ζ y) := by
        unfold coverTurn Fm
        rw [div_neg, div_inv_eq_mul]; ring
      rw [k0] at k
      refine mul_left_cancel₀ Complex.I_ne_zero (k.trans ?_)
      linear_combination (lr u.1.W t (om u.1.W t (ζ y))) * Complex.I_sq
    have hft : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
    have k2 : 2 * π * ((em u.1.W t (ζ y) - u.1.W 0) / fullTurn).re = u.1.W t + 2 * π * (ζ y).re + (lr u.1.W t (om u.1.W t (ζ y))).im - u.1.W 0 := by
      rw [Complex.div_ofReal_re, show (2 * π : ℝ) = fullTurn from rfl, mul_div_cancel₀ _ hft, h4]; simp [Complex.mul_re, Complex.mul_im, fullTurn]
    have k3 : 2 * π * ((em u.1.W t (ζ y) - u.1.W 0) / fullTurn).im = 2 * π * (ζ y).im - (lr u.1.W t (om u.1.W t (ζ y))).re := by
      rw [Complex.div_ofReal_im, show (2 * π : ℝ) = fullTurn from rfl, mul_div_cancel₀ _ hft, h4]; simp [Complex.mul_re, Complex.mul_im, fullTurn]
    dsimp only
    rw [k2, k3, hρ]
    unfold mm
    rw [Complex.sub_im]
    dsimp only [Pi.neg_apply]
    have k4 := chi_dual' hK
    rw [show chi p.K = -chi (dual p.K) by rw [k4, neg_neg]]
    ring

/-! ### The chart -/

variable {p : ConeProfile} {δ ρ : ℝ} {u : DiskPair} {t : ℝ≥0} {g : HField} {m : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region} {κ : ℝ}

theorem Start.pt_of (h : Start p δ ρ u g m e V O κ) {z : Sph} (hz : z ∈ closure half) : ∃ c : ℂ, m z = pt c ∧ 0 ≤ c.im ∧ ‖c‖ < δ := by
  obtain ⟨c, hc, e1⟩ := h.small ⟨z, hz, rfl⟩
  refine ⟨c, e1.symm, ?_, mem_ball_zero_iff.1 hc⟩
  have h1 : m z ∈ closure half := closure_mono h.sub (h.ext.2.image_closure ⟨z, hz, rfl⟩)
  rw [← e1] at h1
  exact N59_2Fin.closure_half_im h1

theorem Start.mu (h : Start p δ ρ u g m e V O κ) {y : ℝ} (hy : y ∈ Ioo (-κ) 0) : ∃ c : ℝ, m (realPt y) = realPt c ∧ c < 0 ∧ -δ < c := by
  obtain ⟨μ, h1, h2⟩ := h.real
  have hκ := h.pos
  have i0 : (0 : ℝ) ∈ Icc (-κ) κ := ⟨by linarith, hκ.le⟩
  have iy : y ∈ Icc (-κ) κ := ⟨hy.1.le, by linarith [hy.2]⟩
  have h3 : μ 0 = 0 := by
    have h4 := h2 0 i0
    have h5 : realPt 0 = pt 0 := by show pt _ = _; rw [Complex.ofReal_zero]
    rw [h5, h.zero] at h4
    have h6 := OnePoint.coe_injective h4
    exact_mod_cast h6.symm
  have h4 := h1 iy i0 hy.2
  rw [h3] at h4
  refine ⟨μ y, h2 y iy, h4, ?_⟩
  obtain ⟨c, c1, -, c3⟩ := h.pt_of (z := realPt y) (N4_5.pt_mem_closure_half (by simp))
  have c4 : ((μ y : ℝ) : ℂ) = c := OnePoint.coe_injective ((h2 y iy).symm.trans c1)
  rw [← c4, Complex.norm_real, Real.norm_eq_abs] at c3
  exact (abs_lt.1 c3).1

/-- The composition. -/
def cmp (u : DiskPair) (t : ℝ≥0) (m : SphereMap) : SphereMap := Et u.1 t ∘ m

theorem Et_pt (r : Radial) (t : ℝ≥0) (z : ℂ) : Et r t (pt z) = pt ((em r.W t z - r.W 0) / fullTurn) := by
  unfold Et; rw [ite_eq_right (show ¬(pt z = pole) from OnePoint.coe_ne_infty z)]; rfl

theorem et_im (gA : AllGen u.1.W) (z : ℂ) : (0 ≤ z.im → 0 ≤ ((em u.1.W t z - u.1.W 0) / fullTurn).im) ∧ (0 < z.im → 0 < ((em u.1.W t z - u.1.W 0) / fullTurn).im) := by
  have sp := N23_1.radialCoverInv_spec gA.cont (gA.gen0 t)
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact ⟨fun h => div_nonneg (sp.2.2.1 (em_nonneg (θ := u.1.W) (T := t) h)) hft.le, fun h => div_pos (sp.2.2.2.1 (em_pos.2 h)) hft⟩

/-- **The composed chart.** -/
theorem cmp_of (hK : 0 < p.K) (gA : AllGen u.1.W) {x : ℝ} (hF : Flank u.1 t x) (hδ : δ ≤ 1 / 2) (hx1 : δ ≤ x) (hx2 : δ ≤ 1 - x)
    (h : Start p δ ρ (aft p u t) g m e V O κ) :
    Extended (cmp u t m) half (cmp u t m '' half) ∧ InjOn (cmp u t m) (closure half) ∧ cmp u t m '' half ⊆ half ∧
      ∃ e' : ℂ → ℝ, Lift H (localCoord (cmp u t m ∘ exchange)) e' ∧ (∀ y ∈ Ioo (-κ) 0, Tendsto e' (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0)) ∧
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
  have hstrip : ∀ z ∈ closure half, m z ∈ Strip x := fun z hz => by
    obtain ⟨c, c1, c2, c3⟩ := h.pt_of hz
    have := abs_lt.1 ((Complex.abs_re_le_norm c).trans_lt c3)
    exact ⟨c, c1, c2, by linarith, by linarith⟩
  have hinj : InjOn (cmp u t m) (closure half) := fun a ha b hb e1 => h.inj ha hb (hF.inj (hstrip a ha) (hstrip b hb) e1)
  have hcont : ContinuousOn (cmp u t m) (closure half) := by
    have h1 : ContinuousOn (fun z => pt (G (value (m z)))) (closure half) := by
      refine OnePoint.continuous_coe.comp_continuousOn (hGc.comp (fun z hz => ?_) fun z hz => ?_)
      · obtain ⟨c, c1, -⟩ := h.pt_of hz
        exact (N59_2Fin.continuousAt_value' (by rw [c1]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (h.ext.2 z hz)
      · obtain ⟨c, c1, c2, -⟩ := h.pt_of hz
        show 0 ≤ (value (m z)).im
        rw [c1]; exact c2
    refine h1.congr fun z hz => ?_
    obtain ⟨c, c1, -⟩ := h.pt_of hz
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
        obtain ⟨c, c1, -⟩ := h.pt_of (subset_closure hz)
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
      obtain ⟨c, c1, -, c3⟩ := h.pt_of (ex_cl (le_of_lt hy))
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
  · obtain ⟨c, c1, c2, c3⟩ := h.mu hy
    obtain ⟨ν, n1, n2⟩ := hF.line
    have k1 : Tendsto (mm u.1.W t) (𝓝[H] (c : ℂ)) (𝓝 0) := by
      refine line_mm gA (l := x - 1) (r := 0) (ν := fun θ => u.1.W 0 + fullTurn * ν θ) (fun a ha b hb hab => ?_) (fun θ hθ => ?_) ⟨by linarith, c2⟩
      · have := n1 ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ hab
        dsimp only; nlinarith
      · have h1 := (n2 θ ⟨hθ.1, hθ.2.le⟩).1
        rw [show realPt θ = pt (θ : ℂ) from rfl, Et_pt] at h1
        have h2 := OnePoint.coe_injective h1
        rw [div_eq_iff ft_ne, sub_eq_iff_eq_add] at h2
        rw [h2]; push_cast; ring
    have hy0 : -y⁻¹ ≠ 0 := by have := inv_lt_zero.2 hy.2; linarith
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

end IGBlueprint.Lib.N72_7Fin.Fnr
