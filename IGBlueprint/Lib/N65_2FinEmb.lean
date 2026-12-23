import IGBlueprint.Lib.N65_2FinInc

/-!
# Node 65.2: the inclusion is the lifted chart (`InclStep`)

`embeds_Ph`: the lifted chart `Ph` of 57.2 has the properties which define the inclusion. `embeds_eq`: each map with these properties is `Ph` on the
closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.N57_2Fin (wp ph Ph Ph_mem Ph_half Ph_ne Ph_zero Ph_cont wc_im pt_half real_of half_wc half_ne wp_half wc_wp wp_inj wp_ne wp_wc wp_closure wp_cont wp_up wp_zero cover_wp ph_im ph_cont Ph_conf)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc)

/-- Points of the cover over one point. -/
theorem fibre {u : ℂ} (hu : u ∈ H) {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) (h : coverOut u x = coverOut u y) :
    ∃ n : ℤ, wc x = wc y + 2 * π * n :=
  deck_eq_of_cover_exp_eq ((N59_2Fin.coverOut_eq_iff hu hx hy).1 h)

theorem fibre_in {u : ℂ} (hu : u ∈ H) {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) (h : coverIn u x = coverIn u y) :
    ∃ n : ℤ, wc x = wc y + 2 * π * n := fibre hu hx hy (congrArg exchange h)

theorem out_real {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) : coverOut Complex.I x ∈ half ↔ x ∈ half := by
  have h1 := round_out (wc_im h0 hx)
  rw [wp_wc h0] at h1
  have key : ∀ y ∈ closure half, ∀ E : ℂ, roundIn Complex.I y = pt E → (y ∈ half ↔ ‖E‖ < 1) := by
    intro y hy E he
    induction y using OnePoint.rec with
    | infty =>
      rw [show (OnePoint.infty : Sph) = pole from rfl, N47_2Fin.roundIn_pole I_mem] at he
      rw [← OnePoint.coe_injective he]
      exact ⟨fun h => absurd h N17_2Comp.pole_not_mem_half, fun h => by simp at h⟩
    | coe v =>
      have hv : 0 ≤ v.im := N9_4Fin.mem_shut.1 hy
      rw [show ((v : ℂ) : Sph) = pt v from rfl, N47_2Fin.roundIn_pt I_mem hv] at he
      rw [← OnePoint.coe_injective he]
      constructor
      · intro h; exact N47_2Fin.norm_hd_lt I_mem (pt_half.1 h)
      · intro h
        refine pt_half.2 (lt_of_le_of_ne hv fun e => h.ne ?_)
        have h3 := N62_7Fin.bb_norm_real I_mem v.re
        rwa [show realPt v.re = pt v from congrArg pt (Complex.ext (by simp) (by simpa using e))] at h3
  rw [key _ h1.1 _ h1.2, Complex.norm_exp]
  have h2 : (Complex.I * wc x).re = -(wc x).im := by simp
  rw [h2, Real.exp_lt_one_iff, neg_lt_zero]
  constructor
  · intro h; by_contra hn; exact h.ne' (real_of hx hn h0)
  · exact half_wc

section Good

variable {d : Fusion} (h : Good d)
include h

theorem Good.Ph_injOn : InjOn (Ph (Fusion.r d).W (Fusion.time d)) (closure half) := by
  intro x hx y hy e
  by_cases h0 : x = pt 0
  · subst h0; rw [Ph_zero] at e; exact (Ph_ne.1 e.symm).symm
  have h0' : y ≠ pt 0 := fun e' => h0 (Ph_ne.1 (e.trans (Ph_ne.2 e')))
  have h1 := h.over hx
  rw [e, h.over hy] at h1
  obtain ⟨n, hn⟩ := fibre I_mem h0 h0' (h.inj (out_half hx) (out_half hy) h1.symm)
  have h2 : ph (Fusion.r d).W (Fusion.time d) (wc x) = ph (Fusion.r d).W (Fusion.time d) (wc y) := by
    unfold Ph at e; rw [ite_eq_right h0, ite_eq_right h0'] at e; exact wp_inj e
  rw [hn, h.ph_shift] at h2
  have h3 : (2 * π * n : ℂ) = 0 := by linear_combination h2
  exact N59_2Fin.wc_inj h0 h0' (by rw [hn, h3, add_zero])

theorem Good.Ph_front : Ph (Fusion.r d).W (Fusion.time d) '' (frontier half \ {pt 0}) = Γ d := by
  have hA := h.run.gen
  obtain ⟨g1, g2, g3⟩ := front_image h.marked.2.1 h.inj
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, h0⟩, rfl⟩
    rw [← g3] at hx
    refine ⟨⟨Ph_mem hA hx.1, fun e => h0 (Ph_ne.1 e)⟩, ?_⟩
    rw [h.over hx.1, ← g2]
    exact ⟨_, ⟨out_half hx.1, fun e => hx.2 ((out_real hx.1 h0).1 e)⟩, rfl⟩
  · rintro v ⟨⟨hv, hv0⟩, hv'⟩
    rw [← g2] at hv'
    obtain ⟨q, ⟨hq, hqn⟩, e⟩ := hv'
    -- a logarithmic coordinate of `q`
    obtain ⟨w, hw, hwq⟩ : ∃ w : ℂ, 0 ≤ w.im ∧ coverOut Complex.I (wp w) = q := by
      obtain ⟨m1, m2⟩ := N47_2Fin.dth_roundIn I_mem hq
      obtain ⟨E, hE⟩ : ∃ E : ℂ, roundIn Complex.I q = pt E := by
        induction q using OnePoint.rec with
        | infty => exact ⟨1, N47_2Fin.roundIn_pole I_mem⟩
        | coe y => exact ⟨_, N47_2Fin.roundIn_pt I_mem (N9_4Fin.mem_shut.1 hq)⟩
      rw [hE] at m1 m2
      have hE1 := N47_2Fin.mem_cdisc.1 m1
      have hE0 : E ≠ 0 := fun e0 => hqn (by
        rw [← m2, e0]; simp only [diskToHalf, pt, OnePoint.elim_some, zero_ne_one, ite_false, zero_mul, sub_zero, div_one]; exact ⟨_, I_mem, rfl⟩)
      have hw : 0 ≤ (-Complex.I * Complex.log E).im := by
        have h5 : (-Complex.I * Complex.log E).im = -Real.log ‖E‖ := by simp [Complex.log_re]
        rw [h5, neg_nonneg]; exact Real.log_nonpos (norm_nonneg _) hE1
      refine ⟨_, hw, ?_⟩
      obtain ⟨r1, r2⟩ := round_out hw
      rw [show Complex.I * (-Complex.I * Complex.log E) = Complex.log E by linear_combination (-Complex.log E) * Complex.I_sq,
        Complex.exp_log hE0] at r2
      rw [← (N47_2Fin.dth_roundIn I_mem r1).2, r2, m2]
    have hreal : wp w ∉ half := fun e' => hqn (by rw [← hwq]; exact (out_real (wp_closure hw) (wp_ne w)).2 e')
    have h4 : coverIn d.u v = coverIn d.u (wp (ph (Fusion.r d).W (Fusion.time d) w)) := by rw [h.square hw, hwq, e]
    obtain ⟨n, hn⟩ := fibre_in h.pos hv0 (wp_ne _) h4
    rw [wc_wp, ← h.ph_shift] at hn
    have hw' : 0 ≤ (w + 2 * π * n).im := by simpa using hw
    have hnn : wp (w + 2 * π * n) ∉ half := fun e' => by
      have h6 := half_wc e'
      rw [wc_wp] at h6
      have h7 : 0 < w.im := by simpa using h6
      exact hreal (wp_half h7)
    refine ⟨wp (w + 2 * π * n), ⟨g3 ▸ ⟨wp_closure hw', hnn⟩, wp_ne _⟩, ?_⟩
    unfold Ph
    rw [ite_eq_right (wp_ne _), wc_wp, ← hn, wp_wc hv0]

theorem Good.embeds_Ph : embeds d (Ph (Fusion.r d).W (Fusion.time d)) := by
  have hA := h.run.gen
  obtain ⟨p, -, -, e1, e2, e3⟩ := h.turn
  refine ⟨Ph_zero, ?_, ?_, Ph_cont hA, h.Ph_injOn, fun x hx => Ph_half hA hx, h.Ph_front, fun z hz => ?_, fun x hx => h.over hx⟩
  · unfold Ph
    rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), N59_2Fin.wc_pole, h.ph_zero, e2, wp_up]; rfl
  · rw [right_lap]
    unfold Ph
    rw [ite_eq_right (wp_ne _), wc_wp, e1, wp_up]
    refine congrArg (fun z => N62_7Fin.up (Complex.I * z)) ?_
    have h1 : ∃ n : ℤ, (((Fusion.side d).sign * (2 * π * (-1)) : ℝ) : ℂ) = 0 + 2 * π * n ∧ ((Fusion.side d).sign : ℂ) = -n := by
      cases Fusion.side d with
      | left => exact ⟨1, by simp [Side.sign], by simp [Side.sign]⟩
      | right => exact ⟨-1, by simp [Side.sign], by simp [Side.sign]⟩
    obtain ⟨n, h1, h2⟩ := h1
    rw [h1, h.ph_shift, h.ph_zero, e3, h2]
    ring
  · exact (Ph_conf hA (pt_half.2 hz)).2.differentiableWithinAt

theorem Good.embeds_eq {F : SphereMap} (hF : embeds d F) : EqOn F (Ph (Fusion.r d).W (Fusion.time d)) (closure half) := by
  have hA := h.run.gen
  have hP := h.embeds_Ph
  obtain ⟨f0, f1, -, f2, f3, f4, -, -, f5⟩ := hF
  have hne : ∀ x ∈ closure half, x ≠ pt 0 → F x ≠ pt 0 := fun x hx h0 e =>
    h0 (f3 hx N6_6.pt_zero_mem_closure_half (e.trans f0.symm))
  have hcl : MapsTo F (closure half) (closure half) := f4.closure_of_continuousOn f2
  have hfib : ∀ w ∈ {w : ℂ | 0 ≤ w.im}, ∃ n : ℤ, wc (F (wp w)) = ph (Fusion.r d).W (Fusion.time d) w + 2 * π * n := fun w hw => by
    have h1 : coverIn d.u (F (wp w)) = coverIn d.u (wp (ph (Fusion.r d).W (Fusion.time d) w)) := (f5 (wp_closure hw)).trans (h.square hw).symm
    obtain ⟨n, hn⟩ := fibre_in h.pos (hne _ (wp_closure hw) (wp_ne w)) (wp_ne _) h1
    exact ⟨n, by rw [hn, wc_wp]⟩
  have hc : ContinuousOn (fun w => (wc (F (wp w)) - ph (Fusion.r d).W (Fusion.time d) w).re) {w : ℂ | 0 ≤ w.im} := by
    refine Complex.continuous_re.comp_continuousOn (ContinuousOn.sub (fun w hw => ?_) (ph_cont hA))
    exact ContinuousAt.comp_continuousWithinAt (f := F ∘ wp) (g := wc) (continuousAt_wc (hne _ (wp_closure hw) (wp_ne w)))
      ((f2 _ (wp_closure hw)).comp wp_cont.continuousWithinAt fun z hz => wp_closure hz)
  have h0 : (wc (F (wp 0)) - ph (Fusion.r d).W (Fusion.time d) 0).re = 0 := by
    have h2 := hP.2.1
    unfold Ph at h2
    rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), N59_2Fin.wc_pole] at h2
    rw [wp_zero, f1, ← h2, wc_wp, sub_self, Complex.zero_re]
  intro x hx
  by_cases hx0 : x = pt 0
  · rw [hx0, f0, Ph_zero]
  have hw : wc x ∈ {w : ℂ | 0 ≤ w.im} := wc_im hx0 hx
  have h3 := N63_7Fin.const_of (convex_halfSpace_im_ge 0).isPreconnected hc Real.two_pi_pos (fun w hw => by
    obtain ⟨n, hn⟩ := hfib w hw
    exact ⟨n, by rw [hn, add_sub_cancel_left, show (2 * π * n : ℂ) = ((n * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]⟩) hw
    (show (0 : ℂ) ∈ {w : ℂ | 0 ≤ w.im} by simp)
  rw [h0] at h3
  obtain ⟨n, hn⟩ := hfib _ hw
  rw [hn, add_sub_cancel_left, show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h3
  have h4 : (2 * π * n : ℂ) = 0 := by exact_mod_cast h3
  rw [h4, add_zero] at hn
  unfold Ph
  rw [ite_eq_right hx0, ← hn, wp_wc (hne _ (wp_closure hw) (wp_ne _)), wp_wc hx0]

end Good

theorem inclStep : InclStep := fun _ h => ⟨h.embeds_Ph, fun _ hF => h.embeds_eq hF⟩

/-- **The chosen inclusion is the lifted chart.** -/
theorem Good.incl {d : Fusion} (h : Good d) : EqOn (inclusion d) (Ph (Fusion.r d).W (Fusion.time d)) (closure half) :=
  h.embeds_eq (Classical.epsilon_spec (p := embeds d) ⟨_, h.embeds_Ph⟩)

end IGBlueprint.Lib.N65_2Fin
