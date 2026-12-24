import IGBlueprint.Lib.N11_4TrimFarSideStmt
import IGBlueprint.Lib.N11_4TrimFarTail
import IGBlueprint.Lib.N11_4TrimSideCross
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 11.4, redrawing: the far tail of a labelled flank stays on its own side

The proof of `FarTailOwnSide`.  Read everything in the coordinates turned to the end, and let
`Jw z = z / r + r / z`, which maps the part of the closed half plane outside the disc of radius `r` into the
closed half plane, one to one.  Two curves there cross once: the chain made of the flank on the negative side
(from its last visit of the circle), a large rectangle in the chart of the chord, and the flank on the positive
side; and the end of `tw_barrier`, which goes to the goal.  So their end points are in order.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-! ### The map outside the disc -/

/-- The half plane outside the disc onto the half plane. -/
def twJ (r : ℝ) (z : ℂ) : ℂ := z / r + r / z

theorem tw_J_im {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : r ≤ ‖z‖) :
    (twJ r z).im = z.im * ((‖z‖ ^ 2 - r ^ 2) / (r * ‖z‖ ^ 2)) := by
  have hn : normSq z ≠ 0 := by
    rw [normSq_eq_norm_sq]
    exact pow_ne_zero 2 (hr.trans_le hz).ne'
  have hr' := hr.ne'
  unfold twJ
  rw [add_im, div_ofReal_im, div_im, ofReal_re, ofReal_im, ← normSq_eq_norm_sq]
  field_simp
  ring

theorem tw_J_im_nonneg {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : r ≤ ‖z‖) (h : 0 ≤ z.im) : 0 ≤ (twJ r z).im := by
  rw [tw_J_im hr hz]
  exact mul_nonneg h (div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hr.le hz 2))
    (mul_nonneg hr.le (sq_nonneg _)))

theorem tw_J_inj {r : ℝ} {z w : ℂ} (hr : 0 < r) (hz : r ≤ ‖z‖) (hw : r ≤ ‖w‖) (zi : 0 ≤ z.im)
    (wi : 0 ≤ w.im) (h : twJ r z = twJ r w) : z = w := by
  have z0 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le hz)
  have w0 : w ≠ 0 := norm_pos_iff.1 (hr.trans_le hw)
  have r0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have e : (z - w) * (z * w - (r : ℂ) ^ 2) = 0 := by
    unfold twJ at h
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 e with k | k
  · exact sub_eq_zero.1 k
  have k' : z * w = (r : ℂ) ^ 2 := sub_eq_zero.1 k
  have n : ‖z‖ * ‖w‖ = r ^ 2 := by
    rw [← norm_mul, k', norm_pow, norm_real, Real.norm_of_nonneg hr.le]
  have nz : ‖z‖ = r := le_antisymm (by nlinarith [norm_nonneg z]) hz
  have ec : w = conj z := by
    refine mul_left_cancel₀ z0 ?_
    rw [k', mul_conj, normSq_eq_norm_sq, nz, ofReal_pow]
  have i0 : z.im = 0 := by
    have := congrArg Complex.im ec
    rw [conj_im] at this
    linarith
  rw [ec]
  exact (Complex.ext (by simp) (by simp [i0]))

/-- On the circle the map is twice the cosine of the angle. -/
theorem tw_J_circle {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : ‖z‖ = r) : twJ r z = ((2 * Real.cos (arg z) : ℝ) : ℂ) := by
  have e : z = r * (Real.cos (arg z) + Real.sin (arg z) * I) := by
    conv_lhs => rw [← norm_mul_cos_add_sin_mul_I z, hz]
    push_cast
    ring
  have r0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have z0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hr)
  have c : z * conj z = (r : ℂ) ^ 2 := by
    rw [mul_conj, normSq_eq_norm_sq, hz, ofReal_pow]
  have h1 : (r : ℂ) / z = conj z / r := by
    rw [div_eq_div_iff z0 r0, mul_comm (conj z), c, sq]
  have h2 : z / r + conj z / r = ((2 * (z.re / r) : ℝ) : ℂ) := by
    rw [← add_div, add_conj]
    push_cast
    ring
  unfold twJ
  rw [h1, h2, cos_arg z0, hz]

theorem tw_J_large {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : r ≤ ‖z‖) : ‖z‖ / r - 1 ≤ ‖twJ r z‖ := by
  have z0 : 0 < ‖z‖ := hr.trans_le hz
  have h1 : ‖z / (r : ℂ)‖ = ‖z‖ / r := by rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]
  have h2 : ‖(r : ℂ) / z‖ ≤ 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_le_one z0]
    exact hz
  have := norm_sub_norm_le (z / (r : ℂ)) (-((r : ℂ) / z))
  rw [norm_neg, sub_neg_eq_add, h1] at this
  unfold twJ
  linarith

theorem tw_J_diff {r : ℝ} {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (twJ r) z :=
  (differentiableAt_id.div_const _).add ((differentiableAt_const _).div differentiableAt_id hz)

theorem tw_J_cont {r : ℝ} : ContinuousOn (twJ r) {z : ℂ | z ≠ 0} := fun _ hz =>
  (tw_J_diff hz).continuousAt.continuousWithinAt

/-! ### The sphere -/

theorem tw_im_nonneg {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have e : pt ⁻¹' closure half = closure QuantumZipper.H := by
    have o : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
    rw [o.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
    congr 1
    exact preimage_image_eq _ OnePoint.coe_injective
  have k : z ∈ closure QuantumZipper.H := e ▸ h
  exact closure_lt_subset_le continuous_const continuous_im k

theorem tw_turn_closure (e : End) {p : Sph} (hp : p ∈ closure half) : e.turn p ∈ closure half := by
  have m : MapsTo e.turn half half := fun q hq => by
    obtain ⟨w, hw, hi⟩ := tw_turn_half e hq
    rw [hw]
    exact ⟨w, hi, rfl⟩
  exact m.closure (turn_cont e) hp

theorem tw_value {p : Sph} (hp : p ≠ pole) : p = pt (value p) := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl

theorem tw_value_cont : ContinuousOn value {p : Sph | p ≠ pole} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  rw [tw_value hp]
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem tw_nhds_pole {U : Set Sph} (hU : U ∈ 𝓝 pole) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → pt z ∈ U := by
  obtain ⟨s, ⟨-, sc⟩, sU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hU
  obtain ⟨R, hR⟩ := sc.isBounded.subset_closedBall 0
  refine ⟨R + 1, fun z hz => sU (Or.inl ⟨z, fun k => ?_, rfl⟩)⟩
  have := mem_closedBall_zero_iff.1 (hR k)
  linarith

/-! ### Curves of one real variable -/

theorem tw_join {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc b c)) (e : f b = g b) :
    ContinuousOn (fun s => if s ≤ b then f s else g s) (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc ab bc]
  refine ContinuousOn.union_of_isClosed (hf.congr fun s hs => if_pos hs.2)
    (hg.congr fun s hs => ?_) isClosed_Icc isClosed_Icc
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
    simp only [if_pos le_rfl, e]
  · exact if_neg (not_le.2 h)

/-- The last time a curve which goes to infinity is in a closed disc. -/
theorem tw_last {M : ℝ → ℂ} (hM : ContinuousOn M (Ici 0)) {r : ℝ} (h0 : ‖M 0‖ < r)
    (hinf : Tendsto (fun w => ‖M w‖) atTop atTop) :
    ∃ w1, 0 < w1 ∧ ‖M w1‖ = r ∧ ∀ w, w1 < w → r < ‖M w‖ := by
  obtain ⟨W, hW⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop r)
  set S := Icc 0 (max W 0) ∩ (fun w => ‖M w‖) ⁻¹' Iic r with hS
  have Sc : IsClosed S :=
    (continuous_norm.comp_continuousOn (hM.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have Sk : IsCompact S := isCompact_Icc.of_isClosed_subset Sc inter_subset_left
  have Sn : S.Nonempty := ⟨0, ⟨le_rfl, le_max_right _ _⟩, h0.le⟩
  have hm := Sk.sSup_mem Sn
  set w1 := sSup S with hw1
  have out : ∀ w, w1 < w → r < ‖M w‖ := by
    intro w hw
    rcases le_or_gt w (max W 0) with h | h
    · refine not_le.1 fun k => ?_
      exact (le_csSup Sk.bddAbove ⟨⟨hm.1.1.trans hw.le, h⟩, k⟩).not_gt hw
    · exact hW w ((le_max_left _ _).trans h.le)
  have le : ‖M w1‖ ≤ r := hm.2
  have pos : 0 ≤ w1 := hm.1.1
  have eq : ‖M w1‖ = r := by
    refine le_antisymm le (not_lt.1 fun k => ?_)
    have c : ContinuousWithinAt (fun w => ‖M w‖) (Ioi w1) w1 :=
      ((continuous_norm.comp_continuousOn hM) w1 pos).mono
        fun w hw => pos.trans (le_of_lt hw)
    have := c.eventually_lt_const k
    obtain ⟨w, hw, hw'⟩ := (this.and self_mem_nhdsWithin).exists
    exact (out w hw').not_gt hw
  refine ⟨w1, lt_of_le_of_ne pos fun k => ?_, eq, out⟩
  rw [← k] at eq
  exact h0.ne eq

/-! ### The goal is not on the path so far -/

theorem tw_goal_off {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ}
    {N₀ : ℕ} {B₀ : ℝ} (hJ : J₀.OK) (base : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {p : Sph}
    (hp : J₀.e.turn p = pole) (hc : p ∈ closure half) : p ∉ x.P.trace := by
  intro hP
  have hL := hJ.pos
  set h : ℝ := x.height₀ J₀ .redraw with hh
  set δ : SphereMap := dilation (Real.exp (-(J₀.e.sign * h))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  set past := x.past J₀ .redraw with hpast
  have tr : past.trace = δ '' x.P.trace := N30_2Trace.trace_map _ δc
  have tq : J₀.e.turn (δ p) = pole := by
    have k := turn_dil J₀.e (-h) p
    rw [mul_neg] at k
    rw [hδ, k, hp]
    exact dil_pole _
  have qp : δ p ∈ past.trace := tr ▸ mem_image_of_mem _ hP
  have qc : δ p ∈ closure half := by
    have m : MapsTo δ half half := fun q hq => dil_half hq
    exact m.closure δc hc
  obtain ⟨-, -, hbox, houter, -, hvalid, -, -⟩ := box_facts hJ (κ := .redraw) trivial
  obtain ⟨n, -, thr⟩ := (box_facts hJ (κ := .redraw) trivial).1
  set F := (J₀.box .redraw).F with hF
  have hfront : F.front past := base.front
  obtain ⟨ptw, -, pK, fol, -⟩ := hfront
  have hFv : F.box.valid := hvalid.1
  obtain ⟨T, q0, cut, -, -⟩ := N11_3Fin.exists_cut hFv past
  have hz := N11_3Fin.run_cont past
  have hT := cut.T_mem
  have hq0 : q0 ∈ unitInterval := ⟨cut.σ_mem.1, cut.σ_mem.2.trans hT.2⟩
  have e0 : past.trace = past.run '' Icc 0 T := by
    conv_lhs => rw [ptw, cut.toW]
    rw [N11_3Fin.seg_trace hz N11_3Fin.I0 hT, uIcc_of_le hT.1]
  have split : δ p ∈ (F.box.toV past).trace ∨ δ p ∈ (F.box.crossing past).trace := by
    rw [cut.toV, cut.cross, N11_3Fin.seg_trace hz N11_3Fin.I0 hq0, N11_3Fin.seg_trace hz hq0 hT,
      uIcc_of_le cut.σ_mem.1, uIcc_of_le cut.σ_mem.2, ← mem_union, ← image_union,
      Icc_union_Icc_eq_Icc cut.σ_mem.1 cut.σ_mem.2, ← e0]
    exact qp
  rcases split with k | k
  · have k' : δ p ∈ (F.box.toV past).rev.trace := by
      rw [N14_1.trace_rev_eq]
      exact k
    obtain ⟨i, hi, hqi⟩ := tw_follows fol k'
    rw [houter] at hi hqi
    have m := thr.banks i hi ⟨hqi, qc⟩
    rcases m with m | ⟨m, -⟩
    · rw [tq] at m
      exact OnePoint.infty_ne_coe _ m
    · exact m tq
  · have hcross := hvalid.2.2.2.2.2.2.2.1 _ pK
    have inA : δ p ∈ F.box.area := by
      obtain ⟨z, hzz, ez⟩ := hcross.2.2.2 k
      exact ⟨z, hzz.1.1, ez⟩
    exact end_not_half J₀.e (Or.inr tq) (hFv.2.2 inA)

/-! ### The common lemma -/

set_option maxHeartbeats 2000000 in
theorem tw_farTailOwnSide : FarTailOwnSide := by
  intro J₀ J₁ x r₀ r₁ ρ N₀ B₀ hJ ne base simple far r hr
  have hL := hJ.pos
  set t0 : ℝ := ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L with ht0
  set d' : ℝ := x.D₀ + t0 + 10 * J₀.L with hd'
  have r0 : 0 < r := hr ▸ Real.exp_pos _
  set e := J₀.e with he
  set f := x.d.f with hfdef
  have fc : ContinuousOn f (closure half) := base.good.2.1.2
  have bij : BijOn f half x.d.region := base.good.2.1.1.2.2.1
  have regsub : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    obtain ⟨z, -, ez⟩ := base.region
    rw [ez]
    exact connectedComponentIn_subset _ _
  -- the goal, and the two ends
  have goal : e.turn (f pole) = pole := by
    have k : f pole = J₁.e.turn (pt 0) := base.goal
    rw [k, he]
    have ex0 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have other : J₀.e ≠ J₁.e := ne
    cases h0 : J₀.e <;> cases h1 : J₁.e
    · exact absurd (h0.trans h1.symm) other
    · rw [turn_top, turn_bottom, ex0]
      rfl
    · rw [turn_top, turn_bottom]
      exact ex0
    · exact absurd (h0.trans h1.symm) other
  have polec : pole ∈ closure half := by
    refine mem_closure_of_tendsto (b := atTop) (f := fun v : ℝ => pt (I * (v : ℂ))) ?_ ?_
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      refine tendsto_atTop_mono (fun v => ?_) tendsto_abs_atTop_atTop
      simp only [Function.comp_apply, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, le_refl]
    · filter_upwards [eventually_gt_atTop 0] with v hv
      exact ⟨_, (show 0 < (I * (v : ℂ)).im by simpa using hv), rfl⟩
  have ptc : ∀ ζ : ℂ, 0 ≤ ζ.im → pt ζ ∈ closure half := by
    intro ζ hζ
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun v : ℝ => pt (ζ + I * (v : ℂ))) ?_ ?_
    · have c : Continuous fun v : ℝ => pt (ζ + I * (v : ℂ)) :=
        OnePoint.continuous_coe.comp (continuous_const.add (continuous_const.mul continuous_ofReal))
      have k := c.tendsto 0
      simp only [ofReal_zero, mul_zero, add_zero] at k
      exact k.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv' : (0 : ℝ) < v := hv
      exact ⟨_, (show 0 < (ζ + I * (v : ℂ)).im by simpa using add_pos_of_nonneg_of_pos hζ hv'), rfl⟩
  have goalc : f pole ∈ closure half := by
    have k : f pole = J₁.e.turn (pt 0) := base.goal
    rw [k]
    exact tw_turn_closure _ (ptc 0 (by simp))
  have goalP : f pole ∉ x.P.trace := tw_goal_off hJ base goal goalc
  -- far out in the chart
  have farout : ∀ B : ℝ, ∃ R : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.im → R ≤ ‖ζ‖ →
      e.turn (f (pt ζ)) ∈ (pt '' Metric.closedBall (0 : ℂ) B)ᶜ ∧ f (pt ζ) ∉ x.P.trace := by
    intro B
    have o : IsOpen (e.turn ⁻¹' (pt '' Metric.closedBall (0 : ℂ) B)ᶜ ∩ x.P.traceᶜ) := by
      refine IsOpen.inter (IsOpen.preimage (turn_cont e) ?_) ?_
      · exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
      · exact (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run x.P)).isClosed.isOpen_compl
    have m : f pole ∈ e.turn ⁻¹' (pt '' Metric.closedBall (0 : ℂ) B)ᶜ ∩ x.P.traceᶜ := by
      refine ⟨?_, goalP⟩
      rw [mem_preimage, goal]
      rintro ⟨z, -, k⟩
      exact OnePoint.coe_ne_infty _ k
    have k := (fc pole polec) (o.mem_nhds m)
    rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at k
    obtain ⟨U, hU, sub⟩ := k
    obtain ⟨R, hR⟩ := tw_nhds_pole hU
    exact ⟨R, fun ζ h1 h2 => sub ⟨hR ζ h2, ptc ζ h1⟩⟩
  have big : ∀ {B : ℝ} {p : Sph}, p ∈ (pt '' Metric.closedBall (0 : ℂ) B)ᶜ → p ≠ pole → B < ‖value p‖ := by
    intro B p hp hne
    refine not_le.1 fun k => hp ⟨value p, mem_closedBall_zero_iff.2 k, (tw_value hne).symm⟩
  -- the chart, turned
  set F : ℂ → ℂ := fun ζ => value (e.turn (f (pt ζ))) with hF
  have Fint : ∀ ζ : ℂ, 0 < ζ.im → e.turn (f (pt ζ)) = pt (F ζ) ∧ 0 < (F ζ).im ∧ f (pt ζ) ∈ x.d.region := by
    intro ζ hζ
    have m : f (pt ζ) ∈ x.d.region := bij.mapsTo ⟨ζ, hζ, rfl⟩
    obtain ⟨w, hw, hi⟩ := tw_turn_half e (regsub m).1
    have : F ζ = w := by simp only [hF, hw]; rfl
    rw [this]
    exact ⟨hw, hi, m⟩
  have Finj : ∀ ζ ζ' : ℂ, 0 < ζ.im → 0 < ζ'.im → F ζ = F ζ' → ζ = ζ' := by
    intro ζ ζ' h h' k
    have k1 : e.turn (f (pt ζ)) = e.turn (f (pt ζ')) := by rw [(Fint ζ h).1, (Fint ζ' h').1, k]
    have k2 := bij.injOn (show pt ζ ∈ half from ⟨ζ, h, rfl⟩) ⟨ζ', h', rfl⟩ (turn_inj e k1)
    exact OnePoint.coe_injective k2
  have Fc : ContinuousOn F {ζ : ℂ | 0 ≤ ζ.im ∧ e.turn (f (pt ζ)) ≠ pole} := by
    refine tw_value_cont.comp ((turn_cont e).comp_continuousOn
      (fc.comp OnePoint.continuous_coe.continuousOn fun ζ hζ => ptc ζ hζ.1)) fun ζ hζ => hζ.2
  have Fim : ∀ ζ : ℂ, 0 ≤ ζ.im → e.turn (f (pt ζ)) ≠ pole → 0 ≤ (F ζ).im := by
    intro ζ h1 h2
    refine tw_im_nonneg ?_
    have m : MapsTo f half half := fun q hq => (regsub (bij.mapsTo hq)).1
    have k : f (pt ζ) ∈ closure half := by
      have := (fc.mono Subset.rfl).image_closure (mem_image_of_mem f (ptc ζ h1))
      exact closure_mono m.image_subset this
    have := tw_turn_closure e k
    rwa [tw_value h2] at this
  -- the barrier, turned
  obtain ⟨P, Pc, P0, Phalf, Pax, Poff⟩ := tw_barrier hJ base far
  set M : ℝ → ℂ := fun w => value (e.turn (P w)) with hM
  have Mpt : ∀ w, 0 ≤ w → e.turn (P w) = pt (M w) := by
    intro w hw
    refine tw_value ?_
    rcases hw.eq_or_lt with h | h
    · rw [← h, P0, ← he, tw_turn_turn]
      exact OnePoint.coe_ne_infty _
    · obtain ⟨v, hv, -⟩ := tw_turn_half e (Phalf w h)
      rw [hv]
      exact OnePoint.coe_ne_infty _
  have M0 : M 0 = 0 := by
    simp only [hM, P0, ← he, tw_turn_turn]
    rfl
  have Mim : ∀ w, 0 < w → 0 < (M w).im := by
    intro w hw
    obtain ⟨v, hv, hi⟩ := tw_turn_half e (Phalf w hw)
    have : M w = v := by simp only [hM, hv]; rfl
    rwa [this]
  have Mc : ContinuousOn M (Ici 0) := by
    refine tw_value_cont.comp ((turn_cont e).comp_continuousOn Pc) fun w hw => ?_
    show e.turn (P w) ≠ pole
    rw [Mpt w hw]
    exact OnePoint.coe_ne_infty _
  have Max : ∀ w, 2 ≤ w → M w = F (I * ((w - 2 : ℝ) : ℂ)) := fun w hw => by
    simp only [hM, hF, Pax w hw, ← hfdef]
  have axim : ∀ v : ℝ, (I * (v : ℂ)).im = v := fun v => by simp
  have axn : ∀ v : ℝ, 0 ≤ v → ‖I * (v : ℂ)‖ = v := fun v hv => by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hv]
  have Minf : Tendsto (fun w => ‖M w‖) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    obtain ⟨R, hR⟩ := farout B
    filter_upwards [eventually_ge_atTop (max R 0 + 3)] with w hw
    have a1 := le_max_left R 0
    have a2 := le_max_right R 0
    have w2 : (0 : ℝ) ≤ w - 2 := by linarith
    have k := (hR (I * ((w - 2 : ℝ) : ℂ)) (by rw [axim]; exact w2) (by rw [axn _ w2]; linarith)).1
    have hk : e.turn (f (pt (I * ((w - 2 : ℝ) : ℂ)))) ≠ pole := by
      rw [(Fint _ (by rw [axim]; linarith)).1]
      exact OnePoint.coe_ne_infty _
    rw [Max w (by linarith)]
    exact (big k hk).le
  obtain ⟨w1, w1p, w1r, w1out⟩ := tw_last Mc (r := r) (by rw [M0, norm_zero]; exact r0) Minf
  have Mge : ∀ w, w1 ≤ w → r ≤ ‖M w‖ := fun w hw => by
    rcases hw.eq_or_lt with h | h
    · rw [← h, w1r]
    · exact (w1out w h).le
  -- the barrier misses the flanks
  have Moff : ∀ w, w1 ≤ w → ∀ sd : Side, e.turn (pt (M w)) ∉ (x.c sd).trace := by
    intro w hw sd
    have w0 : 0 ≤ w := w1p.le.trans hw
    have eP : e.turn (pt (M w)) = P w := by rw [← Mpt w w0, tw_turn_turn]
    rw [eP]
    refine Poff w w0 (fun k => ?_) sd
    rw [← he, ← ht0, ← hd', tw_near_iff (Mpt w w0), ← hr] at k
    exact (Mge w hw).not_gt k
  -- the flanks, turned
  set a : Side → Curve := fun sd => e.outward (x.c sd) with ha
  set α : Side → ℝ → ℂ := fun sd u => value (e.turn ((a sd).run u)) with hα
  have af : ∀ sd, (a sd).Simple ∧ e.turn ((a sd).run 0) = pt 0 ∧ e.turn ((a sd).run 1) = pole :=
    fun sd => outward_facts (simple sd).2 (simple sd).1 e
  have atr : ∀ sd, (a sd).trace = (x.c sd).trace := by
    intro sd
    show (e.outward (x.c sd)).trace = _
    unfold End.outward
    split
    · rfl
    · exact N14_1.trace_rev_eq _
  have αpt : ∀ sd, ∀ u ∈ Ico (0 : ℝ) 1, e.turn ((a sd).run u) = pt (α sd u) := by
    intro sd u hu
    refine tw_value fun k => ?_
    have := (af sd).1 ⟨hu.1, hu.2.le⟩ unitInterval.one_mem (turn_inj e (k.trans (af sd).2.2.symm))
    exact hu.2.ne this
  have αim : ∀ sd, ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (α sd u).im := by
    intro sd u hu
    refine tw_im_nonneg ?_
    rw [← αpt sd u hu]
    refine tw_turn_closure e ((simple sd).1.2.2 ?_)
    rw [← atr sd]
    exact ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
  have αc : ∀ sd, ContinuousOn (α sd) (Ico 0 1) := by
    intro sd
    refine tw_value_cont.comp ((turn_cont e).comp_continuousOn
      ((N1_2.continuousOn_run (a sd)).mono Ico_subset_Icc_self)) fun u hu => ?_
    show e.turn ((a sd).run u) ≠ pole
    rw [αpt sd u hu]
    exact OnePoint.coe_ne_infty _
  -- the last visits of the circle
  have level : ∀ sd, ∃ l, LastIn (a sd) (extendedLevel e d') l := by
    intro sd
    refine exists_lastIn (circle_closed _) (meets_circle (af sd).2.1 (af sd).2.2 d') (fun k => ?_) (fun k => ?_)
    · obtain ⟨w, hw, hn⟩ := of_mem_level k
      rw [(af sd).2.1] at hw
      have : w = 0 := (OnePoint.coe_injective hw).symm
      rw [this, norm_zero] at hn
      exact (Real.exp_pos _).ne hn
    · obtain ⟨w, hw, -⟩ := of_mem_level k
      rw [(af sd).2.2] at hw
      exact OnePoint.infty_ne_coe _ hw
  choose l hl using level
  have lI : ∀ sd, l sd ∈ Ico (0 : ℝ) 1 := fun sd => ⟨(hl sd).mem.1.le, (hl sd).mem.2⟩
  have αl : ∀ sd, ‖α sd (l sd)‖ = r := by
    intro sd
    obtain ⟨w, hw, hn⟩ := of_mem_level (hl sd).hit
    rw [αpt sd _ (lI sd)] at hw
    rw [OnePoint.coe_injective hw, hn, hr]
  have αbig : ∀ sd, ∀ u ∈ Ico (l sd) 1, r ≤ ‖α sd u‖ := by
    intro sd u hu
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, αl sd]
    refine not_lt.1 fun k => ?_
    -- it would have to come back to the circle on its way to infinity
    have inf : Tendsto (fun v => (a sd).run v) (𝓝[<] 1) (𝓝 ((a sd).run 1)) :=
      ((N1_2.continuousOn_run (a sd)) 1 unitInterval.one_mem).mono_left
        (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
    have o : IsOpen (pt '' Metric.closedBall (0 : ℂ) r)ᶜ :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have m : e.turn ((a sd).run 1) ∈ (pt '' Metric.closedBall (0 : ℂ) r)ᶜ := by
      rw [(af sd).2.2]
      rintro ⟨z, -, kz⟩
      exact OnePoint.coe_ne_infty _ kz
    have ev := ((turn_cont e).tendsto _ |>.comp inf).eventually (o.mem_nhds m)
    obtain ⟨v, hv, hv'⟩ := (ev.and (Ioo_mem_nhdsLT hu.2)).exists
    have vI : v ∈ Ico (0 : ℝ) 1 := ⟨hu.1.trans hv'.1.le |>.trans' (lI sd).1, hv'.2⟩
    have vb : r < ‖α sd v‖ := by
      refine big (p := e.turn ((a sd).run v)) hv ?_
      rw [αpt sd v vI]
      exact OnePoint.coe_ne_infty _
    have sub : Icc u v ⊆ Ico 0 1 := fun w hw =>
      ⟨((lI sd).1.trans hu.1).trans hw.1, hw.2.trans_lt hv'.2⟩
    obtain ⟨w, hw, ew⟩ := intermediate_value_Icc hv'.1.le
      (continuous_norm.comp_continuousOn ((αc sd).mono sub)) ⟨k.le, vb.le⟩
    refine (hl sd).out w ⟨h.trans_le hw.1, (sub hw).2.le⟩ ?_
    refine mem_level_of (αpt sd w (sub hw)) ?_
    rw [← hr]
    exact ew
  -- the two sides
  set tn : Side := departSide e .left with htn
  set tp : Side := departSide e .right with htp
  have sides : (∀ sd, sd = tn ∨ sd = tp) ∧ e.turn '' tn.physicalRay = realPt '' Iio 0 ∧
      e.turn '' tp.physicalRay = realPt '' Ioi 0 := by
    have rl : Side.left.ray = Iio (0 : ℝ) := by
      ext v
      show 0 < (-1 : ℝ) * v ↔ v < 0
      constructor <;> intro h <;> linarith
    have rr : Side.right.ray = Ioi (0 : ℝ) := by
      ext v
      show 0 < (1 : ℝ) * v ↔ 0 < v
      rw [one_mul]
    have exr : ∀ v : ℝ, v ≠ 0 → exchange (realPt v) = realPt (-v⁻¹) := fun v hv => by
      show exchange (pt (v : ℂ)) = pt ((-v⁻¹ : ℝ) : ℂ)
      rw [exch_pt (ofReal_ne_zero.2 hv)]
      push_cast
      rfl
    have im1 : exchange '' (realPt '' Ioi (0 : ℝ)) = realPt '' Iio 0 := by
      ext p
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hv' : (0 : ℝ) < v := hv
        exact ⟨-v⁻¹, neg_lt_zero.2 (inv_pos.2 hv'), (exr v hv'.ne').symm⟩
      · rintro ⟨v, hv, rfl⟩
        have hv' : v < (0 : ℝ) := hv
        have h0 : (0 : ℝ) < -v⁻¹ := neg_pos.2 (inv_lt_zero.2 hv')
        refine ⟨_, ⟨-v⁻¹, h0, rfl⟩, ?_⟩
        rw [exr _ h0.ne', inv_neg, inv_inv, neg_neg]
    have im2 : exchange '' (realPt '' Iio (0 : ℝ)) = realPt '' Ioi 0 := by
      rw [← im1, image_image]
      simp only [N3_2.exchange_exchange, image_id']
    cases h0 : e
    · have e1 : tn = .left := by rw [htn, h0]; rfl
      have e2 : tp = .right := by rw [htp, h0]; rfl
      rw [e1, e2, turn_bottom]
      refine ⟨fun sd => by cases sd <;> simp, ?_, ?_⟩
      · show id '' (realPt '' Side.left.ray) = _
        rw [image_id, rl]
      · show id '' (realPt '' Side.right.ray) = _
        rw [image_id, rr]
    · have e1 : tn = .right := by rw [htn, h0]; rfl
      have e2 : tp = .left := by rw [htp, h0]; rfl
      rw [e1, e2, turn_top]
      refine ⟨fun sd => by cases sd <;> simp, ?_, ?_⟩
      · show exchange '' (realPt '' Side.right.ray) = _
        rw [rr, im1]
      · show exchange '' (realPt '' Side.left.ray) = _
        rw [rl, im2]
  -- a bound for the parts near the circle
  have bnd : ∃ B : ℝ, r ≤ B ∧ (∀ w ∈ Icc (0 : ℝ) (max w1 2), ‖M w‖ ≤ B) ∧
      ∀ sd, ∀ u ∈ Icc (0 : ℝ) (l sd), ‖α sd u‖ ≤ B := by
    obtain ⟨B1, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max w1 2)).exists_bound_of_continuousOn
      (Mc.mono Icc_subset_Ici_self)
    have s : ∀ sd, Icc (0 : ℝ) (l sd) ⊆ Ico 0 1 := fun sd u hu => ⟨hu.1, hu.2.trans_lt (lI sd).2⟩
    obtain ⟨B2, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := l .left)).exists_bound_of_continuousOn
      ((αc .left).mono (s .left))
    obtain ⟨B3, h3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := l .right)).exists_bound_of_continuousOn
      ((αc .right).mono (s .right))
    refine ⟨max r (max B1 (max B2 B3)), le_max_left _ _, fun w hw => (h1 w hw).trans
      ((le_max_left _ _).trans (le_max_right _ _)), fun sd u hu => ?_⟩
    cases sd
    · exact (h2 u hu).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (h3 u hu).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨B, rB, BM, Bα⟩ := bnd
  -- the rectangle
  obtain ⟨R0, hR0⟩ := farout B
  set R : ℝ := max R0 1 with hR
  have R1 : (1 : ℝ) ≤ R := le_max_right _ _
  have Rf : ∀ ζ : ℂ, 0 ≤ ζ.im → R ≤ ‖ζ‖ →
      e.turn (f (pt ζ)) ∈ (pt '' Metric.closedBall (0 : ℂ) B)ᶜ ∧ f (pt ζ) ∉ x.P.trace :=
    fun ζ h1 h2 => hR0 ζ h1 ((le_max_left _ _).trans h2)
  have pick : ∀ c : ℝ, ∃ v ∈ Ioo (c - 1) (c + 1), f (realPt v) ≠ f pole := fun c =>
    fibre_no_interval base.good.2.1 (fun q hq => (regsub hq).1) _ one_pos
  obtain ⟨xm, xmI, xmne⟩ := pick (-R - 1)
  obtain ⟨xp, xpI, xpne⟩ := pick (R + 1)
  have xmR : xm < -R := by linarith [xmI.2]
  have xpR : R < xp := by linarith [xpI.1]
  -- the two ends of the rectangle lie on the flanks, beyond the circle
  have foot : ∀ (v : ℝ) (sd : Side), R ≤ ‖(v : ℂ)‖ → f (realPt v) ≠ f pole →
      f (realPt v) ∈ (x.c sd).trace ∪ x.P.trace →
      e.turn (f (pt (v : ℂ))) ≠ pole ∧ B < ‖F v‖ ∧ ∃ u ∈ Ico (l sd) 1, α sd u = F v := by
    intro v sd hv hne hmem
    have np : e.turn (f (pt (v : ℂ))) ≠ pole := fun k => hne (turn_inj e (k.trans goal.symm))
    have k := Rf v (by simp) hv
    have bg : B < ‖F v‖ := big k.1 np
    refine ⟨np, bg, ?_⟩
    have mc : f (realPt v) ∈ (a sd).trace := by
      rw [atr sd]
      exact hmem.resolve_right k.2
    obtain ⟨u, uI, eu⟩ := mc
    have u1 : u < 1 := by
      refine lt_of_le_of_ne uI.2 fun h => np ?_
      show e.turn (f (realPt v)) = pole
      rw [← eu, h, (af sd).2.2]
    have eα : α sd u = F v := by
      simp only [hα, eu]
      rfl
    refine ⟨u, ⟨not_lt.1 fun h => ?_, u1⟩, eα⟩
    have := Bα sd u ⟨uI.1, h.le⟩
    rw [eα] at this
    exact this.not_gt bg
  have nm : R ≤ ‖(xm : ℂ)‖ := by
    rw [norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have np' : R ≤ ‖(xp : ℂ)‖ := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    exact xpR.le
  have bankm : f (realPt xm) ∈ (x.c tn).trace ∪ x.P.trace := by
    refine base.banks .left ⟨_, ⟨xm, ?_, rfl⟩, rfl⟩
    show 0 < (-1 : ℝ) * xm
    linarith
  have bankp : f (realPt xp) ∈ (x.c tp).trace ∪ x.P.trace := by
    refine base.banks .right ⟨_, ⟨xp, ?_, rfl⟩, rfl⟩
    show 0 < (1 : ℝ) * xp
    linarith
  obtain ⟨xmnp, xmbig, um, umI, eum⟩ := foot xm tn nm xmne bankm
  obtain ⟨xpnp, xpbig, up, upI, eup⟩ := foot xp tp np' xpne bankp
  set H : ℝ := max R w1 + 1 with hH
  have HR : R ≤ H := by rw [hH]; linarith [le_max_left R w1]
  have Hw : w1 < H + 2 := by rw [hH]; linarith [le_max_right R w1]
  have H0 : 0 < H := by linarith
  -- points of the rectangle are far out
  have rect : ∀ ζ : ℂ, 0 ≤ ζ.im → R ≤ ‖ζ‖ → e.turn (f (pt ζ)) ≠ pole → B < ‖F ζ‖ ∧ 0 ≤ (F ζ).im :=
    fun ζ h1 h2 h3 => ⟨big (Rf ζ h1 h2).1 h3, Fim ζ h1 h3⟩
  have npint : ∀ ζ : ℂ, 0 < ζ.im → e.turn (f (pt ζ)) ≠ pole := fun ζ h => by
    rw [(Fint ζ h).1]
    exact OnePoint.coe_ne_infty _
  -- the three sides of the rectangle
  set ζ1 : ℝ → ℂ := fun v => (xm : ℂ) + ((v * H : ℝ) : ℂ) * I with hζ1
  set ζ2 : ℝ → ℂ := fun v => ((xm + v * (xp - xm) : ℝ) : ℂ) + (H : ℂ) * I with hζ2
  set ζ3 : ℝ → ℂ := fun v => (xp : ℂ) + (((1 - v) * H : ℝ) : ℂ) * I with hζ3
  have vert : ∀ (y s : ℝ), R ≤ ‖(y : ℂ)‖ → 0 ≤ s → R ≤ ‖(y : ℂ) + (s : ℂ) * I‖ := by
    intro y s hy _
    refine hy.trans ?_
    rw [norm_real, Real.norm_eq_abs]
    have := abs_re_le_norm ((y : ℂ) + (s : ℂ) * I)
    simpa using this
  have vim : ∀ (y s : ℝ), ((y : ℂ) + (s : ℂ) * I).im = s := fun y s => by simp
  have vre : ∀ (y s : ℝ), ((y : ℂ) + (s : ℂ) * I).re = y := fun y s => by simp
  have hor : ∀ y : ℝ, R ≤ ‖(y : ℂ) + (H : ℂ) * I‖ := by
    intro y
    refine HR.trans ?_
    have := abs_im_le_norm ((y : ℂ) + (H : ℂ) * I)
    rw [vim, abs_of_pos H0] at this
    exact this
  have mem1 : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ1 v).im ∧ e.turn (f (pt (ζ1 v))) ≠ pole ∧ R ≤ ‖ζ1 v‖ := by
    intro v hv
    have s0 : 0 ≤ v * H := mul_nonneg hv.1 H0.le
    refine ⟨by rw [hζ1]; simp only [vim]; exact s0, ?_, vert _ _ nm s0⟩
    rcases hv.1.eq_or_lt with h | h
    · have : ζ1 v = (xm : ℂ) := by simp only [hζ1, ← h, zero_mul, ofReal_zero, add_zero]
      rw [this]
      exact xmnp
    · refine npint _ ?_
      simp only [hζ1, vim]
      exact mul_pos h H0
  have mem3 : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ3 v).im ∧ e.turn (f (pt (ζ3 v))) ≠ pole ∧ R ≤ ‖ζ3 v‖ := by
    intro v hv
    have s0 : 0 ≤ (1 - v) * H := mul_nonneg (sub_nonneg.2 hv.2) H0.le
    refine ⟨by rw [hζ3]; simp only [vim]; exact s0, ?_, vert _ _ np' s0⟩
    rcases hv.2.eq_or_lt with h | h
    · have : ζ3 v = (xp : ℂ) := by simp only [hζ3, h, sub_self, zero_mul, ofReal_zero, add_zero]
      rw [this]
      exact xpnp
    · refine npint _ ?_
      simp only [hζ3, vim]
      exact mul_pos (sub_pos.2 h) H0
  have mem2 : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ2 v).im ∧ e.turn (f (pt (ζ2 v))) ≠ pole ∧ R ≤ ‖ζ2 v‖ := by
    intro v _
    have i : (ζ2 v).im = H := vim _ _
    exact ⟨i ▸ H0.le, npint _ (i ▸ H0), hor _⟩
  -- the chain, outside the disc
  set A1 : ℝ → ℂ := fun v => α tn (l tn + v * (um - l tn)) with hA1
  set A5 : ℝ → ℂ := fun v => α tp (up + v * (l tp - up)) with hA5
  have par1 : ∀ v ∈ Icc (0 : ℝ) 1, l tn + v * (um - l tn) ∈ Ico (l tn) 1 := by
    intro v hv
    have d : 0 ≤ um - l tn := sub_nonneg.2 umI.1
    refine ⟨le_add_of_nonneg_right (mul_nonneg hv.1 d), lt_of_le_of_lt ?_ umI.2⟩
    have := mul_le_of_le_one_left d hv.2
    linarith
  have par5 : ∀ v ∈ Icc (0 : ℝ) 1, up + v * (l tp - up) ∈ Ico (l tp) 1 := by
    intro v hv
    have d : 0 ≤ up - l tp := sub_nonneg.2 upI.1
    have m1 := mul_le_of_le_one_left d hv.2
    have m2 := mul_nonneg hv.1 d
    have eq : up + v * (l tp - up) = up - v * (up - l tp) := by ring
    rw [eq]
    exact ⟨by linarith, lt_of_le_of_lt (by linarith) upI.2⟩
  have sub1 : ∀ sd, Ico (l sd) 1 ⊆ Ico 0 1 := fun sd => Ico_subset_Ico_left (lI sd).1
  set S : Set ℂ := {z | r ≤ ‖z‖ ∧ 0 ≤ z.im} with hS
  have A1S : MapsTo A1 (Icc 0 1) S := fun v hv =>
    ⟨αbig tn _ (par1 v hv), αim tn _ (sub1 tn (par1 v hv))⟩
  have A5S : MapsTo A5 (Icc 0 1) S := fun v hv =>
    ⟨αbig tp _ (par5 v hv), αim tp _ (sub1 tp (par5 v hv))⟩
  have FS : ∀ ζ : ℂ, 0 ≤ ζ.im → e.turn (f (pt ζ)) ≠ pole → R ≤ ‖ζ‖ → F ζ ∈ S :=
    fun ζ h1 h2 h3 => ⟨rB.trans (rect ζ h1 h3 h2).1.le, (rect ζ h1 h3 h2).2⟩
  have A1c : ContinuousOn A1 (Icc 0 1) :=
    (αc tn).comp (by fun_prop) fun v hv => sub1 tn (par1 v hv)
  have A5c : ContinuousOn A5 (Icc 0 1) :=
    (αc tp).comp (by fun_prop) fun v hv => sub1 tp (par5 v hv)
  have Fζc : ∀ ζ : ℝ → ℂ, Continuous ζ →
      (∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ v).im ∧ e.turn (f (pt (ζ v))) ≠ pole ∧ R ≤ ‖ζ v‖) →
      ContinuousOn (fun v => F (ζ v)) (Icc 0 1) := fun ζ c m =>
    Fc.comp c.continuousOn fun v hv => ⟨(m v hv).1, (m v hv).2.1⟩
  have z1c : Continuous ζ1 := by rw [hζ1]; fun_prop
  have z2c : Continuous ζ2 := by rw [hζ2]; fun_prop
  have z3c : Continuous ζ3 := by rw [hζ3]; fun_prop
  -- the joints
  have j1 : A1 1 = F (ζ1 0) := by
    have : ζ1 0 = (xm : ℂ) := by simp only [hζ1, zero_mul, ofReal_zero, add_zero]
    rw [this]
    simp only [hA1]
    rw [show l tn + 1 * (um - l tn) = um by ring, eum]
  have j2 : F (ζ1 1) = F (ζ2 0) := by
    congr 1
    simp only [hζ1, hζ2, one_mul, zero_mul, add_zero]
  have j3 : F (ζ2 1) = F (ζ3 0) := by
    congr 1
    simp only [hζ2, hζ3, one_mul, sub_zero]
    rw [show xm + (xp - xm) = xp by ring]
  have j4 : F (ζ3 1) = A5 0 := by
    have : ζ3 1 = (xp : ℂ) := by simp only [hζ3, sub_self, zero_mul, ofReal_zero, add_zero]
    rw [this]
    simp only [hA5]
    rw [show up + 0 * (l tp - up) = up by ring, eup]
  set C : ℝ → ℂ := fun s => if s ≤ 1 / 5 then A1 (5 * s) else if s ≤ 2 / 5 then F (ζ1 (5 * s - 1))
    else if s ≤ 3 / 5 then F (ζ2 (5 * s - 2)) else if s ≤ 4 / 5 then F (ζ3 (5 * s - 3))
    else A5 (5 * s - 4) with hC
  have shift : ∀ (g : ℝ → ℂ), ContinuousOn g (Icc 0 1) → ∀ k : ℝ,
      ContinuousOn (fun s => g (5 * s - k)) (Icc (k / 5) ((k + 1) / 5)) := by
    intro g hg k
    refine hg.comp (by fun_prop) fun s hs => ⟨?_, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
  have Cc : ContinuousOn C (Icc 0 1) := by
    have p1 : ContinuousOn (fun s => A1 (5 * s)) (Icc 0 (1 / 5)) := by
      have := shift A1 A1c 0
      simp only [sub_zero, zero_div, zero_add] at this
      exact this
    have p2 := shift _ (Fζc ζ1 z1c mem1) 1
    have p3 := shift _ (Fζc ζ2 z2c mem2) 2
    have p4 := shift _ (Fζc ζ3 z3c mem3) 3
    have p5 := shift A5 A5c 4
    norm_num only at p2 p3 p4 p5
    have q4 := tw_join (a := 3 / 5) (b := 4 / 5) (c := 1) (by norm_num) (by norm_num) p4 p5 (by
      norm_num
      exact j4)
    have q3 := tw_join (a := 2 / 5) (b := 3 / 5) (c := 1) (by norm_num) (by norm_num) p3 q4 (by
      norm_num
      exact j3)
    have q2 := tw_join (a := 1 / 5) (b := 2 / 5) (c := 1) (by norm_num) (by norm_num) p2 q3 (by
      norm_num
      exact j2)
    exact tw_join (a := 0) (b := 1 / 5) (c := 1) (by norm_num) (by norm_num) p1 q2 (by
      norm_num
      exact j1)
  -- what the points of the chain are
  have Ccases : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ sd, ∃ u ∈ Ico (l sd) 1, C s = α sd u ∧ C s ∈ S) ∨
      (∃ ζ : ℂ, C s = F ζ ∧ 0 ≤ ζ.im ∧ e.turn (f (pt ζ)) ≠ pole ∧ R ≤ ‖ζ‖ ∧
        ((ζ.re ≠ 0 ∧ (ζ.im = 0 → ∃ v : ℝ, ζ = v ∧ ∃ sd, f (realPt v) ∈ (x.c sd).trace ∪ x.P.trace)) ∨
          (s ∈ Icc (2 / 5 : ℝ) (3 / 5) ∧ ζ = ζ2 (5 * s - 2)))) := by
    intro s hs
    have side : ∀ (y t : ℝ), y ≠ 0 → (∃ sd, f (realPt y) ∈ (x.c sd).trace ∪ x.P.trace) →
        ((y : ℂ) + (t : ℂ) * I).re ≠ 0 ∧ (((y : ℂ) + (t : ℂ) * I).im = 0 →
          ∃ v : ℝ, (y : ℂ) + (t : ℂ) * I = v ∧ ∃ sd, f (realPt v) ∈ (x.c sd).trace ∪ x.P.trace) := by
      intro y t hy hb
      refine ⟨by rw [vre]; exact hy, fun h => ⟨y, ?_, hb⟩⟩
      rw [vim] at h
      rw [h, ofReal_zero, zero_mul, add_zero]
    have xm0 : xm ≠ 0 := by intro h; rw [h] at xmR; linarith
    have xp0 : xp ≠ 0 := by intro h; rw [h] at xpR; linarith
    by_cases h1 : s ≤ 1 / 5
    · have e1 : C s = A1 (5 * s) := if_pos h1
      have m : 5 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      exact Or.inl ⟨tn, _, par1 _ m, e1, e1 ▸ A1S m⟩
    by_cases h2 : s ≤ 2 / 5
    · have e1 : C s = F (ζ1 (5 * s - 1)) := by simp only [hC, if_neg h1, if_pos h2]
      have m : 5 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine Or.inr ⟨_, e1, (mem1 _ m).1, (mem1 _ m).2.1, (mem1 _ m).2.2, Or.inl ?_⟩
      exact side xm _ xm0 ⟨tn, bankm⟩
    by_cases h3 : s ≤ 3 / 5
    · have e1 : C s = F (ζ2 (5 * s - 2)) := by simp only [hC, if_neg h1, if_neg h2, if_pos h3]
      have m : 5 * s - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact Or.inr ⟨_, e1, (mem2 _ m).1, (mem2 _ m).2.1, (mem2 _ m).2.2,
        Or.inr ⟨⟨(not_le.1 h2).le, h3⟩, rfl⟩⟩
    by_cases h4 : s ≤ 4 / 5
    · have e1 : C s = F (ζ3 (5 * s - 3)) := by simp only [hC, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      have m : 5 * s - 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine Or.inr ⟨_, e1, (mem3 _ m).1, (mem3 _ m).2.1, (mem3 _ m).2.2, Or.inl ?_⟩
      exact side xp _ xp0 ⟨tp, bankp⟩
    · have e1 : C s = A5 (5 * s - 4) := by simp only [hC, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      have m : 5 * s - 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      exact Or.inl ⟨tp, _, par5 _ m, e1, e1 ▸ A5S m⟩
  have CS : ∀ s ∈ Icc (0 : ℝ) 1, C s ∈ S := by
    intro s hs
    rcases Ccases s hs with ⟨-, -, -, -, m⟩ | ⟨ζ, ec, h1, h2, h3, -⟩
    · exact m
    · exact ec ▸ FS ζ h1 h2 h3
  -- the barrier, run on `[0, 1)`
  set W : ℝ := H + 2 - w1 with hW
  have W0 : 0 < W := sub_pos.2 Hw
  set φ : ℝ → ℝ := fun τ => 2 * W * τ + max 0 (τ - 3 / 4) / (1 - τ) with hφ
  have φ0 : φ 0 = 0 := by
    simp only [hφ, mul_zero, zero_add, sub_zero, div_one, zero_sub]
    exact max_eq_left (by norm_num)
  have φlin : ∀ τ : ℝ, τ ≤ 3 / 4 → φ τ = 2 * W * τ := fun τ h => by
    simp only [hφ, max_eq_left (show τ - 3 / 4 ≤ 0 by linarith), zero_div, add_zero]
  have φmono : StrictMonoOn φ (Ico 0 1) := by
    intro u hu v hv h
    have h1 : 2 * W * u < 2 * W * v := mul_lt_mul_of_pos_left h (by linarith)
    have h2 : max 0 (u - 3 / 4) / (1 - u) ≤ max 0 (v - 3 / 4) / (1 - v) :=
      div_le_div₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) (sub_pos.2 hv.2) (by linarith)
    exact add_lt_add_of_lt_of_le h1 h2
  have φnn : ∀ τ ∈ Ico (0 : ℝ) 1, 0 ≤ φ τ := fun τ hτ => by
    have := φmono.monotoneOn (left_mem_Ico.2 zero_lt_one) hτ hτ.1
    rwa [φ0] at this
  have φc : ContinuousOn φ (Ico 0 1) := by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ => ?_)
    exact (sub_pos.2 hτ.2).ne'
  set D : ℝ → ℂ := fun τ => M (w1 + φ τ) with hD
  have Dw : ∀ τ ∈ Ico (0 : ℝ) 1, w1 ≤ w1 + φ τ := fun τ hτ => le_add_of_nonneg_right (φnn τ hτ)
  have DS : ∀ τ ∈ Ico (0 : ℝ) 1, D τ ∈ S := fun τ hτ =>
    ⟨Mge _ (Dw τ hτ), (Mim _ (w1p.trans_le (Dw τ hτ))).le⟩
  have Dc : ContinuousOn D (Ico 0 1) :=
    Mc.comp (continuousOn_const.add φc) fun τ hτ => w1p.le.trans (Dw τ hτ)
  have S0 : S ⊆ {z : ℂ | z ≠ 0} := fun z hz => norm_pos_iff.1 (r0.trans_le hz.1)
  have Dinf : Tendsto (fun τ => ‖twJ r (D τ)‖) (𝓝[<] (1 : ℝ)) atTop := by
    have φinf : Tendsto φ (𝓝[<] 1) atTop := by
      have inv : Tendsto (fun τ : ℝ => (1 - τ)⁻¹) (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have c : Continuous fun τ : ℝ => 1 - τ := by fun_prop
          have k := c.tendsto 1
          rw [sub_self] at k
          exact k.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact sub_pos.2 (show τ < 1 from hτ)
      refine tendsto_atTop_mono' _ ?_ (inv.atTop_mul_const (show (0 : ℝ) < 1 / 8 by norm_num))
      filter_upwards [Ioo_mem_nhdsLT (show (7 / 8 : ℝ) < 1 by norm_num)] with τ hτ
      have h1 : (1 : ℝ) / 8 ≤ max 0 (τ - 3 / 4) := le_max_of_le_right (by linarith [hτ.1])
      have h2 : 0 ≤ 2 * W * τ := mul_nonneg (by linarith) (by linarith [hτ.1])
      have h3 : (1 - τ)⁻¹ * (1 / 8) ≤ max 0 (τ - 3 / 4) / (1 - τ) := by
        rw [div_eq_inv_mul (max 0 (τ - 3 / 4))]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (sub_pos.2 hτ.2).le)
      exact h3.trans (le_add_of_nonneg_left h2)
    have Dbig : Tendsto (fun τ => ‖D τ‖) (𝓝[<] 1) atTop :=
      Minf.comp (tendsto_atTop_add_const_left _ w1 φinf)
    have k : Tendsto (fun τ => ‖D τ‖ / r - 1) (𝓝[<] 1) atTop :=
      tendsto_atTop_add_const_right _ (-1) (Dbig.atTop_div_const r0)
    refine tendsto_atTop_mono' _ ?_ k
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
    exact tw_J_large r0 (DS τ ⟨hτ.1.le, hτ.2⟩).1
  -- they cross once
  set δ0 : ℝ := xp - xm with hδ0
  have d0 : 0 < δ0 := by rw [hδ0]; linarith
  set s0 : ℝ := (2 + -xm / δ0) / 5 with hs0
  have q01 : -xm / δ0 ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) d0, (div_lt_one d0).2 ?_⟩
    rw [hδ0]
    linarith
  have s0m : s0 ∈ Ioo (2 / 5 : ℝ) (3 / 5) := by
    rw [hs0]
    exact ⟨by linarith [q01.1], by linarith [q01.2]⟩
  have s0e : δ0 * (5 * s0) = 2 * δ0 - xm := by
    have h5 : 5 * s0 = 2 + -xm / δ0 := by rw [hs0]; ring
    rw [h5]
    field_simp
    ring
  have zeta2 : ∀ s : ℝ, ζ2 (5 * s - 2) = (H : ℂ) * I + ((5 * δ0 * (s - s0) : ℝ) : ℂ) := by
    intro s
    have : xm + (5 * s - 2) * δ0 = 5 * δ0 * (s - s0) := by linear_combination s0e
    simp only [hζ2, ← hδ0]
    rw [this]
    ring
  have meet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1, twJ r (C s) = twJ r (D τ) → s = s0 ∧ τ = 1 / 2 := by
    intro s hs τ hτ h
    have eq : C s = D τ := tw_J_inj r0 (CS s hs).1 (DS τ hτ).1 (CS s hs).2 (DS τ hτ).2 h
    have wge := Dw τ hτ
    rcases Ccases s hs with ⟨sd, u, uI, ec, -⟩ | ⟨ζ, ec, h1, h2, h3, hcase⟩
    · refine absurd ?_ (Moff _ wge sd)
      have k : M (w1 + φ τ) = α sd u := by
        rw [← ec, eq] <;> rfl
      rw [k, ← αpt sd u (sub1 sd uI), tw_turn_turn, ← atr sd]
      exact ⟨u, ⟨(sub1 sd uI).1, uI.2.le⟩, rfl⟩
    have Fz : F ζ = M (w1 + φ τ) := by rw [← ec, eq] <;> rfl
    have w2 : 2 < w1 + φ τ := by
      refine not_le.1 fun k => ?_
      have := BM (w1 + φ τ) ⟨w1p.le.trans wge, k.trans (le_max_right _ _)⟩
      rw [← Fz] at this
      exact this.not_gt (rect ζ h1 h3 h2).1
    set y : ℝ := w1 + φ τ - 2 with hy
    have y0 : 0 < y := sub_pos.2 w2
    have Fy : F ζ = F (I * (y : ℂ)) := by rw [Fz, Max _ w2.le]
    have yim : 0 < (I * (y : ℂ)).im := by rw [axim]; exact y0
    have zi : 0 < ζ.im := by
      refine lt_of_le_of_ne h1 fun k => ?_
      rcases hcase with ⟨-, onb⟩ | ⟨-, ez⟩
      swap
      · rw [ez, show (ζ2 (5 * s - 2)).im = H from vim _ _] at k
        exact H0.ne k
      obtain ⟨v, ev, sd, mv⟩ := onb k.symm
      have k1 : e.turn (f (realPt v)) = e.turn (f (pt (I * (y : ℂ)))) := by
        have k2 : e.turn (f (pt ζ)) = pt (F ζ) := tw_value h2
        rw [ev] at k2
        rw [show e.turn (f (realPt v)) = e.turn (f (pt (v : ℂ))) from rfl, k2, ← ev, Fy,
          (Fint _ yim).1]
      have k3 := turn_inj e k1
      have m := (regsub (Fint _ yim).2.2).2
      rw [← k3] at m
      refine m ?_
      rcases mv with mv | mv
      · exact Or.inl (mem_iUnion.2 ⟨sd, mv⟩)
      · exact Or.inr mv
    have zy : ζ = I * (y : ℂ) := Finj _ _ zi yim Fy
    rcases hcase with ⟨re0, -⟩ | ⟨sI, ez⟩
    · refine absurd ?_ re0
      rw [zy]
      simp
    rw [ez, zeta2] at zy
    have kre := congrArg Complex.re zy
    have kim := congrArg Complex.im zy
    have e1 : ((H : ℂ) * I + ((5 * δ0 * (s - s0) : ℝ) : ℂ)).re = 5 * δ0 * (s - s0) := by
      simp [-ofReal_mul, -ofReal_sub]
    have e2 : ((H : ℂ) * I + ((5 * δ0 * (s - s0) : ℝ) : ℂ)).im = H := by
      simp [-ofReal_mul, -ofReal_sub]
    rw [e1] at kre
    rw [e2, axim] at kim
    have sre : 5 * δ0 * (s - s0) = 0 := by rw [kre]; simp
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.1 sre with k | k
      · exact absurd k (mul_pos (by norm_num) d0).ne'
      · exact sub_eq_zero.1 k
    · have h12 : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      refine φmono.injOn hτ h12 ?_
      rw [φlin (1 / 2) (by norm_num)]
      have : φ τ = W := by
        rw [hW]
        linarith
      rw [this]
      ring
  -- the chart at the crossing
  set U : Set ℂ := {ζ | 0 < ζ.im ∧ r < ‖F ζ‖} with hU
  have Fco : ContinuousOn F {ζ : ℂ | 0 < ζ.im} :=
    Fc.mono fun ζ h => ⟨le_of_lt h, npint ζ h⟩
  have Uo : IsOpen U := by
    have := (continuous_norm.comp_continuousOn Fco).isOpen_inter_preimage
      (isOpen_lt continuous_const continuous_im) (isOpen_Ioi (a := r))
    exact this
  set G : ℂ → ℂ := fun ζ => twJ r (F ζ) with hG
  have Fdiff : ∀ ζ : ℂ, 0 < ζ.im → DifferentiableAt ℂ F ζ := by
    intro ζ hζ
    have m := (Fint ζ hζ).2.2
    have hpt : pt ζ ∈ half := ⟨ζ, hζ, rfl⟩
    have nf : f (pt ζ) ≠ pole := by
      intro k
      obtain ⟨w, -, kw⟩ := (regsub m).1
      exact OnePoint.coe_ne_infty w (kw.trans k)
    have dl : DifferentiableAt ℂ (localCoord f) ζ := base.good.2.1.1.2.2.2.2 ζ hpt nf
    have ev : ∀ᶠ z in 𝓝 ζ, 0 < z.im := (isOpen_lt continuous_const continuous_im).mem_nhds hζ
    cases h0 : e
    · have : F = localCoord f := by
        funext z
        simp only [hF, h0, turn_bottom]
        rfl
      rw [this]
      exact dl
    · have lc0 : localCoord f ζ ≠ 0 := by
        intro k
        have k1 : f (pt ζ) = pt 0 := by rw [tw_value nf]; exact congrArg pt k
        exact end_not_half End.bottom (Or.inl (by rw [turn_bottom]; exact k1)) (regsub m).1
      have : F =ᶠ[𝓝 ζ] fun z => -(localCoord f z)⁻¹ := by
        have nz : ∀ᶠ z in 𝓝 ζ, localCoord f z ≠ 0 := dl.continuousAt.eventually_ne lc0
        filter_upwards [ev, nz] with z hz hz0
        have nfz : f (pt z) ≠ pole := by
          intro k
          obtain ⟨w, -, kw⟩ := (regsub (Fint z hz).2.2).1
          exact OnePoint.coe_ne_infty w (kw.trans k)
        have ez : f (pt z) = pt (localCoord f z) := tw_value nfz
        simp only [hF, h0, turn_top]
        rw [ez, exch_pt hz0]
        rfl
      exact ((dl.inv lc0).neg).congr_of_eventuallyEq this
  have Gdiff : DifferentiableOn ℂ G U := fun ζ hζ =>
    ((tw_J_diff (norm_pos_iff.1 (r0.trans hζ.2))).comp ζ (Fdiff ζ hζ.1)).differentiableWithinAt
  have Ginj : InjOn G U := by
    intro u hu v hv h
    exact Finj u v hu.1 hv.1 (tw_J_inj r0 hu.2.le hv.2.le (Fint u hu.1).2.1.le (Fint v hv.1).2.1.le h)
  set ξ : ℂ := (H : ℂ) * I with hξ
  have ξim : ξ.im = H := by simp [hξ]
  have ξU : ξ ∈ U := by
    have i : 0 < ξ.im := ξim ▸ H0
    have n : R ≤ ‖ξ‖ := by
      have := hor 0
      simpa [hξ] using this
    exact ⟨i, lt_of_le_of_lt rB (rect ξ i.le n (npint ξ i)).1⟩
  have Gs : HasStrictDerivAt G (deriv G ξ) ξ :=
    (Gdiff.analyticAt (Uo.mem_nhds ξU)).hasStrictDerivAt
  have D0 : deriv G ξ ≠ 0 := IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn Uo Gdiff Ginj ξU
  have loc : ∀ᶠ p : ℝ × ℝ in 𝓝 (s0, (1 / 2 : ℝ)),
      twJ r (C p.1) - twJ r (D p.2) = G (ξ + ((5 * δ0 * (p.1 - s0) : ℝ) : ℂ))
        - G (ξ + ((2 * W * (p.2 - 1 / 2) : ℝ) : ℂ) * I) := by
    have e1 : ∀ᶠ s in 𝓝 s0, s ∈ Ioo (2 / 5 : ℝ) (3 / 5) := Ioo_mem_nhds s0m.1 s0m.2
    have half_W : W / 2 < H := by
      rw [hW]
      linarith [le_max_left R w1, le_max_right R w1]
    have e2 : ∀ᶠ τ in 𝓝 (1 / 2 : ℝ), τ ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ 2 < w1 + 2 * W * τ := by
      refine (show ∀ᶠ τ in 𝓝 (1 / 2 : ℝ), τ ∈ Ioo (1 / 4 : ℝ) (3 / 4) from
        Ioo_mem_nhds (by norm_num) (by norm_num)).and ?_
      have c : Continuous fun τ : ℝ => w1 + 2 * W * τ := by fun_prop
      refine c.continuousAt.eventually_const_lt ?_
      show 2 < w1 + 2 * W * (1 / 2)
      have : w1 + 2 * W * (1 / 2) = H + 2 := by rw [hW]; ring
      rw [this]
      linarith
    rw [nhds_prod_eq]
    filter_upwards [e1.prod_mk e2] with p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have c1 : C p.1 = F (ζ2 (5 * p.1 - 2)) := by
      have a : ¬ p.1 ≤ 1 / 5 := by linarith [h1.1]
      have b : ¬ p.1 ≤ 2 / 5 := not_le.2 h1.1
      simp only [hC, if_neg a, if_neg b, if_pos h1.2.le]
    have c2 : D p.2 = F (ξ + ((2 * W * (p.2 - 1 / 2) : ℝ) : ℂ) * I) := by
      have w : w1 + φ p.2 = w1 + 2 * W * p.2 := by rw [φlin p.2 h2.2.le]
      simp only [hD, w]
      rw [Max _ h3.le]
      congr 1
      have : w1 + 2 * W * p.2 - 2 = H + 2 * W * (p.2 - 1 / 2) := by rw [hW]; ring
      rw [this, hξ]
      push_cast
      ring
    rw [c1, c2, zeta2] <;> rfl
  have key := N11_4.so_cross (γ := fun s => twJ r (C s)) (δ := fun τ => twJ r (D τ))
    (x := 2 * Real.cos (arg (α tn (l tn)))) (y := 2 * Real.cos (arg (α tp (l tp))))
    (z := 2 * Real.cos (arg (D 0))) (s0 := s0) (t0 := 1 / 2) (k1 := 5 * δ0) (k2 := 2 * W)
    (G := G) (D := deriv G ξ) (ξ := ξ)
    (tw_J_cont.comp Cc fun s hs => S0 (CS s hs)) (tw_J_cont.comp Dc fun τ hτ => S0 (DS τ hτ))
    (fun s hs => tw_J_im_nonneg r0 (CS s hs).1 (CS s hs).2)
    (fun τ hτ => tw_J_im_nonneg r0 (DS τ hτ).1 (DS τ hτ).2) (by
      have c : C 0 = α tn (l tn) := by
        have e1 : C 0 = A1 (5 * 0) := if_pos (by norm_num)
        rw [e1]
        simp only [hA1, mul_zero, zero_mul, add_zero]
      show twJ r (C 0) = _
      rw [c]
      exact tw_J_circle r0 (αl tn)) (by
      have c : C 1 = α tp (l tp) := by
        have e1 : C 1 = A5 (5 * 1 - 4) := by
          simp only [hC, if_neg (show ¬ (1 : ℝ) ≤ 1 / 5 by norm_num),
            if_neg (show ¬ (1 : ℝ) ≤ 2 / 5 by norm_num), if_neg (show ¬ (1 : ℝ) ≤ 3 / 5 by norm_num),
            if_neg (show ¬ (1 : ℝ) ≤ 4 / 5 by norm_num)]
        rw [e1]
        simp only [hA5]
        congr 1
        ring
      show twJ r (C 1) = _
      rw [c]
      exact tw_J_circle r0 (αl tp)) (by
      refine tw_J_circle r0 ?_
      simp only [hD, φ0, add_zero]
      exact w1r) Dinf
    ⟨by linarith [s0m.1], by linarith [s0m.2]⟩ ⟨by norm_num, by norm_num⟩ meet
    (mul_pos (by norm_num) d0) (by linarith) Gs D0 loc
  -- the angles
  have D00 : D 0 = M w1 := by simp only [hD, φ0, add_zero]
  have argI : ∀ z : ℂ, 0 ≤ z.im → arg z ∈ Icc 0 π := fun z hz => ⟨arg_nonneg_iff.2 hz, arg_le_pi z⟩
  have m1 := argI (M w1) (Mim w1 w1p).le
  have order : ∀ u v : ℂ, 0 ≤ u.im → 0 ≤ v.im → 2 * Real.cos (arg u) < 2 * Real.cos (arg v) → arg v < arg u := by
    intro u v hu hv h
    exact (Real.strictAntiOn_cos.lt_iff_gt (argI u hu) (argI v hv)).1 (by linarith)
  have on : arg (M w1) < arg (α tn (l tn)) := by
    refine order _ _ (αim tn _ (lI tn)) (Mim w1 w1p).le ?_
    rw [← D00]
    exact key.1
  have op : arg (α tp (l tp)) < arg (M w1) := by
    refine order _ _ (Mim w1 w1p).le (αim tp _ (lI tp)) ?_
    rw [← D00]
    exact key.2
  -- the answer
  refine ⟨fun w => M (w1 + w), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Mc.comp (by fun_prop) fun w hw => add_nonneg w1p.le hw
  · simp only [add_zero]
    exact w1r
  · exact fun w hw => Mim _ (by linarith)
  · exact fun w hw => w1out _ (by linarith)
  · exact Minf.comp (tendsto_atTop_add_const_left _ w1 tendsto_id)
  · exact fun w hw sd => Moff _ (by linarith) sd
  intro sd Pp hP
  have hw : e.wallValue (J₀.p.wall sd) ≠ 0 ∧ J₀.edgePiece sd = Pp := by
    change (if J₀.e.wallValue (J₀.p.wall sd) ≠ 0 then some (J₀.edgePiece sd) else none) = some Pp at hP
    split_ifs at hP with h
    exact ⟨h, Option.some.inj hP⟩
  obtain ⟨hw, ePp⟩ := hw
  have off : Pp.off = t0 := by rw [← ePp]; rfl
  have PB : Pp.X.B.valid := by
    rw [← ePp]
    obtain ⟨-, -, hbox, -, -, hvalid, -, -⟩ := box_facts hJ (κ := .walk sd) hw
    exact hbox ▸ hvalid.1
  have flanks := base.flanks₀ sd
  rw [hP] at flanks
  obtain ⟨uses, hst⟩ := flanks
  have staged : ∀ k ∈ Pp.K, Staged e J₀.L k := by
    rw [← ePp]
    exact fun k hk => ((hJ.central.edgeCompact J₀.h sd hw).2 k hk).2.2.2.1
  obtain ⟨θ, y, hθ, -, -⟩ := used_cut PB (simple sd).1 (simple sd).2 uses
  have past := tw_past_gate PB (simple sd).1 (simple sd).2 uses (L := J₀.L) hL staged
    (by linarith) hst hθ
  have lθ : l sd ≤ θ := by
    refine not_lt.1 fun k => past (l sd) ⟨k.le, (lI sd).2.le⟩ ?_
    refine (tw_near_iff (αpt sd _ (lI sd))).2 ?_
    rw [αl sd, hr, off]
    exact Real.exp_lt_exp.2 (by rw [hd']; linarith)
  have eF : farTail J₀ .redraw (x.c sd) x.D₀ sd Pp
      = ((x.c sd).cutTo e (Pp.X.gate e (x.D₀ + Pp.off))).rev.through (extendedLevel e d') := by
    unfold farTail cutOf
    rw [hP, hd', ← off]
  obtain ⟨fin, tr⟩ := tw_far (simple sd).2 e (isClosed_gate PB _ _) (circle_closed _) hθ (hl sd) lθ
  have fin' : (farTail J₀ .redraw (x.c sd) x.D₀ sd Pp).finish = (a sd).run (l sd) := by
    rw [eF]
    exact fin
  have tr' : (farTail J₀ .redraw (x.c sd) x.D₀ sd Pp).trace ⊆ (a sd).run '' Icc (l sd) θ := by
    rw [eF]
    exact tr
  refine ⟨α sd (l sd), ?_, αl sd, ?_, ?_, ?_⟩
  · rw [fin']
    exact αpt sd _ (lI sd)
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := tr' hp
    have uI : u ∈ Ico (l sd) 1 := ⟨hu.1, lt_of_le_of_lt hu.2 hθ.mem.2⟩
    exact ⟨α sd u, αpt sd u (sub1 sd uI), αim sd u (sub1 sd uI), αbig sd u uI⟩
  · intro hray
    have : sd = tn := by
      rcases sides.1 sd with h | h
      · exact h
      rw [h, sides.2.2] at hray
      have m : realPt 1 ∈ realPt '' Iio (0 : ℝ) := hray ▸ ⟨1, (one_pos : (0 : ℝ) < 1), rfl⟩
      obtain ⟨v, hv, ev⟩ := m
      have : v = 1 := ofReal_injective (OnePoint.coe_injective ev)
      rw [this] at hv
      exact absurd (show (1 : ℝ) < 0 from hv) (by norm_num)
    simp only [add_zero]
    rw [this]
    exact on
  · intro hray
    have : sd = tp := by
      rcases sides.1 sd with h | h
      · rw [h] at hray
        exact absurd sides.2.1 hray
      · exact h
    simp only [add_zero]
    rw [this]
    exact op

end IGBlueprint.Lib.N11_4
