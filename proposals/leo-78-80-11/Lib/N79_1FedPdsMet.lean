import IGBlueprint.Lib.N79_1FedPdsOrd
import IGBlueprint.Lib.N79_1CloMrk
import IGBlueprint.Lib.N79_1FedPckEnd

/-!
# `StayEdge` of node 79.1: lines of one angle meet before a real contact

`meet_near`: if the line from `x` comes to a real point beyond `x'`, then it has met the line of the same angle from a rational point `z` beyond `x'` before. It is the pocket
theorem (`pocketGates`) at the first real contact beyond `x'`, which ends an excursion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedPsd (flat)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid)

variable {q v : ℝ}

/-- For constant data the root does not matter. -/
theorem ready_root (hq : flowing q) {x x' θ : ℝ} (hr : ((flat v).word q x θ).ready) : ((flat v).word q x' θ).ready := by
  have h := (flat_facts hq hr).1
  refine (N79_1Clo.ready_iff_lims hq.1 (flat_valid v) x' θ).2 ?_
  rw [show N5_2Fin.limL (flat v).value x' = v from N5_2Fin.limL_eq (Eventually.of_forall fun _ => rfl),
    show N5_2Fin.limR (flat v).value x' = v from N5_2Fin.limR_eq (Eventually.of_forall fun _ => rfl)]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor <;> linarith

/-- **The first contact beyond a point** ends an excursion. -/
theorem first_beyond {L : Curve} {x x' p t : ℝ} (hs : L.Simple) (h0 : L.run 0 = pt (x : ℂ)) (h1 : L.run 1 = pole) (hh : L.trace ⊆ closure half) (ht : t ∈ Ico (0:ℝ) 1)
    (hp : L.run t = pt (p : ℂ)) (hx : 0 < (x' - x) * (p - x')) (hmiss : ∀ τ ∈ Ico (0:ℝ) 1, L.run τ ≠ realPt x') :
    ∃ τ ∈ Ioc 0 t, ∃ Y : ℝ, L.run τ = realPt Y ∧ 0 < (x' - x) * (Y - x') ∧ ∃ τ₁ ∈ Ico 0 τ, ∀ u ∈ Ioo τ₁ τ, L.run u ∈ pt '' H := by
  have hsub : Icc 0 t ⊆ Ico (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hne : ∀ u ∈ Icc 0 t, L.run u ≠ pole := fun u hu e => (hsub hu).2.ne (hs ⟨hu.1, (hsub hu).2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))
  have hval : ∀ u ∈ Icc 0 t, pt (value (L.run u)) = L.run u := fun u hu => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hne u hu)
    rw [← hz]; rfl
  have cf : ContinuousOn (fun u => value (L.run u)) (Icc 0 t) := fun u hu =>
    ((N59_2Fin.continuousAt_value' (hne u hu)).comp (N17_2Window.continuous_run L).continuousAt).continuousWithinAt
  have cg : ContinuousOn (fun u => (x' - x) * ((value (L.run u)).re - x')) (Icc 0 t) :=
    continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn cf).sub continuousOn_const)
  have ci : ContinuousOn (fun u => (value (L.run u)).im) (Icc 0 t) := Complex.continuous_im.comp_continuousOn cf
  have hK : IsCompact (Icc 0 t ∩ (fun u => ((value (L.run u)).im, (x' - x) * ((value (L.run u)).re - x'))) ⁻¹' ({0} ×ˢ Ici 0)) :=
    isCompact_Icc.of_isClosed_subset ((ci.prodMk cg).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton.prod isClosed_Ici)) inter_subset_left
  have vp : ∀ {u y : ℝ}, L.run u = pt (y : ℂ) → value (L.run u) = (y : ℂ) := fun h => by rw [h]; rfl
  obtain ⟨τ, ⟨hτ, him, hge⟩, hmin⟩ := hK.exists_isLeast ⟨t, ⟨ht.1, le_rfl⟩, by show (value (L.run t)).im = 0; rw [vp hp]; exact Complex.ofReal_im _,
    by show 0 ≤ (x' - x) * ((value (L.run t)).re - x'); rw [vp hp]; exact hx.le⟩
  replace him : (value (L.run τ)).im = 0 := him
  replace hge : 0 ≤ (x' - x) * ((value (L.run τ)).re - x') := hge
  have hY : L.run τ = realPt (value (L.run τ)).re := by
    rw [← hval τ hτ]; exact congrArg pt (Complex.ext rfl him)
  have hxx : x' - x ≠ 0 := left_ne_zero_of_mul hx.ne'
  have hgt : 0 < (x' - x) * ((value (L.run τ)).re - x') := hge.lt_of_ne fun e => by
    have h2 := (mul_eq_zero.1 e.symm).resolve_left hxx
    exact hmiss τ (hsub hτ) (by rw [hY, show (value (L.run τ)).re = x' by linarith])
  have hτ0 : 0 < τ := hτ.1.lt_of_ne fun e => by
    rw [← e, vp h0, Complex.ofReal_re] at hgt
    nlinarith [sq_nonneg (x' - x)]
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 ((cg τ hτ).eventually (lt_mem_nhds hgt))
  refine ⟨τ, ⟨hτ0, hτ.2⟩, _, hY, hgt, max 0 (τ - δ), ⟨le_max_left _ _, max_lt hτ0 (by linarith)⟩, fun u hu => ?_⟩
  have iu : u ∈ Icc 0 t := ⟨(le_max_left _ _).trans hu.1.le, hu.2.le.trans hτ.2⟩
  have hu1 := (le_max_right 0 (τ - δ)).trans_lt hu.1
  have h3 : 0 < (x' - x) * ((value (L.run u)).re - x') := h2 ⟨by rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hu.2], iu⟩
  have h4 : (value (L.run u)).im ≠ 0 := fun e => absurd (hmin ⟨iu, e, h3.le⟩) (not_le.2 hu.2)
  rcases N79_1Fed.half_or_real (hh ⟨u, ⟨iu.1, (hsub iu).2.le⟩, rfl⟩) (hne u iu) with h | ⟨y, h⟩
  · exact h
  · exact absurd (by rw [vp h]; exact Complex.ofReal_im _) h4

/-- **Lines of one angle meet before a real contact.** -/
theorem meet_near (hq : flowing q) {x x' θ : ℝ} (hx : x ≠ x') (hr : ((flat v).word q x θ).ready) : ∀ᵐ h ∂(flat v).law,
    ∀ t ∈ Ico (0:ℝ) 1, ∀ p : ℝ, ((flat v).line q x θ h).run t = pt p → 0 < (x' - x) * (p - x') →
      ∃ z : ℚ, 0 < (x' - x) * (z - x') ∧ ∃ t' ∈ Ico 0 t, ((flat v).line q x θ h).run t' ∈ ((flat v).line q z θ h).trace := by
  have hv := flat_valid v
  filter_upwards [N79_1Fed.pocketGates q hq (flat v) hv x θ hr ∅ (range ((↑) : ℚ → ℝ)) measure_empty (countable_range _) Rat.denseRange_cast (disjoint_empty _),
    (flat_facts hq hr).2, N79_1Clo.ae_miss hq hv hr hx.symm, ae_all_iff.2 fun z : ℚ => (flat_facts hq (ready_root (x' := (z:ℝ)) hq hr)).2] with h H a hm b t ht p hp hpx
  obtain ⟨τ, hτ, Y, hY, hYx, τ₁, hτ₁, hin⟩ := first_beyond a.1 a.2.2.1 a.2.1 a.2.2.2 ht hp hpx hm
  have hd : 0 < |Y - x'| := abs_pos.2 (right_ne_zero_of_mul hYx.ne')
  obtain ⟨_, ⟨z, rfl⟩, -, a', t', s, f, G, hs, -⟩ := (H τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩ Y hY (by
    rw [show N5_2Fin.limL (flat v).value Y = v from N5_2Fin.limL_eq (Eventually.of_forall fun _ => rfl),
      show N5_2Fin.limR (flat v).value Y = v from N5_2Fin.limR_eq (Eventually.of_forall fun _ => rfl)]) _ hd).2 τ₁ hτ₁ hin
  have ht' : 0 < t' := G.zero_le.trans_lt G.lt
  obtain ⟨w, hw, e⟩ := G.small 0 ⟨le_rfl, ht'.le⟩
  have hw' : w = ((z:ℝ) : ℂ) := OnePoint.coe_injective (e.trans (b z).2.2.1)
  rw [hw', mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw
  refine ⟨z, ?_, s, ⟨hτ₁.1.trans hs.1.le, hs.2.trans_le hτ.2⟩, by rw [← G.hit]; exact ⟨t', ⟨ht'.le, G.lt_one.le⟩, rfl⟩⟩
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hYx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h2] at hw
    exact mul_pos h1 (by linarith [(abs_lt.1 hw).1])
  · rw [abs_of_neg h2] at hw
    exact mul_pos_of_neg_of_neg h1 (by linarith [(abs_lt.1 hw).2])

end IGBlueprint.Lib.N79_1FedPds
