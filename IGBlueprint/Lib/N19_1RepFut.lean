import IGBlueprint.Lib.N19_1RepPast
import IGBlueprint.Lib.N19_1CorFut
import IGBlueprint.Lib.N17_1FinGlue
import IGBlueprint.Lib.N17_1FinLaw

/-!
# Node 19.1, repaired: the future in the domain of the arc

`gg a`: a strip chart from `0` to `-1` of the domain left of the arc. `fut_law`: given the past, the remaining path is
a chord in this domain whose word reads zero on the arc and the old weights on the old boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N19_1Cor IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N17_1Fin (Front tn mob_tn glue_eq measurable_glue read_point future_chart dom_off
  arm_sub measurable_tn measurable_ex)
open IGBlueprint.Lib.N16_1Fin (stopAt mob mob_exchange mob_dilation ell First)

local notation "cl" => closure (half : Set Sph)

variable {K : ℝ} {w v : Word} {a : Curve}

/-- The chart of the domain of the arc. -/
def gg (a : Curve) : SphereMap := (incomingChart a ∘ up) ∘ exchange

theorem gg_strip (h : landed a) : StripChart (gg a) (dom a) (pt 0) (realPt (-1)) := by
  have hi := exists_inc h
  have hpd : pole ∉ onSphere (incident a (-1)).dom := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have h1 := N17_2Comp.stripChart_comp hpd hi.strip strip_up Subset.rfl
  have h2 : StripChart (incomingChart a ∘ up) (incomingChart a '' half) (incomingChart a (up (pt 0)))
      (incomingChart a (up pole)) := ⟨⟨h1.1.1, rfl, rfl⟩, h1.2⟩
  have h3 := DefectA03.stripChart_exchange h2
  rw [hi.strip.1.1.1.2.2.1.image_eq] at h3
  have e1 : incomingChart a (up pole) = pt 0 := hi.pole'
  have e2 : incomingChart a (up (pt 0)) = realPt (-1) := by
    rw [← hi.mark_one]; congr 1
    show pt ((0 : ℂ) + ((1 : ℝ) : ℂ)) = pt ((1 : ℝ) : ℂ)
    rw [zero_add]
  rw [e1, e2] at h3
  exact h3

theorem dom_half (h : landed a) : dom a ⊆ half :=
  (N6_6Region.dom_in (exists_inc h).spec.1).trans sdiff_subset

theorem gg_glue (h : landed a) {d : Curve} (hd : d.trace ⊆ cl) :
    N17_1Fin.glue (a, d.map exchange) = d.map (gg a) := by
  have ht : (d.map exchange).trace ⊆ cl := by
    rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange]
    rintro _ ⟨z, hz, rfl⟩; exact mob_exchange.closed (hd hz)
  rw [glue_eq h ht]
  exact N17_2Chart.map_map ccl ccl hd N17_2Rev.continuous_exchange.continuousOn mob_exchange.closed
    ((N17_1Fin.chart_cont h).comp cont_up.continuousOn N17_1Fin.up_closed)

/-- The near side of the chart is on the arc. -/
theorem gg_near (h : landed a) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : gg a (realPt t) ∈ a.trace := by
  have hi := exists_inc h
  have hs := hi.spec.1
  have h2 : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have h3 : (-t⁻¹ + 1 : ℝ) ≠ 0 := by linarith
  have e : gg a (realPt t) = (incident a (-1)).chart (realPt (-(-t⁻¹ + 1)⁻¹)) := by
    show incomingChart a (up (exchange (realPt t))) = _
    rw [DefectA03.exchange_realPt h0.ne', hi.eq,
      show up (realPt (-t⁻¹)) = realPt (-t⁻¹ + 1) from by
        show pt (((-t⁻¹ : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) = pt ((-t⁻¹ + 1 : ℝ) : ℂ)
        push_cast; rfl]
    show (incident a (-1)).chart (exchange _) = _
    rw [DefectA03.exchange_realPt h3]
  rw [e]
  have h4 : 0 < -(-t⁻¹ + 1)⁻¹ := by
    rw [neg_pos]; exact inv_lt_zero.2 (by linarith)
  have h5 : (incident a (-1)).chart (realPt (-(-t⁻¹ + 1)⁻¹)) ∈
      bank (incident a (-1)).chart (incident a (-1)).side.opp := by
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    rw [hi.side]
    show (0 : ℝ) < 1 * _
    linarith
  rw [hs.2.2.2.2.2.2.2.1] at h5
  have h6 := image_mono Ioo_subset_Icc_self h5
  have h7 : (a.part (incident a (-1)).first (incident a (-1)).last).trace =
      a.run '' Icc (incident a (-1)).first (incident a (-1)).last := N15_1.trace_part a hs.1 hs.2.1.le hs.2.2.1
  have h8 : (incident a (-1)).chart (realPt (-(-t⁻¹ + 1)⁻¹)) ∈
      (a.part (incident a (-1)).first (incident a (-1)).last).trace := h6
  rw [h7] at h8
  obtain ⟨r, -, hr⟩ := h8
  rw [← hr]; exact N9_8.run_mem_trace a r

/-- The law of the future. -/
def FutLaw (K : ℝ) (w : Word) (a : Curve) (μ : Measure Curve) : Prop :=
  ∃ v, Rd K 0 (wq w) (Dq K w) (gg a) v ∧ μ = chordIn (gg a) K v

/-- The readings of the future. -/
theorem fut_rd {ψ : SphereMap} {ℓ : ℝ} (hA : ArcOK w a) (hf : Fut w 1 ψ v ℓ) (hv : v.filling K)
    (he : EqOn (tn ∘ ψ) (gg a ∘ dilation ℓ⁻¹) cl) : Rd K 0 (wq w) (Dq K w) (tn ∘ ψ) v := by
  have hℓ := hf.pos
  have htn : ∀ {y : ℝ}, y ≠ 0 → tn (realPt y) = realPt (-y⁻¹ - 1) := fun hy => by
    rw [tn, N16_1Fin.turn_real 1 hy, inv_one]
  have hnh : ∀ y : ℝ, realPt y ∉ half := N7_3Fin.realPt_not_half
  -- a real value
  have key : ∀ (s : Side) (r y : ℝ), y ∈ s.ray → ψ (realPt r) = realPt y → v.cum s |r| = w.cum s |y| →
      ((tn ∘ ψ) (realPt r) ∈ half → v.cum s |r| = 0) ∧
      ∀ q ∈ Dq K w, (tn ∘ ψ) (realPt r) = realPt q → v.cum s |r| = wq w q := by
    intro s r y hy h1 h2
    have hy0 : y ≠ 0 := by rintro rfl; have : 0 < s.sign * 0 := hy; simp at this
    have h3 : (tn ∘ ψ) (realPt r) = realPt (-y⁻¹ - 1) := by show tn (ψ _) = _; rw [h1, htn hy0]
    rw [h3]
    refine ⟨fun h => absurd h (hnh _), fun q _ hq => ?_⟩
    rw [← N9_8.realPt_injective hq, h2, wq, und, show -(-y⁻¹ - 1 + 1)⁻¹ = y by
      rw [sub_add_cancel, inv_neg, inv_inv, neg_neg], wt_ray w hy]
  refine ⟨hv, {ℓ}, finite_singleton _, fun s r hr hn => ?_⟩
  cases s
  · have hr' := ray_left.1 hr
    obtain ⟨y, hy, h1, h2⟩ := hf.left (-r) (by linarith)
    rw [neg_neg] at h1
    refine key .left r (-y) (ray_left.2 (by linarith)) h1 ?_
    rw [abs_of_neg hr', abs_neg, abs_of_pos (by linarith), h2]
  · have hr' := ray_right.1 hr
    rcases lt_or_gt_of_ne (show r ≠ ℓ from hn) with h | h
    · have h1 : v.cum .right |r| = 0 := by rw [abs_of_pos hr']; exact hf.mid r hr'.le h
      refine ⟨fun _ => h1, fun q hq hq' => ?_⟩
      exfalso
      obtain ⟨⟨q', rfl⟩, -⟩ := id hq
      refine hA.rat q' (Dq_ne hq).1 ?_
      rw [← hq', he (N9_8.realPt_mem_closure_half r)]
      show gg a (dilation ℓ⁻¹ (realPt r)) ∈ _
      rw [N61_1.dilation_realPt]
      refine gg_near hA.land (mul_pos (inv_pos.2 hℓ) hr') ?_
      rw [inv_mul_eq_div, div_lt_one hℓ]; exact h
    · obtain ⟨y, hy, h1, h2⟩ := hf.right r h
      refine key .right r y (ray_right.2 hy) h1 ?_
      rw [abs_of_pos hr', abs_of_pos hy, h2]

theorem dil_inv {β : ℝ} (hβ : 0 < β) (z : Sph) : dilation β⁻¹ (dilation β z) = z := by
  have h := N16_1Fin.dilation_cancel (inv_pos.2 hβ).ne' z
  rwa [inv_inv] at h

/-- **The future given the past.** -/
theorem fut_law (hK : 8 ≤ K) (hw : w.filling K) : ∃ κ : Curve → Measure Curve,
    Given (chordal K w) (stopAt 1).cut (stopAt 1).tail κ ∧ ∀ᵐ c ∂chordal K w, ∀ a, ArcOK w a →
      Edge 1 (((stopAt 1).cut c).map tn) → Front (escaping a) (alongRay .right) (((stopAt 1).cut c).map tn) →
      FutLaw K w a ((κ ((stopAt 1).cut c)).map fun d => d.map tn) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨κ, hG, hae⟩ := rst_fill hK hw one_pos
  refine ⟨κ, hG, ?_⟩
  filter_upwards [hae] with c ⟨v, ⟨s, t, hf, hseg, hfut⟩, hv, hκ⟩ a hA h4 h5
  have h3 := hA.land
  rw [← hseg] at h4 h5 hκ hfut ⊢
  have hℓ := hf.ell_pos
  have hℓ' := inv_pos.2 hℓ
  obtain ⟨U, hU, hc⟩ := segChart_chord hf.good hf.pos
  have hψ' : MapsTo (segChart (s.segment t)) cl cl := fun w hw => by
    have := hc.1.2.image_closure (mem_image_of_mem _ hw)
    rw [hc.1.1.2.2.1.image_eq] at this
    exact closure_mono ((comp_closed hU).1.trans sdiff_subset) this
  have he : EqOn (tn ∘ segChart (s.segment t)) (gg a ∘ dilation (ell s t)⁻¹) cl :=
    read_point (exists_inc h3) hℓ
      (future_chart (exists_inc h3) hf ((arm_sub h3).trans h5.subL) (dom_off (exists_inc h3) h3 h5) h4.gap)
  have h6 := (fut_rd hA hfut hv he).congr he
  have hdc : Continuous (dilation (ell s t)) := N61_1.continuous_dilation hℓ.ne'
  have hdc' : Continuous (dilation (ell s t)⁻¹) := N61_1.continuous_dilation hℓ'.ne'
  have hgg := (gg_strip h3).1.1.2
  have ht := N3_2.ae_trace hK0 hv.1.1
  refine ⟨N61_1.wdil (ell s t)⁻¹ v, (h6.dil hℓ).congr fun z _ => congrArg (gg a) (dil_inv hℓ z), ?_⟩
  rw [chordIn, chord_dil hK0 hv.1.1 hℓ', inChart_comp ht hdc'.continuousOn (mob_dilation hℓ').closed hgg,
    ← inChart_congr ht he, ← inChart_comp ht hc.1.2 hψ' mob_tn.cont.continuousOn, inChart]
  congr 1
  exact hκ.2.symm

end IGBlueprint.Lib.N19_1Rep
