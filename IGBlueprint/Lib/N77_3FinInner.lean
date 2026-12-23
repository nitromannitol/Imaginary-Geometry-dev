import IGBlueprint.Lib.N77_3FinFirstAcc
import IGBlueprint.Lib.N77_3FinFirstStp

/-!
# Node 77.3: a chart of a subdomain which contains full neighborhoods of both ends

`Inner φ`: the chart `φ` maps the half-plane into itself, fixes `0` and `∞`, and its image contains the half-plane near
`0` and near `∞`. Then `φ` is real and has single values near both ends (`Inner.bank`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine kor kor_zero kor_pole kor_half)
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_inj)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ f : SphereMap}

theorem sem_cht (hf : Sem f) : ChordChart f (f '' half) (f (pt 0)) (f pole) := by
  have ho : IsOpen (f '' half) := by
    have : f '' half = pt '' (localCoord f '' H) := by
      ext p; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨_, ⟨z, hz, rfl⟩, (hf.pt_eq hz).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨pt z, ⟨z, hz, rfl⟩, hf.pt_eq hz⟩
    rw [this]
    refine OnePoint.isOpenMap_coe _ (N3_2.open_upper_image hf.diff fun z hz w hw h => ?_)
    refine OnePoint.coe_injective (hf.injh (mem_half.2 hz) (mem_half.2 hw) ?_)
    exact (hf.pt_eq hz).trans ((congrArg pt h).trans (hf.pt_eq hw).symm)
  refine ⟨⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image f (hf.cont.mono subset_closure)⟩,
    ⟨mapsTo_image _ _, hf.injh, surjOn_image _ _⟩, hf.cont.mono subset_closure, fun z hz _ => ?_⟩, hf.cont⟩, rfl, rfl⟩
  exact (hf.diff z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))

theorem sem_out (hf : Sem f) (hp : f pole ∉ f '' half) {z : Sph} (hz : z ∈ closure half) (h : z ∉ half) :
    f z ∉ f '' half :=
  chart_out (fun h => by
    obtain ⟨q, hq, e⟩ := h
    exact N17_2Comp.pole_not_mem_half (e ▸ hf.up hq)) (sem_cht hf) hp hz h

/-- The chart `φ` of a subdomain which is all of the half-plane near `0` and near `∞`. -/
structure Inner (φ : SphereMap) : Prop where
  sem : Sem φ
  zero : φ (pt 0) = pt 0
  inf : φ pole = pole
  near : ∃ ρ > 0, half ∩ disk ρ ⊆ φ '' half
  far : ∃ R > 0, half ∩ far R ⊆ φ '' half

theorem half_ball_conn (t : ℂ) (δ : ℝ) : IsPreconnected (pt '' (ball t δ ∩ H)) :=
  (((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _ OnePoint.continuous_coe.continuousOn

namespace Inner

theorem out (h : Inner φ) {z : Sph} (hz : z ∈ closure half) (hn : z ∉ half) : φ z ∉ φ '' half :=
  sem_out h.sem (by
    rintro ⟨q, hq, e⟩
    rw [h.inf] at e
    exact N17_2Comp.pole_not_mem_half (e ▸ h.sem.up hq)) hz hn

/-- The same chart seen from infinity. -/
theorem conj (h : Inner φ) : Inner (exchange ∘ φ ∘ exchange) where
  sem := by
    have hx := Fine.exch.toSem
    refine ⟨hx.cont.comp (h.sem.cont.comp hx.cont hx.maps) (h.sem.maps.comp hx.maps),
      hx.injh.comp (h.sem.injh.comp hx.injh hx.up) (h.sem.up.comp hx.up), hx.up.comp (h.sem.up.comp hx.up), ?_⟩
    have h1 : DifferentiableOn ℂ (localCoord φ ∘ localCoord exchange) H := h.sem.diff.comp hx.diff hx.mapsH
    refine (hx.diff.comp h1 (h.sem.mapsH.comp hx.mapsH)).congr fun z hz => ?_
    show value (exchange (φ (exchange (pt z)))) = value (exchange (pt (localCoord φ (localCoord exchange z))))
    rw [hx.pt_eq hz, h.sem.pt_eq (hx.mapsH hz)]
  zero := by
    show exchange (φ (exchange (pt 0))) = _
    rw [N6_3.exchange_zero, h.inf, N6_3.exchange_pole]
  inf := by
    show exchange (φ (exchange pole)) = _
    rw [N6_3.exchange_pole, h.zero, N6_3.exchange_zero]
  near := by
    obtain ⟨R, hR, hs⟩ := h.far
    refine ⟨(2 * R)⁻¹, by positivity, ?_⟩
    rintro p ⟨hp, hd⟩
    have hq := Fine.exch.up hp
    have hF : exchange p ∈ Sup.far R := by
      obtain ⟨z, hz, rfl⟩ := hp
      have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) hz
      rw [N6_3.exchange_pt hz0, pt_far, norm_neg, norm_inv]
      rw [pt_disk] at hd
      have h1 := inv_anti₀ (norm_pos_iff.2 hz0) hd
      rw [inv_inv] at h1; linarith
    obtain ⟨q, hq', e⟩ := hs ⟨hq, hF⟩
    refine ⟨exchange q, Fine.exch.up hq', ?_⟩
    show exchange (φ (exchange (exchange q))) = p
    rw [N3_2.exchange_exchange, e, N3_2.exchange_exchange]
  far := by
    obtain ⟨ρ, hρ, hs⟩ := h.near
    refine ⟨ρ⁻¹, by positivity, ?_⟩
    rintro p ⟨hp, hd⟩
    have hq := Fine.exch.up hp
    have hF : exchange p ∈ disk ρ := by
      obtain ⟨z, hz, rfl⟩ := hp
      have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) hz
      rw [N6_3.exchange_pt hz0, pt_disk, norm_neg, norm_inv]
      rw [pt_far] at hd
      have h1 := inv_anti₀ (by positivity) hd.le
      rwa [inv_inv] at h1
    obtain ⟨q, hq', e⟩ := hs ⟨hq, hF⟩
    refine ⟨exchange q, Fine.exch.up hq', ?_⟩
    show exchange (φ (exchange (exchange q))) = p
    rw [N3_2.exchange_exchange, e, N3_2.exchange_exchange]

/-- Near `0` the chart is real and has single values. -/
theorem bank0 (h : Inner φ) : ∃ a > 0, ∀ x : ℝ, |x| < a → (∃ t, φ (realPt x) = realPt t) ∧
    ∀ y ∈ closure half, φ (realPt x) = φ y → y = realPt x := by
  obtain ⟨ρ, hρ, hs⟩ := h.near
  have hO : IsOpen (pt '' ball (0 : ℂ) ρ) := OnePoint.isOpenMap_coe _ isOpen_ball
  have hc : Continuous fun x : ℝ => φ (realPt x) := h.sem.cont.comp_continuous
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), φ (realPt x) ∈ pt '' ball (0 : ℂ) ρ :=
    hc.continuousAt.eventually (hO.mem_nhds (by
      show φ (realPt 0) ∈ _
      rw [N7_3Fin.realPt_zero, h.zero]; exact ⟨0, mem_ball_self hρ, rfl⟩))
  obtain ⟨a, ha, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨a, ha, fun x hx => ?_⟩
  obtain ⟨w, hw, e⟩ := h2 (y := x) (by rwa [Real.dist_eq, sub_zero])
  have hout := h.out (realPt_mem x) (realPt_not_half x)
  have hreal : ∃ t, φ (realPt x) = realPt t := by
    rcases closed_cases (h.sem.maps (realPt_mem x)) with h3 | h3 | h3
    · refine absurd (hs ⟨h3, ?_⟩) hout
      rw [← e, pt_disk]; exact (mem_ball_zero_iff.1 hw).le
    · rw [← e] at h3; exact absurd h3 (OnePoint.coe_ne_infty _)
    · exact h3
  refine ⟨hreal, fun y hy hxy => ?_⟩
  obtain ⟨t, ht⟩ := hreal
  have hpole : φ pole ≠ φ (realPt x) := by rw [h.inf, ht]; exact (OnePoint.coe_ne_infty _).symm
  rcases closed_cases hy with h3 | h3 | ⟨y', h3⟩
  · exact absurd ⟨y, h3, hxy.symm⟩ hout
  · rw [h3] at hxy; exact absurd hxy.symm hpole
  · rw [h3] at hxy ⊢
    refine congrArg realPt (single h.sem hout hpole (fun O hO1 hO2 => ?_) hxy.symm rfl)
    have hw' : pt w ∈ O := by rw [e]; exact hO2
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 ((hO1.preimage OnePoint.continuous_coe).inter isOpen_ball) w ⟨hw', hw⟩
    refine ⟨pt '' ball w δ, OnePoint.isOpenMap_coe _ isOpen_ball, ⟨w, mem_ball_self hδ, e⟩, ?_⟩
    rintro u hu v hv ⟨u', hu', eu⟩ ⟨v', hv', ev⟩
    refine ⟨pt '' (ball w δ ∩ H), half_ball_conn _ _, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact hs ⟨mem_half.2 hz', pt_disk.2 (mem_ball_zero_iff.1 (hδO hz).2).le⟩
    · rintro _ ⟨z, ⟨hz, -⟩, rfl⟩; exact (hδO hz).1
    · exact ⟨u', ⟨hu', mem_half.1 (eu ▸ h.sem.up hu)⟩, eu⟩
    · exact ⟨v', ⟨hv', mem_half.1 (ev ▸ h.sem.up hv)⟩, ev⟩

theorem exchange_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
  rw [N6_3.exchange_pt (by exact_mod_cast hx)]
  congr 1; push_cast; rfl

/-- **Near both ends the chart is real and has single values.** -/
theorem bank (h : Inner φ) : ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ x : ℝ, |x| ∉ Icc a b →
    (∃ t, φ (realPt x) = realPt t) ∧ ∀ y ∈ closure half, φ (realPt x) = φ y → y = realPt x) := by
  obtain ⟨a, ha, h1⟩ := h.bank0
  obtain ⟨b, hb, h2⟩ := h.conj.bank0
  refine ⟨a / 2, max a (2 / b), by positivity, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun x hx => ?_⟩
  by_cases h3 : |x| < a / 2
  · exact h1 x (by linarith)
  have h4 : max a (2 / b) < |x| := not_le.1 fun h4 => hx ⟨not_lt.1 h3, h4⟩
  have h5 : 0 < |x| := (by positivity : (0 : ℝ) < max a (2 / b)).trans h4
  have hx0 : x ≠ 0 := abs_pos.1 h5
  have hx' : |-x⁻¹| < b := by
    rw [abs_neg, abs_inv]
    have h6 : 2 / b < |x| := (le_max_right _ _).trans_lt h4
    rw [inv_lt_comm₀ h5 hb]
    refine lt_of_le_of_lt ?_ h6
    rw [inv_eq_one_div]; gcongr; norm_num
  obtain ⟨⟨t, ht⟩, h7⟩ := h2 _ hx'
  have e1 : exchange (realPt (-x⁻¹)) = realPt x := by
    rw [exchange_real (neg_ne_zero.2 (inv_ne_zero hx0))]; congr 1; field_simp
  have e2 : φ (realPt x) = exchange (realPt t) := by
    rw [← ht]
    show _ = exchange (exchange (φ (exchange (realPt (-x⁻¹)))))
    rw [N3_2.exchange_exchange, e1]
  have h8 : ∀ y ∈ closure half, φ (realPt x) = φ y → y = realPt x := fun y hy e => by
    have h9 := h7 (exchange y) (Fine.exch.maps hy) (by
      show exchange (φ (exchange (realPt (-x⁻¹)))) = exchange (φ (exchange (exchange y)))
      rw [e1, N3_2.exchange_exchange, e])
    rw [← N3_2.exchange_exchange y, h9, e1]
  refine ⟨?_, h8⟩
  by_cases ht0 : t = 0
  · rw [ht0, N7_3Fin.realPt_zero, N6_3.exchange_zero, ← h.inf] at e2
    exact absurd (h8 _ pole_mem e2).symm (OnePoint.coe_ne_infty _)
  · exact ⟨_, e2.trans (exchange_real ht0)⟩

/-- The value at the end `∞` is single. -/
theorem pole_only (h : Inner φ) {y : Sph} (hy : y ∈ closure half) (e : φ y = pole) : y = pole := by
  obtain ⟨b, hb, h2⟩ := h.conj.bank0
  have h3 := (h2 0 (by simpa using hb)).2 (exchange y) (Fine.exch.maps hy) (by
    show exchange (φ (exchange (realPt 0))) = exchange (φ (exchange (exchange y)))
    rw [N3_2.exchange_exchange, e, N7_3Fin.realPt_zero, N6_3.exchange_zero, h.inf])
  rw [← N3_2.exchange_exchange y, h3, N7_3Fin.realPt_zero, N6_3.exchange_zero]

theorem fine (h : Inner φ) : Fine φ where
  toSem := h.sem
  kor := by
    rintro p (rfl | rfl | hp)
    · rw [h.zero]; exact kor_zero
    · rw [h.inf]; exact kor_pole
    · exact kor_half (h.sem.up hp)
  sg := by
    rintro p hp q (rfl | rfl | hq) e
    · obtain ⟨a, ha, h1⟩ := h.bank0
      exact (h1 0 (by simpa using ha)).2 p hp (by rw [N7_3Fin.realPt_zero, e])
    · exact h.pole_only hp (e.trans h.inf)
    · by_cases h1 : p ∈ half
      · exact h.sem.injh h1 hq e
      · exact absurd ⟨q, hq, e.symm⟩ (h.out hp h1)

end Inner

end IGBlueprint.Lib.N77_3Fin.Sup
