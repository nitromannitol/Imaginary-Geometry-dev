import IGBlueprint.Lib.N14_1FinTrcPosPth
import IGBlueprint.Lib.N14_1FinTrcTrfUpp
import IGBlueprint.Lib.N14_1FinOvlSup
import IGBlueprint.Lib.N11_2FinStaTube
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N62_6FinGlu

/-!
# Node 11.4, a positive chance above the line `w`: from paths to chords

* `curve_of_thr`: paths in the open half-plane, from points near `0` to points far away, whose images are in an open set `D`, give a chord whose image is in `D`, if
  the images of `0` and `∞` are in `D`.
* `pos_of_curve`: then the image of a random chord is in `D` with positive probability (support theorem of the chords of legal words).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrcPos
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcCor (JArc arc_join)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The piece of a simple arc between the last visit of a small circle and the first visit of a large one. -/
theorem cut_arc {β : ℝ → ℂ} (hc : ContinuousOn β (Icc 0 1)) (hi : InjOn β (Icc 0 1)) {r R : ℝ} (h0 : ‖β 0‖ < r) (hr : r < R) (h1 : R < ‖β 1‖) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 ⊆ β '' Icc 0 1 ∧ ‖g 0‖ = r ∧ ‖g 1‖ = R ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ‖g t‖ ∈ Ioo r R := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hn := hc.norm
  have cT : IsCompact (Icc (0 : ℝ) 1 ∩ (fun x => ‖β x‖) ⁻¹' Ici R) :=
    isCompact_Icc.of_isClosed_subset (hn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨T, ⟨⟨T0, T1⟩, hT⟩, hTm⟩ := cT.exists_isLeast ⟨1, i1, h1.le⟩
  have eT : ‖β T‖ = R := by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc T0 (hn.mono (Icc_subset_Icc_right T1)) (show R ∈ Icc ‖β 0‖ ‖β T‖ from ⟨by linarith, hT⟩)
    have h2 : T ≤ s := hTm ⟨⟨hs.1, hs.2.trans T1⟩, e.ge⟩
    rwa [le_antisymm h2 hs.2]
  have hnT := hn.mono (Icc_subset_Icc_right T1)
  have cS : IsCompact (Icc (0 : ℝ) T ∩ (fun x => ‖β x‖) ⁻¹' Iic r) :=
    isCompact_Icc.of_isClosed_subset (hnT.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨S, ⟨⟨S0, S1⟩, hS⟩, hSm⟩ := cS.exists_isGreatest ⟨0, ⟨le_rfl, T0⟩, h0.le⟩
  have hS : ‖β S‖ ≤ r := hS
  have eS : ‖β S‖ = r := by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc S1 (hnT.mono (Icc_subset_Icc_left S0)) (show r ∈ Icc ‖β S‖ ‖β T‖ from ⟨hS, by linarith⟩)
    have h2 : s ≤ S := hSm ⟨⟨S0.trans hs.1, hs.2⟩, e.le⟩
    rwa [le_antisymm h2 hs.1] at e
  have hST : S < T := lt_of_le_of_ne S1 fun h => by rw [h, eT] at eS; linarith
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, S + (T - S) * t ∈ Icc S T := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, S + (T - S) * t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨S0.trans (hm t ht).1, (hm t ht).2.trans T1⟩
  refine ⟨fun t => β (S + (T - S) * t), hc.comp (by fun_prop) hsub, fun x hx y hy e => ?_, ?_, by simpa using eS, by simpa using eT, fun t ht => ⟨?_, ?_⟩⟩
  · have := hi (hsub x hx) (hsub y hy) e
    exact mul_left_cancel₀ (sub_pos.2 hST).ne' (by linarith)
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, hsub t ht, rfl⟩
  · by_contra h
    have h2 : S + (T - S) * t ≤ S := hSm ⟨⟨(hsub t (Ioo_subset_Icc_self ht)).1, (hm t (Ioo_subset_Icc_self ht)).2⟩, not_lt.1 h⟩
    nlinarith [ht.1]
  · by_contra h
    have h2 : T ≤ S + (T - S) * t := hTm ⟨hsub t (Ioo_subset_Icc_self ht), not_lt.1 h⟩
    nlinarith [ht.2]

/-- **Paths in the preimage of `D` give a chord in it.** -/
theorem curve_of_thr {W : Set Sph} (hW : IsOpen W) (h0 : pt 0 ∈ W) (h1 : pole ∈ W) (hT : Thr {z : ℂ | 0 < z.im ∧ pt z ∈ W}) :
    ∃ e : Curve, Middle e ∧ e.trace ⊆ W := by
  have hWo : IsOpen (pt ⁻¹' W) := hW.preimage OnePoint.continuous_coe
  obtain ⟨r₀, r1, b0⟩ := Metric.isOpen_iff.1 hWo 0 h0
  obtain ⟨N, N0, b1⟩ := N15_3Acc.far_of_nhds_pole (hW.mem_nhds h1)
  set r₂ := max N r₀
  have hr₂ : 0 < r₂ := lt_max_of_lt_right r1
  obtain ⟨z₁, z₂, a1, a2, hj⟩ := hT (r₀ / 2) (half_pos r1) (r₂ + 1)
  have hO : IsOpen {z : ℂ | 0 < z.im ∧ pt z ∈ W} := (isOpen_lt continuous_const Complex.continuous_im).inter hWo
  let γ := hj.somePath
  have hsub : range γ ⊆ {z : ℂ | 0 < z.im ∧ pt z ∈ W} := by rintro _ ⟨s, rfl⟩; exact hj.somePath_mem s
  have hC := (isPreconnected_range γ.continuous).subset_connectedComponentIn (show z₁ ∈ range γ from ⟨0, γ.source⟩) hsub
  obtain ⟨A, hA, hJ⟩ := arc_join (hO.connectedComponentIn (x := z₁)) isPreconnected_connectedComponentIn (hC ⟨0, γ.source⟩) (hC ⟨1, γ.target⟩)
  have hrr : r₀ / 2 < r₂ + 1 := by linarith [le_max_right N r₀]
  rcases hJ with ⟨e, -⟩ | ⟨β, c1, c2, c3, c4, c5⟩
  · rw [e] at a1; linarith
  obtain ⟨g, d1, d2, d3, d4, d5, d6⟩ := cut_arc c1 c2 (r := r₀ / 2) (R := r₂ + 1) (by rw [c3]; exact a1) hrr (by rw [c4]; exact a2)
  have hgO : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g t).im ∧ pt (g t) ∈ W := fun t ht =>
    connectedComponentIn_subset {z : ℂ | 0 < z.im ∧ pt z ∈ W} z₁ (hA (c5 ▸ d3 ⟨t, ht, rfl⟩))
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, i0⟩ (Complex.continuous_im.comp_continuousOn d1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn d1
  obtain ⟨η, hη, b2⟩ := (isCompact_Icc.image_of_continuousOn d1).exists_thickening_subset_open hWo
    (by rintro _ ⟨t, ht, rfl⟩; exact (hgO t ht).2)
  obtain ⟨δ, hδ, key⟩ := N14_1FinTrcRom.trail (C := M) (η := min η (r₀ / 2)) (hgO t₀ ht₀).1 (lt_min hη (half_pos r1)) (lt_add_one r₂) hr₂
  obtain ⟨e, a, e1, e2, e3⟩ := key id (fun _ => W) g d1 d2 (fun t ht => ⟨hmin ht, hM t ht⟩) d5 (by rw [d4]; exact d6)
    (fun w _ hw => b0 (mem_ball_zero_iff.2 (by rw [d4] at hw; linarith [min_le_right η (r₀ / 2)])))
    (fun t ht w _ hw => b2 (mem_thickening_iff.2 ⟨g t, ⟨t, ht, rfl⟩, by rw [dist_eq_norm]; exact hw.trans_le (min_le_left _ _)⟩))
    ⟨h1, fun w _ hw => b1 w ((le_max_left _ _).trans_lt hw)⟩
  refine ⟨e, e1, ?_⟩
  have hh : e.trace ⊆ closure half := e1.1.2.2
  have hin : ∀ i, i < 3 → ∀ t ∈ Icc (a i) (a (i + 1)), t ∈ Icc (0 : ℝ) 1 → e.run t ∈ W := fun i hi t ht ht' => by
    have h3 : e.run t ∈ (e.part (a i) (a (i + 1))).trace := by
      rw [N11_2FinSta.div_trace e2 e hi]; exact ⟨t, ht, rfl⟩
    refine e3 i hi _ h3 ⟨?_, hh ⟨t, ht', rfl⟩⟩
    show sdist (e.run t) (e.run t) < δ
    rw [CurveBorel.sdist_self]; exact hδ
  rintro _ ⟨t, ht, rfl⟩
  have a0 : a 0 = 0 := e2.1
  have a3 : a 3 = 1 := e2.2.1
  rcases le_total t (a 1) with h2 | h2
  · exact hin 0 (by norm_num) t ⟨a0 ▸ ht.1, h2⟩ ht
  · rcases le_total t (a 2) with h3 | h3
    · exact hin 1 (by norm_num) t ⟨h2, h3⟩ ht
    · exact hin 2 (by norm_num) t ⟨h3, by rw [a3]; exact ht.2⟩ ht

/-- **A good chord gives good paths in the open half-plane**: it is moved up a little. -/
theorem thr_of_way {W : Set Sph} (hW : IsOpen W) {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0) (h1 : c.finish = pole) (hcW : c.trace ⊆ W) :
    Thr {z : ℂ | 0 < z.im ∧ pt z ∈ W} := by
  intro r hr N
  have hWo : IsOpen (pt ⁻¹' W) := hW.preimage OnePoint.continuous_coe
  have hrun := N17_2Window.continuous_run c
  have h0 : c.run 0 = pt 0 := h0
  have h1 : c.run 1 = pole := h1
  have cT : IsCompact (Icc (0 : ℝ) 1 ∩ c.run ⁻¹' {pole}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hrun)
  obtain ⟨T, ⟨⟨T0, T1⟩, hT⟩, hTm⟩ := cT.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hT : c.run T = pole := hT
  have hTpos : 0 < T := lt_of_le_of_ne T0 fun h => by rw [← h, h0] at hT; exact OnePoint.coe_ne_infty _ hT
  have hnb : ∀ᶠ s in 𝓝[<] T, c.run s ∈ insert pole (pt '' (closedBall (0 : ℂ) (N + 1))ᶜ) := by
    refine (hrun.continuousAt (x := T)).continuousWithinAt.eventually ?_
    rw [hT]; exact N15_3Acc.nhds_pole_of _
  obtain ⟨S, hS, hS0, hST⟩ := (hnb.and (Ioo_mem_nhdsLT hTpos)).exists
  have hne : ∀ s ∈ Icc (0 : ℝ) S, c.run s ≠ pole := fun s hs h => by
    have : T ≤ s := hTm ⟨⟨hs.1, by linarith [hs.2]⟩, h⟩
    linarith [hs.2]
  have hval : ∀ s ∈ Icc (0 : ℝ) S, pt (value (c.run s)) = c.run s := fun s hs => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hne s hs)
    rw [← hz]; rfl
  have hg : ContinuousOn (fun s => value (c.run s)) (Icc 0 S) := fun s hs =>
    ((N4_5.continuousAt_value (hne s hs)).comp hrun.continuousAt).continuousWithinAt
  have hmem : ∀ s ∈ Icc (0 : ℝ) S, c.run s ∈ c.trace := fun s hs => ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
  obtain ⟨η, hη, b⟩ := (isCompact_Icc.image_of_continuousOn hg).exists_thickening_subset_open hWo
    (by rintro _ ⟨s, hs, rfl⟩; show pt _ ∈ W; rw [hval s hs]; exact hcW (hmem s hs))
  obtain ⟨ε, e0, e1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < min η (min r 1) := exists_between (lt_min hη (lt_min hr one_pos))
  have e2 : ε < η := e1.trans_le (min_le_left _ _)
  have e3 : ε < r := e1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε < 1 := e1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnε : ‖(ε : ℂ) * Complex.I‖ = ε := by simp [abs_of_pos e0]
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, S * u ∈ Icc (0 : ℝ) S := fun u hu => ⟨mul_nonneg hS0.le hu.1, by nlinarith [hu.2]⟩
  have hv0 : value (c.run 0) = 0 := by rw [h0]; rfl
  refine ⟨(ε : ℂ) * Complex.I, value (c.run S) + (ε : ℂ) * Complex.I, by rw [hnε]; exact e3, ?_,
    JoinedIn.ofLine (f := fun u => value (c.run (S * u)) + (ε : ℂ) * Complex.I) ((hg.comp (by fun_prop) hm).add continuousOn_const)
      (by simp [hv0]) (by simp) ?_⟩
  · rcases hS with h | ⟨z, hz, e⟩
    · exact absurd h (hne S ⟨hS0.le, le_rfl⟩)
    · rw [← e]
      have hz : N + 1 < ‖z‖ := by simpa using hz
      have h3 := norm_sub_norm_le z (-((ε : ℂ) * Complex.I))
      rw [norm_neg, hnε, sub_neg_eq_add] at h3
      show N < ‖z + (ε : ℂ) * Complex.I‖
      linarith
  · rintro _ ⟨u, hu, rfl⟩
    have h2 := hval _ (hm u hu)
    have h3 : 0 ≤ (value (c.run (S * u))).im := N6_3Fin.closure_half_coe (by rw [h2]; exact hc (hmem _ (hm u hu)))
    refine ⟨?_, b (mem_thickening_iff.2 ⟨_, ⟨_, hm u hu, rfl⟩, ?_⟩)⟩
    · show 0 < (value (c.run (S * u)) + (ε : ℂ) * Complex.I).im
      simp; linarith
    · rw [dist_eq_norm, add_sub_cancel_left, hnε]; exact e2

variable {k : ℝ} {d : ChordData}

/-- **A random chord is in the set with positive probability.** -/
theorem pos_of_curve (hk : ordinary k) (hd : d.good) (hl : d.w.legal) {D : Set Sph} (hD : IsOpen D) (h0 : d.f (pt 0) ∈ D) (h1 : d.f pole ∈ D)
    (hT : Thr {z : ℂ | 0 < z.im ∧ d.f (pt z) ∈ D}) {S : Set Curve} (hin : ∀ u : Curve, u.start = d.launch → u.trace ⊆ D → u ∈ S) :
    d.law k S ≠ 0 := by
  intro hn
  obtain ⟨W, hW, e⟩ := continuousOn_iff'.1 hd.2.1.2 D hD
  have hiff : ∀ p ∈ closure half, p ∈ W ↔ d.f p ∈ D := fun p hp =>
    ⟨fun h => (show p ∈ d.f ⁻¹' D ∩ closure half by rw [e]; exact ⟨h, hp⟩).1, fun h => (show p ∈ W ∩ closure half by rw [← e]; exact ⟨h, hp⟩).1⟩
  obtain ⟨c₀, m, hc₀⟩ := curve_of_thr hW ((hiff _ (N14_1FinTrcFwd.closed_pt (z := 0) le_rfl)).2 h0) ((hiff _ N4_5.pole_mem_closure_half).2 h1) (by
    refine fun r hr N => ?_
    obtain ⟨z₁, z₂, a1, a2, a3⟩ := hT r hr N
    exact ⟨z₁, z₂, a1, a2, a3.mono fun z hz => ⟨hz.1, (hiff _ (N14_1FinTrcFwd.closed_pt hz.1.le)).2 hz.2⟩⟩)
  let T : Tube := ⟨1, fun _ => W⟩
  have hTf : ∀ c : Curve, T.follows c ↔ c.trace ⊆ W := fun c => by
    constructor
    · rintro ⟨a, ha, h⟩
      have h2 := h 0 one_pos
      rw [N11_2FinSta.div_trace ha c one_pos, ha.1, show a (0 + 1) = 1 from ha.2.1] at h2
      exact h2
    · intro h
      have ha : T.division fun i => (i : ℝ) := ⟨by simp, by simp [T], fun i _ => by simp⟩
      refine ⟨_, ha, fun i hi => ?_⟩
      rw [N11_2FinSta.div_trace ha c hi]
      have : i = 0 := Nat.lt_one_iff.1 hi
      subst this
      have e0 : c.run '' Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) = c.trace := by
        rw [show ((0 : ℕ) : ℝ) = 0 by norm_num, show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num]; rfl
      exact e0.trans_subset h
  obtain ⟨ε, hε, h2⟩ := N11_2FinSta.follows_open (T := T) ⟨one_pos, fun _ _ => hW⟩ ((hTf c₀).2 hc₀)
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hd.2.1.2 (ae_trace_half hk hd.1)
  have h3 : ∀ᵐ c ∂chordal k d.w, c.map d.f ∉ S := ae_of_ae_map hfm (measure_eq_zero_iff_ae_notMem.1 hn)
  have h4 : ∀ᵐ c ∂chordal k d.w, (c.map d.f).start = d.launch ∧ (c.map d.f).finish = d.goal := ae_of_ae_map hfm (ae_ends hk hd hl)
  refine N14_1FinOvl.supp_all k d.w hk hl c₀ m ε hε (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h3, h4, ae_trace_half hk hd.1] with c c1 c2 c3 c4
  refine c1 (hin _ c2.1 ?_)
  rw [N62_6Fin.trace_map' (hd.2.1.2.mono c3)]
  rintro _ ⟨p, hp, rfl⟩
  exact (hiff p (c3 hp)).1 ((hTf c).1 (h2 c c4) hp)

end IGBlueprint.Lib.N14_1FinTrcPos
