import IGBlueprint.Lib.N72_0FinWlc
import IGBlueprint.Lib.N72_3FinRooRay

/-!
# Node 72.0: the plane ray has a lift between two walls, for every `K > 4`

`cap_low`: below eight the part of the band far on the left is in small lenses. `sl_ae`: almost every field gives `Sl` for its lifted ray and its two walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Wls

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl wa wc)
open IGBlueprint.Lib.N72_3Fin.Roo (Hc Ec An)
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N29_5Fin (lineArc pk)
open InteractingSLE.WangWu (jordanIn)

variable {a c : Passage} {K : ℝ} {p : Seed}

theorem lo_part {f : ℝ → ℂ} (hf : ProperLine f) (M : ℝ) : ∃ X₀, (∀ x ≤ X₀, (f x).re < M) ∧ ∀ X₁, ∃ m, ∀ x, X₁ ≤ x → m ≤ (f x).re := by
  obtain ⟨X₀, h⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot M))
  refine ⟨X₀, h, fun X₁ => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop 0))
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := X₁) (b := max X₁ N)).bddBelow_image (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨min m 0, fun x hx => ?_⟩
  rcases le_total x (max X₁ N) with h2 | h2
  · exact (min_le_left _ _).trans (hm ⟨x, ⟨hx, h2⟩, rfl⟩)
  · exact (min_le_right _ _).trans (hN x ((le_max_right _ _).trans h2)).le

/-- A bounded open set is on one side of a vertical line if its frontier is. -/
theorem half_of_frontier {D : Set ℂ} (hD : IsCompact (closure D)) {m : ℝ} :
    ((∀ w ∈ closure D \ D, m ≤ w.re) → IsOpen D → ∀ w ∈ D, m ≤ w.re) ∧ ((∀ w ∈ closure D \ D, w.re < m) → IsOpen D → ∀ w ∈ D, w.re < m) := by
  have mv : ∀ {w : ℂ}, IsOpen D → w ∈ D → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ v ∈ D, σ * w.re < σ * v.re := by
    intro w ho hw σ hσ
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho w hw
    refine ⟨w + ((σ * (ε / 2) : ℝ) : ℂ), hb ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]; linarith
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [Complex.add_re, Complex.ofReal_re]
      rcases hσ with rfl | rfl <;> nlinarith
  constructor
  · intro h ho w hw
    obtain ⟨v, hv, hmin⟩ := hD.exists_isMinOn ⟨w, subset_closure hw⟩ Complex.continuous_re.continuousOn
    have h1 : v.re ≤ w.re := hmin (subset_closure hw)
    by_cases hvD : v ∈ D
    · obtain ⟨u, hu, h2⟩ := mv ho hvD (-1) (Or.inr rfl)
      have h3 : v.re ≤ u.re := hmin (subset_closure hu)
      linarith
    · exact (h v ⟨hv, hvD⟩).trans h1
  · intro h ho w hw
    obtain ⟨v, hv, hmax⟩ := hD.exists_isMaxOn ⟨w, subset_closure hw⟩ Complex.continuous_re.continuousOn
    have h1 : w.re ≤ v.re := hmax (subset_closure hw)
    by_cases hvD : v ∈ D
    · obtain ⟨u, hu, h2⟩ := mv ho hvD 1 (Or.inl rfl)
      have h3 : u.re ≤ v.re := hmax (subset_closure hu)
      linarith
    · exact h1.trans_lt (h v ⟨hv, hvD⟩)

/-- **Below eight the left part of the band is in small lenses.** -/
theorem cap_low (S : N48_4Fin.Str a c) (hcon : ∀ b : ℝ, ∃ z ∈ range a.pos ∩ range c.pos, z.re < b)
    (hcpt : ∀ U, IsComp (a.gapRegion c) U → IsCompact (closure U)) (M : ℝ) : ∃ R, ∀ u ∈ Bd a c, u.re < R → u ∈ Wl a c ∨
      ∀ G : Set ℂ, IsPreconnected G → u ∈ G → Disjoint G (Wl a c) → ∀ z ∈ G, z.re < M := by
  obtain ⟨X₀, hX, hXm⟩ := lo_part S.la M
  obtain ⟨Y₀, hY, hYm⟩ := lo_part S.lc M
  obtain ⟨m, hm⟩ := hXm X₀
  obtain ⟨n, hn⟩ := hYm Y₀
  obtain ⟨z₀, ⟨⟨x₀, ex⟩, ⟨y₀, ey⟩⟩, hz₀⟩ := hcon (min m n)
  have hx₀ : x₀ < X₀ := not_le.1 fun h => by have := hm _ h; rw [ex] at this; linarith [min_le_left m n]
  have hy₀ : y₀ < Y₀ := not_le.1 fun h => by have := hn _ h; rw [ey] at this; linarith [min_le_right m n]
  obtain ⟨m', hm'⟩ := hXm x₀
  obtain ⟨n', hn'⟩ := hYm y₀
  refine ⟨min m' n', fun u hu hur => ?_⟩
  by_cases hw : u ∈ Wl a c
  · exact Or.inl hw
  right
  intro G hG huG hd
  have hug : u ∈ a.gapRegion c := by
    constructor
    · by_contra h3; exact hw (Or.inl (N29_5Fin.mem_range_of_notMem S.la h3 hu.1))
    · by_contra h3; exact hw (Or.inr (N29_5Fin.mem_range_of_notMem S.lc hu.2 h3))
  have hgo : IsOpen (a.gapRegion c) := S.la.sides.1.inter S.lc.sides.2.1
  have hGg : G ⊆ a.gapRegion c := by
    refine hG.subset_left_of_subset_union hgo (isClosed_closure (s := a.gapRegion c)).isOpen_compl (Set.disjoint_left.2 fun w hw hw' => hw' (subset_closure hw)) (fun w hw => ?_)
      ⟨u, huG, hug⟩
    by_cases h1 : w ∈ closure (a.gapRegion c)
    · left
      by_contra h2
      have h3 : w ∈ frontier (upSet a.pos ∩ downSet c.pos) := by rw [frontier, (show IsOpen (upSet a.pos ∩ downSet c.pos) from hgo).interior_eq]; exact ⟨h1, h2⟩
      refine Set.disjoint_left.1 hd hw ?_
      rcases frontier_inter_subset _ _ h3 with h4 | h4
      · exact Or.inl ((N48_4Fin.frontier_down S.la).2 ▸ h4.1)
      · exact Or.inr ((N48_4Fin.frontier_down S.lc).1 ▸ h4.2)
    · exact Or.inr h1
  obtain ⟨l, hl, hD⟩ := N40_4Fin.exists_incident S.la S.lc S.h1 S.h2 hug
  have hGD : G ⊆ points l.dom := by rw [hD]; exact hG.subset_connectedComponentIn huG hGg
  have huD := hGD huG
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := S.cof hl
  have hcl := hcpt _ hl.2.1
  -- the frontier is on the two arcs
  have hfr : ∀ w ∈ closure (points l.dom) \ points l.dom, (∃ x, Real.sigmoid x ∈ Icc s₀ s₁ ∧ w = a.pos x) ∨ ∃ y, Real.sigmoid y ∈ Icc t₀ t₁ ∧ w = c.pos y := by
    rintro w ⟨h1, h2⟩
    have h3 : packed w ∈ closure l.room := image_closure_subset_closure_image (OnePoint.continuous_coe.comp N29_5Fin.continuous_pk) ⟨w, h1, rfl⟩
    rw [C.closure_room S, InteractingSLE.WangWu.closure_jordanIn (S.jor C.cell)] at h3
    obtain ⟨v, hv, e⟩ := h3
    obtain rfl : v = pk w := OnePoint.coe_injective e
    have key : ∀ {f : ℝ → ℂ} {s : ℝ}, s ∈ Icc (0:ℝ) 1 → lineArc f s = pk w → ∃ x, Real.sigmoid x = s ∧ w = f x := fun {f s} hs e => by
      have h0 : s ≠ 0 := by rintro rfl; rw [N29_5Fin.lineArc_zero] at e; exact N29_5Fin.neg_one_notMem_Diam (e ▸ N29_5Fin.pk_mem w)
      have h1 : s ≠ 1 := by rintro rfl; rw [N29_5Fin.lineArc_one] at e; exact N29_5Fin.one_notMem_Diam (e ▸ N29_5Fin.pk_mem w)
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
      exact ⟨N29_5Fin.lt s, N48_4Fin.sig_lt hs', N29_5Fin.pk_injective (by rw [← e, N29_5Fin.lineArc_mid hs'])⟩
    rcases hv with h | ⟨s, hs, e'⟩ | ⟨s, hs, e'⟩
    · refine absurd ?_ h2
      have h4 : packed w ∈ l.room := by rw [C.room]; exact ⟨_, h, rfl⟩
      obtain ⟨w', hw', e'⟩ := h4
      rwa [← N55_1Fin.packed_inj e']
    · obtain ⟨x, h4, h5⟩ := key (C.cell.sIcc hs) e'
      exact Or.inl ⟨x, h4 ▸ hs, h5⟩
    · obtain ⟨x, h4, h5⟩ := key (C.cell.tIcc hs) e'
      exact Or.inr ⟨x, h4 ▸ hs, h5⟩
  have e0 : lineArc a.pos (Real.sigmoid x₀) = lineArc c.pos (Real.sigmoid y₀) := by rw [N48_4Fin.arc_sig, N48_4Fin.arc_sig, ex, ey]
  have hxI := Ioo_subset_Icc_self (N48_4Fin.sig_mem x₀)
  have hyI := Ioo_subset_Icc_self (N48_4Fin.sig_mem y₀)
  have hopen : IsOpen (points l.dom) := l.dom.isOpen
  rcases le_or_gt s₁ (Real.sigmoid x₀) with h1 | h1
  · have h2 : t₁ ≤ Real.sigmoid y₀ := not_lt.1 fun h => absurd ((S.lt_iff hxI C.cell.s1I hyI C.cell.t1I e0 C.cell.closing).2 h) (not_lt.2 h1)
    exact fun z hz => (half_of_frontier hcl).2 (fun w hw => by
      rcases hfr w hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact hX x ((Real.sigmoid_le_iff.1 (hx.2.trans h1)).trans hx₀.le)
      · exact hY y ((Real.sigmoid_le_iff.1 (hy.2.trans h2)).trans hy₀.le)) hopen z (hGD hz)
  · have h2 : Real.sigmoid x₀ ≤ s₀ := not_lt.1 fun h => C.cell.free _ ⟨h, h1⟩ _ hyI e0
    have h3 : Real.sigmoid y₀ ≤ t₀ := not_lt.1 fun h => absurd ((S.lt_iff C.cell.s0I hxI C.cell.t0I hyI C.cell.opening e0).2 h) (not_lt.2 h2)
    have h4 := (half_of_frontier hcl (m := min m' n')).1 (fun w hw => by
      rcases hfr w hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact (min_le_left _ _).trans (hm' x (Real.sigmoid_le_iff.1 (h2.trans hx.1)))
      · exact (min_le_right _ _).trans (hn' y (Real.sigmoid_le_iff.1 (h3.trans hy.1)))) hopen u huD
    exact absurd hur (not_lt.2 h4)

/-- Points far up in the half-plane go far to the left. -/
theorem ec_low {d : InwardLift} {w : ℝ → ℝ} (R : Dr d w) (τ : ℝ) (M : ℝ) : ∃ B, ∀ z ∈ Hc, B < z.im → (Ec d w τ z).re < M := by
  have C := N45_1Fin.chart R.drv.1 τ
  have h1 : ContinuousAt (localCoord (d.f τ)) 0 :=
    (C.norm.1.2.2.2.2 0 ⟨0, by simp [D], rfl⟩ (by rw [C.norm.2.1]; exact OnePoint.coe_ne_infty 0)).continuousAt
  have h2 : ∀ᶠ v in 𝓝 (0:ℂ), ‖localCoord (d.f τ) v‖ < Real.exp M := by
    have := h1.norm.tendsto
    rw [C.at_zero, norm_zero] at this
    exact this.eventually (gt_mem_nhds (Real.exp_pos M))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨max 0 (-Real.log ε / (2 * π)), fun z hz hB => ?_⟩
  have hzH : z ∈ H := (le_max_left _ _).trans_lt hB
  have h3 : ‖An (w τ) z‖ < ε := by
    rw [N72_3Fin.Roo.an_norm, ← Real.lt_log_iff_exp_lt hε]
    have hB' := (le_max_right _ _).trans_lt hB
    rw [div_lt_iff₀ Real.two_pi_pos] at hB'; linarith
  have h4 := hball (show dist (An (w τ) z) 0 < ε by rwa [dist_zero_right])
  rw [ey_exp_val R τ ⟨hz, ey_dis R τ hzH⟩] at h4
  exact Real.exp_lt_exp.1 h4

/-- The point of a time of the strip curve. -/
theorem vis_of {d : InwardLift} (hd : d.valid) {u : ℂ} (h : packed u ∈ (N48_4Fin.strip d.L).trace) : ∃ t, d.L t = u := by
  obtain ⟨A, hA, hAm, hAs, hAr⟩ := N56_4Fin.exists_time hd
  obtain ⟨q, hq, e⟩ := h
  have hne : ∀ z : ℂ, z ∉ N29_5Fin.Diam → packed u ≠ pt z := fun z hz h => hz (OnePoint.coe_injective h ▸ N29_5Fin.pk_mem u)
  have hq' : q ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hq.1 fun h => ?_, lt_of_le_of_ne hq.2 fun h => ?_⟩
    · rw [← h, N72_3Fin.Roo.strip_one hd] at e; exact hne 1 N29_5Fin.one_notMem_Diam e.symm
    · rw [h, N72_3Fin.Roo.strip_neg hd] at e; exact hne (-1) N29_5Fin.neg_one_notMem_Diam e.symm
  obtain ⟨t, rfl⟩ := hAs q hq'
  exact ⟨t, N55_1Fin.packed_inj (by rw [← hAr, e])⟩

/-- The packed path of a lift is its strip curve. -/
theorem packed_strip (d : InwardLift) : d.packedPath = N48_4Fin.strip d.L := by
  refine N1_2.ofFun_congr fun t ht => ?_
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [N48_4Fin.stp_zero]; simp
  · rw [N48_4Fin.stp_one]; simp
  · rw [N48_4Fin.stp_mid _ h, ite_eq_right (not_le.2 h.1), ite_eq_left h.2]
    rfl

/-- **For almost every field each lift of the strip path runs between its two walls.** -/
theorem sl_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ d : InwardLift, d.valid → d.packedPath = conicalPath K p x.rep → Sl (wa p x.rep) (wc p x.rep) d := by
  filter_upwards [N55_1Fin.sec_ae hp, N55_1Fin.viewStep K p hp, N72_3Fin.Roo.own_ae hp] with x G ⟨V, _⟩ hO d c2 hs
  rw [packed_strip] at hs
  obtain ⟨T, hT, L, P⟩ := N72_3Fin.Roo.lens_path hp G hO c2 hs
  refine ⟨L.str, fun t => ?_, fun u hu => vis_of c2 ?_, P.bka, P.bkc, ?_⟩
  · obtain ⟨A, hA, hAm, -, hAr⟩ := N56_4Fin.exists_time c2
    by_contra hn
    have h3 := V.off _ hn
    unfold N55_1Fin.Vs Curve.visits at h3
    rw [encard_eq_zero, ← hs] at h3
    exact eq_empty_iff_forall_notMem.1 h3 (A t) ⟨Ioo_subset_Icc_self (hAm t), hAr t⟩
  · have h3 := V.on u hu
    rw [hs]
    obtain ⟨q, hq, e⟩ : ((conicalPath K p x.rep).times (packed u)).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      unfold N55_1Fin.Vs Curve.visits at h3
      rw [h, encard_empty] at h3; exact absurd h3 (by norm_num)
    exact ⟨q, hq, e⟩
  · intro M
    have hwall : ∀ u ∈ Wl (wa p x.rep) (wc p x.rep), packed u ∈ (N48_4Fin.strip d.L).trace := fun u hu => by
      have h3 := V.on u hu
      rw [hs]
      obtain ⟨q, hq, e⟩ : ((conicalPath K p x.rep).times (packed u)).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro h
        unfold N55_1Fin.Vs Curve.visits at h3
        rw [h, encard_empty] at h3; exact absurd h3 (by norm_num)
      exact ⟨q, hq, e⟩
    rcases lt_or_ge K 8 with h | h
    · obtain ⟨g1, g2⟩ := G.two.shape.2.2.2.2.2.2 h
      obtain ⟨R, hR⟩ := cap_low L.str g1.1 g2 M
      exact ⟨R, fun u hu hr => (hR u hu hr).imp_left fun hw => vis_of c2 (hwall u hw)⟩
    · refine ⟨0, fun u hu _ => Or.inl (vis_of c2 ?_)⟩
      have ht := G.two.trace h
      rw [hs, show conicalPath K p x.rep = highStrip K p x.rep from ite_eq_right (not_lt.2 h), ht]
      exact ⟨pk u, N29_5Fin.pk_mem_Adm hu.2 hu.1, rfl⟩

end IGBlueprint.Lib.N72_0Fin.Wls
