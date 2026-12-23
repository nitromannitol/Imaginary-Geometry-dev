import IGBlueprint.Lib.N11_1WidRNearHts
import IGBlueprint.Lib.N11_1WidRBank
import IGBlueprint.Lib.N11_1WidCapLaw
import IGBlueprint.Lib.N51_3FinSep
import IGBlueprint.Lib.N7_3FinTrav

/-! # Node 11.4, `PairStep`: the order of the two rails of a gate

`rail_order`: the common part contains the start and the gate before the wall. So, in the coordinate `-1/x`, the lower end of the wall comes before the
upper one (`N51_3Fin.crossing`). Hence the value of the lift at the upper rail depends only on the sides of the two rails (`lift_top`). -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk
  Rails.rec Rails.recOn Rails.top ball_cell' ball_sub ball_wide be_lim be_rail bot_tall box_tall
  box_wide conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex lft_harm log_E
  lowBox low_tall mn_harm mn_rail neg_E q_box q_low rail_ne rail_ne_q real_box reg_bot reg_top
  rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem tall top_path top_tall turn turn_box turn_diff
  turn_im turn_re turn_tall turn_turn turned_lim up_mem v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open LQGMetric
open IGBlueprint.Lib.N25_2 (measurable_fld_iff measurable_eval regular_apply restrictField_eq equivalent_map equivalent_trans gff_gffLaw isProbabilityMeasure_gffLaw measurable_restrictField)

open IGBlueprint.Lib.N11_1FinCap hiding Dic Ga Vs cht nc_ne slab_H toH reads_row gs_up
open IGBlueprint.Lib.Wid.N11_1FinCap
open InteractingSLE.GFF

open IGBlueprint.Lib.Wid.N11_1Rep (core_half core_cont core_closure core_zero)
open IGBlueprint.Lib.Wid.N11_1RepNear (rail_pt rail_tall rail_nb gate_cont)

namespace IGBlueprint.Lib.Wid.N11_4Spr

variable [Tall]

open IGBlueprint

variable {n : ℕ} {A : Bool → Partition n} {N : ℕ} {B δ k : ℝ}

variable {P P' : Partition n}

/-- The coordinate of a boundary point seen from the closing. -/
theorem realPt_bd {x : ℝ} (hx : x ≠ 0) : realPt x = N51_3Fin.bd (-x⁻¹) := by
  unfold N51_3Fin.bd
  rw [DefectA03.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hx)), inv_neg, neg_neg, inv_inv]

/-- The way from zero to `r` through the upper half-plane. -/
def way (r : ℝ) : Set ℂ := segment ℝ 0 Complex.I ∪ segment ℝ Complex.I (r : ℂ)

theorem way_compact (r : ℝ) : IsCompact (way r) := by
  have h : ∀ a b : ℂ, IsCompact (segment ℝ a b) := fun a b => by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact (h _ _).union (h _ _)

theorem way_conn (r : ℝ) : IsPreconnected (way r) :=
  IsPreconnected.union Complex.I (right_mem_segment _ _ _) (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected
    (convex_segment _ _).isPreconnected

theorem way_cases {r : ℝ} {z : ℂ} (hz : z ∈ way r) : z = 0 ∨ z = r ∨ 0 < z.im := by
  rcases hz with hz | hz
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    rcases eq_or_lt_of_le hb with h | h
    · left; rw [← h]; simp
    · right; right; simpa using h
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    rcases eq_or_lt_of_le ha with h | h
    · right; left
      obtain rfl : b = 1 := by linarith
      rw [← h]; simp
    · right; right; simpa using h

theorem half_im {z : ℂ} (h : 0 < z.im) : pt z ∈ half := mem_image_of_mem _ h

theorem way_cl {r : ℝ} {z : ℂ} (hz : z ∈ way r) : pt z ∈ closure half := by
  rcases way_cases hz with rfl | rfl | h
  · have := N9_8.realPt_mem_closure_half 0
    simpa [realPt] using this
  · exact N9_8.realPt_mem_closure_half r
  · exact subset_closure (half_im h)

theorem common_sub (h : P.valid N B δ) {u : Sph} (hu : u ∈ half) : P.core u ∈ half \ P.wall := by
  obtain ⟨z, -, e⟩ := h.2.2.2.2.2.1
  have h1 : P.core u ∈ P.common := mem_image_of_mem _ hu
  rw [e] at h1
  exact connectedComponentIn_subset _ _ h1

/-- A rail point before the wall is the value of `core` at a boundary point. -/
theorem rail_core (h : P.valid N B δ) (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (-4) (0 : ℝ)) :
    ∃ u ∈ closure half, P.core u = P.gate i (t : ℂ) := by
  have htJ : t ∈ J := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hK : IsClosed (P.core '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn (core_cont h)).isClosed
  have h1 : P.gate i (t : ℂ) ∈ P.core '' closure half := by
    have h2 : Tendsto (fun y : ℝ => (⟨t, y⟩ : ℂ)) (𝓝[>] 0) (𝓝[box J 0 Hh] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by
          have : (fun y : ℝ => (⟨t, y⟩ : ℂ)) = fun y : ℝ => (t : ℂ) + y * Complex.I := by
            funext y; apply Complex.ext <;> simp
          rw [this]; fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have e : (⟨t, 0⟩ : ℂ) = (t : ℂ) := rfl
        rwa [e] at this
      · filter_upwards [Ioo_mem_nhdsGT Hh_pos] with y hy using ⟨htJ, hy.1, hy.2⟩
    have h3 := (gate_cont h i (bot_tall htJ)).tendsto.comp h2
    refine hK.mem_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsGT Hh_pos] with y hy
    have h4 : (⟨t, y⟩ : ℂ) ∈ rect := rect_eq ▸ (show (⟨t, y⟩ : ℂ) ∈ box J 0 Hh from ⟨htJ, hy.1, hy.2⟩)
    exact image_mono subset_closure (((h.2.2.2.2.2.2 i _ h4).2 ht.2 : _ ∈ P.common))
  exact h1

theorem gp_ne (h : P.valid N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh) : (gp P i p).re ≠ 0 := by
  obtain ⟨s, a, -, -⟩ := rail_pt h i h1 h2
  intro e
  have a : (0 : ℝ) < s.sign * (gp P i p).re := a
  rw [e, mul_zero] at a
  exact lt_irrefl _ a

theorem gate_bd (h : P.valid N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh) :
    P.gate i p = N51_3Fin.bd (-(gp P i p).re⁻¹) := by
  obtain ⟨s, -, a, -⟩ := rail_pt h i h1 h2
  rw [a, realPt_bd (gp_ne h i h1 h2)]

theorem zero_J : (0 : ℝ) ∈ J := box_J_ne

/-- The transverse segment without its ends. -/
theorem mid_conn (h : P.valid N B δ) (i : Fin n) : ∃ W ⊆ half ∩ P.wall, IsPreconnected W ∧
    P.gate i 0 ∈ closure W ∧ P.gate i iH ∈ closure W := by
  set c : ℝ → ℂ := fun y => (y : ℂ) * Complex.I with hc
  have hcc : Continuous c := by fun_prop
  have hg : ContinuousOn (P.gate i) tall := withRails_eq ▸ (h.2.2.1 i).1
  have hct : ∀ y ∈ Icc 0 Hh, c y ∈ tall := fun y hy => ⟨by simpa [hc] using zero_J, by simpa [hc] using hy⟩
  have hgc : ContinuousOn (P.gate i ∘ c) (Icc 0 Hh) := hg.comp hcc.continuousOn hct
  have hcl : ∀ y ∈ Icc 0 Hh, P.gate i (c y) ∈ closure ((P.gate i ∘ c) '' Ioo 0 Hh) := fun y hy => by
    have h1 : y ∈ closure (Ioo 0 Hh) := by rw [closure_Ioo Hh_ne.symm]; exact hy
    exact ((hgc y hy).mono Ioo_subset_Icc_self).mem_closure_image h1
  refine ⟨(P.gate i ∘ c) '' Ioo 0 Hh, ?_, isPreconnected_Ioo.image _ (hgc.mono Ioo_subset_Icc_self), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : c y ∈ box J 0 Hh := ⟨by simpa [hc] using zero_J, by simpa [hc] using hy.1, by simpa [hc] using hy.2⟩
    refine ⟨(h.2.2.1 i).2.2.1 (rect_eq ▸ h1), mem_iUnion.2 ⟨i, c y, ⟨withRails_eq ▸ box_tall h1, by simp [hc]⟩, rfl⟩⟩
  · simpa [hc] using hcl 0 (left_mem_Icc.2 Hh_nonneg)
  · have := hcl Hh (right_mem_Icc.2 Hh_nonneg)
    have e : c Hh = iH := by apply Complex.ext <;> simp [hc]
    rwa [e] at this

/-- **The order of the two rails.** Seen from the closing, the lower end of the wall comes before the upper one. -/
theorem rail_order (h : P.valid N B δ) (i : Fin n) : -(gp P i 0).re⁻¹ < -(gp P i iH).re⁻¹ := by
  have h0J : (0 : ℂ).re ∈ J := by simpa using zero_J
  have h1J : (iH : ℂ).re ∈ J := by simpa using zero_J
  have r0 : (0 : ℂ).im = 0 ∨ (0 : ℂ).im = Hh := Or.inl rfl
  have r1 : (iH : ℂ).im = 0 ∨ (iH : ℂ).im = Hh := Or.inr (by simp)
  have hR := gp_rail h i
  have hinj := (h.2.2.1 i).2.1
  rw [withRails_eq] at hinj
  by_contra hcon
  have hne : -(gp P i iH).re⁻¹ ≠ -(gp P i 0).re⁻¹ := fun e => by
    have h1 : P.gate i iH = P.gate i 0 := by rw [gate_bd h i h1J r1, gate_bd h i h0J r0, e]
    have h2 := congrArg Complex.im (hinj (rail_tall h1J r1) (rail_tall h0J r0) h1)
    simp at h2
  have hlt := lt_of_le_of_ne (not_lt.1 hcon) hne
  -- points of the lower rail before the wall
  set w : ℝ → ℝ := fun t => -(gp P i (t : ℂ)).re⁻¹ with hw
  have tr : ∀ {t : ℝ}, ((t : ℂ)).im = 0 ∨ ((t : ℂ)).im = Hh := Or.inl (Complex.ofReal_im _)
  have hwc : ContinuousAt w 0 := by
    have hJn : J ∈ 𝓝 (0 : ℝ) := isOpen_J.mem_nhds zero_J
    have h1 : ContinuousAt (fun t : ℝ => (gp P i (t : ℂ)).re) 0 := by
      refine ContinuousOn.continuousAt (s := J) ?_ hJn
      exact Complex.continuous_re.comp_continuousOn (hR.cont.comp Complex.continuous_ofReal.continuousOn fun t ht => bot_tall ht)
    refine (h1.inv₀ ?_).neg
    simpa using gp_ne h i h0J r0
  have ev1 : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), -(gp P i iH).re⁻¹ < w t := by
    refine (hwc.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simpa [hw] using hlt
  have ev2 : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), 0 < (gp P i (t : ℂ)).re * (gp P i 0).re := by
    have h1 : ContinuousAt (fun t : ℝ => (gp P i (t : ℂ)).re * (gp P i 0).re) 0 := by
      refine ContinuousAt.mul (ContinuousOn.continuousAt (s := J) ?_ (isOpen_J.mem_nhds zero_J)) continuousAt_const
      exact Complex.continuous_re.comp_continuousOn (hR.cont.comp Complex.continuous_ofReal.continuousOn fun t ht => bot_tall ht)
    refine (h1.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simpa using mul_self_pos.2 (gp_ne h i h0J r0)
  have ev3 : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), P.gate i (t : ℂ) ≠ P.core pole := by
    by_cases hex : ∃ t₀ ∈ Ioo (-4) (0 : ℝ), P.gate i (t₀ : ℂ) = P.core pole
    · obtain ⟨t₀, ht₀, e₀⟩ := hex
      filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht e
      have h1 := hinj (bot_tall ⟨ht₀.1.trans ht.1, ht.2.trans (by norm_num)⟩) (bot_tall ⟨ht₀.1, ht₀.2.trans (by norm_num)⟩) (e.trans e₀.symm)
      exact ht.1.ne' (by exact_mod_cast h1)
    · push Not at hex
      filter_upwards [Ioo_mem_nhdsLT (show (-4 : ℝ) < 0 by norm_num)] with t ht using hex t ht
  obtain ⟨t, a1, a2, a3, ht⟩ := (ev1.and (ev2.and (ev3.and (Ioo_mem_nhdsLT (show (-4 : ℝ) < 0 by norm_num))))).exists
  have htJ : t ∈ J := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have htJ' : ((t : ℂ)).re ∈ J := by simpa using htJ
  have a4 : w t < -(gp P i 0).re⁻¹ := by
    have h1 := hR.mono htJ zero_J ht.2
    rw [Complex.ofReal_zero] at h1
    refine neg_lt_neg ?_
    rcases lt_or_gt_of_ne (gp_ne h i h0J r0) with h2 | h2
    · exact (inv_lt_inv_of_neg h2 (h1.trans h2)).2 h1
    · have h3 : 0 < (gp P i (t : ℂ)).re := (pos_iff_pos_of_mul_pos a2).2 h2
      exact (inv_lt_inv₀ h2 h3).2 h1
  -- the end of the way in the coordinate of `core`
  obtain ⟨u, hu, eu⟩ := rail_core h i ht
  have hgt := gate_bd h i htJ' tr
  have hnhalf : ∀ x : ℝ, N51_3Fin.bd x ∉ half := fun x hx => by
    have h1 := N51_3Fin.bd_mem x
    rw [N17_2Far.isOpen_half.frontier_eq] at h1
    exact h1.2 hx
  have hun : u ∉ half := fun hc => hnhalf _ (by rw [← hgt, ← eu]; exact core_half h hc)
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = pt (r : ℂ) := by
    rcases N17_2Far.frontier_half_cases (by rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨hu, hun⟩) with rfl | h1
    · exact absurd eu.symm a3
    · exact h1
  have hcw : ContinuousOn (fun z : ℂ => P.core (pt z)) (way r) :=
    (core_cont h).comp OnePoint.continuous_coe.continuousOn fun z hz => way_cl hz
  obtain ⟨W, hW1, hW2, hW3, hW4⟩ := mid_conn h i
  have hB : ∀ q ∈ (fun z : ℂ => P.core (pt z)) '' way r, q = pt 0 ∨ q = P.gate i (t : ℂ) ∨ q ∈ half \ P.wall := by
    rintro _ ⟨z, hz, rfl⟩
    rcases way_cases hz with rfl | rfl | h1
    · exact Or.inl (core_zero h)
    · exact Or.inr (Or.inl eu)
    · exact Or.inr (Or.inr (common_sub h (half_im h1)))
  have h0half : pt 0 ∉ half := by simpa [realPt] using N7_3Fin.realPt_not_half 0
  have hoff : ∀ p : ℂ, p.re = 0 → (p.im = 0 ∨ p.im = Hh) → P.gate i p ∉ (fun z : ℂ => P.core (pt z)) '' way r := fun p hp hr hc => by
    have hpJ : p.re ∈ J := by rw [hp]; exact zero_J
    have hb := gate_bd h i hpJ hr
    rcases hB _ hc with h1 | h1 | h1
    · exact N51_3Fin.bd_ne _ (hb ▸ h1)
    · have h2 := congrArg Complex.re (hinj (rail_tall hpJ hr) (bot_tall htJ) h1)
      rw [hp, Complex.ofReal_re] at h2
      exact ht.2.ne' h2
    · exact hnhalf _ (hb ▸ h1.1)
  refine N51_3Fin.crossing (B := (fun z : ℂ => P.core (pt z)) '' way r) (W := W) (a := -(gp P i iH).re⁻¹) (x := w t) (b := -(gp P i 0).re⁻¹)
    ((way_compact r).image_of_continuousOn hcw).isClosed ((way_conn r).image _ hcw) ?_ a1 a4 ⟨0, Or.inl (left_mem_segment _ _ _), core_zero h⟩
    ⟨r, Or.inr (right_mem_segment _ _ _), eu.trans hgt⟩ ?_ ?_ hW2 ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact core_closure h (way_cl hz)
  · rw [← gate_bd h i h1J r1]; exact hoff _ (by simp) r1
  · rw [← gate_bd h i h0J r0]; exact hoff _ (by simp) r0
  · intro q hq
    refine ⟨(hW1 hq).1, fun hc => ?_⟩
    rcases hB q hc with rfl | h1 | h1
    · exact h0half (hW1 hq).1
    · exact hnhalf _ (hgt ▸ h1 ▸ (hW1 hq).1)
    · exact h1.2 (hW1 hq).2
  · rw [← gate_bd h i h1J r1]; exact hW4
  · rw [← gate_bd h i h0J r0]; exact hW3

/-- The order in the half-plane depends on the sides only. -/
theorem top_iff (h : P.valid N B δ) (i : Fin n) : (gp P i iH).re < (gp P i 0).re ↔ 0 < (gp P i 0).re ∧ (gp P i iH).re < 0 := by
  have ho := rail_order h i
  have n0 := gp_ne h i (p := 0) (by simpa using zero_J) (Or.inl rfl)
  have n1 := gp_ne h i (p := iH) (by simpa using zero_J) (Or.inr (by simp))
  rw [neg_lt_neg_iff] at ho
  refine ⟨fun hlt => ?_, fun hh => hh.2.trans hh.1⟩
  rcases lt_or_gt_of_ne n0 with h0 | h0
  · exact absurd ((inv_lt_inv_of_neg (hlt.trans h0) h0).1 ho) (not_lt.2 hlt.le)
  · refine ⟨h0, ?_⟩
    rcases lt_or_gt_of_ne n1 with h1 | h1
    · exact h1
    · exact absurd ((inv_lt_inv₀ h1 h0).1 ho) (not_lt.2 hlt.le)

/-- The same readings lie at the same side. -/
theorem same_side (h : P.valid N B δ) (h' : P'.valid N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh)
    (hs : P.d.sameReading P'.d (P.gate i p) (P'.gate i p)) : 0 < (gp P i p).re ↔ 0 < (gp P' i p).re := by
  obtain ⟨s, a1, a2, a3⟩ := rail_pt h i h1 h2
  obtain ⟨s', a1', a2', a3'⟩ := rail_pt h' i h1 h2
  rw [a2, a2'] at hs
  have hinj : ∀ {x y : ℝ}, realPt x = realPt y → x = y := fun e => by
    have := pt_inj (show pt _ = pt _ from e); exact_mod_cast this
  rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨t, x, hx, y, hy, e1, e2, e3⟩
  · exact absurd hs (OnePoint.coe_ne_infty _)
  · exact absurd (hinj (hs.trans (by simp [realPt]))) (gp_ne h i h1 h2)
  · rw [hinj e1, hinj e2]
    have hx : 0 < t.sign * x := hx
    have hy : 0 < t.sign * y := hy
    cases t <;> simp only [Side.sign] at hx hy <;> constructor <;> intro _ <;> linarith

/-- **The lifts at the upper rail agree.** -/
theorem lift_top (h : P.valid N B δ) (h' : P'.valid N B δ) (i : Fin n)
    (hs : ∀ z ∈ withRails \ rect, P.d.sameReading P'.d (P.gate i z) (P'.gate i z)) {τ τ' : ℝ}
    (hτ : ∀ p : ℂ, p.re ∈ J → p.im = Hh → Tendsto (lf P i) (𝓝[box J 0 Hh] p) (𝓝 τ))
    (hτ' : ∀ p : ℂ, p.re ∈ J → p.im = Hh → Tendsto (lf P' i) (𝓝[box J 0 Hh] p) (𝓝 τ')) : τ = τ' := by
  have h0J : (0 : ℂ).re ∈ J := by simpa using zero_J
  have h1J : (iH : ℂ).re ∈ J := by simpa using zero_J
  have r0 : (0 : ℂ).im = 0 ∨ (0 : ℂ).im = Hh := Or.inl rfl
  have r1 : (iH : ℂ).im = 0 ∨ (iH : ℂ).im = Hh := Or.inr (by simp)
  have hrd : ∀ {p : ℂ}, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → p ∈ withRails \ rect := fun {p} h1 h2 => by
    refine ⟨withRails_eq ▸ rail_tall h1 h2, fun hr => ?_⟩
    have h3 : 0 < p.im ∧ p.im < Hh := hr.2
    rcases h2 with h2 | h2 <;> rw [h2] at h3
    · exact lt_irrefl _ h3.1
    · exact lt_irrefl _ h3.2
  have hnb := rail_nb (rail_tall h1J r1)
  have val : ∀ {Q : Partition n} {σ : ℝ}, Q.valid N B δ → (∀ p : ℂ, p.re ∈ J → p.im = Hh → Tendsto (lf Q i) (𝓝[box J 0 Hh] p) (𝓝 σ)) →
      σ = if (gp Q i iH).re < (gp Q i 0).re then Real.pi else -Real.pi := fun {Q σ} hQ hσ => by
    have h1 := Lft.top (gp_rail hQ i) (lf_spec hQ i) zero_J zero_J
    rw [Complex.ofReal_zero, zero_add] at h1
    exact tendsto_nhds_unique (hσ iH h1J (by simp)) h1
  rw [val h hτ, val h' hτ']
  have s0 := same_side h h' i h0J r0 (hs _ (hrd h0J r0))
  have s1 := same_side h h' i h1J r1 (hs _ (hrd h1J r1))
  have hneg : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → (0 < x ↔ 0 < y) → (x < 0 ↔ y < 0) := fun {x y} hx hy e => by
    constructor <;> intro h1 <;> by_contra h2
    · exact absurd (e.2 (lt_of_le_of_ne (not_lt.1 h2) hy.symm)) (not_lt.2 h1.le)
    · exact absurd (e.1 (lt_of_le_of_ne (not_lt.1 h2) hx.symm)) (not_lt.2 h1.le)
  have key : (gp P i iH).re < (gp P i 0).re ↔ (gp P' i iH).re < (gp P' i 0).re := by
    rw [top_iff h i, top_iff h' i, s0, hneg (gp_ne h i h1J r1) (gp_ne h' i h1J r1) s1]
  simp only [key]

end IGBlueprint.Lib.Wid.N11_4Spr
