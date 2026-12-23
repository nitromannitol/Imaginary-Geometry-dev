import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N16_1FinClock
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N61_1C

/-!
# Node 17.1: the part of the counterflow in a chamber

`piece_eq`: if a driver traverses a component as a relative driver (IG I, Theorem 1.4), the piece of the path in the
chamber is the relative path read through the chart of the chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.N16_1Fin (Nice tauI_cases)
open IGBlueprint.Lib.N15_1 (tauI tau_strictMono tau_lt_one cfRaw cf_eq cf_clock cfRaw_tau cfRaw_zero)

local notation "I" => unitInterval
local notation "QH" => QuantumZipper.H

/-- The part of a path between two points, by a change of clock. -/
theorem between_ofRaw {p q : RawCurve} (hL : 0 < Curve.clock p 1) {ψ : I → I} (hc : Continuous ψ)
    (hm : Monotone ψ) (hlt : ψ 0 < ψ 1) (hq : ∀ u, q u = p (ψ u)) {x y : Sph}
    (hx : p (ψ 0) = x) (hx' : ∀ u, p u = x → ψ 0 ≤ u) (hy : p (ψ 1) = y)
    (hy' : ∀ u, p u = y → ψ 1 ≤ u) : (Curve.ofRaw p).between x y = Curve.ofRaw q := by
  unfold Curve.between
  rw [N15_1.firstTime_ofRaw hL hx hx', N15_1.firstTime_ofRaw hL hy hy']
  have hφ : ∀ α : I, (N4_3Rep.Phi p α : ℝ) = StrongMarkov.phr p α := fun α => by
    unfold StrongMarkov.phr; rw [projIcc_of_mem zero_le_one α.2]
  rw [hφ, hφ, StrongMarkov.part_ofRaw hL (ψ 0).2 (ψ 1).2 (Subtype.coe_le_coe.2 hlt.le)]
  set a := ψ 0
  set b := ψ 1
  have hab : (0 : ℝ) < b - a := sub_pos.2 (Subtype.coe_lt_coe.2 hlt)
  let r : RawCurve := ⟨fun s => p (projIcc 0 1 zero_le_one ((a : ℝ) + ((b : ℝ) - a) * s)), by fun_prop⟩
  rw [N1_2.ofFun_eq_ofRaw (q := r) fun u => rfl]
  symm
  have hmem : ∀ u, ((ψ u : ℝ) - a) / (b - a) ∈ I := fun u =>
    ⟨div_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 (hm u.2.1))) hab.le,
      (div_le_one hab).2 (sub_le_sub_right (Subtype.coe_le_coe.2 (hm (show u ≤ 1 from u.2.2))) _)⟩
  refine N6_3.ofRaw_comp_mono (ψ := fun u => ⟨_, hmem u⟩) ?_ ?_ ?_ ?_ fun u => ?_
  · exact Continuous.subtype_mk (((continuous_subtype_val.comp hc).sub continuous_const).div_const _) _
  · intro u v huv
    exact Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.2 (hm huv)) _) hab.le)
  · exact Subtype.ext (by show ((ψ 0 : ℝ) - a) / _ = 0; rw [sub_self, zero_div])
  · exact Subtype.ext (by show ((ψ 1 : ℝ) - a) / _ = 1; exact div_self hab.ne')
  · rw [hq]
    show p (ψ u) = p (projIcc 0 1 zero_le_one ((a : ℝ) + ((b : ℝ) - a) * (((ψ u : ℝ) - a) / (b - a))))
    have e : (a : ℝ) + ((b : ℝ) - a) * (((ψ u : ℝ) - a) / (b - a)) = ψ u := by
      rw [mul_div_cancel₀ _ hab.ne']; ring
    rw [e, projIcc_of_mem zero_le_one (ψ u).2]

/-! ### The clock of a traversal -/

/-- The inverse of `tauI`. -/
def timeOf (u : I) : ℝ≥0 := ((u : ℝ) / (1 - u)).toNNReal

theorem timeOf_tau (t : ℝ≥0) : timeOf (tauI t) = t := by
  have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
  have hr : (tauI t : ℝ) / (1 - tauI t) = t := by
    show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
    field_simp; ring
  rw [timeOf, hr, Real.toNNReal_coe]

theorem tau_zero : tauI 0 = 0 := Subtype.ext (by simp [tauI])

theorem continuous_tau : Continuous tauI := by
  refine Continuous.subtype_mk ?_ _
  exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => by
    have := t.2; positivity

/-- The clock of a traversal on the unit interval. -/
def clk (T : ℝ≥0 → ℝ≥0) (u : I) : I :=
  if u < 1 then tauI (T (timeOf u)) else sSup ((fun v => tauI (T (timeOf v))) '' Iio 1)

theorem clk_tau (T : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : clk T (tauI t) = tauI (T t) := by
  rw [clk, ite_eq_left (show tauI t < 1 from tau_lt_one t), timeOf_tau]

theorem clk_one (T : ℝ≥0 → ℝ≥0) : clk T 1 = sSup (range fun t => tauI (T t)) := by
  rw [clk, ite_eq_right (lt_irrefl _)]
  congr 1
  ext v
  constructor
  · rintro ⟨u, -, rfl⟩; exact ⟨timeOf u, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨tauI t, tau_lt_one t, by show tauI (T (timeOf (tauI t))) = _; rw [timeOf_tau]⟩

theorem le_clk_one (T : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : tauI (T t) ≤ clk T 1 := by
  rw [clk_one]; exact le_sSup ⟨t, rfl⟩

theorem clk_mono {T : ℝ≥0 → ℝ≥0} (hT : StrictMono T) : Monotone (clk T) := by
  intro u v huv
  rcases tauI_cases v with rfl | ⟨t, rfl⟩
  · rcases tauI_cases u with rfl | ⟨s, rfl⟩
    · exact le_rfl
    · rw [clk_tau]; exact le_clk_one T s
  · rcases tauI_cases u with rfl | ⟨s, rfl⟩
    · exact absurd huv (not_le.2 (tau_lt_one t))
    · rw [clk_tau, clk_tau]
      exact tau_strictMono.monotone (hT.monotone (tau_strictMono.le_iff_le.1 huv))

theorem clk_cont {T : ℝ≥0 → ℝ≥0} (hT : StrictMono T) (hc : Continuous T) : Continuous (clk T) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_or_eq_of_le (show u ≤ 1 from u.2.2) with hu | rfl
  · have h1 : ContinuousAt timeOf u := by
      have h2 : (1 : ℝ) - u ≠ 0 := (sub_pos.2 (show (u : ℝ) < 1 from hu)).ne'
      exact continuous_real_toNNReal.continuousAt.comp
        (continuous_subtype_val.continuousAt.div (continuousAt_const.sub continuous_subtype_val.continuousAt) h2)
    refine ((continuous_tau.comp hc).continuousAt.comp h1).congr ?_
    filter_upwards [Iio_mem_nhds hu] with v hv
    rw [clk, ite_eq_left (show v < 1 from hv)]; rfl
  · have h1 := (clk_mono hT).tendsto_nhdsLT 1
    have e : sSup (clk T '' Iio 1) = clk T 1 := by
      conv_rhs => rw [clk, ite_eq_right (lt_irrefl _)]
      exact congrArg sSup (image_congr fun v (hv : v < 1) => by rw [clk, ite_eq_left hv])
    rw [e] at h1
    have h3 : ContinuousWithinAt (clk T) (Iic 1) 1 := by
      rw [← Iio_insert, continuousWithinAt_insert_self]; exact h1
    have : (Iic (1 : I)) = univ := eq_univ_of_forall fun v => v.2.2
    rwa [this, continuousWithinAt_univ] at h3

/-! ### The piece -/

theorem dil_pt (β : ℝ) (z : ℂ) : dilation β (pt z) = pt (β * z) := rfl

theorem dil_cont {β : ℝ} (hβ : 0 < β) : Continuous (dilation β) := N61_1.continuous_dilation hβ.ne'

/-- **The piece of the path in a chamber is the relative path.** -/
theorem piece_eq {R L V : Set ℂ} {C : Chamber} (hU : C.U = pt '' V) (hV : IsOpen V) (hm : C.marked)
    (hle : C.leave ≠ pole) {ch : InteractingSLE.Chart} (hc : IsComponentChart R L V ch) {β : ℝ} (hβ : 0 < β)
    (hsc : ∀ z ∈ QH, pt (ch.2.1 z) = C.chart (exchange (pt (β * z)))) {a r : Stage} (ha : Nice a)
    (hr : Nice r) (hne : ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0) (hne' : ∀ t : ℝ≥0, 0 < t → r.η t ≠ 0)
    (ht : IsComponentTraversal ch.2.1 a.W r.W) :
    C.piece (a.path.map exchange) = (r.path.map (dilation β⁻¹)).map C.chart := by
  obtain ⟨T, hTm, hTc, hpre, hpost⟩ := ht
  have hf : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hm
  have hfc : ContinuousOn C.chart (closure half) := hf.1.1.2
  have hf0 : C.chart (pt 0) = C.enter := hf.1.2.1
  have hf1 : C.chart pole = C.leave := hf.1.2.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hrH : ∀ t, 0 ≤ (r.η t).im := fun t =>
    StageLaw.im_nonneg_of_isGeneratingTrace hr.trace hr.2.2.1.continuousOn hr.2.2.2 le_top
  have hdH : ∀ z : ℂ, 0 ≤ z.im → pt ((β⁻¹ : ℝ) * z) ∈ closure half := fun z hz =>
    StrongMarkov.pt_mem_closure_half' (by
      rw [Complex.im_ofReal_mul]; exact mul_nonneg (inv_pos.2 hβ).le hz)
  -- the values of the relative path
  set q₀ : RawCurve := PathMeasurable.raw r with hq₀
  have hdq : ∀ u, dilation β⁻¹ (q₀ u) ∈ closure half := by
    intro u
    rcases tauI_cases u with rfl | ⟨t, rfl⟩
    · rw [hq₀, hr.raw_one]; exact N17_2Chart.pole_mem
    · rw [hq₀, hr.raw_tau]; exact hdH _ (hrH t)
  have e1 : (r.path.map (dilation β⁻¹)).map C.chart = Curve.ofRaw (N17_2Chart.comp C.chart
      (N17_2Chart.comp (dilation β⁻¹) q₀ (K := univ) (dil_cont (inv_pos.2 hβ)).continuousOn fun _ => mem_univ _)
      hfc hdq) := by
    rw [hr.path_eq, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
      (dil_cont (inv_pos.2 hβ)).continuousOn]
    exact N17_2Chart.map_ofRaw hK hdq hfc
  set q := N17_2Chart.comp C.chart
      (N17_2Chart.comp (dilation β⁻¹) q₀ (K := univ) (dil_cont (inv_pos.2 hβ)).continuousOn fun _ => mem_univ _)
      hfc hdq with hq
  have hqt : ∀ t, q (tauI t) = C.chart (pt ((β⁻¹ : ℝ) * r.η t)) := fun t => by
    show C.chart (dilation β⁻¹ (q₀ (tauI t))) = _
    rw [hq₀, hr.raw_tau]; rfl
  have hq1 : q 1 = C.leave := by
    show C.chart (dilation β⁻¹ (q₀ 1)) = _
    rw [hq₀, hr.raw_one, ← hf1]; rfl
  have hq0 : q 0 = C.enter := by
    rw [← tau_zero, hqt, hr.trace.1, mul_zero, hf0]
  have hqn : ∀ t, q (tauI t) ≠ C.leave := fun t h => by
    rw [hqt, ← hf1] at h
    exact OnePoint.coe_ne_infty _ (hf.2 (hdH _ (hrH t)) N17_2Chart.pole_mem h)
  have hel : C.enter ≠ C.leave := by rw [← hq0, ← tau_zero]; exact hqn 0
  -- the counterflow at a positive relative time
  set p := cfRaw ha.1 ha.2.1 with hp
  have hpt : ∀ t, p (tauI t) = exchange (pt (a.η t)) := cfRaw_tau ha.1 ha.2.1
  have hrel : ∀ s : ℝ≥0, 0 < s → q (tauI s) = p (clk T (tauI s)) := by
    intro s hs
    obtain ⟨z, hz1, hz2⟩ := hpost s hs
    obtain ⟨h1, rfl⟩ := N15_1.phys_limit ha.2.2.1 ha.2.2.2 ha.trace hz1
    have h2 := tendsto_nhds_unique hz2 (N15_1.rel_limit hc hV hr.2.2.1 hr.2.2.2 hr.trace (hne' s hs))
    rw [clk_tau, hpt, N6_3.exchange_pt h1, h2, hqt]
    have hwH : -(r.η s)⁻¹ ∈ QuantumZipper.Hbar := GW4Traverse.negInv_mem_Hbar (hrH s)
    have h3 := GW4Traverse.tendsto_invExt hc hV hwH
    have hnb : (𝓝[QH] (-(r.η s)⁻¹)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : closure QH = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]; exact hwH
    have hw0 : -(r.η s)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (hne' s hs))
    have h4 : Tendsto (fun z => C.chart (exchange (pt (β * z)))) (𝓝[QH] (-(r.η s)⁻¹))
        (𝓝 (C.chart (exchange (pt (β * -(r.η s)⁻¹))))) := by
      have h5 : Tendsto (fun z : ℂ => exchange (pt (β * z))) (𝓝[QH] (-(r.η s)⁻¹))
          (𝓝[closure half] (exchange (pt (β * -(r.η s)⁻¹)))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp
            (continuous_const.mul continuous_id))).tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          refine subset_closure (N17_2Raw.mapsTo_exchange_half ⟨_, ?_, rfl⟩)
          show 0 < ((β : ℂ) * z).im
          rw [Complex.im_ofReal_mul]; exact mul_pos hβ hz
      refine (hfc _ ?_).tendsto.comp h5
      refine N17_2Raw.mapsTo_exchange (StrongMarkov.pt_mem_closure_half' ?_)
      rw [Complex.im_ofReal_mul]; exact mul_nonneg hβ.le hwH
    have h6 := tendsto_nhds_unique (((OnePoint.continuous_coe.tendsto _).comp h3).congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hsc z hz)) h4
    have h7 : pt (GW4Traverse.invExt ch (-(r.η s)⁻¹)) = C.chart (exchange (pt (β * -(r.η s)⁻¹))) := h6
    rw [h7, N6_3.exchange_pt (mul_ne_zero (by exact_mod_cast hβ.ne') hw0)]
    congr 2
    rw [mul_inv, inv_neg, inv_inv, Complex.ofReal_inv]; ring
  have hψc := clk_cont hTm hTc
  have hall : ∀ u, q u = p (clk T u) := by
    have hd : Dense (Ioo (0 : I) 1) := by
      have := dense_compl_singleton (0 : I) |>.inter_of_isOpen_right (dense_compl_singleton (1 : I)) isOpen_compl_singleton
      refine this.mono fun u hu => ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu.1), lt_of_le_of_ne u.2.2 hu.2⟩
    have := Continuous.ext_on hd q.continuous (p.continuous.comp hψc) fun u hu => ?_
    · exact fun u => congrFun this u
    · rcases tauI_cases u with rfl | ⟨t, rfl⟩
      · exact absurd hu.2 (lt_irrefl _)
      · refine hrel t (pos_iff_ne_zero.2 ?_)
        rintro rfl
        rw [tau_zero] at hu
        exact lt_irrefl _ hu.1
  -- points of the closed chamber before the clock
  have hclV : ∀ z : ℂ, pt z ∈ closure C.U → z ∈ closure V := fun z hz => by
    have h := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe (pt '' V)
    have h2 : z ∈ (OnePoint.some : ℂ → Sph) ⁻¹' closure (pt '' V) := hU ▸ hz
    rw [h] at h2
    rwa [show (OnePoint.some : ℂ → Sph) ⁻¹' (pt '' V) = V from preimage_image_eq _ OnePoint.coe_injective] at h2
  have hent : C.enter ∈ closure C.U := by
    have h := hfc.image_closure (mem_image_of_mem C.chart (StrongMarkov.pt_mem_closure_half' (z := 0) (by simp)))
    rwa [hf0, hf.1.1.1.2.2.1.image_eq] at h
  have hlea : C.leave ∈ closure C.U := by
    have h := hfc.image_closure (mem_image_of_mem C.chart N17_2Chart.pole_mem)
    rwa [hf1, hf.1.1.1.2.2.1.image_eq] at h
  have hbef : ∀ t : ℝ≥0, 0 < t → t < T 0 → p (tauI t) ∉ closure C.U := by
    intro t h0 h1 h2
    rw [hpt, N6_3.exchange_pt (hne t h0)] at h2
    have h3 := hpre t h1 _ (GW4Traverse.tendsto_negInv (N15_1.tip_tendsto ha.2.2.1 ha.2.2.2 ha.trace t) (hne t h0))
    rw [GW4Traverse.image_inv_eq hc] at h3
    exact h3 (hclV _ h2)
  have hp0 : p 0 = pole := cfRaw_zero ha.1 ha.2.1
  have hcl0 : clk T 0 = tauI (T 0) := by rw [← tau_zero, clk_tau]
  have hpe : p (clk T 0) = C.enter := by rw [← hall, hq0]
  have hpl : p (clk T 1) = C.leave := by rw [← hall, hq1]
  rw [e1, Chamber.piece, cf_eq ha.1 ha.2.1]
  refine between_ofRaw (cf_clock ha.1 ha.2.1) hψc (clk_mono hTm) ?_ hall hpe (fun u hu => ?_) hpl fun u hu => ?_
  · refine lt_of_le_of_ne (clk_mono hTm zero_le_one) fun h => hel ?_
    rw [← hpe, ← hpl, h]
  · rw [hcl0]
    rcases tauI_cases u with rfl | ⟨t, rfl⟩
    · exact unitInterval.le_one'
    refine tau_strictMono.monotone (not_lt.1 fun hlt => ?_)
    rcases eq_zero_or_pos t with rfl | h0
    · change p (tauI 0) = _ at hu
      rw [tau_zero, hp0] at hu
      rw [hcl0, hpt, ← hu, N6_3.exchange_pt (hne _ hlt)] at hpe
      exact OnePoint.coe_ne_infty _ hpe
    · exact hbef t h0 hlt (by change p (tauI t) = _ at hu; rw [hu]; exact hent)
  · by_contra hlt
    rw [not_le] at hlt
    change p u = _ at hu
    rcases tauI_cases u with rfl | ⟨t, rfl⟩
    · exact absurd hlt (not_lt.2 unitInterval.le_one')
    rcases lt_or_ge t (T 0) with h1 | h1
    · rcases eq_zero_or_pos t with rfl | h0
      · rw [tau_zero, hp0] at hu; exact hle hu.symm
      · exact hbef t h0 h1 (by rw [hu]; exact hlea)
    · rw [clk_one, lt_sSup_iff] at hlt
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hlt
      have hs' := tau_strictMono.lt_iff_lt.1 hs
      obtain ⟨σ, -, rfl⟩ := intermediate_value_Icc (zero_le : 0 ≤ s) hTc.continuousOn ⟨h1, hs'.le⟩
      rw [← clk_tau, ← hall] at hu
      exact hqn σ hu

end IGBlueprint.Lib.N17_1Fin
