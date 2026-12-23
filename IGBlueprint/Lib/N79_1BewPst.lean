import IGBlueprint.Lib.N79_1FedBevPst
import IGBlueprint.Lib.N79_1TrwMis

/-!
# `LateEventAt` of node 79.1: the past of the path of either line is measurable

`val_iff`, `Vs_meas` of `N79_1FedBevVal`, `N79_1FedBevPst`, for a radial path of which only `N79_1Trw.Rg` is known (generated, with a continuous tip).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Bew

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedBev
open IGBlueprint.Lib.N79_1Trw (Rg)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N24_2Fin (pc pd)

variable {I : AnnularCut} {x : ℝ} {r : Radial} {α : ℝ → ℝ} {τ : ℝ≥0} {Y : C(unitInterval, ℂ)} {G : Set Cod} {s : ℝ≥0}

theorem val_iff (hI : I.marked) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) (hαc : Continuous α)
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))) (hr : Rg r) :
    Val I α x (r.W 0) (radialTip r.W) τ Y ↔ ∃ A Pt, Rp I x r A τ Pt ∧ ∀ v, Y v = Pt (tm τ v) := by
  have hA := hr.gen
  obtain ⟨-, hlt, -, -, -, -, -, hac, harg⟩ := ref_read I hI ht
  have hW0 : radialCoverTip r.W 0 = (r.W 0 : ℂ) := N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)
  have htip0 : ‖radialTip r.W 0‖ = 1 := by rw [tip_norm hr.exp, hW0]; simp
  constructor
  · intro h
    have hτ := h.pos
    set N : ℂ → ℝ := N79_1FedBev.ext x (refArg I) α with hN
    have hNc : Continuous N := ext_cont hx hac hαc hα
    have hargN : ∀ v, ArgOf (N (Y v)) (radialTip r.W (tm τ v)) := fun v => by
      rw [← h.map v]
      rcases (h.re v).1.eq_or_lt with h0 | h0
      · rw [ext_zero (h.re v) h0.symm, hN, ext_zero (h.re v) h0.symm]
        exact ⟨norm_ne_zero_iff.1 (by rw [N79_1FedBev.norm_cis']; exact one_ne_zero), by rw [N79_1FedBev.norm_cis']; simp⟩
      · rw [ext_pos (h.re v) h0, hN, ext_pos (h.re v) h0]
        exact harg _ ⟨h0, (h.re v).2.trans_lt hx.2⟩
    have hargC : ∀ u, ArgOf (radialCoverTip r.W u).re (radialTip r.W u) := fun u => by
      rw [← hr.exp u]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp]; unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact Complex.ext (by simp) (by simp)
    have hNe : ∀ v, N (Y v) = (radialCoverTip r.W (tm τ v)).re := by
      set D : unitInterval → ℝ := fun v => (N (Y v) - (radialCoverTip r.W (tm τ v)).re) / (2 * π) with hD
      have hDc : Continuous D := ((hNc.comp Y.continuous).sub (Complex.continuous_re.comp (hr.cont.comp
        (tm_cont.comp (continuous_const.prodMk continuous_id))))).div_const _
      have hDm : MapsTo D univ (range ((↑) : ℤ → ℝ)) := fun v _ => by
        obtain ⟨k, hk⟩ := arg_two (hargN v) (hargC _)
        exact ⟨k, by rw [hD]; simp only; rw [hk, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
      have : DiscreteTopology (range ((↑) : ℤ → ℝ)) := (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding).discreteTopology
      obtain ⟨y, -, hy⟩ := isPreconnected_univ.eqOn_const_of_mapsTo ⟨this⟩ hDc.continuousOn hDm ⟨_, 0, rfl⟩
      have h0 : D 0 = 0 := by
        rw [hD]; simp only
        rw [hN, ext_zero (h.re 0) h.base, h.start, show tm τ 0 = 0 by simp [tm], hW0]; simp
      intro v
      have h1 : D v = 0 := (hy (mem_univ v)).trans ((hy (mem_univ 0)).symm.trans h0)
      rw [hD] at h1; simp only at h1
      have := (div_eq_zero_iff.1 h1).resolve_right Real.two_pi_pos.ne'
      linarith
    refine ⟨_, fun u => Y (pls τ u), ⟨hτ, (Y.continuous.comp (pls_cont τ)).continuousOn, ?_, fun u _ => h.re _, ?_, ?_, rfl⟩, fun v => ?_⟩
    · intro u hu w hw e
      have := congrArg (tm τ) (h.inj e)
      rwa [tm_pls hτ hu.2, tm_pls hτ hw.2] at this
    · intro u hu h0
      have h1 := h.map (pls τ u)
      have h2 := hNe (pls τ u)
      rw [tm_pls hτ hu] at h1 h2
      rw [ext_pos (h.re _) h0] at h1
      rw [hN, ext_pos (h.re _) h0] at h2
      exact ⟨⟨h0, (h.re _).2.trans_lt hx.2⟩, h1, h2⟩
    · intro u hu h1
      refine lt_of_le_of_ne (h.re _).1 fun h0 => ?_
      have h2 := h.map (pls τ u)
      rw [tm_pls hτ hu, ext_zero (h.re _) h0.symm] at h2
      rw [← h2, N79_1FedBev.norm_cis'] at h1
      exact lt_irrefl _ h1
    · show Y v = Y (pls τ (tm τ v))
      rw [pls_tm hτ]
  · rintro ⟨A, Pt, h, hY⟩
    have hre : ∀ v, (Y v).re ∈ Icc 0 x := fun v => by rw [hY]; exact h.re _ (tm_le τ v)
    have hz : tm τ 0 = 0 := by simp [tm]
    have hb : (Y 0).re = 0 := by
      refine le_antisymm (not_lt.1 fun h0 => ?_) (hre 0).1
      rw [hY, hz] at h0
      obtain ⟨a, b, -⟩ := h.ins 0 zero_le h0
      have := hlt _ a
      rw [b, htip0] at this
      exact lt_irrefl _ this
    refine ⟨h.pos, fun v w e => ?_, hre, fun v => ?_, hb, ?_⟩
    · rw [hY, hY] at e
      exact tm_inj h.pos (h.inj ⟨zero_le, tm_le τ v⟩ ⟨zero_le, tm_le τ w⟩ e)
    · rcases (hre v).1.eq_or_lt with h0 | h0
      · rw [ext_zero (hre v) h0.symm, hY]
        rw [hY] at h0
        have := edge_val hA hr.cont hr.exp hα h (tm_le τ v) h0.symm
        rw [← hr.exp, this]; unfold cis; rw [mul_comm]
      · rw [ext_pos (hre v) h0, hY]
        rw [hY] at h0
        exact (h.ins _ (tm_le τ v) h0).2.1
    · rw [hY, hz] at hb ⊢
      have := edge_val hA hr.cont hr.exp hα h zero_le hb
      rw [hW0] at this
      exact_mod_cast this.symm

theorem tip_cont {r : Radial} (hr : Rg r) : Continuous (radialTip r.W) := by
  have : radialTip r.W = fun u => Complex.exp (Complex.I * radialCoverTip r.W u) := funext fun u => (hr.exp u).symm
  rw [this]
  exact Complex.continuous_exp.comp (continuous_const.mul hr.cont)

theorem tpv_eq (hG : ∀ z ∈ G, Rg (pd z).1) {z : Cod} (hz : z ∈ G) : tpv G z = radialTip (drv z) := by
  have hA := (hG z hz).gen
  funext u
  unfold tpv
  rw [ite_eq_left hz]
  exact N20_1T.tipM_eq hA.cont (hA.gen0 u)

theorem tpv_cont (hG : ∀ z ∈ G, Rg (pd z).1) (z : Cod) : Continuous (tpv G z) := by
  by_cases hz : z ∈ G
  · rw [tpv_eq hG hz]; exact tip_cont (hG z hz)
  · have : tpv G z = fun _ => 0 := funext fun u => ite_eq_right hz
    rw [this]; exact continuous_const

theorem tpv_meas (hG : ∀ z ∈ G, Rg (pd z).1) (hm : MeasurableSet G) : Measurable fun q : ℝ≥0 × Cod => tpv G q.2 q.1 := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun u z => tpv G z u) (tpv_cont hG) fun u => ?_
  exact Measurable.ite hm ((N20_1T.measurable_tipM u).comp (Measurable.of_eval fun v => drv_meas v)) measurable_const

theorem Vs_meas (hI : I.marked) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) (hαc : Continuous α)
    (hc : ∀ y : ℝ, Tendsto (stubMap I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y))))
    (hG : ∀ z ∈ G, Rg (pd z).1) (hm : MeasurableSet G) : MeasurableSet (Vs I α x G) := by
  have hM : Continuous (N79_1FedBev.ext x (stubMap I) fun y => cis (α y)) :=
    ext_cont hx (ref_read I hI ht).1.continuousOn (by unfold cis; fun_prop) hc
  have hY : Measurable fun q : Cod × (ℝ≥0 × C(unitInterval, ℂ)) => q.2.2 := measurable_snd.comp measurable_snd
  have hτ : Measurable fun q : Cod × (ℝ≥0 × C(unitInterval, ℂ)) => q.2.1 := measurable_fst.comp measurable_snd
  have hev : ∀ v : unitInterval, Measurable fun q : Cod × (ℝ≥0 × C(unitInterval, ℂ)) => q.2.2 v := fun v => ev_meas hY measurable_const
  have e : Vs I α x G = {q | q.1 ∈ G} ∩ ({q | 0 < q.2.1} ∩ ({q | ∀ v : {v : unitInterval × unitInterval // v.1 ≠ v.2}, 0 < dist (q.2.2 v.1.1) (q.2.2 v.1.2)} ∩
      (({q | ∀ v : unitInterval, -(q.2.2 v).re ≤ 0} ∩ {q | ∀ v : unitInterval, (q.2.2 v).re - x ≤ 0}) ∩
      ({q | ∀ v : unitInterval, dist (N79_1FedBev.ext x (stubMap I) (fun y => cis (α y)) (q.2.2 v)) (tpv G q.1 (tm q.2.1 v)) ≤ 0} ∩
      ({q | (q.2.2 0).re = 0} ∩ {q | α (q.2.2 0).im = drv q.1 0}))))) := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, h.pos, fun v => dist_pos.2 (h.inj.ne v.2), ⟨fun v => neg_nonpos.2 (h.re v).1, fun v => sub_nonpos.2 (h.re v).2⟩, fun v => ?_, h.base, h.start⟩
      rw [h.map v, tpv_eq hG h0, dist_self]
    · rintro ⟨h0, h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩
      refine ⟨h0, h1, fun v w e => by_contra fun hne => ?_, fun v => ⟨neg_nonpos.1 (h3 v), sub_nonpos.1 (h4 v)⟩, fun v => ?_, h6, h7⟩
      · exact (h2 ⟨(v, w), hne⟩).ne' (dist_eq_zero.2 e)
      · have := dist_le_zero.1 (h5 v)
        rwa [tpv_eq hG h0] at this
  rw [e]
  refine (measurable_fst hm).inter ((measurableSet_lt measurable_const hτ).inter (.inter ?_ (.inter (.inter ?_ ?_) (.inter ?_ (.inter ?_ ?_)))))
  · exact all_pos (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      fun v => (hev _).dist (hev _)
  · exact all_le (fun q => (Complex.continuous_re.comp q.2.2.continuous).neg) fun v => (Complex.measurable_re.comp (hev v)).neg
  · exact all_le (fun q => (Complex.continuous_re.comp q.2.2.continuous).sub continuous_const) fun v => (Complex.measurable_re.comp (hev v)).sub measurable_const
  · refine all_le (fun q => (hM.comp q.2.2.continuous).dist ((tpv_cont hG _).comp (tm_cont.comp (continuous_const.prodMk continuous_id)))) fun v => ?_
    refine (hM.measurable.comp (hev v)).dist ((tpv_meas hG hm).comp (Measurable.prodMk ?_ measurable_fst))
    exact measurable_const.mul hτ
  · exact measurableSet_eq_fun (Complex.measurable_re.comp (hev 0)) measurable_const
  · exact measurableSet_eq_fun (hαc.measurable.comp (Complex.measurable_im.comp (hev 0))) ((drv_meas 0).comp measurable_fst)

end IGBlueprint.Lib.N79_1Bew
