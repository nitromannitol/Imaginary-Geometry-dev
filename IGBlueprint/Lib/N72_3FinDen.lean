import IGBlueprint.Lib.N72_3FinOld
import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N72_3FinInj
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N65_3FinOld
import IGBlueprint.Lib.N63_3FinACut

/-!
# Node 72.3: `DenseStep` from the comparisons of 72.2

`chart_homeo`: a chart of the disc whose two ends are different points of the circle is a homeomorphism of the sphere on the closed half-plane.
So the band of the chord of a comparison goes over to the disc, and from there to the cover (`N60_4Fin.exists_up`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (strip_roundIn roundIn_pole roundIn_zero Emb disk_closed closed_map walk_closed trace_closed rim_trace pre_of_ordered
  mem_chalf mem_cdisc pole_cdisc)
open IGBlueprint.Lib.N60_4Fin (exists_up Up cover_fill map_comp map_self map_congr ordered_homeo open_half open_disc closed_facts)
open IGBlueprint.Lib.N72_2Fin (I_mem)

variable {f : SphereMap} {e : ℝ}

/-! ### The chart -/

/-- `exchange` as a homeomorphism. -/
def exH : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := N3_2.exchange_exchange
  right_inv := N3_2.exchange_exchange
  continuous_toFun := N17_2Rev.continuous_exchange
  continuous_invFun := N17_2Rev.continuous_exchange

theorem arg_half (he : e ∈ Ioo (0 : ℝ) fullTurn) : cis (e/2) ∈ H ∧ 2 * (cis (e/2)).arg = e := by
  have h1 : e/2 ∈ Ioo (0 : ℝ) π := ⟨by linarith [he.1], by have := he.2; unfold fullTurn at this; linarith⟩
  refine ⟨?_, ?_⟩
  · show 0 < (cis (e/2)).im
    unfold cis
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_mem_Ioo h1
  · unfold cis
    rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith [h1.1, Real.pi_pos], by linarith [h1.2]⟩]
    ring

/-- `roundIn u` is a homeomorphism of the sphere on the closed half-plane. -/
theorem round_homeo {u : ℂ} (hu : u ∈ H) : ∃ h : Sph ≃ₜ Sph, EqOn (roundIn u) h (closure half) := by
  have hy : (0 : ℝ) < u.im := hu
  have hy0 : ((u.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have ha : ((u.im : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero hy0
  refine ⟨(N72_2Fin.aff ((u.im : ℝ) : ℂ)⁻¹ (-(u.re : ℂ) * ((u.im : ℝ) : ℂ)⁻¹) ha).trans N72_2Fin.round, fun x hx => ?_⟩
  show _ = N72_2Fin.round (N72_2Fin.aff _ _ ha x)
  rcases N5_3Fin.closed_half_cases hx with rfl | ⟨z, hz, rfl⟩
  · rw [N72_2Fin.aff_pole, N72_2Fin.round_eq N17_2Chart.pole_mem, roundIn_pole hu, roundIn_pole I_mem]
  · have h1 : 0 ≤ (((u.im : ℝ) : ℂ)⁻¹ * z + -(u.re : ℂ) * ((u.im : ℝ) : ℂ)⁻¹).im := by
      have : (((u.im : ℝ) : ℂ)⁻¹ * z + -(u.re : ℂ) * ((u.im : ℝ) : ℂ)⁻¹) = ((u.im⁻¹ : ℝ) : ℂ) * z + ((-u.re * u.im⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_nonneg (inv_pos.2 hy).le hz
    rw [N72_2Fin.aff_pt, N72_2Fin.round_eq (mem_chalf.2 h1), N47_2Fin.roundIn_pt hu hz, N47_2Fin.roundIn_pt I_mem h1]
    congr 1
    unfold N33_1Fin.hd
    have e1 : u = u.re + u.im * Complex.I := (Complex.re_add_im u).symm
    have e2 : star u = u.re - u.im * Complex.I := by
      apply Complex.ext <;> simp
    have e3 : (((u.im : ℝ) : ℂ)⁻¹ * z + -(u.re : ℂ) * ((u.im : ℝ) : ℂ)⁻¹) - Complex.I = ((u.im : ℝ) : ℂ)⁻¹ * (z - u) := by
      rw [show z - u = z - (u.re + u.im * Complex.I) by rw [← e1]]
      field_simp; ring
    have e4 : (((u.im : ℝ) : ℂ)⁻¹ * z + -(u.re : ℂ) * ((u.im : ℝ) : ℂ)⁻¹) - star Complex.I = ((u.im : ℝ) : ℂ)⁻¹ * (z - star u) := by
      rw [e2, show star Complex.I = -Complex.I from Complex.conj_I]
      field_simp; ring
    rw [e3, e4, mul_div_mul_left _ _ ha]

/-- **The chart is a homeomorphism on the closed half-plane.** -/
theorem chart_homeo (hf : ChordChart f disc (pt 1) (cpt e)) (he : e ∈ Ioo (0 : ℝ) fullTurn) :
    ∃ h : Sph ≃ₜ Sph, EqOn f h (closure half) := by
  obtain ⟨hu, ha⟩ := arg_half he
  have h1 := N15_7Fin.chart_exchange (strip_roundIn hu)
  rw [roundIn_pole hu, roundIn_zero hu, ha] at h1
  have e0 := h1.1.2.1
  have e1 := h1.1.2.2
  obtain ⟨a, ha0, h2⟩ := N13_1Fin.chord_unique (fun h => N47_2Fin.pole_cdisc (subset_closure h)) hf h1.1
    (fun p hp h => h1.2 hp N17_2Chart.pt_zero_mem (h.trans e0.symm)) (fun p hp h => h1.2 hp N17_2Chart.pole_mem (h.trans e1.symm))
  obtain ⟨k, hk⟩ := round_homeo hu
  have ha' : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  refine ⟨((N72_2Fin.aff a 0 ha').trans exH).trans k, fun x hx => ?_⟩
  rw [h2 hx]
  show roundIn _ (exchange (N17_2Chart.aff a 0 x)) = k (exchange (N72_2Fin.aff a 0 ha' x))
  have e3 : N17_2Chart.aff a 0 x = N72_2Fin.aff a 0 ha' x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt _ = pt _; push_cast; rfl
  rw [← e3]
  exact hk (N17_2Raw.mapsTo_exchange (N13_1Fin.Fine.of_aff ha0 |>.maps hx))

/-! ### The band of a comparison -/

theorem round_half {x : Sph} (hx : x ∈ closure disc) : N72_2Fin.round.symm x ∈ closure half := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ closure half, roundIn Complex.I y = x :=
    ⟨diskToHalf Complex.I x, by rw [← N47_2Fin.image_dth I_mem]; exact ⟨x, hx, rfl⟩, N47_2Fin.roundIn_dth I_mem hx⟩
  rw [← N72_2Fin.round_eq hy, Homeomorph.symm_apply_apply]; exact hy

/-- What is read off from the band in the frame at `i`. -/
theorem band_half {K : ℝ} {Z : BankPair} {X : Curve} (hZ : Z.ordered X) (hX : X.trace ⊆ closure half)
    (hb : (Z.projected (roundIn Complex.I)).bandLaw K (X.map (roundIn Complex.I))) :
    Z.closed ⊆ closure half ∧ (∀ C ∈ Z.disks, C.U ⊆ half) ∧ (8 ≤ K → X.trace = Z.closed) := by
  have e1 : Z.projected (roundIn Complex.I) = Z.projected N72_2Fin.round := funext fun s =>
    map_congr fun x hx => (N72_2Fin.round_eq (hX (rim_trace (pre_of_ordered hZ) (by cases s; exacts [Or.inl hx, Or.inr hx])))).symm
  have e2 : X.map (roundIn Complex.I) = X.map N72_2Fin.round := map_congr fun x hx => (N72_2Fin.round_eq (hX hx)).symm
  rw [e1, e2] at hb
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have hE := N72_2Fin.emb_round_symm fun C hC => N72_2Fin.disks_disc h3 hC
  obtain ⟨-, k2, k3⟩ := ordered_homeo N72_2Fin.round.symm h1 hE
  rw [N72_2Fin.proj_symm] at k2 k3
  have hc : Z.closed ⊆ closure half := by rw [k2]; rintro _ ⟨x, hx, rfl⟩; exact round_half (h3 hx)
  refine ⟨hc, fun C hC => ?_, fun hK => ?_⟩
  · refine open_half (N72_2Fin.disk_op hC) ((subset_closure.trans (disk_closed hC)).trans hc) fun hp => ?_
    rw [k3] at hC
    obtain ⟨B, hB, rfl⟩ := hC
    obtain ⟨x, hx, e⟩ := hp
    have hx' := N72_2Fin.disks_disc h3 hB hx
    have e3 : x = pt 1 := by
      rw [← roundIn_pole I_mem, ← N72_2Fin.round_eq N17_2Chart.pole_mem]
      exact (N72_2Fin.round.symm_apply_eq).1 e
    rw [e3] at hx'
    have := N72_2Fin.mem_disc.1 hx'
    simp at this
  · have h5 := h4 hK
    rw [N72_2Fin.traceH] at h5
    rw [k2, ← h5, ← image_comp, show (N72_2Fin.round.symm : Sph → Sph) ∘ N72_2Fin.round = id from funext N72_2Fin.round.symm_apply_apply, image_id]

/-- `z ↦ -z`. -/
def ng : Sph ≃ₜ Sph := N72_2Fin.aff (-1) 0 (by norm_num)

theorem ng_pt (z : ℂ) : ng (pt z) = pt (-z) := by
  refine (N72_2Fin.aff_pt _ z).trans ?_
  congr 1; ring

theorem ng_pole : ng pole = pole := rfl

theorem ng_eq : (ng : Sph → Sph) = dilation (-1) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact (ng_pt z).trans (dil_pt z).symm

theorem ng_ng (x : Sph) : ng (ng x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact (congrArg ng (ng_pt z)).trans ((ng_pt _).trans (by rw [neg_neg]; rfl))

theorem ng_disc {x : Sph} (hx : x ∈ closure disc) : ng x ∈ closure disc := by
  induction x using OnePoint.rec with
  | infty => exact absurd hx pole_cdisc
  | coe z =>
    rw [show ((z : ℂ) : Sph) = pt z from rfl] at hx ⊢
    rw [ng_pt, mem_cdisc, norm_neg]; exact mem_cdisc.1 hx

theorem cone_ng (x : Sph) : coneProjection x = ng (coverDisk Complex.I x) := by rw [ng_eq]; rfl

/-- **A band seen through a chart of the disc lifts to the cover from the opening.** -/
theorem lift_band {K : ℝ} {Z : BankPair} {X A : Curve} (hf : ChordChart f disc (pt 1) (cpt e)) (he : e ∈ Ioo (0 : ℝ) fullTurn)
    (hZ : Z.ordered X) (hX : X.trace ⊆ closure half) (hb : (Z.projected (roundIn Complex.I)).bandLaw K (X.map (roundIn Complex.I)))
    (hA : X.map f = A) (hA0 : A.start = pt 1) (h0 : pt 0 ∉ planarFill A.trace) :
    ∃ (Y : Curve) (W : BankPair), Y.start = pole ∧ Y.trace ⊆ closure half ∧ pt 0 ∉ Y.trace ∧ Y.map coneProjection = A ∧ W.encloses Y ∧
      pt 0 ∉ W.closed ∧ InjOn coneProjection W.closed := by
  obtain ⟨hc, hd, h8⟩ := band_half hZ hX hb
  obtain ⟨k, hk⟩ := chart_homeo hf he
  have hfm : MapsTo f (closure half) (closure disc) := (hf.1.1.2.2.1.mapsTo).closure_of_continuousOn hf.1.2
  set m : Sph ≃ₜ Sph := k.trans ng with hm
  have hmf : ∀ x ∈ closure half, m x = ng (f x) := fun x hx => by rw [hk hx]; rfl
  have hE : Emb m Z Z.disks := by
    refine ⟨m.continuous.continuousOn, m.injective.injOn, fun C hC hp => ?_, fun C hC z hz => ?_⟩
    · obtain ⟨z, -, e⟩ := hd C hC hp; exact OnePoint.coe_ne_infty z e
    · have hz1 := hd C hC hz
      have h1 : f (pt z) ≠ pole := fun e => pole_cdisc (e ▸ hfm (subset_closure hz1))
      have h2 := hf.1.1.2.2.2.2 z hz1 h1
      refine ⟨fun e => h1 ?_, h2.neg.congr_of_eventuallyEq ?_⟩
      · rw [hmf _ (subset_closure hz1)] at e; exact ng.injective (e.trans ng_pole.symm)
      · filter_upwards [N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz1)] with v hv
        have hv1 : pt v ∈ half := ⟨v, hv, rfl⟩
        have h3 : f (pt v) ≠ pole := fun e => pole_cdisc (e ▸ hfm (subset_closure hv1))
        show value (m (pt v)) = -value (f (pt v))
        rw [hmf _ (subset_closure hv1)]
        obtain ⟨w, hw⟩ : ∃ w, f (pt v) = pt w := (OnePoint.ne_infty_iff_exists.1 h3).imp fun _ h => h.symm
        rw [hw, ng_pt]; rfl
  have hsub : m '' Z.closed ⊆ closure disc := by
    rintro _ ⟨x, hx, rfl⟩; rw [hmf x (hc hx)]; exact ng_disc (hfm (hc hx))
  obtain ⟨hB, -⟩ := N72_2Fin.band_map m hZ hE hsub h8
  have hXm : X.map m = A.map ng := by
    rw [← hA, map_comp (hf.1.2.mono hX) ng.continuous.continuousOn]
    exact map_congr fun x hx => hmf x (hX hx)
  rw [hXm] at hB
  set B := Z.projected m with hBdef
  have hs : (A.map ng).start = pt (cis (2 * Complex.I.arg)) := by
    refine ((N7_4Fin.map_facts' ng.continuous.continuousOn).1).trans ?_
    show ng A.start = _
    rw [hA0, ng_pt, arg_I, cis_pi]
  have hB0 : pt 0 ∉ B.closed := by
    rw [hB.2.1, N72_2Fin.traceH, N72_2Fin.fillH ng ng_pole]
    rintro ⟨x, hx, e⟩
    have : x = pt 0 := by rw [← ng_ng x, e, ng_pt, neg_zero]
    exact h0 (this ▸ hx)
  obtain ⟨g, G⟩ := exists_up I_mem hB hs hB0
  have hAB := trace_closed (pre_of_ordered hB.1)
  have hYt : ((A.map ng).map g).trace = g '' (A.map ng).trace := (N7_4Fin.map_facts' (G.cont.mono hAB)).2.2
  have hWc : (B.projected g).closed ⊆ closure half := by rw [G.closed]; rintro _ ⟨z, hz, rfl⟩; exact G.half z hz
  have hcc : (coneProjection : SphereMap) = ng ∘ coverDisk Complex.I := funext cone_ng
  refine ⟨(A.map ng).map g, B.projected g, ?_, ?_, ?_, ?_, ⟨G.ord, cover_fill G.ord hWc, hWc, G.disks⟩, ?_, ?_⟩
  · exact ((N7_4Fin.map_facts' (G.cont.mono hAB)).1).trans G.root
  · rw [hYt]; rintro _ ⟨z, hz, rfl⟩; exact G.half z (hAB hz)
  · rw [hYt]; rintro ⟨z, hz, e⟩; exact G.ne z (hAB hz) e
  · have h1 : ContinuousOn (ng ∘ coverDisk Complex.I) (g '' (A.map ng).trace) := ng.continuous.comp_continuousOn (G.cov hAB)
    rw [hcc, map_comp (G.cont.mono hAB) h1, map_comp ng.continuous.continuousOn]
    · refine map_self fun x hx => ?_
      show ng (coverDisk Complex.I (g (ng x))) = x
      rw [G.back _ (hAB (by rw [N72_2Fin.traceH]; exact ⟨x, hx, rfl⟩)), ng_ng]
    · rw [← N72_2Fin.traceH]; exact h1.comp (G.cont.mono hAB) (mapsTo_image _ _)
  · rw [G.closed]; rintro ⟨z, hz, e⟩; exact G.ne z hz e
  · rw [G.closed]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [cone_ng, cone_ng] at e
    have := ng.injective e
    rw [G.back x hx, G.back y hy] at this
    rw [this]

/-! ### The step -/

theorem arc_one {r : Radial} (hc : Continuous r.tip) (h0 : r.tip 0 = 1) (t : ℝ≥0) : (r.arc t).start = pt 1 := by
  refine (N4_3Rep.start_ofFun (f := fun v : ℝ => pt (r.tip ((t : ℝ) * v).toNNReal)) ?_).trans ?_
  · exact (OnePoint.continuous_coe.comp (hc.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  · show pt (r.tip ((t : ℝ) * 0).toNNReal) = _
    rw [mul_zero, Real.toNNReal_zero, h0]

/-- **`DenseStep` from 72.2** (its first clause on the comparisons, and `Used72_2`). -/
theorem denseStep_of (h : N72_2Fin.Stm72_2) (hu : Used72_2) : DenseStep := by
  intro p hp
  obtain ⟨n, hn, -⟩ := N65_3Fin.exists_list
  have h1 := h p hp.1 (low hp) (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) _ hn
  have h2 : ∀ᵐ r ∂rad p, ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) < fusionTime p r → ∃ v ∈ Ioo s t, r.tip 0 = 1 → Continuous r.tip →
      ∃ (X : Curve) (W : BankPair), LiftAt r v X ∧ W.encloses X ∧ pt 0 ∉ W.closed ∧ InjOn coneProjection W.closed := by
    refine to_path hp (h1.mono fun x hx s t hst ht => ?_)
    obtain ⟨v, hv, B, hB⟩ := hx.2.2.2.2.2.1 s t hst ht
    refine ⟨v, hv, fun h0 hct => ?_⟩
    obtain ⟨⟨⟨O, hO, hAO, h0O, hov, -⟩, hch, -, -, -, hmap, hord, -⟩, ⟨e, he, hcc, -⟩, -, hfill, hband, -⟩ := hB
    have hs : (x.1.arc v).start = pt 1 := arc_one hct h0 v
    have hf0 : pt 0 ∉ planarFill (x.1.arc v).trace := fun h3 => by
      have h4 := hfill ⟨h3, 0, by show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1; simp, rfl⟩
      rw [hov] at h4; exact h0O h4.1
    obtain ⟨Y, W, a1, a2, a3, a4, a5, a6, a7⟩ := lift_band hcc he hord hch hband hmap hs hf0
    exact ⟨Y, W, ⟨a1, a2, a3, a4⟩, a5, a6, a7⟩
  filter_upwards [h2, soundStep_of hu p hp] with r h3 hS s t hst ht
  have ht' : s < (s + t) / 2 ∧ (s + t) / 2 < t := ⟨by rw [lt_div_iff₀ two_pos]; linarith, by rw [div_lt_iff₀ two_pos]; linarith⟩
  have hT : (((s + t) / 2 : ℝ≥0) : ℝ≥0∞) < fusionTime p r := by
    rw [← ENNReal.coe_toNNReal hS.fuse.ne]; exact ENNReal.coe_lt_coe.2 (ht'.2.trans_le ht)
  obtain ⟨v, hv, h4⟩ := h3 s _ ht'.1 hT
  have h0 : r.tip 0 = 1 := by
    have := N63_3Fin.tip_start (v := 1) hS.gen (by rw [arg_1]; exact hS.seed)
    rwa [arg_1, cis_0] at this
  exact ⟨v, ⟨hv.1, hv.2.trans ht'.2⟩, h4 h0 (N47_2Fin.Whole.mk hS.life hS.valid hS.zero hS.cont).tip_cont⟩

end IGBlueprint.Lib.N72_3Fin
