import IGBlueprint.Lib.N65_4FinMe1
import IGBlueprint.Lib.N64_6FinFot
import IGBlueprint.Lib.N64_6FinCel
import IGBlueprint.Lib.N65_2FinOld
import IGBlueprint.Lib.N57_2FinMst

/-!
# Node 65.4, `MeasStep`: the comparisons shortly before the fusion

`reach_meas`: the event that a comparison is available and is the path up to some time in `[a, b]`. `data_meas`: its banks are measurable. `late_out`: the image of
the old bank from a positive time on is the end of the bank of each late comparison.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Candidate (represents cut)
open IGBlueprint.Lib.N47_2Fin (walk_closed pre_of_ordered rim_trace)
open IGBlueprint.Lib.N64_6Fin (cutAt out_cont out_injective map_cancel Cmp cmp_ae avail_meas meas_cutOut outB)
open IGBlueprint.Lib.N60_4Fin (map_comp map_self map_congr Lifted)
open IGBlueprint.Lib.N65_3Fin (rest rest_old end_end)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {w : Word} {u : ℂ} {c : Candidate}

/-! ### The path up to a time -/

/-- The path up to the time `t`, in the outward half-plane. -/
def upTo (u : ℂ) (r : Radial) (t : ℝ≥0) : Curve := (r.arc t).map (toOut u)

theorem upTo_cont (hu : u ∈ H) {r : Radial} (hr : Continuous r.tip) (C : Curve) : Continuous fun t => (upTo u r t).fd C := by
  let F : C(ℝ≥0 × unitInterval, Sph) := ⟨fun p => toOut u (pt (r.tip ((p.1 : ℝ) * p.2).toNNReal)), (out_cont hu).comp
    (OnePoint.continuous_coe.comp (hr.comp (by fun_prop)))⟩
  have h1 : ∀ t, upTo u r t = Curve.ofRaw (F.curry t) := fun t => by
    have h2 : Continuous fun v : ℝ => pt (r.tip ((t : ℝ) * v).toNNReal) := OnePoint.continuous_coe.comp (hr.comp (by fun_prop))
    unfold upTo Radial.arc
    rw [N62_7Fin.map_ofFun h2.continuousOn ((out_cont hu).comp h2).continuousOn]
    exact N17_2Chart.ofFun_eq fun _ => rfl
  have h3 : Continuous fun t => dist (upTo u r t) C := by
    simp_rw [h1]
    exact (CurveBorel.continuous_ofRaw.comp F.curry.continuous).dist continuous_const
  exact h3

/-- **A limit of times.** -/
theorem reach_iff (hu : u ∈ H) {r : Radial} (hr : Continuous r.tip) (C : Curve) {a b : ℝ≥0} (hab : a < b) :
    (∃ t ∈ Icc a b, upTo u r t = C) ↔ ∀ n : ℕ, ∃ q : ℚ, (q : ℝ).toNNReal ∈ Icc a b ∧ (upTo u r (q : ℝ).toNNReal).fd C < 1 / ((n : ℝ) + 1) := by
  have hc := upTo_cont hu hr C
  constructor
  · rintro ⟨t, ht, e⟩ n
    have h1 : (upTo u r t).fd C < 1 / ((n : ℝ) + 1) := by rw [e, show C.fd C = 0 from dist_self C]; positivity
    have h2 : {s | (upTo u r s).fd C < 1 / ((n : ℝ) + 1)} ∈ 𝓝 t := (isOpen_Iio.preimage hc).mem_nhds h1
    have h3 : t ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff_nhds.1 h3 _ h2
    obtain ⟨O, hO, hOo, hsO⟩ := _root_.mem_nhds_iff.1 (inter_mem (hc.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hs1)) (Ioo_mem_nhds hs2.1 hs2.2))
    have h4 : IsOpen (Real.toNNReal ⁻¹' O) := hOo.preimage continuous_real_toNNReal
    obtain ⟨_, hx, q, rfl⟩ := Rat.denseRange_cast (𝕜 := ℝ) |>.inter_open_nonempty _ h4 ⟨(s : ℝ), by show (s : ℝ).toNNReal ∈ O; rwa [Real.toNNReal_coe]⟩
    exact ⟨q, Ioo_subset_Icc_self (hO hx).2, (hO hx).1⟩
  · intro h
    obtain ⟨t, ht, hm⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn ⟨a, le_rfl, hab.le⟩ hc.continuousOn
    refine ⟨t, ht, ?_⟩
    have h0 : (upTo u r t).fd C ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, h1⟩ := h n
      rw [zero_add]
      exact ((isMinOn_iff.1 hm _ hq).trans_lt h1).trans hn
    exact dist_eq_zero.1 (le_antisymm h0 (IGBlueprint.Lib.fd_nonneg _ _))

/-! ### The comparisons -/

/-- The observed data of a comparison. -/
theorem data_meas (h35 : Open35_3) (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hd : c.valid K w) :
    AEMeasurable (fun g => (cut c K w u g).map (toOut u)) ((w.field K).restrict {g | c.available K w g}) ∧
      ∀ s : Side, AEMeasurable (fun g => outB u (c.banks K w u g) s) ((w.field K).restrict {g | c.available K w g}) := by
  have hav := avail_meas hK.1 hw hd
  set P := (w.field K).restrict {g | c.available K w g} with hP
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  obtain ⟨-, B', -, h2⟩ := h47 K w u z {c} hK.1 hw hu hz (countable_singleton c) (fun e he => by rw [show e = c from he]; exact hd)
  obtain ⟨κ, hG, hκ⟩ := h2.1 c (Or.inl rfl)
  have hcmp : ∀ᵐ g ∂P, Cmp K w u c g := (ae_restrict_iff'₀ hav).2 (cmp_ae h35 h47 hK hw hu hd)
  have hO : ∀ s : Side, AEMeasurable (fun g => outB u (c.banks K w u g) s) P := fun s =>
    (N61_1.measurable_cmap (out_cont hu)).comp_aemeasurable ((measurable_pi_apply s).comp_aemeasurable (measurable_snd.comp_aemeasurable hG.1))
  refine ⟨?_, hO⟩
  have hB := N1_1.measurable_start.comp_aemeasurable (hO .left)
  have hT : AEMeasurable (N47_2Fin.targetBranch K w c.e) P := (N51_1Fin.treeMeas h35 K w hK hw c.e hd.1).mono_measure Measure.restrict_le_self
  exact (meas_cutOut.comp_aemeasurable (hT.prodMk hB)).congr (hcmp.mono fun g h => (h.cut_eq hu hd).symm)

/-- The comparison is the path up to a time in `[a, b]`. -/
def Reach (K : ℝ) (w : Word) (u : ℂ) (c : Candidate) (a b : ℝ≥0) : Set HField := {g | ∃ t ∈ Icc a b, represents c K w u g t}

/-- **This event is measurable.** -/
theorem reach_meas (h35 : Open35_3) (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hd : c.valid K w)
    {a b : ℝ≥0} (hab : a < b) : NullMeasurableSet (Reach K w u c a b) (w.field K) := by
  have hav := avail_meas hK.1 hw hd
  have hC := N57_2Fin.aem_ite hav (data_meas h35 h47 hK hw hu hd).1 (Curve.const pole)
  set C : HField → Curve := fun g => if g ∈ {g | c.available K w g} then (cut c K w u g).map (toOut u) else Curve.const pole with hCd
  have hU : ∀ t : ℝ≥0, AEMeasurable (fun g => upTo u (radialTarget K w u g) t) (w.field K) := fun t => by
    have h1 := (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp_aemeasurable (N64_6Fin.cutAt_meas h35 hK hw hu t)
    refine h1.congr (Eventually.of_forall fun g => ?_)
    exact map_comp (N59_2Fin.continuous_diskToHalf u hu).continuousOn N17_2Rev.continuous_exchange.continuousOn
  have hD : ∀ t : ℝ≥0, AEMeasurable (fun g => (upTo u (radialTarget K w u g) t).fd (C g)) (w.field K) := fun t => (hU t).dist hC
  have hS : NullMeasurableSet ({g | c.available K w g} ∩ ⋂ n : ℕ, ⋃ q : ℚ, if (q : ℝ).toNNReal ∈ Icc a b then
      {g | (upTo u (radialTarget K w u g) (q : ℝ).toNNReal).fd (C g) < 1 / ((n : ℝ) + 1)} else ∅) (w.field K) := by
    refine hav.inter (NullMeasurableSet.iInter fun n => NullMeasurableSet.iUnion fun q => ?_)
    split_ifs with h
    · exact nullMeasurableSet_lt (hD _) aemeasurable_const
    · exact MeasurableSet.empty.nullMeasurableSet
  refine hS.congr ?_
  filter_upwards [(N51_1Fin.Tre.pth_of h35 hK hw hu).run] with g hg
  refine propext ?_
  have hr : Continuous (radialTarget K w u g).tip := (hg : N49_3Fin.Run _ (radialTarget K w u g)).gen.tip0
  constructor
  · rintro ⟨ha, h⟩
    obtain ⟨t, ht, e⟩ := (reach_iff hu hr (C g) hab).2 fun n => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 h n)
      split_ifs at hq with h1
      · exact ⟨q, h1, hq⟩
      · exact absurd hq (notMem_empty g)
    refine ⟨t, ht, ha, map_cancel (out_cont hu) (out_injective hu) (e.trans ?_)⟩
    exact ite_eq_left ha
  · rintro ⟨t, ht, ha, e⟩
    have e1 : C g = (cut c K w u g).map (toOut u) := ite_eq_left ha
    refine ⟨ha, mem_iInter.2 fun n => ?_⟩
    obtain ⟨q, h1, h2⟩ := (reach_iff hu hr (C g) hab).1 ⟨t, ht, by rw [e1, ← e]; rfl⟩ n
    refine mem_iUnion.2 ⟨q, ?_⟩
    rw [ite_eq_left h1]; exact h2

/-! ### The old bank and the late comparisons -/

/-- **The old bank from a positive time on is the end of the bank of each late comparison.** -/
theorem late_out {d : Fusion} (h : N65_2Fin.Good d) (hG : N60_4Fin.Good d) (hZ : N60_4Fin.oldShape d (oldBanks d)) (s : Side) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t₀ < Fusion.time d, ∀ t ∈ Ioo t₀ (Fusion.time d), ∀ c, represents c d.K d.w d.u d.g t → N60_3Fin.Late d c t →
      ∃ p ∈ Icc (0 : ℝ) 1, ((oldBanks d s).part x 1).map (coverOut d.u) = (outB d.u (c.banks d.K d.w d.u d.g) s).part p 1 := by
  obtain ⟨t₀, h0, h1⟩ := N60_4Fin.late_band hG hZ s hx
  refine ⟨t₀, h0, fun t ht c hrep hL => ?_⟩
  obtain ⟨W, hW⟩ := N60_4Fin.lifted hG.fused hL
  have hsub : (W s).trace ⊆ (coverTrace d.u ((Fusion.r d).arc t)).trace :=
    (show (_ : Curve).trace ⊆ BankPair.rim _ by cases s; exacts [subset_union_left, subset_union_right]).trans (rim_trace (pre_of_ordered hW.enc.1))
  have hne : ∀ x ∈ (W s).trace, x ≠ pt 0 := fun x hx => by
    obtain ⟨τ, -, e⟩ := N65_2Fin.arc_spots h hG.fused hL.lt.le (hsub hx)
    rw [e, N65_2Fin.spot_wp]; exact N57_2Fin.wp_ne _
  have hcont : ContinuousOn (coverOut d.u) (W s).trace := fun x hx => (N59_2Fin.continuousAt_coverOut h.pos (hne x hx)).continuousWithinAt
  have hdisk : ContinuousOn (coverDisk d.u) (W s).trace := fun x hx => (N60_4Fin.cover_cont d.u (hne x hx)).continuousWithinAt
  have hinj : InjOn (coverOut d.u) (W s).trace := fun x hx y hy e =>
    hW.inj (walk_closed s hx) (walk_closed s hy) (out_injective h.pos e)
  obtain ⟨p, hp, e⟩ := N65_2Fin.suffix_on hcont hinj (h1 t ht c W hrep hW).1
  refine ⟨p, hp, ?_⟩
  have e1 : outB d.u (c.banks d.K d.w d.u d.g) s = (W s).map (coverOut d.u) := by
    rw [← hW.proj]
    exact map_comp hdisk (out_cont h.pos).continuousOn
  rw [e1, ← e]

end IGBlueprint.Lib.N65_4Fin
