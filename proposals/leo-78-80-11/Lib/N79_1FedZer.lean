import IGBlueprint.Lib.N79_1FedZcp

/-!
# `follows_edge` of node 79.1: `ZeroStep`

`zev_of_cap`: a path whose first cap starts along the edge line is in the event `Zev`. `zev_ae`: almost every path is. `zero_of`: `ZeroStep` from
`BeginStep` and `ChartStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N24_2Fin (cod Gp Rm Rm_eq)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {x r₁ κ κ₀ δ : ℝ} {G : Radial → Curve} {y : DiskPair} {Υ : ℂ → ℂ} {c ε : ℚ}

/-- **From the first cap to the event.** -/
theorem zev_of_cap (hI : I.marked) (ht : TipRead I) (hy : Nice p I x G y.1) (ho : Opn o) (ha : o.a = y.1.atCut (refWord p I) 0)
    (hreg : N24_1Fin.Reg o (y.1.rest 0)) (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ)
    (hf : FitZ p I r₁ y.1 o Υ δ c ε)
    (hcap : ∃ v ∈ Ioc (0:ℝ) 1, Runs Υ 0 δ (o.cut (y.1.rest 0)) (rdR p I c ε I.driver (readHalf p I c ε y.2)) 0 v) :
    y ∈ Zev p I r₁ G I.driver := by
  have hr := hy.rn
  have hA := hr.run.gen
  have hv := ho.valid
  have hz : 0 < o.z.im := by rw [ho.im]; exact one_pos
  obtain ⟨τ, Pt, hP⟩ := RefLine.path hy.line
  -- a short time
  obtain ⟨ρ, hρ, hW⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := 0)) κ₀ hκ
  obtain ⟨D₀, d1, d2⟩ := exists_between (show (0:ℝ) < min (κ₀^2) ρ from lt_min (by positivity) hρ)
  have d3 := d2.trans_le (min_le_left _ _)
  have d4 := d2.trans_le (min_le_right _ _)
  set D : ℝ≥0 := ⟨D₀, d1.le⟩ with hD
  have hDr : (D : ℝ) = D₀ := rfl
  have hn : NearAll o y.1 0 D := fun v hv => by
    have h1 : (v : ℝ) ≤ D₀ := NNReal.coe_le_coe.2 hv
    refine near_pts hcn hA ho (by rw [ha]; rfl) hreg hκ h80 h61 (h1.trans d3.le) fun u hu => ?_
    have h2 : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 hu
    have := hW (x := 0 + u) (by rw [NNReal.dist_eq, zero_add, NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg]; exact (h2.trans h1).trans_lt d4)
    rw [Real.dist_eq] at this; exact this.le
  obtain ⟨T1, T2, T3, -⟩ := hreg.exit_spec hv.2.2.1 ho.rpos
  set T : ℝ≥0 := o.time (y.1.rest 0) with hTd
  have hT0 : (0:ℝ) < T := by exact_mod_cast T1
  have hτ0 : (0:ℝ) < τ := by exact_mod_cast hP.pos
  have hcapz : ∀ w : ℝ, capP o (y.1.rest 0) w = zP o y.1 0 ((T : ℝ) * w).toNNReal := fun w => rfl
  -- the piece in the cap
  obtain ⟨v, hv', hrun⟩ := hcap
  have hc := hf.cht
  have hγ0 := (capP_facts hv hreg).1
  obtain ⟨t₂, a1, a2, a3, a4, a5⟩ := param_begin hγ0 hc.cht hv' hrun (m₂ := min (D₀ / T) (τ / T)) (lt_min (by positivity) (by positivity))
  have c1 : (T : ℝ) * t₂ < D₀ := by
    have := a2.trans_le (min_le_left _ _); rwa [lt_div_iff₀' hT0] at this
  have c2 : (T : ℝ) * t₂ < τ := by
    have := a2.trans_le (min_le_right _ _); rwa [lt_div_iff₀' hT0] at this
  have hsub : Icc 0 t₂ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right a3
  have hcont : ContinuousOn (capP o (y.1.rest 0)) (Icc 0 t₂) := hγ0.mono hsub
  have hEq := chart_path hI ht hA hz hP hn hc hT0 le_rfl a1 (by rw [hDr]; exact c1.le) (by rw [NNReal.coe_zero, zero_add]; exact c2.le)
    (fun u hu => (a4 u hu).1) hcont
  obtain ⟨b', b1, b2, b3⟩ := piece_zero hP (b := T * t₂) (mul_pos hT0 a1) c2
  have hγ : ContinuousOn (fun w => pt (Υ (capP o (y.1.rest 0) (0 + (t₂ - 0) * w)))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (hc.cht.diff.continuousOn.comp (hcont.comp (by fun_prop) fun w hw => aff_in a1.le hw)
      fun w hw => (a4 _ (aff_in a1.le hw)).1)
  have h7 : (G y.1).part 0 b' = (Curve.ofFun fun w => pt (Υ (capP o (y.1.rest 0) (0 + (t₂ - 0) * w)))).map rot := by
    rw [b3, N47_2Fin.map_ofFun hγ N79_1Edge.continuous_rot.continuousOn]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun w hw => ?_
    have h8 := hEq (aff_in a1.le hw)
    show pt _ = rot (pt _)
    rw [N79_1Edge.rot_pt]
    refine congrArg pt (Eq.trans ?_ h8.symm)
    show Pt _ = Pt _
    rw [zero_add, show (T : ℝ) * (0 + (t₂ - 0) * w) = T * t₂ * w by ring]
  have h8 : ((G y.1).part 0 b').subarc ((rdR p I c ε I.driver (readHalf p I c ε y.2)).map rot) := by
    rw [h7]; exact N60_1Fin.subarc_map a5 N79_1Edge.continuous_rot.continuousOn
  obtain ⟨b, e1, e2⟩ := exists_rat_btwn b1
  exact ⟨c, ε, b, hf.ok, by exact_mod_cast e1, e2.trans b2, N63_1Fin.subarc_trans (N79_1Pos.part_subarc _ le_rfl e1.le e2.le b1) h8⟩

/-- A chart at the start. -/
theorem start_chart (hCh : ChartStep) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {r : Radial} (hr : Rn p I r) (hv : o.valid)
    (ha : o.a = r.atCut (refWord p I) 0) (hcal : o.calibration p.q 0 (refC p) = 0) : ∃ (Υ : ℂ → ℂ) (δ : ℝ), IsCht p I r 0 o Υ (0 : ℝ) δ := by
  have hA := hr.run.gen
  refine hCh p I hp hI hs ht r 0 o hA hv (by rw [ha]; rfl) (by rw [ha]; rfl) hcal 0 (by rw [abs_zero]; exact hv.2.1) ?_
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, |x| < 3 * o.R := (continuous_abs.continuousAt).eventually_lt_const (by rw [abs_zero]; linarith [hv.2.1])
  filter_upwards [h1] with x hx
  rw [capT_real hv hx, N23_1.radialCoverInv_zero hA.cont (hA.gen0 0) (by simp), Complex.ofReal_im]

/-- **The event of the start has probability one.** -/
theorem zev_ae (h1 : BeginStep) (hCh : ChartStep) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I)
    {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 (refC p) L) (hr₁ : 0 < r₁) (hG : Measurable G)
    (hGl : ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r))
    (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) :
    ∀ᵐ y ∂L (refWord p I), y ∈ Zev p I r₁ G I.driver := by
  have hord := (ref_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ hord
  obtain ⟨K₀, hK₀, hK⟩ := N21_2Fin.exists_fibre hL.1
  have hN := nice_ae hp hI hs ht hL hGl
  have hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset := fun a ha => by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha
  have hS : NullMeasurableSet {y : DiskPair | Nice p I x G y.1 → y ∈ Zev p I r₁ G I.driver} (L (refWord p I)) := by
    refine (Zev_null (r₁ := r₁) (x := I.driver) hp hI ht hG _).congr ?_
    filter_upwards [hN] with y hy
    exact propext ⟨fun h _ => h, fun h => h hy⟩
  have key := fibre_ae hL hord hK (hN.mono fun y hy => hy.rn.gp) hc 0 hS fun r₀ hr₀ => by
    by_cases h : ∃ y₀ : Radial, Rn p I y₀ ∧ cod 0 y₀ = cod 0 r₀
    swap
    · exact Eventually.of_forall fun x y _ hy2 _ hy4 => absurd ⟨y.1, hy4.rn, hy2⟩ h
    obtain ⟨y₀, hy₀, he⟩ := h
    obtain ⟨o, ha, ho, hcal⟩ := exists_open hp (w := y₀.W 0) (v := y₀.V 0 0) (hy₀.leg 0)
    have ha' : o.a = y₀.atCut (refWord p I) 0 := ha
    obtain ⟨Υ, δ, hch⟩ := start_chart hCh hp hI hs ht hy₀ ho.valid ha' hcal
    obtain ⟨δ', c, ε, hfit⟩ := start_fit hp hI hs ht hy₀ ho.valid ha' hr₁ hch
    rw [← (same_of_cod hy₀.gp hr₀ he).cut, ← ha']
    filter_upwards [begin_cap h1 hp hL ho.valid hfit] with z hz y hgp hcod hR hy
    have hS : Same y₀ y.1 0 := same_of_cod hy₀.gp hgp (he.trans hcod.symm)
    rw [Rm_eq _ _ _ _ hgp.cset] at hR
    have hz1 : z.1 = y.1.rest 0 := by rw [← hR]
    have hz2 : y₀.rechart ((refWord p I).strength p.q) (chi p.q) 0 0 y.2 = z.2 := by
      rw [← hR]; exact N24_2Fin.rechart_congr hS.inv _ _ _ _
    rw [hz1] at hz
    exact zev_of_cap hI ht hy ho (ha'.trans (hS.cut _)) hz.1 hcn hκ h80 h61
      ⟨hS.chart hfit.cht, hfit.ok, hfit.cov, hfit.zero, hfit.word, hfit.edge⟩ (hz.2 y.2 hz2)
  filter_upwards [key, hN] with y a b using a b

/-- **The start.** -/
theorem zero_of (h1 : BeginStep) (h2 : ChartStep) : ZeroStep := by
  intro p I hp hI hs ht x hx L hL r hr
  obtain ⟨G, hG, hGl⟩ := ref_line p I hp hI hs ht x hx
  obtain ⟨κ, hκ, hcn⟩ := cap_near
  have hmid : x < mid I x ∧ mid I x < I.modulus := by unfold mid; constructor <;> linarith [hx.2]
  have hx' : mid I x ∈ Ioo 0 I.modulus := ⟨hx.1.trans hmid.1, hmid.2⟩
  have hκ0 : 0 < min (1/80) (κ / 62) := lt_min (by norm_num) (by positivity)
  have h61 : 61 * min (1/80) (κ / 62) < κ := by have := min_le_right (1/80) (κ / 62); linarith
  filter_upwards [zev_ae h1 h2 hp hI hs ht hL (lt_min hr hx'.1) hG hGl hcn hκ0 (min_le_left _ _) h61, nice_ae hp hI hs ht hL hGl]
    with y hy hN A hA h hh t htt hb h0
  have e : A = G y.1 := line_unique hI ht hN.rn.run.gen hA hN.line
  subst e
  subst h0
  obtain ⟨c, ε, b, k1, k2, k3, k4⟩ := hy
  have hb0 : (0:ℝ) < b := by exact_mod_cast k2
  have he := edge_is_read hp hI hs ht hx' k1.small (k1.lt.trans_le (min_le_right _ _)) (c := (c : ℝ)) hh
  rw [← he] at k4
  have hin : (Classical.epsilon (I.EdgeVersion p false c ε I.driver) (I.edgeField p h c ε)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
    by_contra hn
    have e1 : rdR p I c ε I.driver (I.edgeField p h c ε) = Curve.const (pt 0) := by unfold rdR; rw [ite_eq_right hn]
    rw [e1] at k4
    have h5 := sub_trace k4
    rw [N15_1.trace_part _ le_rfl hb0.le k3.le, N54_1Fin.trace_map_on N79_1Edge.continuous_rot.continuousOn] at h5
    have h6 : ∀ s ∈ Icc (0 : ℝ) b, (G y.1).run s = rot (pt 0) := fun s hs => by
      obtain ⟨q, hq, e⟩ := h5 ⟨s, hs, rfl⟩
      rw [N40_4Fin.const_trace] at hq
      rw [← e, mem_singleton_iff.1 hq]
    exact hb0.ne (hN.line.1 ⟨le_rfl, zero_le_one⟩ ⟨hb0.le, k3.le⟩ ((h6 0 ⟨le_rfl, hb0.le⟩).trans (h6 b ⟨hb0.le, le_rfl⟩).symm))
  refine ⟨c, ε, I.driver, 0, b, k1.pos, k1.small, k1.lt.trans_le (min_le_left _ _), k1.near, Or.inl ⟨rfl, rfl, rfl⟩, k1.ready, hb0, k3, ?_⟩
  rw [edgeLine_rdR hin]; exact k4

end IGBlueprint.Lib.N79_1Fed
