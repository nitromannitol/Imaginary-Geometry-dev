import IGBlueprint.Lib.N79_1FedSnfFib
import IGBlueprint.Lib.N79_1FedSnfZst
import IGBlueprint.Lib.N79_1FedZer
import IGBlueprint.Lib.N79_1FedBeg

/-!
# Second line of node 79.1: the start

`begin_cap`, `zev_ae`: as in `N79_1FedZcp`, `N79_1FedZer`; almost every path of `L (foreWord p I)` starts along the edge line from the force.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N24_2Fin (cod Gp Rm Rm_eq)
open IGBlueprint.Lib.N79_1FedSnd (RefLineAt)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {x r₁ κ κ₀ δ : ℝ} {G : Radial → Curve} {y : DiskPair} {r : Radial} {Υ : ℂ → ℂ} {c ε : ℚ}

/-- **The start of the path of the first cap.** -/
theorem begin_cap (hp : p.good) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 (refC p + p.d) L) (hv : o.valid)
    (hf : FitZ p I r₁ r o Υ δ c ε) :
    ∀ᵐ y ∂L o.a, N24_1Fin.Reg o y.1 ∧ ∀ φ : DiskField, r.rechart ((refWord p I).strength p.q) (chi p.q) 0 0 φ = y.2 →
      ∃ v ∈ Ioc (0:ℝ) 1, N79_1Fed.Runs Υ 0 δ (o.cut y.1) (rdS p I c ε I.force (readHalf p I c ε φ)) 0 v := by
  have hg := N24_1.diskGraph_of_diskSurvival hp.1.1 hv (N24_1.diskSurvival_of_diskKernels hp.1.1 hL hv.1)
  have hm := read_meas hp.1.1 hL hv
  have hleg := N24_1.opening_word_legal hv
  have hε : (0:ℝ) < ε := by exact_mod_cast hf.ok.pos
  obtain ⟨Φ, a, hB, hfl⟩ := hf.cht.field c ε hε hf.ok.small hf.cov
  have hk := beginStep p.q hp.1 o.word hleg (stp p I c ε) (stp_valid p I c ε) _ _ I.force hf.edge
    Υ Φ a δ c ε hf.cht.cht hB (by have := hf.zero; rwa [Complex.ofReal_zero] at this) hf.ok.near hf.word hf.ok.ready _ (rdS_reads hp hf.ok)
  have h5 : ∀ᵐ k ∂paired p.q o.word, (fun z : Curve × Fld (hCap (2*o.R)) =>
      ∃ v ∈ Ioc (0:ℝ) 1, N79_1Fed.Runs Υ 0 δ z.1 (rdS p I c ε I.force (coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) z.2)) 0 v)
        (k.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) k.2) := by
    filter_upwards [hk, N37_4Fin.path_offl hp.1 (N5_2.ready_of_legal hleg), N4_1.ae_paired_geom hp.1.1 hleg.1] with k k1 k2 k3
    show ∃ v ∈ Ioc (0:ℝ) 1, N79_1Fed.Runs Υ 0 δ (k.1.through _) (rdS p I c ε I.force (coordField _ Φ a (chi p.q) (restrictField _ k.2))) 0 v
    rw [coord_restS hv hf.cht hB]
    obtain ⟨v, hv', b1, b2⟩ := k1
    have hT := N37_3.firstTime_mem k.1 (outerCircle o.R)
    have hTv : k.1.firstTime (outerCircle o.R) * v ≤ v := mul_le_of_le_one_left hv'.1.le hT.2
    have e : (k.1.through (outerCircle o.R)).part 0 v = k.1.part 0 (k.1.firstTime (outerCircle o.R) * v) :=
      N65_4Fin.through_part k.1 (outerCircle o.R) ⟨hv'.1.le, hv'.2⟩
    have hsub : ((k.1.through (outerCircle o.R)).part 0 v).subarc (k.1.part 0 v) := by
      rw [e]; exact N79_1Pos.part_subarc _ le_rfl (mul_nonneg hT.1 hv'.1.le) hTv hv'.1
    have hin : ∀ t ∈ Icc (0:ℝ) v, ∃ z ∈ ball ((0:ℝ) : ℂ) δ, 0 ≤ z.im ∧ (k.1.through (outerCircle o.R)).run t = pt z := fun t ht => by
      have h4 : (k.1.through (outerCircle o.R)).run t ∈ ((k.1.through (outerCircle o.R)).part 0 v).trace := by
        rw [N15_1.trace_part _ le_rfl hv'.1.le hv'.2]; exact ⟨t, ht, rfl⟩
      have h6 := sub_trace hsub h4
      rw [N15_1.trace_part _ le_rfl hv'.1.le hv'.2] at h6
      obtain ⟨t', ht', e'⟩ := h6
      rw [← e']; exact b1 t' ht'
    refine ⟨v, hv', hin, N63_1Fin.subarc_trans (N60_1Fin.subarc_map hsub ?_) b2⟩
    rw [N15_1.trace_part _ le_rfl hv'.1.le hv'.2]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, -, e'⟩ := b1 t ht
    rw [e']
    refine ContinuousAt.continuousWithinAt ?_
    have h6 : ContinuousAt Υ z := hf.cht.cht.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
    exact OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp h6)
  filter_upwards [cap_transfer (Z := fun z => ∃ v ∈ Ioc (0:ℝ) 1, N79_1Fed.Runs Υ 0 δ z.1 (rdS p I c ε I.force (coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) z.2)) 0 v)
    hp.1 hv hg hm h5, reg_ae hp.1.1 hL hv] with y hy hreg
  refine ⟨hreg, fun φ hφ => ?_⟩
  rw [hfl φ, hφ]; exact hy

/-- **From the first cap to the event.** -/
theorem zev_of_cap (hI : I.marked) (ht : TipRead I) (hy : Nice p I x G y.1) (ho : Opg o) (ha : o.a = y.1.atCut (foreWord p I) 0)
    (hreg : N24_1Fin.Reg o (y.1.rest 0)) (hcn : CapNearS κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ)
    (hf : FitZ p I r₁ y.1 o Υ δ c ε)
    (hcap : ∃ v ∈ Ioc (0:ℝ) 1, N79_1Fed.Runs Υ 0 δ (o.cut (y.1.rest 0)) (rdS p I c ε I.force (readHalf p I c ε y.2)) 0 v) :
    y ∈ Zev p I r₁ G I.force := by
  have hr := hy.rn
  have hA := hr.gen
  have hv := ho.valid
  have hz : 0 < o.z.im := by rw [ho.im]; exact one_pos
  obtain ⟨τ, Pt, hP⟩ := N79_1FedSnd.RefLineAt.path hy.line
  -- a short time
  obtain ⟨ρ, hρ, hW⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := 0)) κ₀ hκ
  obtain ⟨D₀, d1, d2⟩ := exists_between (show (0:ℝ) < min (κ₀^2) ρ from lt_min (by positivity) hρ)
  have d3 := d2.trans_le (min_le_left _ _)
  have d4 := d2.trans_le (min_le_right _ _)
  set D : ℝ≥0 := ⟨D₀, d1.le⟩ with hD
  have hDr : (D : ℝ) = D₀ := rfl
  have hn : NearAll o y.1 0 D := fun v hv => by
    have h1 : (v : ℝ) ≤ D₀ := NNReal.coe_le_coe.2 hv
    refine near_ptsS hcn hA ho (by rw [ha]; rfl) hreg hκ h80 h61 (h1.trans d3.le) fun u hu => ?_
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
  have hEq := chart_pathS hI ht hA hz hP hn hc hT0 le_rfl a1 (by rw [hDr]; exact c1.le) (by rw [NNReal.coe_zero, zero_add]; exact c2.le)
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
  have h8 : ((G y.1).part 0 b').subarc ((rdS p I c ε I.force (readHalf p I c ε y.2)).map rot) := by
    rw [h7]; exact N60_1Fin.subarc_map a5 N79_1Edge.continuous_rot.continuousOn
  obtain ⟨b, e1, e2⟩ := exists_rat_btwn b1
  exact ⟨c, ε, b, hf.ok, by exact_mod_cast e1, e2.trans b2, N63_1Fin.subarc_trans (N79_1Pos.part_subarc _ le_rfl e1.le e2.le b1) h8⟩

/-- A chart at the start. -/
theorem start_chart (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {r : Radial} (hr : Rs p I r) (hv : o.valid)
    (ha : o.a = r.atCut (foreWord p I) 0) (hcal : o.calibration p.q 0 (refC p + p.d) = 0) : ∃ (Υ : ℂ → ℂ) (δ : ℝ), IsChS p I r 0 o Υ (0 : ℝ) δ := by
  have hA := hr.gen
  refine chart_two hI ht hA hv (by rw [ha]; exact fore_strength p I) hcal (x₁ := 0) (by rw [abs_zero]; exact hv.2.1) ?_
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, |x| < 3 * o.R := (continuous_abs.continuousAt).eventually_lt_const (by rw [abs_zero]; linarith [hv.2.1])
  filter_upwards [h1] with x hx
  rw [capT_real hv hx, N23_1.radialCoverInv_zero hA.cont (hA.gen0 0) (by simp), Complex.ofReal_im]

/-- **The event of the start has probability one.** -/
theorem zev_ae (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I)
    {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 (refC p + p.d) L) (hr₁ : 0 < r₁) (hG : Measurable G)
    (hGl : ∀ᵐ r ∂radial p.q 0 (foreWord p I), RefLineAt I x r true (G r))
    (hcn : CapNearS κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) :
    ∀ᵐ y ∂L (foreWord p I), y ∈ Zev p I r₁ G I.force := by
  have hord := (fore_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (foreWord p I)) := hL.1.2 _ hord
  obtain ⟨K₀, hK₀, hK⟩ := N21_2Fin.exists_fibre hL.1
  have hN := nice_ae hp hI hs ht hL hGl
  have hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset := fun a ha => by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha
  have hS : NullMeasurableSet {y : DiskPair | Nice p I x G y.1 → y ∈ Zev p I r₁ G I.force} (L (foreWord p I)) := by
    refine (Zev_null (r₁ := r₁) (x := I.force) hp hI ht hG _).congr ?_
    filter_upwards [hN] with y hy
    exact propext ⟨fun h _ => h, fun h => h hy⟩
  have key := fibre_ae hL hord hK (hN.mono fun y hy => hy.rn.gp) hc 0 hS fun r₀ hr₀ => by
    by_cases h : ∃ y₀ : Radial, Rs p I y₀ ∧ cod 0 y₀ = cod 0 r₀
    swap
    · exact Eventually.of_forall fun x y _ hy2 _ hy4 => absurd ⟨y.1, hy4.rn, hy2⟩ h
    obtain ⟨y₀, hy₀, he⟩ := h
    obtain ⟨o, ha, ho, hcal⟩ := open_at hp hy₀ 0
    have ha' : o.a = y₀.atCut (foreWord p I) 0 := ha
    obtain ⟨Υ, δ, hch⟩ := start_chart hp hI hs ht hy₀ ho.valid ha' hcal
    obtain ⟨δ', c, ε, hfit⟩ := start_fit hp hI hs ht hy₀ ho.valid ha' hr₁ hch
    rw [← (same_of_cod hy₀.gp hr₀ he).cut, ← ha']
    filter_upwards [begin_cap hp hL ho.valid hfit] with z hz y hgp hcod hR hy
    have hS : Same y₀ y.1 0 := same_of_cod hy₀.gp hgp (he.trans hcod.symm)
    rw [Rm_eq _ _ _ _ hgp.cset] at hR
    have hz1 : z.1 = y.1.rest 0 := by rw [← hR]
    have hz2 : y₀.rechart ((refWord p I).strength p.q) (chi p.q) 0 0 y.2 = z.2 := by
      rw [← hR, ← fore_strength p I]; exact N24_2Fin.rechart_congr hS.inv _ _ _ _
    rw [hz1] at hz
    exact zev_of_cap hI ht hy ho (ha'.trans (hS.cut _)) hz.1 hcn hκ h80 h61
      ⟨same_chart hS hfit.cht, hfit.ok, hfit.cov, hfit.zero, hfit.word, hfit.edge⟩ (hz.2 y.2 hz2)
  filter_upwards [key, hN] with y a b using a b

end IGBlueprint.Lib.N79_1FedSnf
