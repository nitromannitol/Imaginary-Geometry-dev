import IGBlueprint.Lib.N79_1FedCod
import IGBlueprint.Lib.RepDiskUniq

/-!
# `follows_edge` of node 79.1: the law

`sev_of_cap`: a good path whose cap has good contacts is in the event `Sev`. `sev_ae`: almost every path of the disk kernel is in this event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N24_2Fin (cod Gp Rm Rm_eq)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {x r₁ κ κ₀ : ℝ} {G : Radial → Curve} {α : ℝ → ℝ} {s d : ℚ≥0} {y : DiskPair}

/-- What is used of a path and its line. -/
structure Nice (p : PairParameters) (I : AnnularCut) (x : ℝ) (G : Radial → Curve) (r : Radial) : Prop where
  rn : Rn p I r
  line : RefLine I x r (G r)

/-- The driver is near on all times. -/
theorem short_all {r : Radial} (hc : Continuous r.W) (h : Short κ₀ s d r) {u : ℝ≥0} (hu : u ≤ ((2 * d : ℚ≥0) : ℝ≥0)) :
    |r.W ((s : ℝ≥0) + u) - r.W s| ≤ κ₀ :=
  rat_all (s := 2 * d) (C := {u : ℝ≥0 | |r.W ((s : ℝ≥0) + u) - r.W s| ≤ κ₀}) (isClosed_le ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).abs continuous_const) h hu

/-- The base in coordinates. -/
theorem base_re {z : ℂ} (h : pt z ∈ I.base) : z.re = 0 := by
  obtain ⟨w, hw, e⟩ := h
  rw [← OnePoint.coe_injective e]; exact hw

/-- The radial time of a contact. -/
theorem contact_time (hr : Rn p I y.1) (hA : RefLine I x y.1 (G y.1)) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (hb : (G y.1).run t ∈ I.base) (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))) :
    ∃ (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ) (u₀ : ℝ≥0), Rp I x y.1 (G y.1) τ Pt ∧ u₀ < τ ∧ (G y.1).run t = pt (Pt u₀) ∧ (Pt u₀).re = 0 ∧
      radialCoverTip y.1.W u₀ = α (hgt G y t) := by
  obtain ⟨τ, Pt, hP⟩ := RefLine.path hA
  obtain ⟨φ, hφ⟩ := hP.clock
  have hmt : t ∈ unitInterval := ⟨ht.1, ht.2.le⟩
  have h1 := hφ ⟨t, hmt⟩
  set v := φ ⟨t, hmt⟩ with hv
  have hv1 : (v : ℝ) < 1 := by
    refine lt_of_le_of_ne v.2.2 fun e => ?_
    have h2 : φ ⟨t, hmt⟩ = φ 1 := Subtype.ext (e.trans (IGBlueprint.Lib.N46_1.iso_one φ).symm)
    have h3 := congrArg Subtype.val (φ.injective h2)
    exact ht.2.ne h3
  have hlt : (v : ℝ).toNNReal * τ < τ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ v.2.1]
    exact mul_lt_of_lt_one_left (by exact_mod_cast hP.pos) hv1
  have h4 : (Pt ((v : ℝ).toNNReal * τ)).re = 0 := base_re (I := I) (h1 ▸ hb)
  refine ⟨τ, Pt, _, hP, hlt, h1, h4, ?_⟩
  rw [edge_val hr.run.gen hr.cont hr.exp hα hP hlt.le h4]
  unfold hgt
  have h5 : (G y.1).run t = pt (Pt ((v : ℝ).toNNReal * τ)) := h1
  rw [h5]; rfl

/-- **From the cap to the event.** -/
theorem sev_of_cap (hCh : ChartStep) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hy : Nice p I x G y.1)
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y)))
    (ho : Opn o) (ha : o.a = y.1.atCut (refWord p I) s) (hcal : o.calibration p.q 0 (refC p) = 0)
    (hreg : N24_1Fin.Reg o (y.1.rest s)) (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) (hd : 0 < d) (hd2 : (2 * d : ℝ) ≤ κ₀^2)
    (hcap : ∀ (x₁ δ : ℝ) (Υ : ℂ → ℂ), IsCht p I y.1 s o Υ x₁ δ → x₁ ≠ 0 → OffT y.1 s (radialCoverInv y.1.W s (capT o x₁)) →
        ∀ t ∈ Ioo (0:ℝ) 1, capP o (y.1.rest s) t = x₁ → ∀ m₁ m₂ : ℝ, m₁ < t → t < m₂ → CapRun p I r₁ y.1 s o y.2 (y.1.rest s) t m₁ m₂) :
    y ∈ Sev p I r₁ κ₀ α G s d := by
  intro hsh t hn
  obtain ⟨htt, hb, hon, n, hoffn⟩ := hn
  have hr := hy.rn
  have hA := hr.run.gen
  obtain ⟨τ, Pt, u₀, hP, h3, hrun, hre, hT⟩ := contact_time hr hy.line ⟨htt.1.le, htt.2⟩ hb hα
  -- the time is in the window
  have hin : u₀ ∈ Icc (s : ℝ≥0) (s + d) := by
    have hK : IsCompact (radialCoverTip y.1.W '' Icc (s : ℝ≥0) (s + d)) := isCompact_Icc.image hr.cont
    have hcl : radialCoverTip y.1.W u₀ ∈ closure (radialCoverTip y.1.W '' Icc (s : ℝ≥0) (s + d)) := by
      rw [Metric.mem_closure_iff]
      intro e he
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
      obtain ⟨u, hu, hu'⟩ := hon m
      refine ⟨_, ⟨(s : ℝ≥0) + u, ⟨le_self_add, by gcongr⟩, rfl⟩, ?_⟩
      rw [tipZ_eq hA, ← hT] at hu'
      rw [dist_comm, dist_eq_norm]; exact hu'.trans_lt hm
    obtain ⟨u, hu, e⟩ := hK.isClosed.closure_subset hcl
    rwa [← hr.inj e]
  -- it is not read into the past
  have hoff : OffT y.1 s (radialCoverTip y.1.W u₀) := by
    have hexp : Continuous fun u : ℝ≥0 => Complex.exp (Complex.I * radialCoverTip y.1.W u) :=
      Complex.continuous_exp.comp (continuous_const.mul hr.cont)
    refine (offT_iff hr.exp _).2 fun u hu e => ?_
    have h4 := rat_all (s := s) (C := {u : ℝ≥0 | 1 / ((n : ℝ) + 1) ≤ ‖Complex.exp (Complex.I * radialCoverTip y.1.W u) -
        Complex.exp (Complex.I * α (hgt G y t))‖}) (isClosed_le continuous_const (hexp.sub continuous_const).norm)
      (fun u hu => by have := hoffn u hu; rw [tipZ_eq hA] at this; exact this) hu
    have h5 : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [mem_ofPred_eq, ← hT, e, hr.exp, sub_self, norm_zero] at h4
    linarith
  have hne : (s : ℝ≥0) ≠ u₀ := fun e => hoff s le_rfl 0 (by rw [e]; simp)
  have hd' : (0 : ℝ≥0) < d := by exact_mod_cast hd
  have hnear : NearAll o y.1 s ((2 * d : ℚ≥0) : ℝ≥0) := fun v hv =>
    near_pts hcn hA ho (by rw [ha]; rfl) hreg hκ h80 h61 ((show (v : ℝ) ≤ ((2 * d : ℚ≥0) : ℝ≥0) from by exact_mod_cast hv).trans (by push_cast; exact hd2))
      fun u hu => short_all hA.cont hsh (hu.trans hv)
  obtain ⟨c, ε, z, a, b, k1, k2, k3, k4, k5, k6⟩ := run_of_cap hCh hp hI hs ht hr hy.line.1 hP ho ha hcal hreg hnear hcap
    (lt_of_le_of_ne hin.1 hne) (hin.2.trans_lt (by push_cast; gcongr; exact lt_mul_of_one_lt_left hd' (by norm_num))) h3 hre hoff
    ⟨htt.1.le, htt.2.le⟩ hrun
  exact ⟨c, ε, z, a, b, k1, k2, k3, k4, k5, k6⟩

/-- Almost every path of the disk kernel is nice. -/
theorem nice_ae (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels p.q 0 (refC p) L) (hGl : ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r)) :
    ∀ᵐ y ∂L (refWord p I), Nice p I x G y.1 := by
  have h1 : ∀ᵐ y ∂L (refWord p I), RefLine I x y.1 (G y.1) := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => RefLine I x r (G r)) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ (ref_legal hp hI hs ht).1).1.1, zero_div]; exact hGl
  filter_upwards [h1, ae_rn hp hI hs ht hL] with y a b using ⟨b, a⟩

/-- **The event has probability one.** -/
theorem sev_ae (h1 : ContactStep) (hCh : ChartStep) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I)
    {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 (refC p) L) (hr₁ : 0 < r₁) (hG : Measurable G)
    (hGl : ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r)) (hαc : Continuous α)
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y)))
    (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) (hd : 0 < d) (hd2 : (2 * d : ℝ) ≤ κ₀^2) :
    ∀ᵐ y ∂L (refWord p I), y ∈ Sev p I r₁ κ₀ α G s d := by
  have hord := (ref_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ hord
  obtain ⟨K₀, hK₀, hK⟩ := N21_2Fin.exists_fibre hL.1
  have hN := nice_ae hp hI hs ht hL hGl
  have hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset := fun a ha => by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha
  have hS0 : NullMeasurableSet (Sev p I r₁ κ₀ α G s d) (L (refWord p I)) :=
    Sev_null hp hI ht hαc hG _ (N24_2Fin.stdAe_pair (hc _ hord))
  have hS : NullMeasurableSet {y : DiskPair | Nice p I x G y.1 → y ∈ Sev p I r₁ κ₀ α G s d} (L (refWord p I)) := by
    refine hS0.congr ?_
    filter_upwards [hN] with y hy
    exact propext ⟨fun h _ => h, fun h => h hy⟩
  have key := fibre_ae hL hord hK (hN.mono fun y hy => hy.rn.gp) hc s hS fun r₀ hr₀ => by
    by_cases h : ∃ y₀ : Radial, Rn p I y₀ ∧ cod s y₀ = cod s r₀
    swap
    · exact Eventually.of_forall fun x y _ hy2 _ hy4 => absurd ⟨y.1, hy4.rn, hy2⟩ h
    obtain ⟨y₀, hy₀, he⟩ := h
    obtain ⟨o, ha, ho, hcal⟩ := exists_open hp (w := y₀.W s) (v := y₀.V 0 s) (hy₀.leg s)
    have ha' : o.a = y₀.atCut (refWord p I) s := ha
    rw [← (same_of_cod hy₀.gp hr₀ he).cut, ← ha']
    filter_upwards [cap_contact h1 hp hI hs ht hL hy₀ ho.valid ha' hr₁] with z hz y hgp hcod hR hy
    have hS : Same y₀ y.1 s := same_of_cod hy₀.gp hgp (he.trans hcod.symm)
    rw [Rm_eq _ _ _ _ hgp.cset] at hR
    have hz1 : z.1 = y.1.rest s := by rw [← hR]
    have hz2 : y₀.rechart ((refWord p I).strength p.q) (chi p.q) 0 s y.2 = z.2 := by
      rw [← hR]; exact N24_2Fin.rechart_congr hS.inv _ _ _ _
    rw [hz1] at hz
    refine sev_of_cap hCh hp hI hs ht hy hα ho (ha'.trans (hS.cut _)) hcal hz.1 hcn hκ h80 h61 hd hd2 ?_
    intro x₁ δ Υ hc hx0 hoff t htt hrun m₁ m₂ hm₁ hm₂
    refine hS.run (hz.2 y.2 hz2 x₁ δ Υ (hS.symm.chart hc) hx0 ?_ t htt hrun m₁ m₂ hm₁ hm₂)
    rw [hS.cover]; exact hS.symm.off hoff
  filter_upwards [key, hN] with y a b using a b

end IGBlueprint.Lib.N79_1Fed
