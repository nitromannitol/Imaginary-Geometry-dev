import IGBlueprint.Lib.N79_1FedPtaTip
import IGBlueprint.Lib.N79_1FedPtdDrn
import IGBlueprint.Lib.N79_1FedPtcTxt
import IGBlueprint.Lib.N79_1FedPdsArc
import IGBlueprint.Lib.N40_2CorShort

/-!
# Part O1a of `LateDoorS` (node 79.1): `DoorRunS`

`doorRunS_of`: the proof of `N79_1FedPtd.doorRun_of`. The root which it finds is on the tip side of the contact (`tip_side`). For this the path of the cap is a simple curve from `0` to
the circle (`cap_path`), and the lines of the small half disc are simple curves which end on the half circle (`nice_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPta

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1Fed.Taf IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1FedPsd (flatLine Reader)
open IGBlueprint.Lib.N79_1FedPtc (DoorRunS)
open IGBlueprint.Lib.N79_1Clo (InHalf half_mem stopped_in)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {q C κ κ₀ : ℝ} {o : Opening} {r : Radial}

/-- The lines of the field in the small half disc are simple and end on the half circle. -/
def Nice (q v : ℝ) (c ε : ℚ) (g : Fld (halfDisc c ε)) : Prop := ∀ y : ℚ, |(y : ℝ) - c| < ε → ((N79_1FedPsd.flat v).word q (-(y : ℝ)) 0).ready →
  InHalf c ε y (flatLine q v c ε y g) ∧ ∀ z : ℂ, (flatLine q v c ε y g).run 1 = pt z → ‖z + ((c : ℝ) : ℂ)‖ = ε

theorem nice_ae (hq : flowing q) (v : ℝ) (c ε : ℚ) : ∀ᵐ h ∂(N79_1FedPsd.flat v).law, Nice q v c ε (restrictField (halfDisc c ε) h) := by
  refine ae_all_iff.2 fun y => ?_
  by_cases h : |(y : ℝ) - c| < ε ∧ ((N79_1FedPsd.flat v).word q (-(y : ℝ)) 0).ready
  · filter_upwards [(N79_1FedRwl.flat_spec hq v h.1 h.2).2, (N79_1FedPds.flat_facts hq h.2).2] with g g1 ⟨g2, g3, g4, g5⟩ _ _
    have k := stopped_in g2 g4 g5 h.1
    have e : flatLine q v c ε y (restrictField (halfDisc c ε) g) = ((N79_1FedPsd.flat v).line q (-(y : ℝ)) 0 g).through (halfD c ε)ᶜ := g1
    rw [e]
    exact ⟨k, fun z hz => line_end g3 g5 k.near hz⟩
  · exact .of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h

/-- The path of a cap is simple and in the closed half-plane. -/
theorem cut_ae (hq : flowing q) {J : Measure DiskPair} (hv : o.valid) (hg : o.graph q 0 C J)
    (hm : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q 0 C x.2)) J) : ∀ᵐ x ∂J, (o.cut x.1).Simple ∧ (o.cut x.1).trace ⊆ closure half := by
  have hleg := N24_1.opening_word_legal hv
  refine cap_transfer (Z := fun z => z.1.Simple ∧ z.1.trace ⊆ closure half) hq hv hg hm ?_
  filter_upwards [N37_4Fin.path_offl hq (N5_2.ready_of_legal hleg), N4_1.ae_paired_geom hq.1 hleg.1] with k k3 k4
  obtain ⟨h6, h7⟩ := through_piece k3.1 k4.1 hv.2.1
  exact ⟨h6, (sub_trace h7).trans k4.2⟩

/-- **The path of a cap in its own clock.** -/
theorem cap_path (hv : o.valid) (h : N24_1Fin.Reg o r) (hc : (o.cut r).Simple ∧ (o.cut r).trace ⊆ closure half) : Path (capP o r) o.R := by
  have g := N24_1Fin.geo_of_valid hv
  have hz : 0 < o.z.im := by linarith [g.z_big, g.R_pos]
  obtain ⟨s1, s2, -, s4⟩ := h.exit_spec g.z_big g.R_pos
  obtain ⟨g1, g2, g3⟩ := capP_facts hv h
  have hT0 : (0:ℝ) < o.time r := by exact_mod_cast s1
  have hle : ∀ t ∈ Icc (0:ℝ) 1, ((o.time r : ℝ) * t).toNNReal ≤ o.time r := fun t ht =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right hT0.le ht.2)
  refine ⟨g1, fun a ha b hb e => ?_, fun t ht => ?_, g2, fun t ht => ?_, g3⟩
  · have e1 : radialTip r.W ((o.time r : ℝ) * a).toNNReal = radialTip r.W ((o.time r : ℝ) * b).toNNReal := by
      rw [← N24_1Fin.f_inv hz (s4 _ (hle a ha)), ← N24_1Fin.f_inv hz (s4 _ (hle b hb))]; exact congrArg o.f e
    have e2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) (N40_2Cor.tip_injOn h g hc.1 (hle a ha) (hle b hb) e1)
    simp only [Real.coe_toNNReal _ (mul_nonneg hT0.le ha.1), Real.coe_toNNReal _ (mul_nonneg hT0.le hb.1)] at e2
    exact mul_left_cancel₀ hT0.ne' e2
  · have m : pt (capP o r t) ∈ (o.cut r).trace := by
      have e : (o.cut r).trace = _ := N4_1.trace_ofFun_closed (OnePoint.continuous_coe.comp_continuousOn g1)
      rw [e]; exact ⟨t, ht, rfl⟩
    obtain ⟨z, e, h0⟩ := half_mem (hc.2 m) (OnePoint.coe_ne_infty _)
    rw [OnePoint.coe_injective e]; exact h0
  · refine s2 _ (lt_of_le_of_ne (hle t ⟨ht.1, ht.2.le⟩) fun e => ?_)
    have e2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) e
    simp only [Real.coe_toNNReal _ (mul_nonneg hT0.le ht.1)] at e2
    nlinarith [ht.2]

/-- The side of the tip in the coordinate of the cover. -/
theorem side_lift (hv : o.valid) {w x₀ e : ℝ} (hw : o.a.w = w) (hx : |x₀| < o.R) (h : 0 < x₀ * e) : 0 < ((o.lift x₀).im - w) * e := by
  have hR := hv.2.1
  obtain ⟨h1, h2, -⟩ := N24_1.opening_real_gap o hR hv.2.2.1
  have m0 : (0:ℝ) ∈ Ioo (-(3 * o.R)) (3 * o.R) := ⟨by linarith, by linarith⟩
  have mx : x₀ ∈ Ioo (-(3 * o.R)) (3 * o.R) := ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
  rw [← hw]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have := h1 m0 mx a1
    simp only at this h2
    exact mul_pos (by linarith) a2
  · have := h1 mx m0 a1
    simp only at this h2
    exact mul_pos_of_neg_of_neg (by linarith) a2

/-- **`DoorRunS`** for small `κ₀`. -/
theorem doorRunS_of (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) : DoorRunS κ₀ := by
  intro p hp L hL w v hl hg c ε f a hf ho val hB b hb
  obtain ⟨o, ha, hO, hcal⟩ := exists_open hp hl
  obtain ⟨V, hV⟩ := N79_1FedVrd.valueRead
  have hv := hO.valid
  have h4 := tips_ae hp hL hg hl.1
  rw [← ha] at hB h4 ⊢
  set st := o.a.strength p.q with hst
  have hgr := N24_1.diskGraph_of_diskSurvival hp.1.1 hv (N24_1.diskSurvival_of_diskKernels hp.1.1 hL hv.1)
  have hm := read_meas hp.1.1 hL hv
  have h1 : ∀ᵐ x ∂L o.a, ∀ (i : Fin 4) (c' ε' : ℚ), (∃ Υ Ψ x₁ δ, DSpot p.q p.ρ o c ε f i c' ε' Υ Ψ x₁ δ) → ∃ Υ Ψ x₁ δ, DSpot p.q p.ρ o c ε f i c' ε' Υ Ψ x₁ δ ∧
      (V c' ε' (discRead p.q st c' ε' f a x.2) = vals p.q p.ρ i ∧ Nice p.q (vals p.q p.ρ i) c' ε' (discRead p.q st c' ε' f a x.2)) ∧
      Hitg p.q (vals p.q p.ρ i) Ψ x₁ δ c' ε' (fun y => flatLine p.q (vals p.q p.ρ i) c' ε' y (discRead p.q st c' ε' f a x.2)) (o.cut x.1) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ?_
    by_cases h : ∃ Υ Ψ x₁ δ, DSpot p.q p.ρ o c ε f i c' ε' Υ Ψ x₁ δ
    · obtain ⟨Υ, Ψ, x₁, δ, S⟩ := h
      have hε' : 0 < ε' := by exact_mod_cast S.pos
      filter_upwards [door_spot_ae hp.1 hv hgr hm hst.symm hcal hf S.chart S.pos S.cov S.data (P := fun g => V c' ε' g = vals p.q p.ρ i ∧ Nice p.q (vals p.q p.ρ i) c' ε' g)
        (((hV c' ε' hε').2 _).and (nice_ae hp.1 _ c' ε')) (F := fun y => flatLine p.q (vals p.q p.ρ i) c' ε' y) fun y h2 h3 => rdF_reads hp.1 h2 h3] with x hx _
        using ⟨Υ, Ψ, x₁, δ, S, hx⟩
    · exact .of_forall fun x h' => absurd h' h
  have h2 : ∀ᵐ x ∂L o.a, ∀ c' ε' : ℚ, 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → V c' ε' (discRead p.q st c' ε' f a x.2) = val := by
    refine ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ?_
    by_cases h : 0 < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε
    · filter_upwards [hB (fun g => V c' ε' (restrictField (halfDisc c' ε') g) = val) (((hV c' ε' h.1).2 val).mono fun g hg => by
        rw [N5_4.restrict_restrict (small_le h.2) disc_half]; exact hg)] with x hx _ _
      rwa [discRead_restrict hf h.2] at hx
    · exact .of_forall fun x a1 a2 => absurd ⟨a1, a2⟩ h
  filter_upwards [h1, h2, reg_ae hp.1.1 hL hv, h4, cut_ae hp.1 hv hgr hm] with x k1 k2 k3 ⟨hA, hi⟩ k5
  intro hsh v₀ hv0 hvb ξ hξc hT
  have hR := hv.2.1
  have hbr : (v₀ : ℝ) ≤ b := by exact_mod_cast hvb
  have hu0r : (0 : ℝ) < v₀ := by exact_mod_cast hv0
  -- the short time
  have hsh' : ∀ u : ℝ≥0, u ≤ ((2 * b : ℚ≥0) : ℝ≥0) → |x.1.W u - x.1.W 0| ≤ κ₀ := fun u hu => by
    have := short_all hA.cont hsh hu; simpa using this
  have hN : ∀ u : ℝ≥0, (u : ℝ) ≤ 2 * b → ‖o.inv (x.1.tip u)‖ < o.R ∧ 0 ≤ (o.inv (x.1.tip u)).im ∧
      ((radialCoverTip x.1.W u).im = 0 → (o.inv (x.1.tip u)).im = 0) ∧ capT o (o.inv (x.1.tip u)) = radialCoverTip x.1.W u := fun u hu =>
    near0 hcn hO k3 hκ h80 h61 (hu.trans hb) fun u' hu' => hsh' u' (hu'.trans (by rw [← NNReal.coe_le_coe]; push_cast; exact hu))
  obtain ⟨g1, g2, g3⟩ := capP_facts hv k3
  set T : ℝ := (o.time x.1 : ℝ) with hTd
  have g := N24_1Fin.geo_of_valid hv
  have hex := k3.exit_spec g.z_big g.R_pos
  have hT0 : 0 < T := by have := hex.1; rw [hTd]; exact_mod_cast this
  have hTl : (2 * b : ℝ) < T := by
    by_contra h
    have h1 := (hN (o.time x.1) (not_lt.1 h)).1
    exact absurd hex.2.2.1 (ne_of_lt h1)
  have hcap : ∀ s : ℝ, 0 ≤ s → capP o x.1 (s / T) = o.inv (x.1.tip s.toNNReal) := fun s hs => by
    unfold capP; rw [← hTd, mul_div_cancel₀ _ hT0.ne']
  -- the contact point
  have hξ2 : |ξ + c| < 2 * ε := by linarith [abs_nonneg (ξ + (c : ℝ))]
  have hfr : (f ξ).im = 0 := hf.good.cht.real ξ (by rwa [sub_neg_eq_add])
  have hfe : f ξ = (((f ξ).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hfr])
  obtain ⟨n1, n2, n3, n4⟩ := hN v₀ (by linarith)
  set x₀ : ℝ := (o.inv (x.1.tip v₀)).re with hx₀
  have hxe : o.inv (x.1.tip v₀) = x₀ := Complex.ext rfl (by rw [n3 (by rw [hT, hfr])]; simp)
  rw [hxe] at n1 n4
  have hxR : |x₀| < o.R := by rwa [Complex.norm_real, Real.norm_eq_abs] at n1
  have hξ : capT o x₀ = f ξ := n4.trans hT
  have hlift : (((o.lift x₀).im : ℝ) : ℂ) = f ξ := by rw [← capT_real hv (by linarith)]; exact hξ
  have hw0 : x.1.W 0 = w := by rw [k3.zero, ha]; rfl
  have hx0 : x₀ ≠ 0 := fun h0 => by
    have h1 := (hN 0 (by rw [NNReal.coe_zero]; linarith)).2.2.2
    have h2 := hcap 0 le_rfl
    rw [zero_div, g2, Real.toNNReal_zero] at h2
    rw [← h2, N23_1.radialCoverTip_zero hA.cont (N23_1Fin.AllGen.gen0 hA 0), hw0] at h1
    rw [h0, Complex.ofReal_zero, h1] at hξ
    exact (ho ξ hξ2 0).1 (by rw [← hξ]; simp)
  have hmark : ∀ n : ℤ, (o.lift x₀).im ≠ v + n * (2 * π) := fun n e => (ho ξ hξ2 n).2 (by rw [← hlift, e])
  have ht0 : (v₀ : ℝ) / T ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one hT0).2 (by linarith)⟩
  have hγ : capP o x.1 (v₀ / T) = x₀ := (hcap _ v₀.coe_nonneg).trans (by rw [Real.toNNReal_coe, hxe])
  obtain ⟨i, hw⟩ := arc_data (q := p.q) ha hv hg hxR hx0 (by simpa using hmark 0) (by simpa using hmark 1)
  obtain ⟨c', ε', e1, e2, e3, hS⟩ := exists_dspot hv hf hxR hξ hξc hw
  have e1' : 0 < ε' := by exact_mod_cast e1
  obtain ⟨Υ, Ψ, x₁, δ, S, ⟨hval, hnice⟩, hh⟩ := k1 i c' ε' hS
  have hvv : vals p.q p.ρ i = val := hval.symm.trans (k2 c' ε' e1' e2)
  obtain ⟨r1, r2⟩ := S.reads hv hxR hξ e3
  have hxm : (x₀ : ℂ) ∈ ball (x₁ : ℂ) δ := N79_1Fed.Cha.real_mem.2 r1
  have hxε : ‖Ψ x₀ + c'‖ < ε' := by rw [r2, ← Complex.ofReal_ratCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact e3
  -- the path stays in the small half disc
  have hev : ∀ᶠ s in 𝓝 ((v₀ : ℝ) / T), ‖Ψ (capP o x.1 s) + c'‖ < ε' := by
    have c1 : ContinuousAt (capP o x.1) ((v₀ : ℝ) / T) := g1.continuousAt (Icc_mem_nhds ht0.1 ht0.2)
    have c2 : ContinuousAt Ψ (capP o x.1 ((v₀ : ℝ) / T)) := by
      rw [hγ]; exact S.chart.good.cht.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hxm)
    exact ((c2.comp c1).add continuousAt_const).norm.eventually_lt_const (by show ‖Ψ (capP o x.1 ((v₀ : ℝ) / T)) + c'‖ < ε'; rw [hγ]; exact hxε)
  obtain ⟨m₁, m₂, hm, hmsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  obtain ⟨y, hy, t₁, t₂, l0, l1, l2, l3, l4, l5, l6, l7⟩ := hitg_param g1 S.chart.good.cht hh ht0 hγ (by rw [g2]; exact_mod_cast hx0.symm)
    (fun e => by rw [e, Complex.norm_real, Real.norm_eq_abs] at g3; linarith) r1 (by exact_mod_cast hxε) hm.1
    (show (v₀ : ℝ) / T < min m₂ (2 * b / T) from lt_min hm.2 (by gcongr; linarith))
  have l4a := l4.trans_le (min_le_left _ _)
  have l4b := l4.trans_le (min_le_right _ _)
  have hdiv : ∀ u ∈ Icc (t₁ * T) (t₂ * T), u / T ∈ Icc t₁ t₂ := fun u hu => ⟨(le_div_iff₀ hT0).2 hu.1, (div_le_iff₀ hT0).2 hu.2⟩
  -- the side of the root
  obtain ⟨n1', n2'⟩ := hnice y hy.1 hy.2
  have hside : 0 < x₀ * (ξ + y) := tip_side (cap_path hv k3 k5) S.chart.good S.pos S.cov n1' n2' hγ hx0 r1 r2 l0 l2 l3 l5 (fun s hs => (l6 s hs).1)
    (l7 t₁ t₂ le_rfl (l2.trans l3).le le_rfl)
  have hsign : 0 < ((f ξ).re - w) * (ξ + y) := by
    have e5 : (f ξ).re = (o.lift x₀).im := by rw [← hlift, Complex.ofReal_re]
    rw [e5]; exact side_lift hv (by rw [ha]; rfl) hxR hside
  refine ⟨c', ε', y, e1', e2, hy.1, by rw [← hvv]; exact hy.2, hsign, t₁ * T, t₂ * T, fun u => Ψ (capP o x.1 (u / T)), mul_nonneg l0 hT0.le, (lt_div_iff₀ hT0).1 l2,
    (div_lt_iff₀ hT0).1 l3, ?_, fun u hu => ?_, ?_⟩
  · have c1 : ContinuousOn (fun s => Ψ (capP o x.1 s)) (Icc t₁ t₂) :=
      S.chart.good.cht.diff.continuousOn.comp (g1.mono (Icc_subset_Icc l0 (l4b.le.trans ((div_le_one hT0).2 hTl.le)))) fun s hs => (l6 s hs).1
    exact c1.comp (by fun_prop) hdiv
  · have m := hdiv u hu
    obtain ⟨m1, m2⟩ := l6 _ m
    have hu0 : 0 ≤ u := (mul_nonneg l0 hT0.le).trans hu.1
    refine ⟨good_nonneg S.chart.good m1 m2, by exact_mod_cast hmsub ⟨l1.trans_le m.1, m.2.trans_lt l4a⟩, ?_⟩
    have hu2 : u ≤ 2 * b := hu.2.trans ((lt_div_iff₀ hT0).1 l4b).le
    rw [S.chart.comp _ m1, S.chart.cap.eq _ m1 m2, hcap u hu0]
    exact (hN u.toNNReal (by rw [Real.coe_toNNReal _ hu0]; exact hu2)).2.2.2.symm
  · have h7 := l7 t₁ t₂ le_rfl (l2.trans l3).le le_rfl
    rw [discRead_restrict hf e2, ← hvv]
    convert h7 using 1
    refine N32_3Fin.ofFun_congr fun u hu => ?_
    show pt (Ψ (capP o x.1 ((t₁ * T + (t₂ * T - t₁ * T) * u) / T))) = _
    rw [show (t₁ * T + (t₂ * T - t₁ * T) * u) / T = t₁ + (t₂ - t₁) * u by field_simp]

/-- **`DoorRunS`** for some `κ > 0`, the same as in `exists_doorRun`. -/
theorem exists_doorRunS : ∃ κ : ℝ, κ > 0 ∧ DoorRunS κ := by
  obtain ⟨κ, hκ, hcn⟩ := cap_near
  exact ⟨min (1/80) (κ/62), lt_min (by norm_num) (by linarith), doorRunS_of hcn (lt_min (by norm_num) (by linarith)) (min_le_left _ _)
    (by linarith [min_le_right (1/80 : ℝ) (κ/62)])⟩

/-- For each smaller `κ` too. -/
theorem exists_doorRunS_le : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → DoorRunS κ := by
  obtain ⟨κ, hκ, hcn⟩ := cap_near
  exact ⟨min (1/80) (κ/62), lt_min (by norm_num) (by linarith), fun κ' h0 h => doorRunS_of hcn h0 (h.trans (min_le_left _ _))
    (by linarith [h.trans (min_le_right (1/80 : ℝ) (κ/62))])⟩

end IGBlueprint.Lib.N79_1FedPta
