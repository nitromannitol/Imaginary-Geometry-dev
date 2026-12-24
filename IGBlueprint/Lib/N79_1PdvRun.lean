import IGBlueprint.Lib.N79_1PdvMrk
import IGBlueprint.Lib.N79_1FedSnfOne
import IGBlueprint.Lib.N79_1FedPtaDrn

/-!
# Second line of node 79.1: `DoorRunT κ`, the run of the path in the door

The proof of `N79_1FedPtaDrn.doorRunS_of` for the word with three marks. The opening is that of `N79_1FedSnf.exists_open`; the contacts are read in the kernel with the constant
`refC p + p.d` (`N79_1FedSnf.ae_shift`), for which the calibration is 0; the data near the contact are given by `arc_dataT`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pdv

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPtc
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedSnf IGBlueprint.Lib.N79_1Sty
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Edge (rot injective_rot)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.Lib.N24_2Fin (pc pd pd_pc cod Rm Rm_eq Gp)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

attribute [local instance] N22_1Fin.fldStd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1Fed.Taf IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1FedPsd (flatLine Reader)
open IGBlueprint.Lib.N79_1FedPtc (DoorRunS)
open IGBlueprint.Lib.N79_1Clo (InHalf half_mem stopped_in)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {κ κ₀ : ℝ} {o : Opening} {r : Radial}

/-- `N79_1Fed.Taf.near0` for the openings of any word. -/
theorem near0T (hn : CapNearS κ) (ho : Opg o) (h : N24_1Fin.Reg o r) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ κ₀^2) (hosc : ∀ u ≤ t, |r.W u - r.W 0| ≤ κ₀) :
    ‖o.inv (r.tip t)‖ < o.R ∧ 0 ≤ (o.inv (r.tip t)).im ∧ ((radialCoverTip r.W t).im = 0 → (o.inv (r.tip t)).im = 0) ∧
      capT o (o.inv (r.tip t)) = radialCoverTip r.W t := by
  have h1 := N23_1.radialCoverTip_small h.cont (h.gen t) hκ h80 ht hosc
  have h2 : 0 ≤ (radialCoverTip r.W t).im := N23_1.radialCoverTip_im_nonneg h.cont (h.gen t)
  have h3 := hn o ho _ h2 (by rw [← h.zero]; exact h1.trans_lt h61)
  rw [N23_1.radialCoverTip_exp h.cont (h.gen t)] at h3
  exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.2⟩

/-- **`DoorRunT`** for small `κ₀`. -/
theorem doorRunT_of (hcn : CapNearS κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) : DoorRunT κ₀ := by
  intro p hp L hL w v₀' v₁ v₂ hl k c ε f a hf ho val hB b hb
  obtain ⟨o, ha, hO⟩ := N79_1FedSnf.exists_open hl le_rfl
  have hcal : o.calibration p.q 0 (refC p + p.d) = 0 := by
    rw [← N79_1FedSnd.const_right p hp]; exact calib_force hp.1.1 hO.valid ha
  have hord := cutW_order hl.1
  obtain ⟨V, hV⟩ := N79_1FedVrd.valueRead
  have hv := hO.valid
  have hst : o.a.strength p.q = stT p := by rw [ha]; exact cutW_strength p _ _ _ _
  have hleg : o.a.legal := by rw [ha]; exact hl
  rw [← ha] at hB ⊢
  have hgr₀ := N24_1.diskGraph_of_diskSurvival hp.1.1 hv (N24_1.diskSurvival_of_diskKernels hp.1.1 hL hv.1)
  have hm₀ := read_meas hp.1.1 hL hv
  have h1 := ae_shift (P := fun x : DiskPair => ∀ (i : Fin 4) (c' ε' : ℚ), (∃ Υ Ψ x₁ δ, DSpot p.q p.ρ o c ε f i c' ε' Υ Ψ x₁ δ) → ∃ Υ Ψ x₁ δ, DSpot p.q p.ρ o c ε f i c' ε' Υ Ψ x₁ δ ∧
      (V c' ε' (discRead p.q (stT p) c' ε' f a x.2) = vals p.q p.ρ i ∧ N79_1FedPta.Nice p.q (vals p.q p.ρ i) c' ε' (discRead p.q (stT p) c' ε' f a x.2)) ∧
      Hitg p.q (vals p.q p.ρ i) Ψ x₁ δ c' ε' (fun y => flatLine p.q (vals p.q p.ρ i) c' ε' y (discRead p.q (stT p) c' ε' f a x.2)) (o.cut x.1)) hp.1.1 hL hleg fun L hL => by
    have hgr := N24_1.diskGraph_of_diskSurvival hp.1.1 hv (N24_1.diskSurvival_of_diskKernels hp.1.1 hL hv.1)
    have hm := read_meas hp.1.1 hL hv
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ?_
    by_cases h : ∃ Υ Ψ x₁ δ, DSpot p.q p.ρ o c ε f i c' ε' Υ Ψ x₁ δ
    · obtain ⟨Υ, Ψ, x₁, δ, S⟩ := h
      have hε' : 0 < ε' := by exact_mod_cast S.pos
      filter_upwards [door_spot_ae hp.1 hv hgr hm hst hcal hf S.chart S.pos S.cov S.data (P := fun g => V c' ε' g = vals p.q p.ρ i ∧ N79_1FedPta.Nice p.q (vals p.q p.ρ i) c' ε' g)
        (((hV c' ε' hε').2 _).and (N79_1FedPta.nice_ae hp.1 _ c' ε')) (F := fun y => flatLine p.q (vals p.q p.ρ i) c' ε' y) fun y h2 h3 => rdF_reads hp.1 h2 h3] with x hx _
        using ⟨Υ, Ψ, x₁, δ, S, hx⟩
    · exact .of_forall fun x h' => absurd h' h
  have h2 : ∀ᵐ x ∂L o.a, ∀ c' ε' : ℚ, 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → V c' ε' (discRead p.q (stT p) c' ε' f a (shift x.2 p.d)) = val := by
    refine ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ?_
    by_cases h : 0 < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε
    · filter_upwards [hB (fun g => V c' ε' (restrictField (halfDisc c' ε') g) = val) (((hV c' ε' h.1).2 val).mono fun g hg => by
        rw [N5_4.restrict_restrict (small_le h.2) disc_half]; exact hg)] with x hx _ _
      rwa [readT_eq hp hf, discRead_restrict hf h.2] at hx
    · exact .of_forall fun x a1 a2 => absurd ⟨a1, a2⟩ h
  filter_upwards [h1, h2, reg_ae hp.1.1 hL hv, N79_1FedPta.cut_ae hp.1 hv hgr₀ hm₀] with x k1 k2 k3 k5
  intro hsh u₀ hv0 hvb ξ hξc hT
  have hR := hv.2.1
  have hbr : (u₀ : ℝ) ≤ b := by exact_mod_cast hvb
  have hu0r : (0 : ℝ) < u₀ := by exact_mod_cast hv0
  -- the short time
  have hsh' : ∀ u : ℝ≥0, u ≤ ((2 * b : ℚ≥0) : ℝ≥0) → |x.1.W u - x.1.W 0| ≤ κ₀ := fun u hu => by
    have := short_all k3.cont hsh hu; simpa using this
  have hN : ∀ u : ℝ≥0, (u : ℝ) ≤ 2 * b → ‖o.inv (x.1.tip u)‖ < o.R ∧ 0 ≤ (o.inv (x.1.tip u)).im ∧
      ((radialCoverTip x.1.W u).im = 0 → (o.inv (x.1.tip u)).im = 0) ∧ capT o (o.inv (x.1.tip u)) = radialCoverTip x.1.W u := fun u hu =>
    near0T hcn hO k3 hκ h80 h61 (hu.trans hb) fun u' hu' => hsh' u' (hu'.trans (by rw [← NNReal.coe_le_coe]; push_cast; exact hu))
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
  obtain ⟨n1, n2, n3, n4⟩ := hN u₀ (by linarith)
  set x₀ : ℝ := (o.inv (x.1.tip u₀)).re with hx₀
  have hxe : o.inv (x.1.tip u₀) = x₀ := Complex.ext rfl (by rw [n3 (by rw [hT, hfr])]; simp)
  rw [hxe] at n1 n4
  have hxR : |x₀| < o.R := by rwa [Complex.norm_real, Real.norm_eq_abs] at n1
  have hξ : capT o x₀ = f ξ := n4.trans hT
  have hlift : (((o.lift x₀).im : ℝ) : ℂ) = f ξ := by rw [← capT_real hv (by linarith)]; exact hξ
  have hw0 : x.1.W 0 = w := by rw [k3.zero, ha]; rfl
  have hx0 : x₀ ≠ 0 := fun h0 => by
    have h1 := (hN 0 (by rw [NNReal.coe_zero]; linarith)).2.2.2
    have h2 := hcap 0 le_rfl
    rw [zero_div, g2, Real.toNNReal_zero] at h2
    rw [← h2, N23_1.radialCoverTip_zero k3.cont (k3.gen 0), hw0] at h1
    rw [h0, Complex.ofReal_zero, h1] at hξ
    exact ((off_all hord (ho ξ hξ2).1 (ho ξ hξ2).2 0).1 (by rw [← hξ]; simp))
  have hre : (o.lift x₀).im = (f ξ).re := by rw [← hlift, Complex.ofReal_re]
  have ht0 : (u₀ : ℝ) / T ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one hT0).2 (by linarith)⟩
  have hγ : capP o x.1 (u₀ / T) = x₀ := (hcap _ u₀.coe_nonneg).trans (by rw [Real.toNNReal_coe, hxe])
  obtain ⟨i, hw⟩ := arc_dataT ha hv hxR hx0 (by rw [hre]; exact (ho ξ hξ2).1) (by rw [hre]; exact (ho ξ hξ2).2)
  obtain ⟨c', ε', e1, e2, e3, hS⟩ := exists_dspot hv hf hxR hξ hξc hw
  have e1' : 0 < ε' := by exact_mod_cast e1
  obtain ⟨Υ, Ψ, x₁, δ, S, ⟨hval, hnice⟩, hh⟩ := k1 i c' ε' hS
  have hvv : vals p.q p.ρ i = val := hval.symm.trans (k2 c' ε' e1' e2)
  obtain ⟨r1, r2⟩ := S.reads hv hxR hξ e3
  have hxm : (x₀ : ℂ) ∈ ball (x₁ : ℂ) δ := N79_1Fed.Cha.real_mem.2 r1
  have hxε : ‖Ψ x₀ + c'‖ < ε' := by rw [r2, ← Complex.ofReal_ratCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact e3
  -- the path stays in the small half disc
  have hev : ∀ᶠ s in 𝓝 ((u₀ : ℝ) / T), ‖Ψ (capP o x.1 s) + c'‖ < ε' := by
    have c1 : ContinuousAt (capP o x.1) ((u₀ : ℝ) / T) := g1.continuousAt (Icc_mem_nhds ht0.1 ht0.2)
    have c2 : ContinuousAt Ψ (capP o x.1 ((u₀ : ℝ) / T)) := by
      rw [hγ]; exact S.chart.good.cht.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hxm)
    exact ((c2.comp c1).add continuousAt_const).norm.eventually_lt_const (by show ‖Ψ (capP o x.1 ((u₀ : ℝ) / T)) + c'‖ < ε'; rw [hγ]; exact hxε)
  obtain ⟨m₁, m₂, hm, hmsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  obtain ⟨y, hy, t₁, t₂, l0, l1, l2, l3, l4, l5, l6, l7⟩ := hitg_param g1 S.chart.good.cht hh ht0 hγ (by rw [g2]; exact_mod_cast hx0.symm)
    (fun e => by rw [e, Complex.norm_real, Real.norm_eq_abs] at g3; linarith) r1 (by exact_mod_cast hxε) hm.1
    (show (u₀ : ℝ) / T < min m₂ (2 * b / T) from lt_min hm.2 (by gcongr; linarith))
  have l4a := l4.trans_le (min_le_left _ _)
  have l4b := l4.trans_le (min_le_right _ _)
  have hdiv : ∀ u ∈ Icc (t₁ * T) (t₂ * T), u / T ∈ Icc t₁ t₂ := fun u hu => ⟨(le_div_iff₀ hT0).2 hu.1, (div_le_iff₀ hT0).2 hu.2⟩
  -- the side of the root
  obtain ⟨n1', n2'⟩ := hnice y hy.1 hy.2
  have hside : 0 < x₀ * (ξ + y) := N79_1FedPta.tip_side (N79_1FedPta.cap_path hv k3 k5) S.chart.good S.pos S.cov n1' n2' hγ hx0 r1 r2 l0 l2 l3 l5 (fun s hs => (l6 s hs).1)
    (l7 t₁ t₂ le_rfl (l2.trans l3).le le_rfl)
  have hsign : 0 < ((f ξ).re - w) * (ξ + y) := by
    have e5 : (f ξ).re = (o.lift x₀).im := by rw [← hlift, Complex.ofReal_re]
    rw [e5]; exact N79_1FedPta.side_lift hv (by rw [ha]; rfl) hxR hside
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
    rw [readT_eq hp hf, discRead_restrict hf e2, ← hvv]
    convert h7 using 1
    refine N32_3Fin.ofFun_congr fun u hu => ?_
    show pt (Ψ (capP o x.1 ((t₁ * T + (t₂ * T - t₁ * T) * u) / T))) = _
    rw [show (t₁ * T + (t₂ * T - t₁ * T) * u) / T = t₁ + (t₂ - t₁) * u by field_simp]

/-- **`DoorRunT κ`** for each small `κ`. -/
theorem exists_doorRunT : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → DoorRunT κ := by
  obtain ⟨κ, hκ, hcn⟩ := cap_near'
  exact ⟨min (1/80) (κ/62), lt_min (by norm_num) (by linarith), fun κ' h0 h => doorRunT_of hcn h0 (h.trans (min_le_left _ _))
    (by linarith [h.trans (min_le_right (1/80 : ℝ) (κ/62))])⟩

end IGBlueprint.Lib.N79_1Pdv
