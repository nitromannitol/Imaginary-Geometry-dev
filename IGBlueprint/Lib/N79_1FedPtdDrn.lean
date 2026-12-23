import IGBlueprint.Lib.N79_1FedPtdDsp
import IGBlueprint.Lib.N79_1FedVrd
import IGBlueprint.Lib.N79_1FedTafFib

/-!
# Node 79.1: `DoorRun`

`doorRun_of`: shortly after the start the path of the disk kernel runs, at each contact with the flat side of a door, along a line of the field in the door. The path is read in the cap at its tip
(`near0`); there `contactStep` is used with the chart into the door (`door_spot_ae`). The constant of the cap is the constant of the door, because both are read from the same field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1Fed.Taf
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1FedCon (mem_disc)
open IGBlueprint.Lib.N79_1FedPsd (flatLine Reader)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {q st val c ε c' ε' κ κ₀ : ℝ} {f Ψ : ℂ → ℂ} {a : ℂ → ℝ}

theorem small_le (h : |c' - c| + ε' ≤ ε) : halfDisc c' ε' ≤ halfDisc c ε := fun ζ hζ => by
  obtain ⟨h1, h2⟩ := mem_disc.1 hζ
  refine mem_disc.2 ⟨h1, ?_⟩
  have e1 : ζ + ((c : ℝ) : ℂ) = (ζ + ((c' : ℝ) : ℂ)) - ((c' - c : ℝ) : ℂ) := by push_cast; ring
  have e2 := norm_sub_le (ζ + ((c' : ℝ) : ℂ)) ((c' - c : ℝ) : ℂ)
  rw [← e1, Complex.norm_real, Real.norm_eq_abs] at e2
  linarith

/-- The field in a smaller half disc. -/
theorem discRead_restrict (hf : Into c ε f a) (h : |c' - c| + ε' ≤ ε) (φ : DiskField) :
    restrictField (halfDisc c' ε') (discRead q st c ε f a φ) = discRead q st c' ε' f a φ := by
  have hs : ∀ ζ ∈ points (halfDisc c ε), ζ ∈ points (halfDisc c (2 * ε)) := fun ζ hζ => by
    obtain ⟨h1, h2⟩ := mem_disc.1 hζ
    exact mem_disc.2 ⟨h1, by linarith [norm_nonneg (ζ + (c : ℂ))]⟩
  have hb : ∀ ζ ∈ points (halfDisc c ε), ζ ∈ ball ((-c : ℝ) : ℂ) (2 * ε) := fun ζ hζ => by
    rw [mem_ball_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact (mem_disc.1 (hs ζ hζ)).2
  have hfc : ContinuousOn f (points (halfDisc c ε)) := hf.good.cht.diff.continuousOn.mono hb
  refine N21_2.restrictField_pullAdd (small_le h) ((hf.good.cht.diff.mono hb).const_mul Complex.I).cexp (hf.one.mono hs) (fun ζ hζ => ?_) ?_ φ
  · rw [N21_1Pair.points_diskWin, IGBlueprint.D, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hf.good.cht.up ζ (hb ζ hζ) (mem_disc.1 hζ).1
  · have h1 := Complex.continuous_re.comp_continuousOn hfc
    exact (continuousOn_const.mul h1).sub (continuousOn_const.mul ((h1.add continuousOn_const).add (hf.cont.mono hb)))

theorem good_nonneg {x r : ℝ} (h : N79_1Fed.Cha.Good Ψ x r) {z : ℂ} (hz : z ∈ ball (x : ℂ) r) (h0 : 0 ≤ z.im) : 0 ≤ (Ψ z).im := by
  rcases h0.eq_or_lt with h1 | h1
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    rw [e] at hz ⊢
    exact (h.cht.real _ (N79_1Fed.Cha.real_mem.1 hz)).ge
  · exact (h.cht.up z hz h1).le

/-- **`DoorRun`** for small `κ₀`. -/
theorem doorRun_of (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) : DoorRun κ₀ := by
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
      V c' ε' (discRead p.q st c' ε' f a x.2) = vals p.q p.ρ i ∧
      Hitg p.q (vals p.q p.ρ i) Ψ x₁ δ c' ε' (fun y => flatLine p.q (vals p.q p.ρ i) c' ε' y (discRead p.q st c' ε' f a x.2)) (o.cut x.1) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ?_
    by_cases h : ∃ Υ Ψ x₁ δ, DSpot p.q p.ρ o c ε f i c' ε' Υ Ψ x₁ δ
    · obtain ⟨Υ, Ψ, x₁, δ, S⟩ := h
      have hε' : 0 < ε' := by exact_mod_cast S.pos
      filter_upwards [door_spot_ae hp.1 hv hgr hm hst.symm hcal hf S.chart S.pos S.cov S.data (P := fun g => V c' ε' g = vals p.q p.ρ i)
        ((hV c' ε' hε').2 _) (F := fun y => flatLine p.q (vals p.q p.ρ i) c' ε' y) fun y h2 h3 => rdF_reads hp.1 h2 h3] with x hx _
        using ⟨Υ, Ψ, x₁, δ, S, hx⟩
    · exact .of_forall fun x h' => absurd h' h
  have h2 : ∀ᵐ x ∂L o.a, ∀ c' ε' : ℚ, 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → V c' ε' (discRead p.q st c' ε' f a x.2) = val := by
    refine ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ?_
    by_cases h : 0 < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε
    · filter_upwards [hB (fun g => V c' ε' (restrictField (halfDisc c' ε') g) = val) (((hV c' ε' h.1).2 val).mono fun g hg => by
        rw [N5_4.restrict_restrict (small_le h.2) disc_half]; exact hg)] with x hx _ _
      rwa [discRead_restrict hf h.2] at hx
    · exact .of_forall fun x a1 a2 => absurd ⟨a1, a2⟩ h
  filter_upwards [h1, h2, reg_ae hp.1.1 hL hv, h4] with x k1 k2 k3 ⟨hA, hi⟩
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
  obtain ⟨Υ, Ψ, x₁, δ, S, hval, hh⟩ := k1 i c' ε' hS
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
  obtain ⟨y, hy, t₁, t₂, l0, l1, l2, l3, l4, -, l6, l7⟩ := hitg_param g1 S.chart.good.cht hh ht0 hγ (by rw [g2]; exact_mod_cast hx0.symm)
    (fun e => by rw [e, Complex.norm_real, Real.norm_eq_abs] at g3; linarith) r1 (by exact_mod_cast hxε) hm.1
    (show (v₀ : ℝ) / T < min m₂ (2 * b / T) from lt_min hm.2 (by gcongr; linarith))
  have l4a := l4.trans_le (min_le_left _ _)
  have l4b := l4.trans_le (min_le_right _ _)
  have hdiv : ∀ u ∈ Icc (t₁ * T) (t₂ * T), u / T ∈ Icc t₁ t₂ := fun u hu => ⟨(le_div_iff₀ hT0).2 hu.1, (div_le_iff₀ hT0).2 hu.2⟩
  refine ⟨c', ε', y, e1', e2, hy.1, by rw [← hvv]; exact hy.2, t₁ * T, t₂ * T, fun u => Ψ (capP o x.1 (u / T)), mul_nonneg l0 hT0.le, (lt_div_iff₀ hT0).1 l2,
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

/-- **`DoorRun`** for some `κ > 0`. -/
theorem exists_doorRun : ∃ κ : ℝ, 0 < κ ∧ DoorRun κ := by
  obtain ⟨κ, hκ, hcn⟩ := cap_near
  exact ⟨min (1/80) (κ/62), lt_min (by norm_num) (by linarith), doorRun_of hcn (lt_min (by norm_num) (by linarith)) (min_le_left _ _)
    (by linarith [min_le_right (1/80 : ℝ) (κ/62)])⟩

end IGBlueprint.Lib.N79_1FedPtd
