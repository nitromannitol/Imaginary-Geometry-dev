import IGBlueprint.Lib.N27_3GeoArc
import IGBlueprint.Lib.N27_3GeoAvoid
import IGBlueprint.Lib.N27_3GeoChart
import IGBlueprint.Lib.N27_3GeoHeights
import IGBlueprint.Lib.N27_3GeoHit
import IGBlueprint.Lib.N27_3GeoImage
import IGBlueprint.Lib.N27_3GeoLand
import IGBlueprint.Lib.N27_3GeoLive
import IGBlueprint.Lib.N27_3GeoMark
import IGBlueprint.Lib.N27_3GeoSide
import IGBlueprint.Lib.N27_3GeoTime
import InteractingSLE.Spec.Supplement.Aux10FullLocal

/-! The receiver time and the chart of one contact below the critical weight
(part G1 of `shore_geometry`, node 27.3). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal Real Classical
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N27_3

open InteractingSLE InteractingSLE.MartChar.RealFlow N42_1GeomCarrier
open QuantumZipper (IsForwardSol fwdMap fwdMapInv)

variable {k : ℝ} {g : GatePair}

/-- The inside of the curve of the two lines, moved to the receiver's coordinate,
lies in the unbounded component of the complement of the receiver up to the
landing time. -/
theorem inside_notMem_fillH {A B : ℝ → ℂ} {s t x y : ℝ} {J E : Set ℂ} {u0 : ℝ}
    (hJ : IsJordanCurve J)
    (hJdef : J = A '' Icc 0 s ∪ B '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc x y)
    (hE : IsCompact E) (hEJ : ∀ z ∈ E, z + (x : ℂ) ∉ jordanIn J)
    (hJim : ∀ z ∈ J, 0 ≤ z.im) (hu0 : u0 ∈ Ioo 0 t) (hBim : 0 < (B u0).im)
    (hBE : B u0 - (x : ℂ) ∉ fillH E) (hBE' : B u0 - (x : ℂ) ∉ E) :
    (fun z => z + (x : ℂ)) ⁻¹' jordanIn J ⊆
      {z : ℂ | 0 < z.im} \ fillH E := by
  have hJo : IsOpen (jordanIn J) := InteractingSLE.WangWu.isOpen_jordanIn hJ
  have hJH : jordanIn J ⊆ {z : ℂ | 0 < z.im} := by
    have hlow : {z : ℂ | z.im < 0} ⊆ jordanOut J := by
      refine InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected
        (convex_halfSpace_im_lt 0).isPreconnected (fun hb => ?_) ?_
      · obtain ⟨C, hC⟩ := hb.exists_norm_le
        have h := hC (-((|C| + 1 : ℝ) : ℂ) * Complex.I) (by
          change (-((|C| + 1 : ℝ) : ℂ) * Complex.I).im < 0
          rw [← Complex.ofReal_neg, Complex.im_ofReal_mul, Complex.I_im]
          linarith [abs_nonneg C])
        rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at h
        linarith [le_abs_self C]
      · exact Set.disjoint_left.2 fun z hz hzJ => absurd (hJim z hzJ) (not_le.2 hz)
    have hge : jordanIn J ⊆ {z : ℂ | 0 ≤ z.im} := by
      intro z hz
      by_contra h
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hz
        (hlow (show z.im < 0 from not_le.1 h))
    have := interior_maximal hge hJo
    rwa [Complex.interior_setOf_le_im] at this
  intro z hz
  change z + (x : ℂ) ∈ jordanIn J at hz
  have hzH : 0 < z.im := by simpa using (show 0 < (z + (x : ℂ)).im from hJH hz)
  refine ⟨hzH, ?_⟩
  set D := (fun z : ℂ => z + (x : ℂ)) ⁻¹' jordanIn J with hD
  have hDpre : IsPreconnected D := by
    have h : D = (fun w : ℂ => w - (x : ℂ)) '' jordanIn J := by
      ext w
      constructor
      · intro hw
        exact ⟨w + x, hw, by ring⟩
      · rintro ⟨v, hv, rfl⟩
        change v - (x : ℂ) + x ∈ jordanIn J
        rwa [sub_add_cancel]
    rw [h]
    exact (InteractingSLE.WangWu.isPreconnected_jordanIn hJ).image _
      (continuous_id.sub continuous_const).continuousOn
  have hb : B u0 ∈ J := by
    rw [hJdef]
    exact Or.inl (Or.inr ⟨u0, Ioo_subset_Icc_self hu0, rfl⟩)
  set b : ℂ := B u0 - (x : ℂ) with hbdef
  have hbim : 0 < b.im := by simpa [hbdef] using hBim
  have hN : Eᶜ ∩ {w : ℂ | 0 < w.im} ∈ 𝓝 b :=
    inter_mem (hE.isClosed.isOpen_compl.mem_nhds hBE')
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hbim)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hmeet : (ball b ε ∩ D).Nonempty := by
    have h := InteractingSLE.WangWu.mem_closure_jordanIn hJ hb
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 h ε hε
    refine ⟨w - x, ?_, ?_⟩
    · rw [mem_ball, dist_comm]
      have : dist b (w - (x : ℂ)) = dist (B u0) w := by
        rw [hbdef, dist_sub_right]
      rwa [this]
    · change w - (x : ℂ) + x ∈ jordanIn J
      rwa [sub_add_cancel]
  have hS : IsPreconnected (ball b ε ∪ D) :=
    IsPreconnected.union' hmeet (convex_ball b ε).isPreconnected hDpre
  have hsub : ball b ε ∪ D ⊆ {w : ℂ | 0 < w.im} \ closure E := by
    rw [hE.isClosed.closure_eq]
    rintro w (hw | hw)
    · exact ⟨(hball hw).2, (hball hw).1⟩
    · change w + (x : ℂ) ∈ jordanIn J at hw
      refine ⟨by simpa using (show 0 < (w + (x : ℂ)).im from hJH hw), fun hwE => hEJ w hwE hw⟩
  exact notMem_fillH_of_preconnected hS hsub (Or.inl (mem_ball_self hε)) hBE z (Or.inr hz)

/-- G1: the receiver time and the chart. -/
theorem geo_time (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t → weightAt k g e ≤ crit k →
      ∃ (q : ℚ≥0) (yhit r : ℝ) (φ : ℂ → ℂ),
        let K := shoreKey k g (recStage k g h) q
        let γ := fun u => keyF K ((g.second k h).pos u)
        Alive k g q h ∧ Uniformized (recStage k g h) K φ r ∧ HitArc γ t yhit ∧
        ChartHeights K e.opp (weightAt k g e) yhit ∧
        (∀ u ∈ Ioo 0 t, φ (γ u) = (g.second k h).pos u - (g.y : ℂ)) ∧
        InitialArcs (incCurve k g h) φ γ t := by
  have hk0 : 0 < k := hk.1
  have hXne : g.y - g.x ≠ 0 := sub_ne_zero.2 hg.2.1.symm
  have hg' : (⟨g.steps, g.y, g.x, g.β, g.α⟩ : GatePair).valid k :=
    ⟨hg.1, hg.2.1.symm, hg.2.2.2, hg.2.2.1⟩
  filter_upwards [ae_first_live hk g hg,
    (ae_first_live hk ⟨g.steps, g.y, g.x, g.β, g.α⟩ hg' :),
    ae_receiver_misses hk g hg hXne, initial_arcs hk g hg, geo_heights hk g hg]
    with h hliveA hliveB hmiss hinit hheights
  intro e T s t hor _
  obtain ⟨hsign, hAarc, hBarc, hfirst, hsigned⟩ := hor
  set a := recStage k g h with ha
  set P := g.first k h with hP
  set B := g.second k h with hB
  obtain ⟨hgood, -, A, hAη, hAl, hA0⟩ := hliveA
  obtain ⟨-, -, A', -, -, hB0⟩ := hliveB
  change LiveParam B at A'
  change B.pos 0 = (g.y : ℂ) at hB0
  change LiveParam P at A
  change P.pos 0 = (g.x : ℂ) at hA0
  change A.η = fun t => a.η t + (g.x : ℂ) at hAη
  change A.life = a.life at hAl
  obtain ⟨-, hsT, -, -, hmeet, hdisj⟩ := hfirst
  obtain ⟨⟨⟨d, hd, hdI, -⟩, -, -⟩, f, hstraight, hfrom, -⟩ := hsigned
  obtain ⟨-, hT1, -, hAH'⟩ := hAarc
  obtain ⟨ht0, ht1, -, hBH'⟩ := hBarc
  have hs0 : 0 < s := by
    have h1 : s - d ∈ Ioo (0 : ℝ) 1 := hdI ⟨le_rfl, by linarith⟩
    linarith [h1.1]
  have hAsub : Icc (0 : ℝ) T ⊆ Ico 0 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hT1⟩
  have hBsub : Icc (0 : ℝ) t ⊆ Ico 0 1 := fun u hu => ⟨hu.1, hu.2.trans_lt ht1⟩
  have hAc : ContinuousOn P.pos (Icc 0 T) := A.path.mono hAsub
  have hBc : ContinuousOn B.pos (Icc 0 t) := A'.path.mono hBsub
  have hAinj : InjOn P.pos (Icc 0 T) := A.simple.mono hAsub
  have hBinj : InjOn B.pos (Icc 0 t) := A'.simple.mono hBsub
  have hAH : ∀ u ∈ Ioc 0 T, 0 < (P.pos u).im := fun u hu => hAH' hu
  have hBH : ∀ u ∈ Ioc 0 t, 0 < (B.pos u).im := fun u hu => hBH' hu
  have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs0.le, hsT.le⟩
  have huniq : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 t, P.pos u = B.pos v → u = s := by
    intro u hu v hv huv
    rcases hv.2.eq_or_lt with hvt | hvt
    · rw [hvt, ← hmeet] at huv
      exact hAinj hu hsI huv
    exfalso
    rcases hv.1.eq_or_lt with hv0 | hv0
    · rw [← hv0, hB0] at huv
      rcases hu.1.eq_or_lt with hu0 | hu0
      · rw [← hu0, hA0] at huv
        exact hg.2.1 (Complex.ofReal_injective huv)
      · have h1 := hAH u ⟨hu0, hu.2⟩
        rw [huv, Complex.ofReal_im] at h1
        exact lt_irrefl 0 h1
    · rcases hu.1.eq_or_lt with hu0 | hu0
      · rw [← hu0, hA0] at huv
        have h1 := hBH v ⟨hv0, hv.2⟩
        rw [← huv, Complex.ofReal_im] at h1
        exact lt_irrefl 0 h1
      · exact (Set.disjoint_left.1 hdisj ⟨v, ⟨⟨hv0, hvt.trans ht1⟩, hvt⟩, rfl⟩
          ⟨u, ⟨⟨hu0, hu.2.trans_lt hT1⟩, hu.2⟩, huv⟩).elim
  have hfresh : ∀ u ∈ Ioo 0 t, ∀ v ∈ Icc 0 T, B.pos u ≠ P.pos v := by
    intro u hu v hv huv
    have hvs : v = s := huniq v hv u (Ioo_subset_Icc_self hu) huv.symm
    rw [hvs, hmeet] at huv
    exact hu.2.ne (hBinj (Ioo_subset_Icc_self hu) (right_mem_Icc.2 ht0.le) huv)
  have hreg := (good_spec hgood).1
  have hgen : a.generated := hreg.2.1
  have hW : Continuous a.W := hreg.1.1
  have hW0 : a.W 0 = 0 := hreg.2.2.1
  have hinj : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life} := (good_spec hgood).2.2.2.2.1
  have hsH : 0 < (P.pos s).im := hAH s ⟨hs0, hsT.le⟩
  obtain ⟨q, hq1, hq2, hqlife, halive, -⟩ := exists_contact_time hgen hW hW0 hinj hXne hmiss A
    hAη hAl hA0 hs0 hsT hT1 ht0 hsH hBc hB0 hBH hmeet hfresh
  set Q : ℝ≥0 := (q : ℝ≥0) with hQ
  set V : ℝ → ℝ := a.toDrive.realDriver with hVdef
  have hV : Continuous V := hW.comp continuous_real_toNNReal
  have hV0 : V 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  have hsA : s ∈ Ico (0 : ℝ) 1 := hAsub hsI
  have hTA : T ∈ Ico (0 : ℝ) 1 := ⟨hs0.le.trans hsT.le, hT1⟩
  have hQ0 : 0 < Q := by
    have h1 : A.q 0 < A.q s := A.mono (left_mem_Ico.2 zero_lt_one) hsA hs0
    rw [A.zero] at h1
    exact h1.trans hq1
  set X : ℝ := g.y - g.x with hXdef
  have hXη : (X : ℂ) ∉ a.η '' Icc 0 Q := by
    rintro ⟨τ, hτ, hτX⟩
    exact hmiss τ ((ENNReal.coe_le_coe.2 hτ.2).trans_lt hqlife) hτX
  set p : ℝ≥0 := A.q s with hp
  have hηp : a.η p + (g.x : ℂ) = P.pos s := by
    have h1 := A.pos s hsA
    rw [hAη] at h1
    exact h1
  have hmeetX : B.pos t - (g.x : ℂ) = a.η p := by
    rw [← hmeet, ← hηp, add_sub_cancel_right]
  have hηim : 0 < (a.η p).im := by
    have h1 := congrArg Complex.im hηp
    simp only [Complex.add_im, Complex.ofReal_im, add_zero] at h1
    rwa [h1]
  have hoff : ∀ u ∈ Ioo 0 t, ∀ τ ≤ Q, B.pos u - (g.x : ℂ) ≠ a.η τ := by
    intro u hu τ hτ hτu
    have hτlife : (τ : ℝ≥0∞) < A.life := by
      rw [hAl]
      exact (ENNReal.coe_le_coe.2 hτ).trans_lt hqlife
    obtain ⟨v, hv, hvτ⟩ := A.onto.surjOn hτlife
    have hvT : v ≤ T := by
      by_contra hcon
      have h1 := A.mono hTA hv (not_le.1 hcon)
      rw [hvτ] at h1
      exact (hτ.trans_lt hq2).not_gt h1
    have h1 := A.pos v hv
    rw [hvτ, hAη] at h1
    have h2 : B.pos u = a.η τ + (g.x : ℂ) := by
      rw [← hτu, sub_add_cancel]
    exact hfresh u hu v ⟨hv.1, hvT⟩ (h2.trans h1)
  obtain ⟨σ, φ0, r0, hσ, hr0, hφ0, hinv0, hlim0, -, -, -⟩ :=
    slit_chart hV hV0 Q.coe_nonneg hXne halive
  have hσK : σ = keyShift (shoreKey k g a Q) :=
    Complex.ofReal_injective (hσ.symm.trans (fwdMap_start_eq_keyShift hk0 hg hgood hqlife halive))
  have hlim00 : Tendsto (fun z => fwdMap V Q (z + (X : ℂ)) - (σ : ℂ)) (𝓝[H] 0) (𝓝 0) := by
    have h1 := hlim0 0 (Or.inr ⟨0, ⟨by linarith, hr0⟩, Complex.ofReal_zero⟩)
    rwa [hφ0.zero] at h1
  have hη : IsGeneratingTrace a.W a.life a.η := hgen.1
  obtain ⟨y', hc, hPD, hfσ, hfy, hΦy, harc, -⟩ :=
    hit_data (w := a.W) (x := g.x) (y := g.y) (B := B.pos) (p := p) (X := X) (σ := σ) (φ := φ0)
      hη hW.continuousOn hW0 hinj hqlife hQ0 hXne hXη hr0 hφ0 hinv0 hlim00 hσ hV rfl ht0 hBc
      hBinj hB0 hBH hq1.le hmeetX hoff
  change ∀ u ∈ Ioo 0 t, B.pos u - (g.x : ℂ) ∈ H \ fillH (a.η '' Icc 0 Q) at hPD
  change Tendsto (fun u => fwdMap V Q (B.pos u - (g.x : ℂ))) (𝓝[>] 0) (𝓝 (σ : ℂ)) at hfσ
  change Tendsto (fun u => fwdMap V Q (B.pos u - (g.x : ℂ))) (𝓝[<] t) (𝓝 (y' : ℂ)) at hfy
  change extendFrom H (fwdMapInv V Q) (y' : ℂ) = a.η p at hΦy
  change InteractingSLE.Sec7.ReverseArc.IsChart a.η Q (fwdMap V Q)
    (extendFrom H (fwdMapInv V Q)) at hc
  change HitArc (fun u => fwdMap V Q (B.pos u - (g.x : ℂ)) - (σ : ℂ)) t (y' - σ) at harc
  -- signs
  have hes : e.sign = 1 ∨ e.sign = -1 := by
    cases e
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨u, hu⟩ := halive
  have huq : u Q = (σ : ℂ) := by
    rw [← hσ]
    exact (QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨Q.coe_nonneg, le_rfl⟩).symm
  have hsX : 0 < e.sign * X := hsign
  have hsσ : 0 < e.sign * σ := by
    have hre : (u Q).re = σ := by rw [huq, Complex.ofReal_re]
    rcases lt_or_gt_of_ne hXne with hX | hX
    · have h1 := InteractingSLE.Aux10.re_neg_of_isForwardSol hV hV0 hX hu Q ⟨Q.coe_nonneg, le_rfl⟩
      rw [hre] at h1
      rcases hes with he | he <;> rw [he] at hsX ⊢ <;> linarith
    · have h1 := InteractingSLE.Aux10.re_pos_of_isForwardSol hV hV0 hX hu Q ⟨Q.coe_nonneg, le_rfl⟩
      rw [hre] at h1
      rcases hes with he | he <;> rw [he] at hsX ⊢ <;> linarith
  have hΦim : 0 < (extendFrom H (fwdMapInv V Q) (y' : ℂ)).im := by rwa [hΦy]
  have hbound : e.sign * y' < rightImg (fun r => e.sign * V r) 0 Q - e.sign * V Q :=
    image_lt_rightImg hV hV0 Q.coe_nonneg hes hc.inv_cont hΦim
  have hstart : rightImg (fun r => e.sign * V r) 0 Q - e.sign * V Q ≤ e.sign * σ :=
    rightImg_sub_le hV hV0 Q.coe_nonneg hes hsX hu huq
  have hyσ : y' ≠ σ := by
    intro h1
    rw [h1] at hbound
    linarith
  have hy0 : y' ≠ 0 := by
    intro h1
    have h2 : a.η p = a.η Q := by
      rw [← hΦy, h1, Complex.ofReal_zero]
      exact hc.tip
    have h3 : p = Q := hinj ((ENNReal.coe_le_coe.2 hq1.le).trans hqlife.le) hqlife.le h2
    exact hq1.ne h3
  have hσ0 : σ ≠ 0 := by
    intro h1
    rw [h1, mul_zero] at hsσ
    exact lt_irrefl 0 hsσ
  -- the Jordan curve of the two lines
  obtain ⟨hF, hF0, N, hN, hmono, him⟩ := hstraight
  have hfromF : ∀ᶠ v in 𝓝[<] t, e.sign * (f.F (B.pos v)).im ≤ 0 := by
    refine hfrom.1.mono fun v hv => ?_
    unfold Flattening.height at hv
    linarith
  obtain ⟨hJ, hout⟩ := after_outside hs0 ht0 hsT hAc hBc hAinj hBinj hA0 hB0 hes hsX hAH hBH
    hmeet huniq hF hF0 hN hmono him hfromF
  set J := P.pos '' Icc 0 s ∪ B.pos '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc g.x g.y with hJdef
  have hJim : ∀ z ∈ J, 0 ≤ z.im := by
    rintro z ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨τ, -, rfl⟩)
    · rcases hv.1.eq_or_lt with h0 | h0
      · rw [← h0, hA0, Complex.ofReal_im]
      · exact (hAH v ⟨h0, hv.2.trans hsT.le⟩).le
    · rcases hv.1.eq_or_lt with h0 | h0
      · rw [← h0, hB0, Complex.ofReal_im]
      · exact (hBH v ⟨h0, hv.2⟩).le
    · simp
  set E : Set ℂ := a.η '' Icc 0 Q with hE
  have hEc : IsCompact E :=
    isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun τ hτ =>
      (ENNReal.coe_le_coe.2 hτ.2).trans_lt hqlife |>.le)
  have hqq : ∀ τ ∈ Icc 0 Q, ∃ v ∈ Ico (0 : ℝ) 1, v < T ∧ A.q v = τ ∧
      a.η τ + (g.x : ℂ) = P.pos v := by
    intro τ hτ
    have hτlife : (τ : ℝ≥0∞) < A.life := by
      rw [hAl]
      exact (ENNReal.coe_le_coe.2 hτ.2).trans_lt hqlife
    obtain ⟨v, hv, hvτ⟩ := A.onto.surjOn hτlife
    refine ⟨v, hv, ?_, hvτ, ?_⟩
    · by_contra hcon
      have h1 : A.q T ≤ A.q v := A.mono.monotoneOn hTA hv (not_lt.1 hcon)
      rw [hvτ] at h1
      exact (hτ.2.trans_lt hq2).not_ge h1
    · have h1 := A.pos v hv
      rw [hvτ, hAη] at h1
      exact h1
  have hEJ : ∀ z ∈ E, z + (g.x : ℂ) ∉ jordanIn J := by
    rintro _ ⟨τ, hτ, rfl⟩ hin
    obtain ⟨v, hv, hvT, -, hvpos⟩ := hqq τ hτ
    rw [hvpos] at hin
    by_cases hvs : v ≤ s
    · exact InteractingSLE.WangWu.jordanIn_subset_compl J hin
        (Or.inl (Or.inl ⟨v, ⟨hv.1, hvs⟩, rfl⟩))
    · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hin
        (hout v ⟨not_le.1 hvs, hvT.le⟩)
  have hu0 : t / 2 ∈ Ioo 0 t := ⟨by linarith, by linarith⟩
  have hu0P := hPD (t / 2) hu0
  have hDsub : (fun z => z + (g.x : ℂ)) ⁻¹' jordanIn J ⊆ H \ fillH E := by
    refine inside_notMem_fillH hJ hJdef hEc hEJ hJim hu0
      (hBH _ ⟨hu0.1, hu0.2.le⟩) hu0P.2 ?_
    rintro ⟨τ, hτ, hτu⟩
    exact hoff (t / 2) hu0 τ hτ.2 hτu.symm
  set D : Set ℂ := (fun z => z + (g.x : ℂ)) ⁻¹' jordanIn J with hD
  have hcontadd : Continuous fun z : ℂ => z + (g.x : ℂ) := continuous_id.add continuous_const
  have hDo : IsOpen D := (InteractingSLE.WangWu.isOpen_jordanIn hJ).preimage hcontadd
  have hDcl : ∀ z ∈ closure D, z ∈ H \ fillH E → z ∈ D ∨
      z ∈ (fun u => B.pos u - (g.x : ℂ)) '' Ioo 0 t := by
    intro z hz hzdom
    have h1 : z + (g.x : ℂ) ∈ closure (jordanIn J) :=
      hcontadd.closure_preimage_subset _ hz
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at h1
    rcases h1 with h1 | h1
    · exact Or.inl h1
    right
    have hzim : 0 < (z + (g.x : ℂ)).im := by simpa using (show 0 < z.im from hzdom.1)
    rcases h1 with (⟨v, hv, hvz⟩ | ⟨v, hv, hvz⟩) | ⟨τ, -, hτz⟩
    · exfalso
      have hvA : v ∈ Ico (0 : ℝ) 1 := hAsub ⟨hv.1, hv.2.trans hsT.le⟩
      have h2 := A.pos v hvA
      rw [hAη] at h2
      have hzη : z = a.η (A.q v) := by
        have h3 : a.η (A.q v) + (g.x : ℂ) = z + (g.x : ℂ) := h2.trans hvz
        exact (add_right_cancel h3).symm
      have hle : A.q v ≤ Q := (A.mono.monotoneOn hvA hsA hv.2).trans hq1.le
      exact hzdom.2 ⟨hzdom.1, Or.inl (subset_closure ⟨A.q v, ⟨zero_le, hle⟩, hzη.symm⟩)⟩
    · have hzB : B.pos v - (g.x : ℂ) = z := by rw [hvz, add_sub_cancel_right]
      refine ⟨v, ⟨?_, ?_⟩, hzB⟩
      · refine hv.1.lt_of_ne fun h0 => ?_
        rw [← hvz, ← h0, hB0, Complex.ofReal_im] at hzim
        exact lt_irrefl 0 hzim
      · refine hv.2.lt_of_ne fun h0 => ?_
        have h2 : z = a.η p := by rw [← hzB, h0, hmeetX]
        exact hzdom.2 ⟨hzdom.1, Or.inl (subset_closure ⟨p, ⟨zero_le, hq1.le⟩, h2.symm⟩)⟩
    · rw [← hτz, Complex.ofReal_im] at hzim
      exact (lt_irrefl 0 hzim).elim
  have hmissD : a.η Q ∉ closure D := by
    intro hcl
    have h1 : a.η Q + (g.x : ℂ) ∈ closure (jordanIn J) :=
      hcontadd.closure_preimage_subset _ hcl
    obtain ⟨v, hv, hvT, hvq, hvpos⟩ := hqq Q (right_mem_Icc.2 zero_le)
    rw [hvpos] at h1
    have hsv : s < v := by
      by_contra hcon
      have h2 := A.mono.monotoneOn hv hsA (not_lt.1 hcon)
      rw [hvq] at h2
      exact hq1.not_ge h2
    have h2 := hout v ⟨hsv, hvT.le⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h1 _
      (InteractingSLE.WangWu.isOpen_jordanOut hJ) h2
    exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hw2 hw1
  have hcorner : ∀ δ > 0, ∃ w : ℝ, w ∈ uIoo y' σ ∧ |w - σ| < δ ∧ ∃ x0 : ℂ,
      (𝓝[H] x0).NeBot ∧ Tendsto (fwdMap V Q) (𝓝[H] x0) (𝓝 (w : ℂ)) ∧
      ∀ᶠ z in 𝓝[H] x0, z ∈ D := by
    intro δ hδ
    have hφc : ContinuousAt (fun v : ℝ => (φ0 (v : ℂ)).re) 0 := by
      have h1 : DifferentiableAt ℂ φ0 (0 : ℂ) := hφ0.diff.differentiableAt
        ((isOpen_halfPlane.union isOpen_ball).mem_nhds (Or.inr (mem_ball_self hr0)))
      have h2 : ContinuousAt φ0 ((0 : ℝ) : ℂ) := by simpa using h1.continuousAt
      exact Complex.continuous_re.continuousAt.comp
        (h2.comp Complex.continuous_ofReal.continuousAt)
    have hgap : 0 < e.sign * (σ - y') := by
      rw [mul_sub]
      linarith
    have hXa : 0 < |X| := abs_pos.2 hXne
    have hsmall : ∀ᶠ v : ℝ in 𝓝 0, |(φ0 (v : ℂ)).re| < |X| ∧ |v| < min r0 δ ∧
        |v| < e.sign * (σ - y') := by
      have h1 : ∀ᶠ v : ℝ in 𝓝 0, |(φ0 (v : ℂ)).re| < |X| := by
        have := (continuous_abs.continuousAt.comp hφc)
        refine this.eventually_lt_const ?_
        simpa [hφ0.zero] using hXa
      have h2 : ∀ᶠ v : ℝ in 𝓝 0, |v| < min r0 δ :=
        continuous_abs.continuousAt.eventually_lt_const (by simpa using lt_min hr0 hδ)
      have h3 : ∀ᶠ v : ℝ in 𝓝 0, |v| < e.sign * (σ - y') :=
        continuous_abs.continuousAt.eventually_lt_const (by simpa using hgap)
      filter_upwards [h1, h2, h3] with v a1 a2 a3 using ⟨a1, a2, a3⟩
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hsmall
    set w1 : ℝ := -(e.sign * (ε / 2)) with hw1
    have hw1ε : dist w1 0 < ε := by
      have h : |e.sign| = 1 := by rcases hes with he | he <;> simp [he]
      rw [Real.dist_0_eq_abs, hw1, abs_neg, abs_mul, h, one_mul, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    obtain ⟨hφX, hw1r, hw1g⟩ := hb hw1ε
    have hw1I : w1 ∈ Ioo (-r0) r0 := abs_lt.1 (hw1r.trans_le (min_le_left _ _))
    have h0I : (0 : ℝ) ∈ Ioo (-r0) r0 := ⟨by linarith, hr0⟩
    have hφ00 : (φ0 ((0 : ℝ) : ℂ)).re = 0 := by simp [hφ0.zero]
    have hφim : (φ0 (w1 : ℂ)).im = 0 := (hφ0.real w1 hw1I).1
    set ρ : ℝ := (φ0 (w1 : ℂ)).re with hρ
    have hφρ : φ0 (w1 : ℂ) = (ρ : ℂ) := Complex.ext (by simp [hρ]) (by simp [hφim])
    have hw1s : e.sign * w1 = -(ε / 2) := by
      rcases hes with he | he <;> rw [hw1, he] <;> ring
    have hρs : e.sign * ρ < 0 := by
      rcases hes with he | he
      · have h1 : w1 < 0 := by rw [he] at hw1s; linarith
        have h2 := hφ0.mono hw1I h0I h1
        change ρ < (φ0 ((0 : ℝ) : ℂ)).re at h2
        rw [hφ00] at h2
        rw [he]
        linarith
      · have h1 : 0 < w1 := by rw [he] at hw1s; linarith
        have h2 := hφ0.mono h0I hw1I h1
        change (φ0 ((0 : ℝ) : ℂ)).re < ρ at h2
        rw [hφ00] at h2
        rw [he]
        linarith
    have hρX : |ρ| < |X| := hφX
    have hsw : e.sign * (σ + w1) = e.sign * σ - ε / 2 := by
      rw [mul_add, hw1s]
      ring
    have hw1abs : |w1| = ε / 2 := by
      have h : |e.sign| = 1 := by rcases hes with he | he <;> simp [he]
      rw [hw1, abs_neg, abs_mul, h, one_mul, abs_of_pos (half_pos hε)]
    have hwI : σ + w1 ∈ uIoo y' σ := by
      rw [hw1abs] at hw1g
      rcases hes with he | he
      · rw [he, one_mul] at hw1g
        have h1 : w1 = -(ε / 2) := by rw [hw1, he, one_mul]
        rw [uIoo_of_lt (by linarith : y' < σ)]
        exact ⟨by linarith, by linarith⟩
      · rw [he] at hw1g
        have h1 : w1 = ε / 2 := by rw [hw1, he]; ring
        rw [uIoo_of_gt (by linarith : σ < y')]
        exact ⟨by linarith, by linarith⟩
    set x0 : ℝ := ρ + X with hx0
    have hxI : g.x + x0 ∈ uIoo g.x g.y := by
      have hy : g.x + x0 = g.y + ρ := by rw [hx0, hXdef]; ring
      rcases hes with he | he
      · rw [he, one_mul] at hρs hsX
        rw [abs_of_neg hρs, abs_of_pos hsX] at hρX
        rw [uIoo_of_lt (by linarith [hXdef] : g.x < g.y)]
        exact ⟨by linarith [hXdef], by linarith⟩
      · rw [he] at hρs hsX
        have hρp : 0 < ρ := by linarith
        have hXn : X < 0 := by linarith
        rw [abs_of_pos hρp, abs_of_neg hXn] at hρX
        rw [uIoo_of_gt (by linarith [hXdef] : g.y < g.x)]
        exact ⟨by linarith, by linarith [hXdef]⟩
    refine ⟨σ + w1, hwI, ?_, (x0 : ℂ), ?_, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact hw1r.trans_le (min_le_right _ _)
    · refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      change (x0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOf_lt_im]
      simp
    · have h1 := hlim0 (w1 : ℂ) (Or.inr ⟨w1, hw1I, rfl⟩)
      rw [hφρ] at h1
      have h2 : Tendsto (fun ζ : ℂ => ζ - (X : ℂ)) (𝓝[H] (x0 : ℂ)) (𝓝[H] (ρ : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ζ hζ => ?_⟩
        · have h3 : Tendsto (fun ζ : ℂ => ζ - (X : ℂ)) (𝓝 (x0 : ℂ)) (𝓝 ((x0 : ℂ) - X)) :=
            tendsto_id.sub_const _
          have h4 : (x0 : ℂ) - (X : ℂ) = (ρ : ℂ) := by
            rw [hx0]
            push_cast
            ring
          rw [h4] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · change 0 < (ζ - (X : ℂ)).im
          simpa using (show 0 < ζ.im from hζ)
      have h5 := (h1.comp h2).add_const (σ : ℂ)
      have h6 : (w1 : ℂ) + (σ : ℂ) = ((σ + w1 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h6] at h5
      refine h5.congr fun ζ => ?_
      simp only [Function.comp, sub_add_cancel]
    · have hbdry : ((g.x + x0 : ℝ) : ℂ) ∈ closure (jordanIn J) := by
        apply InteractingSLE.WangWu.mem_closure_jordanIn hJ
        exact Or.inr ⟨g.x + x0, uIoo_subset_uIcc_self hxI, rfl⟩
      have hxx : g.x + x0 ≠ g.x ∧ g.x + x0 ≠ g.y := by
        constructor
        · intro h1
          rw [h1] at hxI
          rcases lt_or_gt_of_ne hg.2.1 with h2 | h2
          · rw [uIoo_of_lt h2] at hxI
            exact lt_irrefl _ hxI.1
          · rw [uIoo_of_gt h2] at hxI
            exact lt_irrefl _ hxI.2
        · intro h1
          rw [h1] at hxI
          rcases lt_or_gt_of_ne hg.2.1 with h2 | h2
          · rw [uIoo_of_lt h2] at hxI
            exact lt_irrefl _ hxI.2
          · rw [uIoo_of_gt h2] at hxI
            exact lt_irrefl _ hxI.1
      set M : Set ℂ := P.pos '' Icc 0 s ∪ B.pos '' Icc 0 t with hM
      have hMc : IsCompact M :=
        (isCompact_Icc.image_of_continuousOn (hAc.mono (Icc_subset_Icc_right hsT.le))).union
          (isCompact_Icc.image_of_continuousOn hBc)
      have hxM : ((g.x + x0 : ℝ) : ℂ) ∉ M := by
        rintro (⟨v, hv, hvx⟩ | ⟨v, hv, hvx⟩)
        · rcases hv.1.eq_or_lt with h0 | h0
          · rw [← h0, hA0] at hvx
            exact hxx.1 (Complex.ofReal_injective hvx).symm
          · have h1 := hAH v ⟨h0, hv.2.trans hsT.le⟩
            rw [hvx, Complex.ofReal_im] at h1
            exact lt_irrefl 0 h1
        · rcases hv.1.eq_or_lt with h0 | h0
          · rw [← h0, hB0] at hvx
            exact hxx.2 (Complex.ofReal_injective hvx).symm
          · have h1 := hBH v ⟨h0, hv.2⟩
            rw [hvx, Complex.ofReal_im] at h1
            exact lt_irrefl 0 h1
      obtain ⟨ρ1, hρ1, hball⟩ := Metric.mem_nhds_iff.1 (hMc.isClosed.isOpen_compl.mem_nhds hxM)
      set c : ℂ := ((g.x + x0 : ℝ) : ℂ) with hc'
      set U : Set ℂ := ball c ρ1 ∩ {z : ℂ | 0 < z.im} with hU
      have hUpre : IsPreconnected U :=
        ((convex_ball c ρ1).inter (convex_halfSpace_im_gt 0)).isPreconnected
      have hUJ : U ⊆ Jᶜ := by
        rintro z ⟨hz1, hz2⟩ (hzM | ⟨τ, -, hτz⟩)
        · exact hball hz1 hzM
        · change 0 < z.im at hz2
          rw [← hτz, Complex.ofReal_im] at hz2
          exact lt_irrefl 0 hz2
      have hUne : (U ∩ jordanIn J).Nonempty := by
        obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hbdry ρ1 hρ1
        have hzU : z ∈ U := by
          refine ⟨by rwa [mem_ball, dist_comm], ?_⟩
          have hge : 0 ≤ z.im := by
            by_contra hcon
            have h1 : z ∈ jordanOut J := by
              refine InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected (Γ := J)
                (convex_halfSpace_im_lt 0).isPreconnected (fun hbd => ?_)
                (Set.disjoint_left.2 fun w hw hwJ => absurd (hJim w hwJ) (not_le.2 hw))
                (not_le.1 hcon)
              obtain ⟨C, hC⟩ := hbd.exists_norm_le
              have h := hC (-((|C| + 1 : ℝ) : ℂ) * Complex.I) (by
                change (-((|C| + 1 : ℝ) : ℂ) * Complex.I).im < 0
                rw [← Complex.ofReal_neg, Complex.im_ofReal_mul, Complex.I_im]
                linarith [abs_nonneg C])
              rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)] at h
              linarith [le_abs_self C]
            exact Set.disjoint_left.1
              (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hz h1
          have hopen : jordanIn J ⊆ {w : ℂ | 0 < w.im} := by
            have hge' : jordanIn J ⊆ {w : ℂ | 0 ≤ w.im} := by
              intro w hw
              have := hDsub (show w - (g.x : ℂ) ∈ D by
                change w - (g.x : ℂ) + g.x ∈ jordanIn J
                rwa [sub_add_cancel])
              have h1 : 0 < (w - (g.x : ℂ)).im := this.1
              have h2 : 0 < w.im := by simpa using h1
              exact h2.le
            have := interior_maximal hge' (InteractingSLE.WangWu.isOpen_jordanIn hJ)
            rwa [Complex.interior_setOf_le_im] at this
          exact hopen hz
        exact ⟨z, hzU, hz⟩
      have hUin : U ⊆ jordanIn J :=
        InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ hUpre
          (Set.disjoint_left.2 fun z hz => hUJ hz) hUne
      have hshift : ball (x0 : ℂ) ρ1 ∈ 𝓝 (x0 : ℂ) := ball_mem_nhds _ hρ1
      filter_upwards [mem_nhdsWithin_of_mem_nhds hshift, self_mem_nhdsWithin] with z hz hzH
      change z + (g.x : ℂ) ∈ jordanIn J
      refine hUin ⟨?_, ?_⟩
      · rw [mem_ball, hc']
        have h1 : ((g.x + x0 : ℝ) : ℂ) = (x0 : ℂ) + (g.x : ℂ) := by
          push_cast
          ring
        rw [h1, dist_add_right]
        exact mem_ball.1 hz
      · change 0 < (z + (g.x : ℂ)).im
        simpa using (show 0 < z.im from hzH)
  have hyside : 0 < y' * σ :=
    land_side (η := a.η) (q := Q) (f := fwdMap V Q) (Φ := extendFrom H (fwdMapInv V Q))
      (P := fun u => B.pos u - (g.x : ℂ)) (σ := σ) (y := y') (t := t) (D := D) hc ht0
      (hBc.sub continuousOn_const) hPD hfσ hfy hy0 hσ0 hDo hDsub hDcl hmissD hcorner hyσ
  have hsy : 0 < e.sign * y' := by
    have h1 : 0 < (e.sign * y') * (e.sign * σ) := by
      have h2 : (e.sign * y') * (e.sign * σ) = y' * σ := by
        rcases hes with he | he <;> rw [he] <;> ring
      rwa [h2]
    exact pos_of_mul_pos_left h1 hsσ.le
  have hKshift : y' - σ + keyShift (shoreKey k g a Q) = y' := by
    rw [← hσK]
    ring
  have hch : ChartHeights (shoreKey k g a Q) e.opp (weightAt k g e) (y' - σ) := by
    refine hheights q e hqlife hsign ⟨u, hu⟩ (y' - σ) ?_ ?_
    · change 0 < e.sign * (y' - σ + keyShift (shoreKey k g a Q))
      rwa [hKshift]
    · change e.sign * (y' - σ + keyShift (shoreKey k g a Q)) <
        rightImg (fun r => e.sign * V r) 0 Q - e.sign * V Q
      rwa [hKshift]
  obtain ⟨φ, r, hunif, -, hlimφ, hfwd⟩ :=
    chart_data hk0 hg hgood hW hW0 hqlife ⟨u, hu⟩ hch.nearStart
  have hlimφ0 : Tendsto (fun z => fwdMap V Q (z + (X : ℂ)) - (σ : ℂ)) (𝓝[H] 0) (𝓝 0) := by
    have h1 := hlimφ 0 (Or.inr ⟨0, ⟨by linarith [hunif.pos], hunif.pos⟩, Complex.ofReal_zero⟩)
    rw [hunif.collar.zero, ← hσK] at h1
    exact h1
  have hinvφ : ∀ z ∈ H, φ z + (X : ℂ) = fwdMapInv V Q (z + (σ : ℂ)) := by
    intro z hz
    have h1 := hunif.unzip z hz
    rw [← hσK] at h1
    exact h1.symm
  obtain ⟨y2, -, -, -, hfy2, -, -, hφγ⟩ :=
    hit_data (w := a.W) (x := g.x) (y := g.y) (B := B.pos) (p := p) (X := X) (σ := σ) (φ := φ)
      hη hW.continuousOn hW0 hinj hqlife hQ0 hXne hXη hunif.pos hunif.collar hinvφ hlimφ0 hσ
      hV rfl ht0 hBc hBinj hB0 hBH hq1.le hmeetX hoff
  have hγ : (fun v => keyF (shoreKey k g a Q) (B.pos v)) =
      fun v => fwdMap V Q (B.pos v - (g.x : ℂ)) - (σ : ℂ) := by
    funext v
    unfold keyF
    rw [hfwd, hσK]
  refine ⟨q, y' - σ, r, φ, hqlife, hunif, ?_, hch, ?_, ?_⟩
  · change HitArc (fun v => keyF (shoreKey k g a Q) (B.pos v)) t (y' - σ)
    rw [hγ]
    exact harc
  · intro v hv
    change φ (keyF (shoreKey k g a Q) (B.pos v)) = B.pos v - (g.y : ℂ)
    rw [congrFun hγ v]
    exact hφγ v hv
  · refine hinit φ _ t ht1 fun v hv => ?_
    change φ (keyF (shoreKey k g a Q) (B.pos v)) = B.pos v - (g.y : ℂ)
    rw [congrFun hγ v]
    exact hφγ v hv

end IGBlueprint.Lib.N27_3
