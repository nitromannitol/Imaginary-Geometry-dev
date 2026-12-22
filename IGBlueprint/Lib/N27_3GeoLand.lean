import InteractingSLE.Spec.Sec7.ReverseArcModel
import InteractingSLE.Spec.Supplement.SBLemmaS2LiftCluster

/-! A curve reaching the first line in the complement of its hull has a single image point in the
chart of the first line, on the side of its starting point (node 27.3). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open QuantumZipper (H Hbar)
open InteractingSLE (fillH)

namespace IGBlueprint.Lib.N27_3

variable {η : ℝ≥0 → ℂ} {q : ℝ≥0} {f Φ : ℂ → ℂ} {P : ℝ → ℂ} {t : ℝ}

/-- The image of the arriving curve has a limit, a real preimage of the meeting point. -/
theorem land_tendsto (hc : InteractingSLE.Sec7.ReverseArc.IsChart η q f Φ)
    (hfib : ∀ z, (Φ ⁻¹' {z} ∩ {v | 0 ≤ v.im}).Finite) (ht : 0 < t)
    (hP : ContinuousOn P (Icc 0 t))
    (hPD : ∀ u ∈ Ioo 0 t, P u ∈ H \ fillH (η '' Icc 0 q))
    (hPt : P t ∈ H) (hPη : P t ∈ η '' Icc 0 q) :
    ∃ y : ℝ, Tendsto (fun u => f (P u)) (𝓝[<] t) (𝓝 (y : ℂ)) ∧ Φ (y : ℂ) = P t := by
  have hPtfill : P t ∈ fillH (η '' Icc 0 q) := ⟨hPt, Or.inl (subset_closure hPη)⟩
  set Y : Set ℂ := (fun u : ℝ => (u : ℂ)) '' Ioo 0 t with hY
  set F : ℂ → ℂ := fun w => f (P w.re) with hF
  have hmapre : ∀ w ∈ Y, w.re ∈ Ioo 0 t ∧ (w.re : ℂ) = w := by
    rintro w ⟨u, hu, rfl⟩
    simpa using hu
  have htY : (t : ℂ) ∈ closure Y := by
    refine map_mem_closure Complex.continuous_ofReal (s := Ioo 0 t) ?_ (mapsTo_image _ _)
    rw [closure_Ioo ht.ne]
    exact ⟨ht.le, le_rfl⟩
  have hPat : Tendsto (fun w : ℂ => P w.re) (𝓝[Y] (t : ℂ)) (𝓝 (P t)) := by
    have h1 : Tendsto (fun w : ℂ => w.re) (𝓝[Y] (t : ℂ)) (𝓝[Icc 0 t] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_re.tendsto' (t : ℂ) t (Complex.ofReal_re t)).mono_left
          nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun w hw => Ioo_subset_Icc_self (hmapre w hw).1
    exact (hP t ⟨ht.le, le_rfl⟩).tendsto.comp h1
  have hFc : ContinuousOn F Y :=
    hc.cont.comp (hP.comp Complex.continuous_re.continuousOn fun w hw =>
      Ioo_subset_Icc_self (hmapre w hw).1) fun w hw => hPD _ (hmapre w hw).1
  have hFH : ∀ w ∈ Y, F w ∈ H := fun w hw => hc.maps (hPD _ (hmapre w hw).1)
  -- every cluster value is a real preimage of the meeting point
  have hcl : ∀ y, MapClusterPt y (𝓝[Y] (t : ℂ)) F →
      y ∈ Φ ⁻¹' {P t} ∩ {v | 0 ≤ v.im} := by
    intro y hy
    obtain ⟨U, hUle, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hy
    have hUY : ∀ᶠ w in (U : Filter ℂ), w ∈ Y := hUle self_mem_nhdsWithin
    have hyim : y ∈ Hbar := by
      have hHbar : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
      refine hHbar.mem_of_tendsto hUt (hUY.mono fun w hw => ?_)
      exact le_of_lt (show 0 < (F w).im from hFH w hw)
    have h1 : Tendsto (fun w => Φ (F w)) U (𝓝 (Φ y)) := by
      have h2 : Tendsto F (U : Filter ℂ) (𝓝[Hbar] y) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hUt, hUY.mono fun w hw => ?_⟩
        exact le_of_lt (show 0 < (F w).im from hFH w hw)
      exact (hc.inv_cont y hyim).tendsto.comp h2
    have h3 : Tendsto (fun w => Φ (F w)) U (𝓝 (P t)) := by
      refine (hPat.mono_left hUle).congr' (hUY.mono fun w hw => ?_)
      exact (hc.inv_f _ (hPD _ (hmapre w hw).1)).symm
    exact ⟨tendsto_nhds_unique h1 h3, hyim⟩
  obtain ⟨C, hC⟩ := hc.bdd
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hP).isBounded.exists_norm_le
  have hbound : ∀ w ∈ Y ∩ ball (t : ℂ) 1, ‖F w‖ ≤ M + C := by
    rintro w ⟨hw, -⟩
    have hu := (hmapre w hw).1
    have h1 := hC _ (hPD _ hu)
    have h2 := hM _ ⟨w.re, Ioo_subset_Icc_self hu, rfl⟩
    have h3 := norm_le_insert' (F w) (P w.re)
    change ‖F w - P w.re‖ ≤ C at h1
    linarith
  have hlc : ∀ ε > 0, ∃ δ > 0, ∃ V ⊆ Y ∩ ball (t : ℂ) ε, IsPreconnected V ∧
      Y ∩ ball (t : ℂ) δ ⊆ V := by
    intro ε hε
    refine ⟨ε, hε, Y ∩ ball (t : ℂ) ε, subset_rfl, ?_, subset_rfl⟩
    have he : Y ∩ ball (t : ℂ) ε =
        (fun u : ℝ => (u : ℂ)) '' (Ioo 0 t ∩ ball t ε) := by
      ext w
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hw⟩
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        rw [mem_ball, Real.dist_eq]
        rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at hw
      · rintro ⟨u, ⟨hu, hb⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          ← Real.dist_eq]
        exact hb
    rw [he]
    refine IsPreconnected.image ?_ _ Complex.continuous_ofReal.continuousOn
    exact ((convex_Ioo 0 t).inter (convex_ball t ε)).isPreconnected
  obtain ⟨y, hy⟩ := InteractingSLE.Theorem14.SB.exists_tendsto_of_cluster (hfib (P t)) htY hFc one_pos hbound
    hcl hlc
  have : (𝓝[Y] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htY
  obtain ⟨hyΦ, hyim⟩ := hcl y hy.mapClusterPt
  have hyre : y.im = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) hyim
    have h1 := hc.inv_mem (show y ∈ H from h)
    have h2 : Φ y = P t := hyΦ
    rw [h2] at h1
    exact h1.2 hPtfill
  have hye : ((y.re : ℝ) : ℂ) = y := Complex.ext (by simp) (by simp [hyre])
  refine ⟨y.re, ?_, by rw [hye]; exact hyΦ⟩
  rw [hye]
  have h1 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[<] t) (𝓝[Y] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT ht] with u hu
      exact ⟨u, hu, rfl⟩
  have h2 := hy.comp h1
  refine h2.congr fun u => ?_
  change f (P ((u : ℂ)).re) = f (P u)
  rw [Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
/-- The limit is on the side of the starting image when the first line continues outside a domain
bounded by the arriving curve and the first line. -/
theorem land_side (hc : InteractingSLE.Sec7.ReverseArc.IsChart η q f Φ) (ht : 0 < t)
    (hP : ContinuousOn P (Icc 0 t))
    (hPD : ∀ u ∈ Ioo 0 t, P u ∈ H \ fillH (η '' Icc 0 q))
    {σ y : ℝ} (hσ : Tendsto (fun u => f (P u)) (𝓝[>] 0) (𝓝 (σ : ℂ)))
    (hy : Tendsto (fun u => f (P u)) (𝓝[<] t) (𝓝 (y : ℂ)))
    (hy0 : y ≠ 0) (hσ0 : σ ≠ 0)
    {D : Set ℂ} (hDo : IsOpen D) (hDsub : D ⊆ H \ fillH (η '' Icc 0 q))
    (hDcl : ∀ z ∈ closure D, z ∈ H \ fillH (η '' Icc 0 q) → z ∈ D ∨ z ∈ P '' Ioo 0 t)
    (hmiss : η q ∉ closure D)
    (hcorner : ∀ δ > 0, ∃ w : ℝ, w ∈ uIoo y σ ∧ |w - σ| < δ ∧ ∃ x : ℂ,
      (𝓝[H] x).NeBot ∧ Tendsto f (𝓝[H] x) (𝓝 (w : ℂ)) ∧ ∀ᶠ z in 𝓝[H] x, z ∈ D)
    (hyσ : y ≠ σ) :
    0 < y * σ := by
  -- the closed image of the arriving curve
  set g : ℝ → ℂ := extendFrom (Ioo 0 t) (fun u => f (P u)) with hg
  have hfP : ContinuousOn (fun u => f (P u)) (Ioo 0 t) :=
    hc.cont.comp (hP.mono Ioo_subset_Icc_self) hPD
  have hgc : ContinuousOn g (Icc 0 t) := continuousOn_Icc_extendFrom_Ioo hfP hσ hy
  set K : Set ℂ := g '' Icc 0 t with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hgc
  have hgmid : ∀ u ∈ Ioo 0 t, g u = f (P u) := fun u hu =>
    extendFrom_extends hfP u hu
  have hg0 : g 0 = σ := eq_lim_at_left_extendFrom_Ioo ht hσ
  have hgt : g t = y := eq_lim_at_right_extendFrom_Ioo ht hy
  have hKne : K.Nonempty := ⟨g 0, 0, ⟨le_rfl, ht.le⟩, rfl⟩
  have hHim : ∀ u ∈ Ioo 0 t, 0 < (f (P u)).im := fun u hu => hc.maps (hPD u hu)
  have hIK : ∀ a ∈ uIoo y σ, (a : ℂ) ∉ K := by
    rintro a ha ⟨u, hu, he⟩
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0, hg0] at he
      have h := Complex.ofReal_injective he
      subst h
      rcases le_total y σ with h | h
      · rw [uIoo_of_le h] at ha
        exact lt_irrefl _ ha.2
      · rw [uIoo_of_ge h] at ha
        exact lt_irrefl _ ha.1
    rcases hu.2.eq_or_lt with h1 | h1
    · rw [h1, hgt] at he
      have h := Complex.ofReal_injective he
      subst h
      rcases le_total y σ with h | h
      · rw [uIoo_of_le h] at ha
        exact lt_irrefl _ ha.1
      · rw [uIoo_of_ge h] at ha
        exact lt_irrefl _ ha.2
    · have h := hHim u ⟨h0, h1⟩
      rw [← hgmid u ⟨h0, h1⟩, he, Complex.ofReal_im] at h
      exact lt_irrefl _ h
  set δK : ℝ → ℝ := fun a => infDist (a : ℂ) K with hδK
  have hδc : Continuous δK := (continuous_infDist_pt K).comp Complex.continuous_ofReal
  have hδpos : ∀ a ∈ uIoo y σ, 0 < δK a := fun a ha =>
    (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hIK a ha)
  set S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 * δK p.1 : ℝ) * I) ''
    (uIoo y σ ×ˢ Ioo (0 : ℝ) 1) with hS
  have hSc : IsPreconnected S := by
    refine IsPreconnected.image (isPreconnected_Ioo.prod isPreconnected_Ioo) _ ?_
    refine Continuous.continuousOn ?_
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_snd.mul (hδc.comp continuous_fst))).mul
        continuous_const)
  have hSre : ∀ a τ : ℝ, ((a : ℂ) + (τ : ℝ) * I).re = a := fun a τ => by simp
  have hSim : ∀ a τ : ℝ, ((a : ℂ) + (τ : ℝ) * I).im = τ := fun a τ => by simp
  have hmemS : ∀ z : ℂ, z.re ∈ uIoo y σ → 0 < z.im → z.im < δK z.re → z ∈ S := by
    intro z h1 h2 h3
    have hd := hδpos _ h1
    refine ⟨(z.re, z.im / δK z.re), ⟨h1, div_pos h2 hd, (div_lt_one hd).2 h3⟩, ?_⟩
    change (z.re : ℂ) + (z.im / δK z.re * δK z.re : ℝ) * I = z
    rw [div_mul_cancel₀ _ hd.ne', Complex.re_add_im]
  have hSH : S ⊆ H := by
    rintro z ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩
    change 0 < ((a : ℂ) + (s * δK a : ℝ) * I).im
    rw [hSim]
    exact mul_pos hs.1 (hδpos a ha)
  have hSK : ∀ z ∈ S, z ∉ K := by
    rintro z ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ hz
    have h1 := infDist_le_dist_of_mem (x := (a : ℂ)) hz
    have hd := hδpos a ha
    rw [dist_eq_norm] at h1
    have h2 : (a : ℂ) - ((a : ℂ) + (s * δK a : ℝ) * I) = -((s * δK a : ℝ) * I) := by ring
    change δK a ≤ ‖(a : ℂ) - ((a : ℂ) + (s * δK a : ℝ) * I)‖ at h1
    rw [h2, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hs.1 hd)] at h1
    nlinarith [hs.2]
  set V : Set ℂ := H ∩ Φ ⁻¹' D with hV
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hVo : IsOpen V :=
    (hc.inv_cont.mono fun z (hz : 0 < z.im) => le_of_lt hz).isOpen_inter_preimage hHo hDo
  have hclos : S ∩ closure V ⊆ V := by
    rintro w ⟨hwS, hwV⟩
    have hwH := hSH hwS
    refine ⟨hwH, ?_⟩
    have hΦ : ContinuousAt Φ w := by
      refine hc.inv_cont.continuousAt (mem_of_superset (hHo.mem_nhds hwH) ?_)
      exact fun z (hz : 0 < z.im) => le_of_lt hz
    have h1 : Φ w ∈ closure D :=
      hΦ.continuousWithinAt.mem_closure hwV fun z hz => hz.2
    rcases hDcl _ h1 (hc.inv_mem hwH) with h | ⟨u, hu, he⟩
    · exact h
    exfalso
    refine hSK w hwS ⟨u, Ioo_subset_Icc_self hu, ?_⟩
    rw [hgmid u hu, he, hc.f_inv w hwH]
  have hne : (S ∩ V).Nonempty := by
    obtain ⟨δ, hδ, -⟩ : ∃ δ : ℝ, 0 < δ ∧ True := ⟨1, one_pos, trivial⟩
    obtain ⟨w, hw, -, x, hxne, hfx, hxD⟩ := hcorner δ hδ
    have h1 : ∀ᶠ z in 𝓝[H] x, f z ∈ uIoo y σ ×ℂ univ := by
      refine hfx.eventually ?_
      refine ((isOpen_Ioo.reProdIm isOpen_univ)).mem_nhds ?_
      exact ⟨hw, mem_univ _⟩
    have h2 : ∀ᶠ z in 𝓝[H] x, (f z).im < δK (f z).re := by
      have hlim : Tendsto (fun z => δK (f z).re - (f z).im) (𝓝[H] x) (𝓝 (δK w - 0)) := by
        have hre : Tendsto (fun z => (f z).re) (𝓝[H] x) (𝓝 w) := by
          simpa only [Function.comp_def, Complex.ofReal_re] using
            (Complex.continuous_re.tendsto (w : ℂ)).comp hfx
        have him : Tendsto (fun z => (f z).im) (𝓝[H] x) (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_im] using
            (Complex.continuous_im.tendsto (w : ℂ)).comp hfx
        exact ((hδc.tendsto w).comp hre).sub him
      rw [sub_zero] at hlim
      exact (hlim.eventually (lt_mem_nhds (hδpos w hw))).mono fun z hz => sub_pos.1 hz
    obtain ⟨z, ⟨hz1, hz2⟩, hzD⟩ := ((h1.and h2).and hxD).exists
    have hzdom := hDsub hzD
    have hfz : f z ∈ H := hc.maps hzdom
    refine ⟨f z, hmemS _ hz1.1 hfz hz2, hfz, ?_⟩
    change Φ (f z) ∈ D
    rw [hc.inv_f z hzdom]
    exact hzD
  have hSV : S ⊆ V := hSc.subset_of_closure_inter_subset hVo hne fun z hz => hclos ⟨hz.2, hz.1⟩
  have h0 : (0 : ℝ) ∉ uIoo y σ := by
    intro h0
    refine hmiss ?_
    have hd := hδpos 0 h0
    have hlim : Tendsto (fun τ : ℝ => Φ ((0 : ℝ) + (τ : ℝ) * I)) (𝓝[>] 0) (𝓝 (η q)) := by
      have h1 : Tendsto (fun τ : ℝ => ((0 : ℝ) : ℂ) + (τ : ℝ) * I) (𝓝[>] 0) (𝓝[Hbar] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous (fun τ : ℝ => ((0 : ℝ) : ℂ) + (τ : ℝ) * I) := by fun_prop
          have h' := h.tendsto 0
          simp only [Complex.ofReal_zero, zero_mul, add_zero] at h' ⊢
          exact h'.mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) => by
            change 0 ≤ (((0 : ℝ) : ℂ) + (τ : ℝ) * I).im
            rw [hSim]
            exact hτ.le
      have h2 := (hc.inv_cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)).tendsto.comp h1
      rwa [hc.tip] at h2
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with τ hτ
    refine (hSV (hmemS _ ?_ ?_ ?_)).2
    · rw [hSre]
      exact h0
    · rw [hSim]
      exact hτ.1
    · rw [hSim, hSre]
      exact hτ.2
  rcases lt_or_gt_of_ne hy0 with h1 | h1 <;> rcases lt_or_gt_of_ne hσ0 with h2 | h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · exact absurd (show (0 : ℝ) ∈ uIoo y σ by
      rw [uIoo_of_le (h1.trans h2).le]; exact ⟨h1, h2⟩) h0
  · exact absurd (show (0 : ℝ) ∈ uIoo y σ by
      rw [uIoo_of_ge (h2.trans h1).le]; exact ⟨h2, h1⟩) h0
  · exact mul_pos h1 h2

end IGBlueprint.Lib.N27_3
