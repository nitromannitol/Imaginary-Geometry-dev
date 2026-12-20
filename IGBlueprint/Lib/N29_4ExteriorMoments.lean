import IGBlueprint.Lib.N29_4HighMoments
import IGBlueprint.Lib.N29_4ConditionalStop
import IGBlueprint.Lib.N29_4HullStop
import IGBlueprint.Lib.N29_4FieldMoments

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

private theorem coe_untopA_of_ne_top {x : WithTop ℝ≥0} (h : x ≠ ⊤) :
    ((x.untopA : ℝ≥0) : WithTop ℝ≥0) = x := by
  obtain ⟨r,rfl⟩ := WithTop.ne_top_iff_exists.1 h
  rfl

/-- A compact observed prefix in an open ball stays there for a short later cut. -/
theorem prefix_in_ball_later {a : HalfPath} (ha : a.valid) {R : ℝ} {t : ℝ≥0}
    (ht : a.track t ⊆ ball 0 R) : ∃ u > t, a.track u ⊆ ball 0 R := by
  have ht0 := ht ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
  obtain ⟨ε,hε,hnear⟩ := Metric.mem_nhds_iff.1 ((ha.1.continuousAt (x := t)).preimage_mem_nhds (isOpen_ball.mem_nhds ht0))
  let u := t+(ε/2).toNNReal
  have htu : t < u := lt_add_of_pos_right _ (Real.toNNReal_pos.2 (by positivity))
  refine ⟨u,htu,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  by_cases hv' : v ≤ t
  · exact ht ⟨v,⟨zero_le,hv'⟩,rfl⟩
  · apply hnear
    rw [mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast le_of_not_ge hv'))]
    have hh : (v : ℝ) ≤ (t : ℝ)+ε/2 := by
      have hh' : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hv.2
      simpa [u,max_eq_left (show 0 ≤ ε/2 by positivity)] using hh'
    linarith

/-- A valid observed prefix with a supplied continuous driver and strict
physical radius margin. -/
def HighPrefixGood {Ω : Type} (X : Ω → HalfPath) (W : Ω → ℝ≥0 → ℝ) (R : ℝ) (t : ℝ≥0) : Set Ω :=
  {x | (X x).valid ∧ (X x).capContinuous (W x) ∧ (X x).track t ⊆ ball 0 R}

theorem highPrefix_hull {Ω : Type} {X : Ω → HalfPath} {W : Ω → ℝ≥0 → ℝ} {R : ℝ} (hR : 0 < R)
    {t : ℝ≥0} {x : Ω} (hx : x ∈ HighPrefixGood X W R t) : fillH ((X x).track t) ⊆ closedBall 0 R := by
  apply fillH_subset_closedBall_zero
  exact closure_minimal (hx.2.2.trans ball_subset_closedBall) isClosed_closedBall

/-- Transfer any continuous high-prefix conditional observable to its
stopped continuous martingale version in the usual augmentation. -/
theorem highPrefix_conditional_stop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {W : Ω → ℝ≥0 → ℝ}
    {R : ℝ} {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) {U : ℝ≥0 → Ω → ℝ}
    (hdet : ∀ t, ∀ᵐ x ∂P, x ∈ HighPrefixGood X W R t → P[ξ | F t] x = U t x)
    (hc : ∀ x t, x ∈ HighPrefixGood X W R t → ContinuousOn (U · x) (Iic t))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (usualAugmentation F P) τ)
    (hτfin : ∀ x, τ x ≠ ⊤)
    (hsafe : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → x ∈ HighPrefixGood X W R t) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧ (∀ x, Continuous (Y · x)) ∧
      ∀ᵐ x ∂P, ∀ t, Y t x = stoppedProcess U τ t x := by
  refine stopped_conditional_martingale_version hξ hdet ?_ hτ hsafe ?_
  · intro x t ht s _ _ hlim
    obtain ⟨u,htu,hu⟩ := prefix_in_ball_later ht.1 ht.2.2
    have hgood : x ∈ HighPrefixGood X W R u := ⟨ht.1,ht.2.1,hu⟩
    have hev : ∀ᶠ n in atTop, s n ≤ u := (hlim.eventually (gt_mem_nhds htu)).mono fun n hn => hn.le
    refine ⟨hev.mono fun n hn => ⟨ht.1,ht.2.1,(image_mono (Icc_subset_Icc_right hn)).trans hu⟩,?_⟩
    exact ((hc x u hgood t htu.le).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hlim,hev⟩)
  · filter_upwards [hsafe] with x hx
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.1 (hτfin x)
    have hE := hx u hu.le
    have he : (fun t => stoppedProcess U τ t x) = fun t => U (min t u) x := by
      funext t
      simp only [stoppedProcess,←hu]
      rw [←WithTop.coe_min]
      rfl
    rw [he]
    exact (hc x u hE).comp_continuous (continuous_id.min continuous_const) (fun t => show min t u ≤ u from min_le_right _ _)

/-- At a bounded hull stop a high test and the products of two high tests
in the simple-path exterior-covariance branch have continuous stopped
martingale versions. Their values use the exact tested force and Green reads. -/
theorem exterior_high_stopped_moments {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t) {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {m₀ : ℂ → ℝ} (hh : GFF P h m₀) {M : ChordMeans Ω}
    (hm : IsMeanProcess P F X h M) (hc : ExteriorCovariance P F X h M)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ᵐ x ∂P, (X x).capContinuous (W x))
    (hf : ∀ᵐ x ∂P, ∀ t, (X x).formula q w b t (W x t) 0 (M x t))
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
      (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      (∀ (r : ℝ) (hr : 8*(R+1)+2 < r), ∃ Y : ℝ≥0 → Ω → ℝ,
        Martingale Y (usualAugmentation F P) P ∧ (∀ x, Continuous (Y · x)) ∧
        ∀ᵐ x ∂P, ∀ t, Y t x = stoppedProcess (fun t x => M x t (highBump r (by linarith))) τ t x) ∧
      (∀ (r s : ℝ) (hr : 8*(R+1)+2 < r) (hs : 8*(R+1)+2 < s), ∃ Y : ℝ≥0 → Ω → ℝ,
        Martingale Y (usualAugmentation F P) P ∧ (∀ x, Continuous (Y · x)) ∧
        ∀ᵐ x ∂P, ∀ t, Y t x = stoppedProcess (fun t x => M x t (highBump r (by linarith))*M x t (highBump s (by linarith)) +
          greenCov ((X x).exterior t) (highBump r (by linarith)) (highBump s (by linarith))) τ t x) := by
  letI : IsProbabilityMeasure P := hh.1
  obtain ⟨τ,hτ,hτT,hτeq⟩ := exists_hull_stop hX hA hR T
  have hτ' : IsStoppingTime (usualAugmentation F P) τ := fun t => nullAugmented_le_usualAugmentation F P t _ (hτ t)
  have hsaf : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → x ∈ HighPrefixGood X W (R+1) t := by
    filter_upwards [hX,hW,hτeq] with x hx hWx hτx t ht
    have hbefore : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [hτx.1] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact ⟨hx,hWx,(track_bounded_of_before_exit hx hR hbefore).trans (closedBall_subset_ball (by linarith))⟩
  have hτfin (x : Ω) : τ x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT x)
  refine ⟨τ,hτ',hτT,hτeq.mono fun _ h => h.1,?_,?_⟩
  · intro r hr
    let φ := highBump r (by linarith)
    let U := fun t x => (X x).forceMean q w b t (W x t) 0 (r*I)*GFF.bumpMass
    have hdet (t : ℝ≥0) : ∀ᵐ x ∂P, x ∈ HighPrefixGood X W (R+1) t → P[(fun x => h x φ) | F t] x = U t x := by
      filter_upwards [hm t φ,hf] with x hm' hf' hx
      have hB := highBump_survives hx.1 (show 0 < R+1 by linarith) (highPrefix_hull (show 0 < R+1 by linarith) hx) hr le_rfl
      have hs : (X x).survives φ t := (GFF.tsupport_bumpFun_subset zero_lt_one).trans hB
      rw [←hm' hs]
      simpa [φ,highBump,U] using formula_bump_read hx.1 (hf' t) zero_lt_one hB
    have hcont (x : Ω) (t : ℝ≥0) (hx : x ∈ HighPrefixGood X W (R+1) t) : ContinuousOn (U · x) (Iic t) :=
      (high_force_time_continuous hx.1 q hw b 0 (capContinuous_continuous hx.1 hx.2.1) (show 0 < R+1 by linarith)
        (highPrefix_hull (show 0 < R+1 by linarith) hx) (by linarith)).mul (continuousOn_const (c := GFF.bumpMass))
    obtain ⟨Y,hY,hYc,hYe⟩ := highPrefix_conditional_stop (gff_test_memLp hh φ (p := 2) (by norm_num)) hdet hcont hτ' hτfin hsaf
    refine ⟨Y,hY,hYc,?_⟩
    filter_upwards [hYe,hsaf,hf] with x hx hsafe hf t
    rw [hx t]
    let u := (min (t : WithTop ℝ≥0) (τ x)).untopA
    have hu : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ x) := by
      have hfin : min (t : WithTop ℝ≥0) (τ x) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact coe_untopA_of_ne_top hfin
    have hE := hsafe u (hu ▸ min_le_right _ _)
    have hB := highBump_survives hE.1 (show 0 < R+1 by linarith) (highPrefix_hull (show 0 < R+1 by linarith) hE) hr le_rfl
    simpa [stoppedProcess,u,U,φ,highBump] using (formula_bump_read hE.1 (hf u) zero_lt_one hB).symm
  · intro r s hr hs
    let φ := highBump r (by linarith)
    let ψ := highBump s (by linarith)
    let U := fun t x => ((X x).forceMean q w b t (W x t) 0 (r*I)*GFF.bumpMass)*
      ((X x).forceMean q w b t (W x t) 0 (s*I)*GFF.bumpMass) +
      (greenCov H φ ψ-GFF.bumpMass*GFF.bumpMass*actualGreenDiff (X x) t (r*I) (s*I))
    have hread (x : Ω) (t : ℝ≥0) (hx : x ∈ HighPrefixGood X W (R+1) t)
        (hf' : (X x).formula q w b t (W x t) 0 (M x t)) :
        U t x = M x t φ*M x t ψ+greenCov ((X x).exterior t) φ ψ := by
      have hrB := highBump_survives hx.1 (show 0 < R+1 by linarith) (highPrefix_hull (show 0 < R+1 by linarith) hx) hr le_rfl
      have hsB := highBump_survives hx.1 (show 0 < R+1 by linarith) (highPrefix_hull (show 0 < R+1 by linarith) hx) hs le_rfl
      have hφ := formula_bump_read hx.1 hf' zero_lt_one hrB
      have hψ := formula_bump_read hx.1 hf' zero_lt_one hsB
      have hcov := actualGreen_bumps hx.1 t zero_lt_one zero_lt_one hrB hsB
      change M x t φ = _ at hφ
      change M x t ψ = _ at hψ
      change greenCov H φ ψ-greenCov ((X x).exterior t) φ ψ = _ at hcov
      simp only [one_pow,one_mul] at hφ hψ hcov
      unfold U
      rw [hφ,hψ]
      linarith
    have hdet (t : ℝ≥0) : ∀ᵐ x ∂P, x ∈ HighPrefixGood X W (R+1) t → P[(fun x => h x φ*h x ψ) | F t] x = U t x := by
      filter_upwards [hc t φ ψ,hf] with x hc' hf' hx
      have hrB := highBump_survives hx.1 (show 0 < R+1 by linarith) (highPrefix_hull (show 0 < R+1 by linarith) hx) hr le_rfl
      have hsB := highBump_survives hx.1 (show 0 < R+1 by linarith) (highPrefix_hull (show 0 < R+1 by linarith) hx) hs le_rfl
      have hsφ : (X x).survives φ t := (GFF.tsupport_bumpFun_subset zero_lt_one).trans hrB
      have hsψ : (X x).survives ψ t := (GFF.tsupport_bumpFun_subset zero_lt_one).trans hsB
      rw [hc' hsφ hsψ,hread x t hx (hf' t)]
    have hcont (x : Ω) (t : ℝ≥0) (hx : x ∈ HighPrefixGood X W (R+1) t) : ContinuousOn (U · x) (Iic t) := by
      have hR' : 0 < R+1 := by linarith
      have hK' := highPrefix_hull hR' hx
      have h1 := (high_force_time_continuous hx.1 q hw b 0 (capContinuous_continuous hx.1 hx.2.1) hR' hK' (show 8*(R+1)<r by linarith)).mul (continuousOn_const (c := GFF.bumpMass))
      have h2 := (high_force_time_continuous hx.1 q hw b 0 (capContinuous_continuous hx.1 hx.2.1) hR' hK' (show 8*(R+1)<s by linarith)).mul (continuousOn_const (c := GFF.bumpMass))
      have h3 := highGreenDiff_continuous hx.1 hR' hK' hr hs
      exact (h1.mul h2).add (continuousOn_const.sub (continuousOn_const.mul h3))
    obtain ⟨Y,hY,hYc,hYe⟩ := highPrefix_conditional_stop (gff_product_memLp_two hh φ ψ) hdet hcont hτ' hτfin hsaf
    refine ⟨Y,hY,hYc,?_⟩
    filter_upwards [hYe,hsaf,hf] with x hx hsafe hf t
    rw [hx t]
    let u := (min (t : WithTop ℝ≥0) (τ x)).untopA
    have hu : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ x) := by
      have hfin : min (t : WithTop ℝ≥0) (τ x) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact coe_untopA_of_ne_top hfin
    exact hread x u (hsafe u (hu ▸ min_le_right _ _)) (hf u)

end IGBlueprint.Lib.N29_4
