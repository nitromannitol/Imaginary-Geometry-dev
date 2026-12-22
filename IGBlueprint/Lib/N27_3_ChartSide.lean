import IGBlueprint.Lib.N27_3_NoLaterSwitch
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N27_3_HalfDisc
import IGBlueprint.Lib.N27_3_Orientation
import IGBlueprint.Lib.N27_3_Inside

/-! The side on which the second line continues after the first contact, node 27.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open InteractingSLE InteractingSLE.Supp9B QuantumZipper

namespace IGBlueprint.Lib.N27_3

variable {k : ℝ}

theorem argOf_self {u : ℂ} (hu : u ≠ 0) : ArgOf u.arg u :=
  ⟨hu, (Complex.norm_mul_exp_arg_mul_I u).symm⟩

theorem argOf_div {x y : ℝ} {u v : ℂ} (hu : ArgOf x u) (hv : ArgOf y v) :
    ArgOf (x - y) (u / v) := by
  refine ⟨div_ne_zero hu.1 hv.1, ?_⟩
  calc u / v = ((‖u‖ : ℂ) * cis x) / ((‖v‖ : ℂ) * cis y) := congrArg₂ (· / ·) hu.2 hv.2
    _ = (‖u / v‖ : ℂ) * cis (x - y) := by
      rw [norm_div]; unfold cis; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]

/-- A conformal chart read in flattening coordinates has a divided-difference argument near each
point of its domain. -/
theorem exists_pairLift_comp {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hF : PairLift univ F L)
    {φ : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hφ : DifferentiableOn ℂ φ D) (hinj : InjOn φ D)
    {c : ℂ} (hc : F.symm c ∈ D) :
    ∃ r > (0 : ℝ), ∃ K : ℂ → ℂ → ℝ, (∀ z ∈ ball c r, F.symm z ∈ D) ∧
      ContinuousOn (fun z => φ (F.symm z)) (ball c r) ∧
      PairLift (ball c r) (fun z => φ (F.symm z)) K := by
  set z0 := F.symm c with hz0
  set m := deriv φ z0 with hm
  have hm0 : m ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hD hφ hinj hc
  have hmn : 0 < ‖m‖ := norm_pos_iff.2 hm0
  have hs : HasStrictDerivAt φ m z0 := (hφ.analyticAt (hD.mem_nhds hc)).hasStrictDerivAt
  have h1 := hs.hasStrictFDerivAt.isLittleO.def (show (0 : ℝ) < ‖m‖ / 2 by positivity)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : F.symm ⁻¹' (D ∩ ball z0 ε) ∈ 𝓝 c :=
    F.symm.continuous.continuousAt.preimage_mem_nhds
      (inter_mem (hD.mem_nhds hc) (ball_mem_nhds _ hε))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h2
  have hmemD : ∀ z ∈ ball c r, F.symm z ∈ D := fun z hz => (hsub hz).1
  have hmemB : ∀ z ∈ ball c r, dist (F.symm z) z0 < ε := fun z hz => (hsub hz).2
  set q : ℂ → ℂ → ℂ := fun z w => (φ (F.symm w) - φ (F.symm z)) / (F.symm w - F.symm z) / m
    with hq
  set K : ℂ → ℂ → ℝ := fun z w => m.arg + (q z w).arg - L (F.symm z) (F.symm w) with hK
  have hne : ∀ z w : ℂ, z ≠ w → F.symm w - F.symm z ≠ 0 := fun z w h =>
    sub_ne_zero.2 (F.symm.injective.ne h.symm)
  have hre : ∀ z ∈ ball c r, ∀ w ∈ ball c r, z ≠ w → 0 < (q z w).re := by
    intro z hz w hw hzw
    have hd0 := hne z w hzw
    have h3 := hball (show dist (F.symm w, F.symm z) (z0, z0) < ε from by
      rw [Prod.dist_eq]; exact max_lt (hmemB w hw) (hmemB z hz))
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h3
    have h4 : q z w - 1 = (φ (F.symm w) - φ (F.symm z) - (F.symm w - F.symm z) * m) /
        ((F.symm w - F.symm z) * m) := by
      simp only [hq]
      field_simp
    have h5 : ‖q z w - 1‖ ≤ 1 / 2 := by
      rw [h4, norm_div, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.2 hd0) hmn)]
      refine h3.trans_eq (by ring)
    have h6 := (abs_le.1 ((Complex.abs_re_le_norm (q z w - 1)).trans h5)).1
    rw [Complex.sub_re, Complex.one_re] at h6
    linarith
  have hco : ContinuousOn (fun z => φ (F.symm z)) (ball c r) :=
    hφ.continuousOn.comp F.symm.continuous.continuousOn hmemD
  refine ⟨r, hr, K, hmemD, hco, ?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
  · set S : Set (ℂ × ℂ) := {z | z.1 ∈ ball c r ∧ z.2 ∈ ball c r ∧ z.1 ≠ z.2} with hS
    have hf1 : ContinuousOn (fun p : ℂ × ℂ => F.symm p.1) S :=
      (F.symm.continuous.comp continuous_fst).continuousOn
    have hf2 : ContinuousOn (fun p : ℂ × ℂ => F.symm p.2) S :=
      (F.symm.continuous.comp continuous_snd).continuousOn
    have hq1 : ContinuousOn (fun p : ℂ × ℂ => q p.1 p.2) S :=
      (((hco.comp continuousOn_snd fun p hp => hp.2.1).sub
        (hco.comp continuousOn_fst fun p hp => hp.1)).div (hf2.sub hf1)
        fun p hp => hne _ _ hp.2.2).div_const m
    have ha : ContinuousOn (fun p : ℂ × ℂ => (q p.1 p.2).arg) S := by
      intro p hp
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (f := fun p : ℂ × ℂ => q p.1 p.2)
        (Complex.continuousAt_arg (Or.inl (hre _ hp.1 _ hp.2.1 hp.2.2))) (hq1 p hp)
    have hL : ContinuousOn (fun p : ℂ × ℂ => L (F.symm p.1) (F.symm p.2)) S :=
      hF.1.comp (hf1.prodMk hf2) fun p hp =>
        ⟨mem_univ _, mem_univ _, F.symm.injective.ne hp.2.2⟩
    exact (continuousOn_const.add ha).sub hL
  · have hd0 := hne z w hzw
    have hq0 : q z w ≠ 0 := fun h => by
      have := hre z hz w hw hzw
      rw [h] at this
      exact lt_irrefl _ this
    have hF2 := hF.2 (F.symm z) (mem_univ _) (F.symm w) (mem_univ _) (F.symm.injective.ne hzw)
    have h3 := argOf_div (argOf_mul (argOf_self hm0) (argOf_self hq0)) hF2.1
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have he : m * q z w / ((F (F.symm w) - F (F.symm z)) / (F.symm w - F.symm z))
        = (φ (F.symm w) - φ (F.symm z)) / (w - z) := by
      rw [F.apply_symm_apply, F.apply_symm_apply]
      simp only [hq]
      field_simp
    rw [he] at h3
    exact h3
  · have hF2 := hF.2 (F.symm z) (mem_univ _) (F.symm w) (mem_univ _) (F.symm.injective.ne hzw)
    have he : q z w = q w z := by
      simp only [hq]
      rw [← neg_sub (φ (F.symm z)), ← neg_sub (F.symm z) (F.symm w), neg_div_neg_eq]
    simp only [hK, he, hF2.2]

theorem chartSide {g : GatePair} {h : HField} {e : Side} {T s t : ℝ}
    (hor : Oriented k g h e T s t) (hd : CrossData k g h e s t)
    (F : Flattening) (hf : F.straight (g.first k h) s) :
    ∀ᶠ v in 𝓝[>] t, 0 ≤ F.height e.opp (g.second k h) v := by
  obtain ⟨hxy, haT, hbt, hfirst, -⟩ := hor
  obtain ⟨hTI, hsT, hisoA, hfreshB, hab, hdisj⟩ := hfirst
  have haI : (g.first k h).I = Ioo 0 1 := rfl
  have hbI : (g.second k h).I = Ioo 0 1 := rfl
  unfold CrossData at hd
  dsimp only at hd
  unfold Flattening.height
  generalize g.first k h = a at *
  generalize g.second k h = b at *
  have hs : s ∈ Ioo (0 : ℝ) 1 := haI ▸ hisoA.2.1.1
  have ht : t ∈ Ioo (0 : ℝ) 1 := hbI ▸ hfreshB.2.1.1
  have hT : T ∈ Ioo (0 : ℝ) 1 := haI ▸ hTI
  obtain ⟨A, B, hax, hby, hfc, hcr, -⟩ := hd
  obtain ⟨hPL, hF0, N, hN, hmono, hflat⟩ := hf
  set σ : ℝ := e.sign with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσdef]; cases e <;> simp [Side.sign]
  have hopp : e.opp.sign = -σ := by rw [hσdef]; cases e <;> simp [Side.sign, Side.opp]
  rw [hopp, neg_neg]
  have hsI := Ioo_subset_Ico_self hs
  have htI := Ioo_subset_Ico_self ht
  have haH : ∀ u ∈ Ioc (0 : ℝ) T, a.pos u ∈ H := fun u hu => haT.2.2.2 hu
  obtain ⟨t2, htt2, ht21, hbH⟩ : ∃ t2, t < t2 ∧ t2 < 1 ∧ ∀ v ∈ Ioc (0 : ℝ) t2, b.pos v ∈ H := by
    have hc : ContinuousAt b.pos t := B.path.continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
    have hH : b.pos t ∈ H := hbt.2.2.2 ⟨ht.1, le_rfl⟩
    have hev : ∀ᶠ v in 𝓝 t, b.pos v ∈ H ∧ v < 1 :=
      Filter.Eventually.and (hc.eventually_mem (QuantumZipper.isOpen_H.mem_nhds hH))
        (Iio_mem_nhds ht.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : ∀ v, t ≤ v → v < t + δ → b.pos v ∈ H ∧ v < 1 := fun v h1 h2 =>
      hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have h2 := hmem (t + δ / 2) (by linarith) (by linarith)
    refine ⟨t + δ / 2, by linarith, h2.2, fun v hv => ?_⟩
    by_cases hvr : v ≤ t
    · exact hbt.2.2.2 ⟨hv.1, hvr⟩
    · exact (hmem v (le_of_not_ge hvr) (hv.2.trans_lt (by linarith))).1
  -- the chart at the first contact
  have hchart : ∃ D : Set ℂ, IsOpen D ∧ ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ InjOn φ D ∧
      MapsTo φ D H ∧ ∃ α β : ℝ≥0 → ℂ, IsProperCurve α ∧ IsProperCurve β ∧ α 0 = 0 ∧
        (∀ u ∈ Ioc s T, a.pos u ∈ D ∧ φ (a.pos u) = α (A.q u - A.q s)) ∧
        (∀ v ∈ Ioc t t2, b.pos v ∈ D ∧ φ (b.pos v) = β (B.q v - B.q t)) ∧
        Disjoint (range β) (if σ = 1 then rightSide α else leftSide α) ∧
        D = unboundedPart (H \ (a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t)) ∧
        Tendsto φ (𝓝[D] (a.pos s)) (𝓝 0) := by
    have haH' : ∀ u ∈ Ioc s T, a.pos u ∈ H := fun u hu => haH u ⟨hs.1.trans hu.1, hu.2⟩
    have hbH' : ∀ v ∈ Ioc t t2, b.pos v ∈ H := fun v hv => hbH v ⟨ht.1.trans hv.1, hv.2⟩
    cases e
    case right =>
      have h1 : σ = 1 := by rw [hσdef]; rfl
      obtain ⟨D, hD, φ, hdf, hin, hmp, β, α, hβ, hα, hβ0, hα0, hb, ha, hsub, hDf, htd⟩ :=
        crossing_chart B A htI hsI ht21 hT.2 htt2 hsT hbH' haH'
          ⟨hfc.2.1, hfc.1, hfc.2.2.1.symm, fun s' t' h1 h2 h3 =>
            (hfc.2.2.2 t' s' h2 h1 h3.symm).symm⟩ hcr
      refine ⟨D, hD, φ, hdf, hin, hmp, α, β, hα, hβ, hα0, ha, hb, ?_, ?_, ?_⟩
      · rw [if_pos h1]
        refine Set.disjoint_left.2 fun z hz hR => ?_
        rcases hsub hz with hL | hS
        · exact Set.disjoint_left.1
            (disjoint_leftSide_rightSide hα (by rw [hα0]; rfl)) hL hR
        · exact (connectedComponentIn_subset _ _ hR) hS
      · rw [hDf, union_comm]
      · rw [hab]; exact htd
    case left =>
      have h1 : σ ≠ 1 := by rw [hσdef]; norm_num [Side.sign]
      obtain ⟨D, hD, φ, hdf, hin, hmp, α, β, hα, hβ, hα0, hβ0, ha, hb, hsub, hDf, htd⟩ :=
        crossing_chart A B hsI htI hT.2 ht21 hsT htt2 haH' hbH' hfc hcr
      refine ⟨D, hD, φ, hdf, hin, hmp, α, β, hα, hβ, hα0, ha, hb, ?_, hDf, htd⟩
      rw [if_neg h1]
      exact disjoint_range_leftSide hα hβ hα0 hβ0 hsub
  obtain ⟨D, hD, φ, hdiff, hinj, hmaps, α, β, hα, hβ, hα0, haD, hbD, hdisS, hDf, htend⟩ := hchart
  have hα0i : (α 0).im = 0 := by rw [hα0]; rfl
  -- the window of the first line
  obtain ⟨d, hd0, hdN⟩ : ∃ d : ℝ, 0 < d ∧ Icc (s - d) (s + d) ⊆ N ∩ Ioo 0 T := by
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
      (inter_mem hN (isOpen_Ioo.mem_nhds (show s ∈ Ioo 0 T from ⟨hs.1, hsT⟩)))
    refine ⟨ε / 2, by positivity, fun u hu => hεN ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlo : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have hmid : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have hhi : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have hlo0 : 0 < s - d := (hdN hlo).2.1
  have hhiT : s + d < T := (hdN hhi).2.2
  have hwin : Icc (s - d) (s + d) ⊆ Ico (0 : ℝ) 1 := fun u hu =>
    ⟨(hdN hu).2.1.le, (hdN hu).2.2.trans hT.2⟩
  set re : ℝ → ℝ := fun u => (F.F (a.pos u)).re with hre
  have hres : re s = 0 := by
    show (F.F (a.pos s)).re = 0
    rw [hF0, Complex.zero_re]
  have hmonoW : StrictMonoOn re (Icc (s - d) (s + d)) := hmono.mono fun u hu => (hdN hu).1
  have hreval : ∀ u ∈ Icc (s - d) (s + d), ((re u : ℝ) : ℂ) = F.F (a.pos u) := fun u hu =>
    Complex.ext rfl (by rw [Complex.ofReal_im, hflat u (hdN hu).1])
  have hrec : ContinuousOn re (Icc (s - d) (s + d)) :=
    Complex.continuous_re.comp_continuousOn (F.F.continuous.comp_continuousOn (A.path.mono hwin))
  have hre1 : re (s - d) < 0 := hres ▸ hmonoW hlo hmid (by linarith)
  have hre2 : 0 < re (s + d) := hres ▸ hmonoW hmid hhi (by linarith)
  -- the other part of the first line stays away from the contact
  set τ2 : ℝ≥0 := A.q (s + d) - A.q s with hτ2
  have hsle : A.q s < A.q (s + d) := A.mono hsI (hwin hhi) (by linarith)
  have hτ20 : 0 < τ2 := tsub_pos_of_lt hsle
  have hK2c : IsClosed (α '' Ici τ2) := by
    have hp : IsProperMap α := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨hα.1, ?_⟩
      rw [cocompact_eq_atTop, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
      exact tendsto_comap_iff.2 hα.2.2.2
    exact hp.isClosedMap _ isClosed_Ici
  have h0K2 : (0 : ℂ) ∉ α '' Ici τ2 := by
    rintro ⟨τ, hτ, hτ0⟩
    have : τ = 0 := hα.2.1 (hτ0.trans hα0.symm)
    rw [this] at hτ
    exact not_le.2 hτ20 hτ
  have hFz : F.F.symm 0 = a.pos s := by rw [← hF0]; exact F.F.symm_apply_apply _
  have hzH : a.pos s ∈ H := haH s ⟨hs.1, hsT.le⟩
  have hW1 : F.F.symm ⁻¹' (H ∩ {x | x ∈ D → φ x ∉ α '' Ici τ2}) ∈ 𝓝 (0 : ℂ) := by
    refine F.F.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hFz]
    exact inter_mem (QuantumZipper.isOpen_H.mem_nhds hzH)
      (eventually_nhdsWithin_iff.1 (htend.eventually (hK2c.isOpen_compl.mem_nhds h0K2)))
  set K1 : Set ℂ := (fun u => F.F (a.pos u)) '' (Icc 0 (s - d) ∪ Icc (s + d) T) ∪
    {F.F (b.pos 0)} with hK1
  have hK1c : IsClosed K1 := by
    have hsub : Icc 0 (s - d) ∪ Icc (s + d) T ⊆ Ico (0 : ℝ) 1 := by
      rintro u (hu | hu)
      · exact ⟨hu.1, hu.2.trans_lt (by linarith [hs.2])⟩
      · exact ⟨(by linarith [hs.1] : (0 : ℝ) ≤ s + d).trans hu.1, hu.2.trans_lt hT.2⟩
    exact (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
      (F.F.continuous.comp_continuousOn (A.path.mono hsub))).isClosed).union isClosed_singleton
  have hyx : g.y ≠ g.x := fun hh => by
    rw [hh, sub_self, mul_zero] at hxy
    exact lt_irrefl _ hxy
  have hreal_ne : ∀ (x : ℝ), (x : ℂ) ∉ H := fun x hx => by
    have : 0 < (x : ℂ).im := hx
    rw [Complex.ofReal_im] at this
    exact lt_irrefl _ this
  have hmeet : ∀ u ∈ Icc (0 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) t, a.pos u = b.pos v → u = s ∧ v = t := by
    intro u hu v hv huv
    have huI : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hT.2⟩
    rcases hv.2.eq_or_lt with rfl | hvt
    · exact ⟨A.simple huI hsI (huv.trans hab.symm), rfl⟩
    exfalso
    rcases hu.1.eq_or_lt with rfl | hu0
    · rcases hv.1.eq_or_lt with rfl | hv0
      · rw [hax, hby] at huv
        exact hyx (Complex.ofReal_injective huv).symm
      · have hbv : b.pos v ∈ H := hbt.2.2.2 ⟨hv0, hvt.le⟩
        rw [← huv, hax] at hbv
        exact hreal_ne _ hbv
    · rcases hv.1.eq_or_lt with rfl | hv0
      · have hau : a.pos u ∈ H := haH u ⟨hu0, hu.2⟩
        rw [huv, hby] at hau
        exact hreal_ne _ hau
      · have hmemb : b.pos v ∈ b.pos '' (b.I ∩ Iio t) :=
          ⟨v, ⟨by rw [hbI]; exact ⟨hv0, hvt.trans ht.2⟩, hvt⟩, rfl⟩
        refine Set.disjoint_left.1 hdisj hmemb
          ⟨u, ⟨by rw [haI]; exact ⟨hu0, huI.2⟩, hu.2⟩, huv⟩
  have hFb0 : F.F (b.pos 0) ≠ 0 := by
    intro hh
    have h1 : b.pos 0 = a.pos s := F.F.injective (hh.trans hF0.symm)
    exact ht.1.ne ((hmeet s ⟨hs.1.le, hsT.le⟩ 0 ⟨le_rfl, ht.1.le⟩ h1.symm).2)
  have h0K1 : (0 : ℂ) ∉ K1 := by
    rintro (⟨u, hu, hu0⟩ | hb0)
    · have huI : u ∈ Ico (0 : ℝ) 1 := by
        rcases hu with hu | hu
        · exact ⟨hu.1, hu.2.trans_lt (by linarith [hs.2])⟩
        · exact ⟨(by linarith [hs.1] : (0 : ℝ) ≤ s + d).trans hu.1, hu.2.trans_lt hT.2⟩
      have h1 : u = s := A.simple huI hsI (F.F.injective (hu0.trans hF0.symm))
      rcases hu with hu | hu
      · linarith [hu.2]
      · linarith [hu.1]
    · exact hFb0 (mem_singleton_iff.1 hb0).symm
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧
      (∀ w : ℂ, ‖w‖ ≤ r → F.F.symm w ∈ H ∧ (F.F.symm w ∈ D → φ (F.F.symm w) ∉ α '' Ici τ2)) ∧
      ∀ w : ℂ, ‖w‖ ≤ r → w ∉ K1 := by
    obtain ⟨ρ1, hρ1, h1⟩ := Metric.mem_nhds_iff.1 hW1
    obtain ⟨ρ2, hρ2, h2⟩ := Metric.mem_nhds_iff.1 (hK1c.isOpen_compl.mem_nhds h0K1)
    have hm : 0 < min ρ1 ρ2 := lt_min hρ1 hρ2
    refine ⟨min ρ1 ρ2 / 2, by positivity, fun w hw => h1 ?_, fun w hw => h2 ?_⟩
    · exact mem_ball_zero_iff.2 (lt_of_le_of_lt hw
        (lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)))
    · exact mem_ball_zero_iff.2 (lt_of_le_of_lt hw
        (lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)))
  have hfar : ∀ u ∈ Icc (0 : ℝ) (s - d) ∪ Icc (s + d) T, r < ‖F.F (a.pos u)‖ := fun u hu =>
    lt_of_not_ge fun hc => hr2 _ hc (Or.inl ⟨u, hu, rfl⟩)
  have hfarb : r < ‖F.F (b.pos 0)‖ := lt_of_not_ge fun hc => hr2 _ hc (Or.inr rfl)
  have hreal : ∀ x : ℝ, |x| ≤ r → ∃ u ∈ Icc (s - d) (s + d), F.F (a.pos u) = (x : ℂ) := by
    intro x hx
    have h1 := hfar (s - d) (Or.inl ⟨hlo0.le, le_rfl⟩)
    have h2 := hfar (s + d) (Or.inr ⟨le_rfl, hhiT.le⟩)
    rw [← hreval _ hlo, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre1] at h1
    rw [← hreval _ hhi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre2] at h2
    rw [abs_le] at hx
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith : s - d ≤ s + d) hrec
      (show x ∈ Icc (re (s - d)) (re (s + d)) from ⟨by linarith, by linarith⟩)
    exact ⟨u, hu, by rw [← hreval u hu, hue]⟩
  -- one point on each side of the contact
  have hcont_s : ContinuousAt (fun u => F.F (a.pos u)) s :=
    F.F.continuous.continuousAt.comp (A.path.continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ico_self))
  have hsmall : ∀ᶠ u in 𝓝 s, ‖F.F (a.pos u)‖ < r := by
    have h1 : ∀ᶠ u in 𝓝 s, F.F (a.pos u) ∈ ball (0 : ℂ) r :=
      hcont_s.eventually_mem (by rw [hF0]; exact ball_mem_nhds _ hr)
    exact h1.mono fun u hu => mem_ball_zero_iff.1 hu
  obtain ⟨u1, hu1s, hu1d, hu1r⟩ : ∃ u1, s < u1 ∧ u1 < s + d ∧ ‖F.F (a.pos u1)‖ < r := by
    have h1 : ∀ᶠ u in 𝓝[>] s, s < u ∧ u < s + d ∧ ‖F.F (a.pos u)‖ < r := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : s < s + d)),
        nhdsWithin_le_nhds hsmall] with u h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact h1.exists
  obtain ⟨u', hu's, hu'd, hu'r⟩ : ∃ u', u' < s ∧ s - d < u' ∧ ‖F.F (a.pos u')‖ < r := by
    have h1 : ∀ᶠ u in 𝓝[<] s, u < s ∧ s - d < u ∧ ‖F.F (a.pos u)‖ < r := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : s - d < s)),
        nhdsWithin_le_nhds hsmall] with u h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact h1.exists
  have hu1W : u1 ∈ Icc (s - d) (s + d) := ⟨by linarith, hu1d.le⟩
  have hu'W : u' ∈ Icc (s - d) (s + d) := ⟨hu'd.le, by linarith⟩
  set c : ℝ := re u1 with hc
  set c' : ℝ := re u' with hc'
  have hc0 : 0 < c := hres ▸ hmonoW hmid hu1W hu1s
  have hc'0 : c' < 0 := hres ▸ hmonoW hu'W hmid hu's
  have hcr' : c < r := by
    rw [← hreval _ hu1W, Complex.norm_real, Real.norm_eq_abs] at hu1r
    exact (le_abs_self _).trans_lt hu1r
  have hc'r : -r < c' := by
    rw [← hreval _ hu'W, Complex.norm_real, Real.norm_eq_abs] at hu'r
    exact (abs_lt.1 hu'r).1
  -- the last part of the second line inside the disc
  have hbc : ContinuousOn (fun v => F.F (b.pos v)) (Icc 0 t) :=
    F.F.continuous.comp_continuousOn (B.path.mono fun v hv => ⟨hv.1, hv.2.trans_lt ht.2⟩)
  have hFbt : F.F (b.pos t) = 0 := by rw [← hab]; exact hF0
  obtain ⟨wi, hwi0, hwit, hwir, hin⟩ : ∃ wi, 0 ≤ wi ∧ wi < t ∧ ‖F.F (b.pos wi)‖ = r ∧
      ∀ v ∈ Ioc wi t, ‖F.F (b.pos v)‖ < r := by
    set M : Set ℝ := Icc 0 t ∩ (fun v => ‖F.F (b.pos v)‖) ⁻¹' Ici r with hM
    have hMc : IsCompact M := isCompact_Icc.of_isClosed_subset
      (hbc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    have hMne : M.Nonempty := ⟨0, ⟨le_rfl, ht.1.le⟩, hfarb.le⟩
    have hmem := hMc.sSup_mem hMne
    set wi := sSup M with hwi
    have hle : ∀ v ∈ M, v ≤ wi := fun v hv => le_csSup hMc.bddAbove hv
    have hwit : wi < t := by
      refine lt_of_le_of_ne hmem.1.2 fun hh => ?_
      have h1 : r ≤ ‖F.F (b.pos wi)‖ := hmem.2
      rw [hh, hFbt, norm_zero] at h1
      linarith
    have hin : ∀ v ∈ Ioc wi t, ‖F.F (b.pos v)‖ < r := fun v hv =>
      lt_of_not_ge fun hc => not_le.2 hv.1 (hle v ⟨⟨hmem.1.1.trans hv.1.le, hv.2⟩, hc⟩)
    refine ⟨wi, hmem.1.1, hwit, le_antisymm (le_of_not_gt fun hgt => ?_) hmem.2, hin⟩
    have hsub : Icc wi t ⊆ Icc 0 t := Icc_subset_Icc hmem.1.1 le_rfl
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc' hwit.le (hbc.norm.mono hsub)
      (show r ∈ Icc ‖F.F (b.pos t)‖ ‖F.F (b.pos wi)‖ from
        ⟨by rw [hFbt, norm_zero]; exact hr.le, hgt.le⟩)
    have hvw : v = wi := le_antisymm (hle v ⟨hsub hv, le_of_eq hve.symm⟩) hv.1
    rw [hvw] at hve
    exact hgt.ne' hve
  set par : ℝ → ℝ := fun τ => wi + τ * (t - wi) with hpar
  set βr : ℝ → ℂ := fun τ => F.F (b.pos (par τ)) with hβr
  have hpar_mem : ∀ τ ∈ Icc (0 : ℝ) 1, par τ ∈ Icc wi t := by
    intro τ hτ
    have h1 : 0 ≤ t - wi := by linarith
    have h2 := mul_le_mul_of_nonneg_right hτ.2 h1
    have h3 := mul_nonneg hτ.1 h1
    exact ⟨by simp only [hpar]; linarith, by simp only [hpar]; linarith⟩
  have hbinj : InjOn (fun v => F.F (b.pos v)) (Icc 0 t) := fun v hv w hw hh =>
    B.simple ⟨hv.1, hv.2.trans_lt ht.2⟩ ⟨hw.1, hw.2.trans_lt ht.2⟩ (F.F.injective hh)
  have hsubw : Icc wi t ⊆ Icc 0 t := Icc_subset_Icc hwi0 le_rfl
  have hβc : ContinuousOn βr (Icc 0 1) :=
    (hbc.mono hsubw).comp (by fun_prop : Continuous par).continuousOn hpar_mem
  have hβi : InjOn βr (Icc 0 1) := by
    intro x hx y hy hh
    have h1 := hbinj (hsubw (hpar_mem x hx)) (hsubw (hpar_mem y hy)) hh
    simp only [hpar] at h1
    exact mul_right_cancel₀ (sub_ne_zero.2 hwit.ne') (add_left_cancel h1)
  have hβ0 : ‖βr 0‖ = r := by
    have h1 : par 0 = wi := by simp [hpar]
    simp only [hβr, h1]; exact hwir
  have hβ1 : βr 1 = 0 := by
    have h1 : par 1 = t := by simp [hpar]
    simp only [hβr, h1]; exact hFbt
  have hβlt : ∀ τ ∈ Ioc (0 : ℝ) 1, ‖βr τ‖ < r := by
    intro τ hτ
    refine hin _ ⟨?_, (hpar_mem τ (Ioc_subset_Icc_self hτ)).2⟩
    have := mul_pos hτ.1 (sub_pos.2 hwit)
    simp only [hpar]; linarith
  -- the second line before the contact has no real point in the disc
  have hnoreal : ∀ v ∈ Ico (0 : ℝ) t, ∀ x : ℝ, |x| ≤ r → F.F (b.pos v) ≠ (x : ℂ) := by
    intro v hv x hx hh
    obtain ⟨u, hu, hue⟩ := hreal x hx
    have huv : a.pos u = b.pos v := F.F.injective (hue.trans hh.symm)
    have h1 := hmeet u ⟨(hdN hu).2.1.le, (hdN hu).2.2.le⟩ v ⟨hv.1, hv.2.le⟩ huv
    exact hv.2.ne h1.2
  have hβim : ∀ τ ∈ Ioo (0 : ℝ) 1, (βr τ).im ≠ 0 := by
    intro τ hτ him
    have h1 := mul_pos hτ.1 (sub_pos.2 hwit)
    have h2 := mul_lt_mul_of_pos_right hτ.2 (sub_pos.2 hwit)
    have hp : par τ ∈ Ioo wi t := ⟨by simp only [hpar]; linarith, by simp only [hpar]; linarith⟩
    have hn : ‖βr τ‖ < r := hβlt τ ⟨hτ.1, hτ.2.le⟩
    refine hnoreal (par τ) ⟨hwi0.trans hp.1.le, hp.2⟩ (βr τ).re
      ((Complex.abs_re_le_norm _).trans hn.le) ?_
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
  set E : Set ℂ := (fun v => F.F (b.pos v)) '' Icc 0 wi with hE
  have hEc : IsCompact E := isCompact_Icc.image_of_continuousOn
    (hbc.mono (Icc_subset_Icc le_rfl hwit.le))
  have hEr : ∀ x : ℝ, |x| ≤ r → (x : ℂ) ∉ E := by
    rintro x hx ⟨v, hv, hve⟩
    exact hnoreal v ⟨hv.1, hv.2.trans_lt hwit⟩ x hx hve
  have hEβ : ∀ w ∈ E, w ∈ βr '' Icc 0 1 → ‖w‖ = r := by
    rintro w ⟨v, hv, rfl⟩ ⟨τ, hτ, hτe⟩
    have h1 := hbinj (hsubw (hpar_mem τ hτ)) ⟨hv.1, hv.2.trans hwit.le⟩ hτe
    have h2 : v = wi := le_antisymm hv.2 (h1 ▸ (hpar_mem τ hτ).1)
    show ‖F.F (b.pos v)‖ = r
    rw [h2]; exact hwir
  have hcover : ∀ v ∈ Icc (0 : ℝ) t, F.F (b.pos v) ∈ βr '' Icc 0 1 ∪ E := by
    intro v hv
    by_cases h1 : v ≤ wi
    · exact Or.inr ⟨v, ⟨hv.1, h1⟩, rfl⟩
    refine Or.inl ⟨(v - wi) / (t - wi), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (sub_pos.2 hwit)]; linarith [hv.2]
    · have h2 : par ((v - wi) / (t - wi)) = v := by
        simp only [hpar]
        rw [div_mul_cancel₀ _ (sub_ne_zero.2 hwit.ne')]; ring
      simp only [hβr, h2]
  -- reflect when the bad side is the upper one
  obtain ⟨κ, hκc, hκκ, hκn, hκr, hκi⟩ : ∃ κ : ℂ → ℂ, Continuous κ ∧ (∀ z, κ (κ z) = z) ∧
      (∀ z, ‖κ z‖ = ‖z‖) ∧ (∀ x : ℝ, κ x = x) ∧
      ∀ x η : ℝ, κ ((x : ℂ) - η * Complex.I) = (x : ℂ) - σ * η * Complex.I ∧
        ∀ z : ℂ, (κ z).im = σ * z.im := by
    rcases hσ with h1 | h1
    · refine ⟨id, continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun x η => ?_⟩
      exact ⟨by rw [h1]; simp, fun z => by rw [h1, one_mul]; rfl⟩
    · refine ⟨starRingEnd ℂ, Complex.continuous_conj, fun z => Complex.conj_conj z,
        fun z => Complex.norm_conj z, fun x => Complex.conj_ofReal x, fun x η => ?_⟩
      refine ⟨?_, fun z => by rw [h1, Complex.conj_im]; ring⟩
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, h1]
      push_cast; ring
  have hκinj : Function.Injective κ := fun x y hh => by rw [← hκκ x, hh, hκκ]
  have hκim : ∀ z : ℂ, (κ z).im = σ * z.im := (hκi 0 0).2
  have hκs : ∀ x η : ℝ, κ ((x : ℂ) - η * Complex.I) = (x : ℂ) - σ * η * Complex.I :=
    fun x η => (hκi x η).1
  have hsd := halfDisc_shore (r := r) hr (β := κ ∘ βr) (hκc.comp_continuousOn hβc)
    (fun x hx y hy hh => hβi hx hy (hκinj hh)) (by simp only [Function.comp, hκn]; exact hβ0)
    (fun τ hτ => by simp only [Function.comp, hκn]; exact hβlt τ hτ)
    (by
      have h0 : κ 0 = 0 := by simpa using hκr 0
      simp only [Function.comp, hβ1, h0])
    (fun τ hτ => by
      simp only [Function.comp, hκim]
      refine mul_ne_zero ?_ (hβim τ hτ)
      rcases hσ with h1 | h1 <;> rw [h1] <;> norm_num)
    (E := κ '' E) (hEc.image hκc)
    (fun x hx ⟨w, hw, hwe⟩ => by
      have h1 : w = (x : ℂ) := hκinj (hwe.trans (hκr x).symm)
      exact hEr x hx (h1 ▸ hw))
    (fun w ⟨w0, hw0, hwe⟩ ⟨τ, hτ, hτe⟩ => by
      rw [← hwe, hκn]
      exact hEβ w0 hw0 ⟨τ, hτ, hκinj (hτe.trans hwe.symm)⟩)
    (c := c) (c' := c') ⟨hc0, hcr'⟩ ⟨hc'r, hc'0⟩
  obtain ⟨δ, hδ, hshore⟩ := hsd
  -- the side of the chart at the positive point
  have hFc : F.F.symm (c : ℂ) = a.pos u1 := by
    rw [hreval _ hu1W]; exact F.F.symm_apply_apply _
  have hu1D := haD u1 ⟨hu1s, (hu1d.trans hhiT).le⟩
  obtain ⟨r1, hr10, K, hK1D, hGc, hGK⟩ :=
    exists_pairLift_comp hPL hD hdiff hinj (c := (c : ℂ)) (hFc ▸ hu1D.1)
  set G : ℂ → ℂ := fun z => φ (F.F.symm z) with hG
  have hside : ∀ᶠ η : ℝ in 𝓝[>] 0,
      G (c + η * Complex.I) ∈ leftSide α ∧ G (c - η * Complex.I) ∈ rightSide α := by
    have hu1I : u1 ∈ Ico (0 : ℝ) 1 := hwin hu1W
    obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (u1 - ε) (u1 + ε),
        u ∈ Ioo s (s + d) ∧ F.F (a.pos u) ∈ ball (c : ℂ) r1 := by
      have hc1 : ContinuousAt (fun u => F.F (a.pos u)) u1 :=
        F.F.continuous.continuousAt.comp (A.path.continuousAt (mem_of_superset
          (isOpen_Ioo.mem_nhds (show u1 ∈ Ioo (0 : ℝ) 1 from
            ⟨hs.1.trans hu1s, hu1I.2⟩)) Ioo_subset_Ico_self))
      have h1 : ∀ᶠ u in 𝓝 u1, u ∈ Ioo s (s + d) ∧ F.F (a.pos u) ∈ ball (c : ℂ) r1 :=
        Filter.Eventually.and (isOpen_Ioo.mem_nhds ⟨hu1s, hu1d⟩)
          (hc1.eventually_mem (by rw [← hreval _ hu1W]; exact ball_mem_nhds _ hr10))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨ε / 2, by positivity, fun u hu => hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    set p' := u1 - ε with hp'
    set q' := u1 + ε with hq'
    have hpq : p' ≤ q' := by linarith
    have hp'm : p' ∈ Icc p' q' := ⟨le_rfl, hpq⟩
    have hq'm : q' ∈ Icc p' q' := ⟨hpq, le_rfl⟩
    have hu1m : u1 ∈ Icc p' q' := ⟨by linarith, by linarith⟩
    have hIcc : Icc p' q' ⊆ Icc (s - d) (s + d) := fun u hu =>
      ⟨by linarith [(hεb u hu).1.1], (hεb u hu).1.2.le⟩
    set ρf : ℝ → ℝ := fun u => ((A.q u - A.q s : ℝ≥0) : ℝ) with hρf
    have hqlt : ∀ u ∈ Icc p' q', ∀ v ∈ Icc p' q', u < v → ρf u < ρf v := by
      intro u hu v hv huv
      have h1 : A.q s ≤ A.q u :=
        (A.mono.le_iff_le hsI (hwin (hIcc hu))).2 (hεb u hu).1.1.le
      exact NNReal.coe_lt_coe.2 (tsub_lt_tsub_right_of_le h1
        (A.mono (hwin (hIcc hu)) (hwin (hIcc hv)) huv))
    have hqle : MonotoneOn ρf (Icc p' q') := fun u hu v hv huv => by
      rcases huv.eq_or_lt with h1 | h1
      · rw [h1]
      · exact (hqlt u hu v hv h1).le
    have hρc : ContinuousOn ρf (Icc p' q') := by
      refine NNReal.continuous_coe.comp_continuousOn ?_
      exact (A.cont.mono fun u hu => hwin (hIcc hu)).sub continuousOn_const
    have hp0 : 0 < ρf p' := by
      refine NNReal.coe_pos.2 (tsub_pos_of_lt ?_)
      exact A.mono hsI (hwin (hIcc hp'm)) (hεb p' hp'm).1.1
    have hmemr : ∀ u ∈ Icc p' q', ((re u : ℝ) : ℂ) ∈ ball (c : ℂ) r1 := fun u hu => by
      rw [hreval u (hIcc hu)]; exact (hεb u hu).2
    have habs : ∀ u ∈ Icc p' q', |re u - c| < r1 := fun u hu => by
      have h1 := hmemr u hu
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at h1
      exact h1
    refine side_of_chart (α := α) (G := G) (K := K) (c := c) (x1 := re p') (x2 := re q')
      (r := r1) (p := ρf p') (q := ρf q') (τ1 := ρf u1) (p' := p') (q' := q') (ρ := ρf)
      (y := re) hα hα0 hr10 hGK hGc ?_ ?_ hp0 ?_ hpq hρc rfl rfl ?_ (hrec.mono hIcc) rfl rfl
      hmemr ?_ ?_ ?_
    · exact ⟨by linarith [(abs_lt.1 (habs p' hp'm)).1],
        hmonoW (hIcc hp'm) hu1W (by linarith)⟩
    · exact ⟨hmonoW hu1W (hIcc hq'm) (by linarith),
        by linarith [(abs_lt.1 (habs q' hq'm)).2]⟩
    · exact ⟨hqlt _ hp'm _ hu1m (by linarith), hqlt _ hu1m _ hq'm (by linarith)⟩
    · exact fun u hu => ⟨hqle hp'm hu hu.1, hqle hu hq'm hu.2⟩
    · intro u hu
      have h1 := haD u ⟨(hεb u hu).1.1, ((hεb u hu).1.2.trans hhiT).le⟩
      have h2 : F.F.symm (re u : ℂ) = a.pos u := by
        rw [hreval u (hIcc hu)]; exact F.F.symm_apply_apply _
      simp only [hρf, Real.toNNReal_coe, hG, h2]
      exact h1.2.symm
    · have h1 := hu1D.2
      simp only [hρf, Real.toNNReal_coe, hG, hFc]
      exact h1
    · have h1 := hmaps hu1D.1
      simp only [hG, hFc]
      exact h1
  -- the negative point is inside the Jordan curve of the two arcs
  set J : Set ℂ := a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc g.x g.y
    with hJ
  have hinside : ∀ᶠ η : ℝ in 𝓝[>] 0,
      F.F.symm ((c' : ℂ) - σ * η * Complex.I) ∈ InteractingSLE.WangWu.jordanIn J := by
    set d' : ℝ := min (u' - (s - d)) (s - u') / 2 with hd'
    have hd'0 : 0 < d' := by
      have : 0 < min (u' - (s - d)) (s - u') := lt_min (by linarith) (by linarith)
      positivity
    have hd'1 : d' < u' - (s - d) := by
      have := min_le_left (u' - (s - d)) (s - u')
      simp only [hd'] at hd'0 ⊢; linarith
    have hd'2 : d' < s - u' := by
      have := min_le_right (u' - (s - d)) (s - u')
      simp only [hd'] at hd'0 ⊢; linarith
    have hsubW : Icc (u' - d') (u' + d') ⊆ Icc (s - d) (s + d) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := (inside_of_flat (A := a.pos) (B := b.pos) (s := s) (t := t) (x := g.x) (y := g.y)
      (σ := σ) hs.1 ht.1
      (A.path.mono fun u hu => ⟨hu.1, hu.2.trans_lt hs.2⟩)
      (B.path.mono fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩)
      (A.simple.mono (show Icc (0 : ℝ) s ⊆ Ico (0 : ℝ) 1 from
        fun u hu => ⟨hu.1, hu.2.trans_lt hs.2⟩))
      (B.simple.mono (show Icc (0 : ℝ) t ⊆ Ico (0 : ℝ) 1 from
        fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩))
      hax hby hσ hxy (fun u hu => haH u ⟨hu.1, hu.2.trans hsT.le⟩)
      (fun v hv => hbt.2.2.2 hv) hab
      (fun u hu v hv huv => (hmeet u ⟨hu.1, hu.2.trans hsT.le⟩ v hv huv).1)
      (F := F.F) (L := F.L) hPL (u' := u') (d := d') hd'0 (by linarith) (by linarith)
      (fun u hu => hflat u (hdN (hsubW hu)).1) (hmonoW.mono hsubW)).2
    rw [← hreval u' hu'W] at h1
    exact h1
  -- conclude
  by_contra hcon
  have hbad : ∃ᶠ v in 𝓝[>] t, ¬ 0 ≤ σ * (F.F (b.pos v)).im := Filter.not_eventually.1 hcon
  have hnear : ∀ᶠ v in 𝓝[>] t, v ∈ Ioc t t2 ∧ ‖F.F (b.pos v)‖ < δ := by
    have hbct : ContinuousAt (fun v => F.F (b.pos v)) t :=
      F.F.continuous.continuousAt.comp (B.path.continuousAt
        (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self))
    have h1 : ∀ᶠ v in 𝓝 t, F.F (b.pos v) ∈ ball (0 : ℂ) δ :=
      hbct.eventually_mem (by rw [hFbt]; exact ball_mem_nhds _ hδ)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htt2),
      nhdsWithin_le_nhds h1] with v h2 h3 h4
    exact ⟨⟨h2, le_of_lt h3⟩, mem_ball_zero_iff.1 h4⟩
  obtain ⟨w, hwbad, hw, hwδ⟩ := (hbad.and_eventually hnear).exists
  set z : ℂ := F.F (b.pos w) with hz
  have hzβ : κ z ∉ (κ ∘ βr) '' Icc 0 1 := by
    rintro ⟨τ, hτ, hτe⟩
    have h1 : F.F (b.pos (par τ)) = F.F (b.pos w) := hκinj hτe
    have h2 := hpar_mem τ hτ
    have h3 : par τ = w := B.simple ⟨hwi0.trans h2.1, h2.2.trans_lt ht.2⟩
      ⟨ht.1.le.trans hw.1.le, hw.2.trans_lt ht21⟩ (F.F.injective h1)
    exact absurd (h3 ▸ h2.2) (not_le.2 hw.1)
  have hP := hshore (κ z) (by rw [hκn]; exact hwδ) (by rw [hκim]; exact not_le.1 hwbad) hzβ
  obtain ⟨η, hη1, hη2, ⟨P', hP'c, hP's, hzP', hor'⟩⟩ := (hside.and (hinside.and hP)).exists
  set P : Set ℂ := κ '' P' with hPdef
  have hzP : z ∈ P := ⟨κ z, hzP', hκκ z⟩
  have hPmem : ∀ v ∈ P, ‖v‖ < r ∧ v.im ≠ 0 ∧ v ∉ βr '' Icc 0 1 ∪ E := by
    rintro v ⟨v', hv', rfl⟩
    have h1 := hP's hv'
    refine ⟨by rw [hκn]; exact h1.1.1, ?_, ?_⟩
    · rw [hκim]
      refine mul_ne_zero ?_ (ne_of_lt h1.1.2)
      rcases hσ with h2 | h2 <;> rw [h2] <;> norm_num
    · rintro (⟨τ, hτ, hτe⟩ | hvE)
      · exact h1.2 (Or.inl ⟨τ, hτ, by simp only [Function.comp, hτe, hκκ]⟩)
      · exact h1.2 (Or.inr ⟨κ v', hvE, hκκ v'⟩)
  set O : Set ℂ := H \ (a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t) with hO
  have hPO : F.F.symm '' P ⊆ O := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hPmem v hv
    refine ⟨(hr1 v h1.le).1, ?_⟩
    rintro (⟨u, hu, hue⟩ | ⟨u, hu, hue⟩)
    · have hv' : v = F.F (a.pos u) := by rw [hue, F.F.apply_symm_apply]
      by_cases hud : u ≤ s - d
      · have := hfar u (Or.inl ⟨hu.1, hud⟩)
        rw [← hv'] at this
        exact lt_asymm this h1
      · have huW : u ∈ Icc (s - d) (s + d) := ⟨le_of_not_ge hud, by linarith [hu.2]⟩
        exact h2 (by rw [hv']; exact hflat u (hdN huW).1)
    · exact h3 (by
        have hv' : v = F.F (b.pos u) := by rw [hue, F.F.apply_symm_apply]
        rw [hv']; exact hcover u hu)
  have hbw : b.pos w ∈ D := (hbD w hw).1
  have hbwO : b.pos w ∈ unboundedPart O := by rw [hO, ← hDf]; exact hbw
  set Lo : Set ℂ := connectedComponentIn O (b.pos w) with hLo
  have hPpre : IsPreconnected (F.F.symm '' P) :=
    (hP'c.image κ hκc.continuousOn).image _ F.F.symm.continuous.continuousOn
  have hbwP : b.pos w ∈ F.F.symm '' P := ⟨z, hzP, F.F.symm_apply_apply _⟩
  have hPLo : F.F.symm '' P ⊆ Lo := hPpre.subset_connectedComponentIn hbwP hPO
  have hLoD : Lo ⊆ D := by
    intro x hx
    rw [hDf]
    refine ⟨connectedComponentIn_subset _ _ hx, ?_⟩
    rw [← connectedComponentIn_eq hx]
    exact hbwO.2
  have hPD : F.F.symm '' P ⊆ D := hPLo.trans hLoD
  rcases hor' with hpos | hneg
  · have hmemP : (c : ℂ) - σ * η * Complex.I ∈ P := ⟨_, hpos, hκs c η⟩
    set S : Set ℂ := if σ = 1 then rightSide α else leftSide α with hS
    have hGS : G ((c : ℂ) - σ * η * Complex.I) ∈ S := by
      rcases hσ with h1 | h1
      · rw [hS, if_pos h1, h1]
        simpa using hη1.2
      · rw [hS, if_neg (by rw [h1]; norm_num), h1]
        have h2 : (c : ℂ) - ((-1 : ℝ) : ℂ) * η * Complex.I = c + η * Complex.I := by
          push_cast; ring
        rw [h2]; exact hη1.1
    have hco : ContinuousOn φ (F.F.symm '' P) := hdiff.continuousOn.mono hPD
    have hpc : IsPreconnected (φ '' (F.F.symm '' P)) := hPpre.image _ hco
    have hcov : φ '' (F.F.symm '' P) ⊆ leftSide α ∪ rightSide α := by
      rw [← compl_seedRayClosure_eq hα hα0i]
      rintro _ ⟨x, hx, rfl⟩
      have hxD := hPD hx
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨h1, h2, -⟩ := hPmem v hv
      have hH : 0 < (φ (F.F.symm v)).im := hmaps hxD
      rintro (⟨τ, hτ⟩ | ⟨-, hray⟩)
      · rcases le_or_gt τ2 τ with hτ2' | hτ2'
        · exact (hr1 v h1.le).2 hxD ⟨τ, hτ2', hτ⟩
        rcases eq_or_ne τ 0 with hτ0 | hτ0
        · rw [← hτ, hτ0, hα0, Complex.zero_im] at hH
          exact lt_irrefl _ hH
        have h3 : A.q s + τ < A.q (s + d) := by
          have := add_lt_add_right hτ2' (A.q s)
          rwa [hτ2, add_tsub_cancel_of_le hsle.le] at this
        have hlife : ((A.q s + τ : ℝ≥0) : ℝ≥0∞) < A.life :=
          (ENNReal.coe_lt_coe.2 h3).trans (A.onto.mapsTo (hwin hhi))
        obtain ⟨u, hu, hue⟩ := A.onto.surjOn hlife
        have hsu : s < u := (A.mono.lt_iff_lt hsI hu).1
          (hue ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 hτ0))
        have hud : u < s + d := (A.mono.lt_iff_lt hu (hwin hhi)).1 (hue ▸ h3)
        have huD := haD u ⟨hsu, (hud.trans hhiT).le⟩
        have hval := huD.2
        rw [hue, add_tsub_cancel_left, hτ] at hval
        have hpt := hinj huD.1 hxD hval
        have hv' : v = F.F (a.pos u) := by rw [hpt, F.F.apply_symm_apply]
        exact h2 (by rw [hv']; exact hflat u (hdN ⟨by linarith, hud.le⟩).1)
      · rw [hα0, Complex.zero_im] at hray
        exact absurd hH (not_lt.2 hray)
    have hLoL : IsOpen (leftSide α) :=
      (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
    have hRo : IsOpen (rightSide α) :=
      (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
    have hdis := disjoint_leftSide_rightSide hα hα0i
    have hw0 : G ((c : ℂ) - σ * η * Complex.I) ∈ φ '' (F.F.symm '' P) :=
      ⟨_, ⟨_, hmemP, rfl⟩, rfl⟩
    have hsubS : φ '' (F.F.symm '' P) ⊆ S := by
      rcases hσ with h1 | h1
      · have hSe : S = rightSide α := by rw [hS, if_pos h1]
        rcases hpc.subset_or_subset hLoL hRo hdis hcov with hc | hc
        · exact absurd (hSe ▸ hGS) (Set.disjoint_left.1 hdis (hc hw0))
        · rw [hSe]; exact hc
      · have hSe : S = leftSide α := by rw [hS, if_neg (by rw [h1]; norm_num)]
        rcases hpc.subset_or_subset hLoL hRo hdis hcov with hc | hc
        · rw [hSe]; exact hc
        · exact absurd (hc hw0) (Set.disjoint_left.1 hdis (hSe ▸ hGS))
    have hbS : φ (b.pos w) ∈ S := hsubS ⟨_, hbwP, rfl⟩
    rw [(hbD w hw).2] at hbS
    exact Set.disjoint_left.1 hdisS (mem_range_self _) hbS
  · have hmemP : (c' : ℂ) - σ * η * Complex.I ∈ P := ⟨_, hneg, hκs c' η⟩
    have hLoJ : Disjoint Lo J := by
      refine Set.disjoint_left.2 fun x hx hxJ => ?_
      have h1 := connectedComponentIn_subset _ _ hx
      rcases hxJ with h2 | ⟨τ, -, rfl⟩
      · exact h1.2 h2
      · exact hreal_ne τ h1.1
    have hout := InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected
      isPreconnected_connectedComponentIn hbwO.2 hLoJ (hPLo ⟨_, hmemP, rfl⟩)
    exact hout.2 hη2.2

end IGBlueprint.Lib.N27_3
