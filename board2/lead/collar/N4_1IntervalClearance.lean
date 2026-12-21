import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import InteractingSLE.Spec.ZhanGT4.D9Clear
import InteractingSLE.Spec.Zhan.AvoidHeight
import InteractingSLE.Spec.Ito.Loewner

/-! If a compact remote hull misses the closed observed hull and its
real points lie beyond two surviving collar endpoints, its moving
image stays uniformly clear of the entire real interval between the
images of those endpoints. This also protects the force positions
which have previously collided with the driver. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_protected_fwdMap {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T)
    {C : Set ℂ} (hC : ∀ z ∈ C, ∃ u, IsForwardSol W z T u) :
    ContinuousOn (fun p : ℝ × ℂ => fwdMap W p.1 p.2) (Icc 0 T ×ˢ C) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  obtain ⟨v,hv⟩ := hC z hz
  obtain ⟨δ,hδ,hl⟩ := exists_two_mul_le_norm_of_isForwardSol hT hv
  have hr : 0 < ZhanGT4.aliveRad T δ := ZhanGT4.aliveRad_pos hδ
  have h := ZhanGT4.continuousOn_fwdMap_aliveDisc hW hv hδ hl (t,z)
    ⟨ht,mem_ball_self hr⟩
  refine h.mono_of_mem_nhdsWithin ?_
  have hz' : ∀ᶠ q : ℝ × ℂ in 𝓝[Icc 0 T ×ˢ C] (t,z), q.2 ∈ ball z (ZhanGT4.aliveRad T δ) :=
    ((continuous_snd.tendsto (t,z)).eventually (ball_mem_nhds z hr)).filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ q in 𝓝[Icc 0 T ×ˢ C] (t,z), q ∈ Icc 0 T ×ˢ C := self_mem_nhdsWithin
  filter_upwards [hz',hmem] with q hqz hq
  exact ⟨hq.1,hqz⟩

theorem real_interval_clearance {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T)
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ Hbar)
    (hd : Disjoint C (closure (fwdHull W T))) {l r : ℝ} (hl : l < W 0) (hr : W 0 < r)
    (hlive : ∃ u, IsForwardSol W (l : ℂ) T u) (hrive : ∃ u, IsForwardSol W (r : ℂ) T u)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ C → x < l ∨ r < x) (hne : C.Nonempty) :
    ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (fwdMap W t l).re (fwdMap W t r).re,
      ∀ z ∈ closure (fwdMap W t '' C), δ ≤ ‖z-(y : ℂ)‖ := by
  have hCalive : ∀ z ∈ C, ∃ u, IsForwardSol W z T u := by
    intro z hz
    have hzi : 0 ≤ z.im := hCH hz
    have hzn : z ∉ closure (fwdHull W T) := Set.disjoint_left.1 hd hz
    rcases hzi.eq_or_lt with hzero|hpos
    · have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzero.symm)
      have hrealz := hreal z.re (he ▸ hz)
      have hx : z.re ≠ W 0 := fun h => by rw [h] at hrealz; exact hrealz.elim (not_lt_of_gt hl) (not_lt_of_gt hr)
      have hn : (z.re : ℂ) ∉ closure (fwdHull W T) := he ▸ hzn
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hn
      have hd' : Disjoint (ball (z.re : ℂ) ε) (fwdHull W T) :=
        Set.disjoint_left.2 fun w hw hwK => hball hw (subset_closure hwK)
      rw [he]
      exact ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hW hx hT hε hd'
    · exact QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hT hpos fun h => hzn (subset_closure h)
  obtain ⟨u,hu⟩ := hlive
  obtain ⟨v,hv⟩ := hrive
  have hfc := continuousOn_protected_fwdMap hW hT hCalive
  have hlc : ContinuousOn (fun t => (fwdMap W t l).re) (Icc 0 T) := by
    apply Complex.continuous_re.comp_continuousOn
    exact hu.1.congr fun t ht => (fwdMap_eq_of_isForwardSol hW hu ht)
  have hrc : ContinuousOn (fun t => (fwdMap W t r).re) (Icc 0 T) := by
    apply Complex.continuous_re.comp_continuousOn
    exact hv.1.congr fun t ht => (fwdMap_eq_of_isForwardSol hW hv ht)
  let P := Icc (0 : ℝ) T ×ˢ C ×ˢ Icc (0 : ℝ) 1
  let b := fun p : ℝ × ℂ × ℝ => (1-p.2.2)*(fwdMap W p.1 l).re+p.2.2*(fwdMap W p.1 r).re
  let R := fun p : ℝ × ℂ × ℝ => ‖fwdMap W p.1 p.2.1-(b p : ℂ)‖
  have hPc : IsCompact P := isCompact_Icc.prod (hC.prod isCompact_Icc)
  have hbc : ContinuousOn b P := by
    have hl' : ContinuousOn (fun p : ℝ × ℂ × ℝ => (fwdMap W p.1 l).re) P := hlc.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hr' : ContinuousOn (fun p : ℝ × ℂ × ℝ => (fwdMap W p.1 r).re) P := hrc.comp continuous_fst.continuousOn (fun p hp => hp.1)
    exact ((continuousOn_const.sub (continuous_snd.snd.continuousOn)).mul hl').add
      (continuous_snd.snd.continuousOn.mul hr')
  have hRc : ContinuousOn R P :=
    ((hfc.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun p hp => ⟨hp.1,hp.2.1⟩)).sub (continuous_ofReal.comp_continuousOn hbc)).norm
  have hPpos : ∀ p ∈ P, 0 < R p := by
    rintro ⟨t,z,lam⟩ ⟨ht,hz,hlam⟩
    apply norm_pos_iff.2
    intro hz0
    have hLR : (fwdMap W t l).re < (fwdMap W t r).re := by
      rw [fwdMap_eq_of_isForwardSol hW hu ht,fwdMap_eq_of_isForwardSol hW hv ht]
      exact Zhan.re_lt_re_of_isForwardSol hW (hl.trans hr) hu hv ht
    have hb : b (t,z,lam) ∈ Icc (fwdMap W t l).re (fwdMap W t r).re := by
      change (fwdMap W t l).re ≤ _ ∧ _ ≤ (fwdMap W t r).re
      constructor <;> dsimp [b] <;> nlinarith [mul_nonneg hlam.1 (sub_nonneg.2 hLR.le),mul_nonneg (sub_nonneg.2 hlam.2) (sub_nonneg.2 hLR.le)]
    have heq : fwdMap W t z = (b (t,z,lam) : ℂ) := sub_eq_zero.1 hz0
    have hzi : 0 ≤ z.im := hCH hz
    rcases hzi.eq_or_lt with hzero|hpos
    · have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzero.symm)
      have hz' : (z.re : ℂ) ∈ C := he ▸ hz
      obtain ⟨q,hq⟩ := hCalive _ hz'
      have hre : (fwdMap W t z).re = (q t).re := by rw [he,fwdMap_eq_of_isForwardSol hW hq ht]
      have hrb := congrArg Complex.re heq
      rw [ofReal_re,hre] at hrb
      rcases hreal z.re hz' with hleft|hright
      · have hlt := Zhan.re_lt_re_of_isForwardSol hW hleft hq hu ht
        rw [← fwdMap_eq_of_isForwardSol hW hu ht,hrb] at hlt
        exact (not_lt_of_ge hb.1) hlt
      · have hlt := Zhan.re_lt_re_of_isForwardSol hW hright hv hq ht
        rw [← fwdMap_eq_of_isForwardSol hW hv ht,hrb] at hlt
        exact (not_lt_of_ge hb.2) hlt
    · have hi := Ito.im_fwdMap_pos hW hT ⟨hpos,fun hK => Set.disjoint_left.1 hd hz (subset_closure hK)⟩ ht
      rw [heq,ofReal_im] at hi
      exact lt_irrefl _ hi
  obtain ⟨z₀,hz₀⟩ := hne
  have hpne : P.Nonempty := ⟨(0,z₀,0),⟨⟨le_rfl,hT⟩,hz₀,⟨le_rfl,zero_le_one⟩⟩⟩
  obtain ⟨p,hp,hmin⟩ := hPc.exists_isMinOn hpne hRc
  refine ⟨R p,hPpos _ hp,?_⟩
  intro t ht y hy z hz
  have hcomp : IsCompact (fwdMap W t '' C) := hC.image_of_continuousOn
    (hfc.comp (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨ht,hw⟩)
  rw [hcomp.isClosed.closure_eq] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  have hLR : (fwdMap W t l).re < (fwdMap W t r).re := by
    rw [fwdMap_eq_of_isForwardSol hW hu ht,fwdMap_eq_of_isForwardSol hW hv ht]
    exact Zhan.re_lt_re_of_isForwardSol hW (hl.trans hr) hu hv ht
  let lam := (y-(fwdMap W t l).re) / ((fwdMap W t r).re-(fwdMap W t l).re)
  have hlam : lam ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hLR.le),
    (div_le_iff₀ (sub_pos.2 hLR)).2 (by linarith [hy.2])⟩
  have hb : b (t,w,lam) = y := by
    dsimp [b,lam]
    field_simp [sub_ne_zero.mpr hLR.ne']
    ring
  have h := hmin (show (t,w,lam) ∈ P from ⟨ht,hw,hlam⟩)
  change R p ≤ ‖fwdMap W t w - (b (t,w,lam) : ℂ)‖ at h
  rwa [hb] at h

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_protected_fwdMap
#print axioms IGBlueprint.Lib.N4_1.real_interval_clearance
