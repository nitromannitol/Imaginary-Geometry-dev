import IGBlueprint.Lib.N4_1ActualTargetRate
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import InteractingSLE.Spec.ZhanGT4.D9Clear
import InteractingSLE.Spec.Zhan.AvoidHeight
import InteractingSLE.Spec.Ito.Loewner


/-! Real buffer endpoints in the normalized passive-target chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem target_wall_interval_clear {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r)
    (hL : N.middle.l ≤ L) (hLi : L < N.inner.l) (hRi : N.inner.r < R) (hRx : R < x) :
    let a := A.wall x
    let l := Sec7.targetChangeReal a (A.wall L)
    let r := Sec7.targetChangeReal a (A.wall R)
    let K := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    l < 0 ∧ 0 < r ∧ ∀ y ∈ Icc l r, (y : ℂ) ∉ closure K := by
  intro a l r K
  have ha : 0 < a := right_anchor_wall_pos hN hA hx
  have hLR : L < R := hLi.trans (hN.1.1.trans (hN.1.2.1.trans hRi))
  have hL0 : L < 0 := hLi.trans hN.1.1
  have hR0 : 0 < R := hN.1.2.1.trans hRi
  have hmid : Icc L R ⊆ N.middle.flat := fun y hy => ⟨hL.trans hy.1,hy.2.trans (hRx.trans hx.2).le⟩
  have hout : ∀ y ∈ N.middle.flat, y ∈ N.outer.flat := fun y hy =>
    Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hy)).1
  have hxmid : x ∈ N.middle.flat := ⟨hL.trans (hLR.trans hRx).le,hx.2.le⟩
  have hlt : ∀ y ∈ Icc L R, A.wall y < a := fun y hy =>
    hA.2.2.2.2.2.2.2.2.1 (hout _ (hmid hy)) (hout _ hxmid) (hy.2.trans_lt hRx)
  let f := fun y : ℝ => Sec7.targetChangeReal a (A.wall y)
  have hmono : StrictMonoOn f (Icc L R) := fun y hy z hz hyz =>
    Sec7.strictMonoOn_targetChangeReal_Iio ha (hlt y hy) (hlt z hz)
      (hA.2.2.2.2.2.2.2.2.1 (hout _ (hmid hy)) (hout _ (hmid hz)) hyz)
  have hwall0 : A.wall 0 = 0 := by
    unfold Launch.wall
    rw [show realPt 0 = pt 0 by simp [realPt],hA.2.1]
    rfl
  have hf0 : f 0 = 0 := by simp [f,hwall0]
  have hleft : L ∈ Icc L R := ⟨le_rfl,hLR.le⟩
  have hright : R ∈ Icc L R := ⟨hLR.le,le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc L R := ⟨hL0.le,hR0.le⟩
  have hc : ContinuousOn (fun y : ℝ => A.wall y) (Icc L R) := by
    apply ContinuousOn.congr (continuous_re.comp_continuousOn ((launch_closed_outer_coordinate hA).1.comp
      continuous_ofReal.continuousOn fun y hy => cap_real_mem_closure hN.2.2.1 (hout y (hmid hy))))
    intro y hy
    change A.wall y = (localCoord A.embed (y : ℂ)).re
    rw [localCoord_real hA (hout y (hmid hy)),ofReal_re]
  have hfc : ContinuousOn f (Icc L R) := by
    intro y hy
    apply ContinuousAt.comp_continuousWithinAt (f := fun z : ℝ => A.wall z)
      (g := Sec7.targetChangeReal a) _ (hc y hy)
    unfold Sec7.targetChangeReal
    fun_prop (disch := exact sub_ne_zero.mpr (hlt y hy).ne')
  refine ⟨by simpa [f,hf0] using (hmono hleft hzero hL0),by simpa [f,hf0] using (hmono hzero hright hR0),?_⟩
  intro y hy
  change y ∈ Icc (f L) (f R) at hy
  rw [← hfc.image_Icc_of_monotoneOn hLR.le hmono.monotoneOn] at hy
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨ε,hε,-,hball⟩ := launch_image_halfball hN hA (cap_real_mem_closure hN.2.1 (hmid hp))
  let D := localCoord A.embed '' points N.outer.inside
  let e := affHomeo a ha (-1)
  have hD : D ⊆ H := by rintro z ⟨w,hw,rfl⟩; exact (embed_pt hA hw).2
  have hdE : Sec7.targetChange a '' D = e '' (anchorMap a '' D) := by
    rw [image_image e (anchorMap a) D]
    apply EqOn.image_eq
    intro z hz
    exact targetChange_eq_anchor_affine ha (Sec7.ne_ofReal_of_mem_H (hD hz) a)
  have hKeq : K = e '' (H \ anchorMap a '' D) := by
    change H \ Sec7.targetChange a '' D = _
    rw [hdE]
    exact (image_affHomeo_diff_H (x := -1) ha _).symm
  have hpne : (A.wall p : ℂ) ≠ (a : ℂ) := fun he => (hlt p hp).ne (Complex.ofReal_injective he)
  have hclear := anchorMap_not_mem_closure_hdiff hpne (not_mem_closure_hdiff_of_halfball hε hball)
  change (f p : ℂ) ∉ closure K
  rw [← Sec7.targetChange_ofReal, targetChange_eq_anchor_affine ha hpne,hKeq,← e.image_closure]
  exact fun h => hclear (e.injective.mem_set_image.1 h)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_wall_interval_clear


/-! Protected real endpoints survive the whole normalized stopped prefix. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem target_wall_off_filled_prefix {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x p : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) (hp : p ∈ N.middle.flat)
    (hpout : p ∉ N.inner.flat) (hpx : p < x) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) :
    (Sec7.targetChangeReal (A.wall x) (A.wall p) : ℂ) ∉
      closure (Sec7.targetChange (A.wall x) '' fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) := by
  let a := A.wall x
  have ha : 0 < a := right_anchor_wall_pos hN hA hx
  let e := affHomeo a ha (-1)
  let C := (anchorMap a ∘ localCoord A.embed) '' closure (points N.inner.inside)
  have hCc : IsCompact C := (launch_retarget_closed_inner hN hA hx).1
  have hfill := (fillH_mono (launch_prefix_subset hN hA h0 hc)).trans (le_of_eq (launch_inner_fill hN hA))
  have hs : Sec7.targetChange a '' fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace ⊆ e '' C := by
    rintro w ⟨z,hz,rfl⟩
    obtain ⟨y,hy,he⟩ := (hfill hz).1
    have hne := sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx y hy)
    refine ⟨anchorMap a z,⟨y,hy,?_⟩,?_⟩
    · change anchorMap a (localCoord A.embed y) = anchorMap a z
      rw [he]
    · exact (targetChange_eq_anchor_affine ha (he ▸ hne)).symm
  intro h
  obtain ⟨w,⟨z,hz,rfl⟩,he⟩ := closure_minimal hs (hCc.image e.continuous).isClosed h
  have hz' : localCoord A.embed z ≠ (a : ℂ) := sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx z hz)
  have he' : Sec7.targetChange a (localCoord A.embed z) = Sec7.targetChange a (A.wall p : ℂ) := by
    rw [targetChange_eq_anchor_affine ha hz',Sec7.targetChange_ofReal]
    exact he
  have hup : p ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hp)).1
  have hza : localCoord A.embed z = (A.wall p : ℂ) := by
    have hxmid : x ∈ N.middle.flat := ⟨hp.1.trans hpx.le,hx.2.le⟩
    have hxout : x ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hxmid)).1
    have hpa : (A.wall p : ℂ) ≠ (a : ℂ) := fun he =>
      (hA.2.2.2.2.2.2.2.2.1 hup hxout hpx).ne (Complex.ofReal_injective he)
    have h := congrArg (Sec7.targetChangeInv a) he'
    rwa [Sec7.targetChangeInv_targetChange ha.ne' hz',Sec7.targetChangeInv_targetChange ha.ne' hpa] at h
  have hpc : (p : ℂ) ∈ closure (points N.outer.inside) := cap_real_mem_closure hN.2.2.1 hup
  have hzout := closure_mono (inner_subset_outer hN) hz
  have hzp : z = (p : ℂ) := (launch_closed_outer_coordinate hA).2 hzout hpc (hza.trans (localCoord_real hA hup).symm)
  exact hpout (cap_real_mem_flat_of_closure hN.1 (hzp ▸ hz))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_wall_off_filled_prefix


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


/-! Uniform reflection clearance along the entire normalized real collar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_target_interval_flow {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r)
    (hL : N.middle.l ≤ L) (hLi : L < N.inner.l) (hRi : N.inner.r < R) (hRx : R < x)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {T : ℝ} (hT : 0 ≤ T)
    (hfill : fwdHull V T = Sec7.targetChange (A.wall x) '' fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) :
    let l := Sec7.targetChangeReal (A.wall x) (A.wall L)
    let r := Sec7.targetChangeReal (A.wall x) (A.wall R)
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    l < 0 ∧ 0 < r ∧ (∃ u, IsForwardSol V (l : ℂ) T u) ∧ (∃ v, IsForwardSol V (r : ℂ) T v) ∧
      ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (fwdMap V t l).re (fwdMap V t r).re,
        ∀ z ∈ closure (fwdMap V t '' K), δ ≤ ‖z-(y : ℂ)‖ := by
  intro l r K
  have hLR : L < R := hLi.trans (hN.1.1.trans (hN.1.2.1.trans hRi))
  obtain ⟨hl,hr,hreal⟩ := target_wall_interval_clear hN hA hx hL hLi hRi hRx
  have hLm : L ∈ N.middle.flat := ⟨hL,(hLR.trans (hRx.trans hx.2)).le⟩
  have hRm : R ∈ N.middle.flat := ⟨hL.trans hLR.le,(hRx.trans hx.2).le⟩
  have hlc : (l : ℂ) ∉ closure (fwdHull V T) := by
    rw [hfill]
    exact target_wall_off_filled_prefix hN hA hx hLm (fun h => hLi.not_ge h.1) (hLR.trans hRx) h0 hc
  have hrc : (r : ℂ) ∉ closure (fwdHull V T) := by
    rw [hfill]
    exact target_wall_off_filled_prefix hN hA hx hRm (fun h => hRi.not_ge h.2) hRx h0 hc
  have alive : ∀ a : ℝ, a ≠ V 0 → (a : ℂ) ∉ closure (fwdHull V T) → ∃ u, IsForwardSol V (a : ℂ) T u := by
    intro a ha hcl
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hcl
    exact ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hV ha hT hε
      (Set.disjoint_left.2 fun z hz h => hball hz (subset_closure h))
  have hlive := alive l (by rw [hV0];exact hl.ne) hlc
  have hrive := alive r (by rw [hV0];exact hr.ne') hrc
  obtain ⟨hK,hd⟩ := launch_target_hull_data hN hA hx h0 hc
  rw [← hfill] at hd
  have hKc : IsCompact (closure K) := hK.2.1.isCompact_closure
  have hKH : closure K ⊆ Hbar := closure_minimal (fun z hz => QuantumZipper.H_subset_Hbar (hK.1 hz)) QuantumZipper.isClosed_Hbar
  have hKreal : ∀ y : ℝ, (y : ℂ) ∈ closure K → y < l ∨ r < y := by
    intro y hy
    by_contra! hn
    exact hreal y ⟨hn.1,hn.2⟩ hy
  refine ⟨hl,hr,hlive,hrive,?_⟩
  by_cases hne : (closure K).Nonempty
  · obtain ⟨δ,hδ,hclear⟩ := real_interval_clearance hV hT hKc hKH (hd.mono_right (subset_insert _ _))
      (by rwa [hV0]) (by rwa [hV0]) hlive hrive hKreal hne
    exact ⟨δ,hδ,fun t ht y hy z hz => hclear t ht y hy z (closure_mono (image_mono subset_closure) hz)⟩
  · have he : K = ∅ := Set.not_nonempty_iff_eq_empty.1 (fun h => hne (h.mono subset_closure))
    refine ⟨1,zero_lt_one,?_⟩
    intro t ht y hy z hz
    rw [he,image_empty,closure_empty] at hz
    exact hz.elim

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_target_interval_flow
