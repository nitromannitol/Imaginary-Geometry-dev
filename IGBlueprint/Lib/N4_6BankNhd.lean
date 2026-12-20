import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N4_5

/-! A genuine open-bank point admits a relative half-plane neighborhood in each
receiving chart. Clearance of the earlier history is therefore retained on a
short incoming and outgoing arc. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N4_6BankNhd

open IGBlueprint IGBlueprint.Lib.N4_1

/-- A real point strictly inside the base interval is off the crosscut edge. -/
theorem base_not_mem_edge {C : Cap} (hC : C.valid) {x : ℝ} (hx : x ∈ Ioo C.l C.r) :
    realPt x ∉ C.edge.trace := by
  rintro ⟨u,hu,he⟩
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0,show C.edge.run 0 = C.edge.start from rfl,hC.2.2.2.1] at he
    have hh := Complex.ofReal_injective (OnePoint.coe_injective he)
    exact hx.1.ne hh
  rcases hu.2.lt_or_eq with h1 | h1
  · have hm := hC.2.2.1.1.2.1 (show realPt x ∈ C.edge.openTrace from ⟨u,⟨h0,h1⟩,he⟩)
    obtain ⟨z,hz,hz'⟩ := hm
    have heq : z = (x : ℂ) := OnePoint.coe_injective hz'
    subst z
    simpa [H,QuantumZipper.H] using hz
  · rw [h1,show C.edge.run 1 = C.edge.finish from rfl,hC.2.2.2.2.1] at he
    have hh := Complex.ofReal_injective (OnePoint.coe_injective he)
    exact hx.2.ne hh.symm

/-- The image of the closed receiving cap contains a relative neighborhood of
any genuine open-bank point. -/
theorem relative_nhd {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hC : C.valid)
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) :
    ∃ U : Set Sph, IsOpen U ∧ A.f (realPt x) ∈ U ∧ U ∩ closure half ⊆ A.neighborhood C := by
  obtain ⟨ε,hε,hup,hcl⟩ := nhd_inside hC ⟨hx.1.le,hx.2.le⟩ (base_not_mem_edge hC hx)
  let δ := min ε (min (x-C.l) (C.r-x))/2
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (lt_min hε (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))) (by norm_num)
  have hδε : δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (min (x-C.l) (C.r-x))]
  have hδl : δ < x-C.l := by
    dsimp [δ]; linarith [min_le_right ε (min (x-C.l) (C.r-x)),min_le_left (x-C.l) (C.r-x),hx.1]
  have hδr : δ < C.r-x := by
    dsimp [δ]; linarith [min_le_right ε (min (x-C.l) (C.r-x)),min_le_right (x-C.l) (C.r-x),hx.2]
  rcases hA with ⟨hw,hAc,hAi,hAm,hpole,hAd,hAl,hmono,hmarks⟩
  let f := localCoord A.f
  have hsource (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) (him : 0 ≤ z.im) : pt z ∈ closure (onSphere C.inside) :=
    hcl z (ball_subset_ball hδε hz) him
  have hsource' (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) (him : 0 < z.im) : z ∈ points C.inside := by
    obtain ⟨w,hw,hwz⟩ := hup z (ball_subset_ball hδε hz) him
    exact OnePoint.coe_injective hwz ▸ hw
  have hfin (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) (him : 0 ≤ z.im) : A.f (pt z) ≠ pole :=
    fun h => hpole ⟨pt z,hsource z hz him,h⟩
  have hpt (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) (him : 0 ≤ z.im) : pt (f z) = A.f (pt z) :=
    N4_5.pt_value' (hfin z hz him)
  have hupI (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) (him : 0 < z.im) : 0 < (f z).im := by
    obtain ⟨w,hw,hwe⟩ := hAm (hup z (ball_subset_ball hδε hz) him)
    have he : f z = w := OnePoint.coe_injective ((hpt z hz him.le).trans hwe.symm)
    rw [he]
    exact hw
  have hreal (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) (him : z.im = 0) : (f z).im = 0 := by
    have hre : |z.re-x| ≤ ‖z-(x : ℂ)‖ := by
      simpa only [sub_re,ofReal_re] using abs_re_le_norm (z-(x : ℂ))
    have hdist : |z.re-x| < δ := hre.trans_lt (by simpa only [mem_ball,Complex.dist_eq] using hz)
    have hh := abs_lt.1 hdist
    obtain ⟨y,hy,he,-⟩ := hmarks z.re ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hze : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using him)
    have hfe : f z = (y : ℂ) := by
      apply OnePoint.coe_injective
      change pt (f z) = realPt y
      rw [hpt z hz him.ge,hze]
      exact he
    simp [hfe]
  have hfcont : ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    intro z hz
    have h1 : ContinuousWithinAt (A.f ∘ pt) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) z :=
      (hAc (pt z) (hsource z hz.1 hz.2)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun z' hz' => hsource z' hz'.1 hz'.2)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := A.f ∘ pt)
      (N4_5.continuousAt_value (hfin z hz.1 hz.2)) h1
  have hfd : DifferentiableOn ℂ f (ball (x : ℂ) δ ∩ {z | 0 < z.im}) :=
    hAd.mono fun z hz => hsource' z hz.1 hz.2
  have hinj : InjOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    intro z hz z' hz' he
    apply OnePoint.coe_injective
    apply hAi (hsource z hz.1 hz.2) (hsource z' hz'.1 hz'.2)
    rw [← hpt z hz.1 hz.2,← hpt z' hz'.1 hz'.2,he]
  obtain ⟨g,hgd,hgf,hgc⟩ := reflection_conj f x δ hδ hfcont hfd hreal
  have hgi := injOn_reflection hupI hreal hinj hgf hgc
  have hgo : IsOpen (g '' ball (x : ℂ) δ) :=
    SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball hgd hgi
  refine ⟨pt '' (g '' ball (x : ℂ) δ),OnePoint.isOpenEmbedding_coe.isOpenMap _ hgo,?_,?_⟩
  · refine ⟨g x,⟨x,mem_ball_self hδ,rfl⟩,?_⟩
    rw [hgf _ (mem_ball_self hδ) (by simp),hpt _ (mem_ball_self hδ) (by simp)]
    rfl
  · rintro _ ⟨⟨_,⟨z,hz,rfl⟩,rfl⟩,hh⟩
    have hgim : 0 ≤ (g z).im := N1_1.mem_closure_half hh
    have hz' : 0 ≤ z.im := by
      by_contra hneg
      exact (not_lt_of_ge hgim) (im_neg_of_lower hupI hgc hz (lt_of_not_ge hneg))
    exact ⟨pt z,hsource z hz hz',by rw [hgf z hz hz',hpt z hz hz']⟩

/-- At a cleared bank contact the path stays in the receiving neighborhood for
some strictly positive further clock interval. -/
theorem exists_continuation_in_cap {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hC : C.valid)
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {c : Curve}
    (hc : c.trace ⊆ closure half) {u t : ℝ} (hclear : A.clear C c u t x) :
    ∃ b : ℝ, t < b ∧ b < 1 ∧ c.run '' Icc t b ⊆ A.neighborhood C := by
  obtain ⟨hu,hut,ht1,hend,-⟩ := hclear
  obtain ⟨U,hUo,hUx,hsub⟩ := relative_nhd hC hA hx
  have htI : t ∈ unitInterval := ⟨hu.trans hut.le,ht1.le⟩
  have hlim := (N1_2.continuousOn_run c t htI).tendsto
  have hev : ∀ᶠ r in 𝓝[unitInterval] t, c.run r ∈ U := hlim.eventually (hUo.mem_nhds (hend.symm ▸ hUx))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  let b := t+min ε (1-t)/2
  have htb : t < b := by dsimp [b]; linarith [lt_min hε (sub_pos.2 ht1)]
  have hb1 : b < 1 := by dsimp [b]; linarith [min_le_right ε (1-t)]
  refine ⟨b,htb,hb1,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  have hrI : r ∈ unitInterval := ⟨htI.1.trans hr.1,hr.2.trans hb1.le⟩
  have hrd : dist r t < ε := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hr.1)]
    dsimp [b] at hr ⊢
    linarith [hr.2,min_le_left ε (1-t)]
  exact hsub ⟨hball hrd hrI,hc ⟨r,hrI,rfl⟩⟩

end IGBlueprint.Lib.N4_6BankNhd
