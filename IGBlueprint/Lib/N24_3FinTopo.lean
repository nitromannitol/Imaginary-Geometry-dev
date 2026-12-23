import IGBlueprint.Lib.N24_3FinHull
import IGBlueprint.Lib.N4_1ChainJordan
import IGBlueprint.Lib.N20_0ExteriorBoundary
import IGBlueprint.S24Coordinate

/-! # Node 24.3: hulls under a conformal chart, topology

For a conformal bijection `f : U → V` of simply connected plane domains fixing zero and a hull
`K ⊆ U`, the exterior domain of `K` inside `U` goes onto the exterior domain of `f K` inside `V`
(`Ch.ext_iff`). The swept components stay inside a compact subset of `U`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N21_3 (chart puncDisc)

/-- A plane domain with a Riemann map. -/
def SC (U : Set ℂ) : Prop := ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ BijOn φ D U

theorem sc_of_scDomain {U : Window} (h : scDomain U) : SC (points U) := by
  obtain ⟨φ,-,-,hb,-,hd⟩ := h
  have key : ∀ w ∈ D, φ (pt w) = pt (localCoord φ w) := fun w hw => by
    obtain ⟨z,-,hz⟩ := hb.mapsTo (show pt w ∈ disc from ⟨w,hw,rfl⟩)
    show φ (pt w) = pt (value (φ (pt w)))
    rw [← hz]; rfl
  refine ⟨localCoord φ,fun w hw => (hd w ⟨w,hw,rfl⟩ ?_).differentiableWithinAt,?_,?_,?_⟩
  · rw [key w hw]; exact OnePoint.coe_ne_infty _
  · intro w hw
    obtain ⟨z,hz,he⟩ := hb.mapsTo (show pt w ∈ disc from ⟨w,hw,rfl⟩)
    rw [key w hw] at he
    rwa [← OnePoint.coe_injective he]
  · intro w hw v hv he
    exact OnePoint.coe_injective (hb.injOn ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩ ((key w hw).trans (he ▸ (key v hv).symm)))
  · intro z hz
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hb.surjOn ⟨z,hz,rfl⟩
    rw [key w hw] at he
    exact ⟨w,hw,OnePoint.coe_injective he⟩

theorem isOpen_image {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hd : DifferentiableOn ℂ f O) (hi : InjOn f O) :
    IsOpen (f '' O) := SmallGammaGeodesics.CC.isOpen_image_conf hO hd hi

theorem isOpen_D : IsOpen D := isOpen_ball

theorem SC.isOpen {U : Set ℂ} (h : SC U) : IsOpen U := by
  obtain ⟨φ,hd,hb⟩ := h
  rw [← hb.image_eq]
  exact isOpen_image isOpen_D hd hb.injOn

theorem SC.isPreconnected {U : Set ℂ} (h : SC U) : IsPreconnected U := by
  obtain ⟨φ,hd,hb⟩ := h
  rw [← hb.image_eq]
  exact (convex_ball _ _).isPreconnected.image _ hd.continuousOn

/-- A compact level of a simply connected domain, with full complement. -/
structure Level (U C : Set ℂ) : Prop where
  hull : Hull C
  sub : C ⊆ U
  full : ext C = Cᶜ

/-- Every compact subset of the domain is inside a level. -/
theorem SC.exists_level {U K : Set ℂ} (h : SC U) (h0 : 0 ∈ U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, Level U C ∧ K ⊆ interior C := by
  obtain ⟨φ,hd,hb⟩ := h
  have hK' : IsCompact (insert 0 K) := hK.insert 0
  have hKU' : insert 0 K ⊆ U := insert_subset h0 hKU
  have ho : ∀ n : ℕ, IsOpen (φ '' ball 0 (1-1/((n : ℝ)+1))) := fun n =>
    isOpen_image isOpen_ball (hd.mono (ball_subset_ball (by have : 0 < 1/((n : ℝ)+1) := by positivity
                                                            linarith)))
      (hb.injOn.mono (ball_subset_ball (by have : 0 < 1/((n : ℝ)+1) := by positivity
                                           linarith)))
  have hlt : ∀ n : ℕ, 1-1/((n : ℝ)+1) < 1 := fun n => by have : 0 < 1/((n : ℝ)+1) := by positivity
                                                         linarith
  have hcov : insert 0 K ⊆ ⋃ n : ℕ, φ '' ball 0 (1-1/((n : ℝ)+1)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hb.surjOn (hKU' hz)
    have hw1 : ‖w‖ < 1 := by simpa [D] using hw
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 hw1)
    exact mem_iUnion.2 ⟨n,w,by simp only [mem_ball,dist_zero_right]; linarith,rfl⟩
  obtain ⟨n,hn⟩ := hK'.elim_directed_cover _ ho hcov (directed_of_isDirected_le fun m n hmn =>
    image_mono (ball_subset_ball (by
      have : 1/((n : ℝ)+1) ≤ 1/((m : ℝ)+1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      linarith)))
  set r : ℝ := 1-1/((n : ℝ)+1) with hr
  have hr1 : r < 1 := hlt n
  have hrD : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball hr1
  have hr0 : 0 < r := by
    obtain ⟨w,hw,-⟩ := hn (mem_insert 0 K)
    exact pos_of_mem_ball hw
  have hc : ContinuousOn φ (closedBall 0 r) := hd.continuousOn.mono hrD
  have hcomp : IsCompact (φ '' closedBall 0 r) := (isCompact_closedBall _ _).image_of_continuousOn hc
  have hsub : φ '' closedBall 0 r ⊆ U := hb.image_eq ▸ image_mono hrD
  have hint : insert 0 K ⊆ interior (φ '' closedBall 0 r) :=
    hn.trans (interior_maximal (image_mono ball_subset_closedBall) (ho n))
  have hpre : IsPreconnected (φ '' closedBall 0 r)ᶜ := by
    refine N4_1Chain.compl_image_connected (E := ball 0 r) (Γ := sphere 0 r) (isCompact_closedBall _ _)
      ball_union_sphere.symm sphere_disjoint_ball.symm (convex_ball _ _).isPreconnected ⟨0,mem_ball_self hr0⟩ hc
      (hb.injOn.mono hrD) (ho n) ?_
    refine ⟨fun w => φ (r*w),?_,?_,?_⟩
    · refine hc.comp (by fun_prop) fun w hw => ?_
      have : ‖w‖ = 1 := by simpa using hw
      simp [this,abs_of_pos hr0]
    · intro w hw v hv he
      have h1 : ‖w‖ = 1 := by simpa using hw
      have h2 : ‖v‖ = 1 := by simpa using hv
      have := hb.injOn (hrD (by simp [h1,abs_of_pos hr0])) (hrD (by simp [h2,abs_of_pos hr0])) he
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') this
    · ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        have h1 : ‖w‖ = 1 := by simpa using hw
        exact ⟨r*w,by simp [h1,abs_of_pos hr0],rfl⟩
      · rintro ⟨w,hw,rfl⟩
        have h1 : ‖w‖ = r := by simpa using hw
        refine ⟨w/r,by simp [h1,abs_of_pos hr0,hr0.ne'],?_⟩
        show φ (r*(w/r)) = φ w
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]
  refine ⟨φ '' closedBall 0 r,⟨⟨hcomp,interior_subset (hint (mem_insert _ _)),?_,?_,?_⟩,hsub,?_⟩,
    (subset_insert _ _).trans hint⟩
  · exact ((convex_closedBall _ _).isConnected ⟨0,mem_closedBall_self hr0.le⟩).image _ hc
  · refine Set.Nontrivial.image_of_injOn ?_ (hb.injOn.mono hrD)
    exact ⟨0,mem_closedBall_self hr0.le,(r : ℂ),by simp [abs_of_pos hr0],(Complex.ofReal_ne_zero.2 hr0.ne').symm⟩
  · have : LocallyPathConnectedSpace (closedBall (0 : ℂ) r) := (convex_closedBall (0 : ℂ) r).locallyPathConnectedSpace
    have : CompactSpace (closedBall (0 : ℂ) r) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have h1 := InteractingSLE.locallyConnectedSpace_range (continuousOn_iff_continuous_domRestrict.1 hc)
    rw [range_domRestrict] at h1
    exact @SphereRiemann.locConn_of_locallyConnectedSpace _ _ _ h1
  · -- the complement in the sphere is connected
    set C := φ '' closedBall 0 r
    have hdense : (pole : Sph) ∈ closure (pt '' Cᶜ) := by
      have hb' : Bornology.IsBounded C := hcomp.isBounded
      rw [mem_closure_iff_nhds]
      intro O hO
      have h1 : pt ⁻¹' O ∈ cocompact ℂ := by
        rw [← Filter.coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty hO
      have h2 : Cᶜ ∈ cocompact ℂ := hcomp.compl_mem_cocompact
      obtain ⟨z,hz⟩ := Filter.nonempty_of_mem (inter_mem h1 h2)
      exact ⟨pt z,hz.1,z,hz.2,rfl⟩
    have h1 : IsPreconnected (insert pole (pt '' Cᶜ)) :=
      (hpre.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset hdense subset_closure)
    have h2 : insert pole (pt '' Cᶜ) ⊆ (pt '' C)ᶜ := by
      rintro _ (rfl | ⟨z,hz,rfl⟩) ⟨v,hv,he⟩
      · exact OnePoint.coe_ne_infty _ he
      · exact hz (OnePoint.coe_injective he ▸ hv)
    have h3 := h1.subset_connectedComponentIn (mem_insert _ _) h2
    ext z
    exact ⟨fun hz hzC => ext_disj hz hzC,fun hz => h3 (Or.inr ⟨z,hz,rfl⟩)⟩
  where
    ext_disj {C : Set ℂ} {z : ℂ} (hz : z ∈ ext C) : z ∉ C := Hull.ext_disjoint hz

theorem ext_anti {K K' : Set ℂ} (h : K ⊆ K') : ext K' ⊆ ext K :=
  preimage_mono (N21_3.unboundedComp_anti h)

/-- The chart modulus grows with the hull. -/
theorem Hull.norm_J_le {K K' : Set ℂ} (h : Hull K) (h' : Hull K') (hs : K ⊆ K') {z : ℂ} (hz : z ∈ ext K') :
    ‖J K z‖ ≤ ‖J K' z‖ := by
  let ψ : ℂ → ℂ := fun w => if w = 0 then 0 else J K (F K' w)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hmem : ∀ w ∈ (puncDisc : Set ℂ), F K' w ∈ ext K := fun w hw => ext_anti hs (h'.F_mem hw)
  have hd : DifferentiableOn ℂ (fun w => J K (F K' w)) (puncDisc : Set ℂ) :=
    h.J_diff.comp h'.F_diff hmem
  have hd' : DifferentiableOn ℂ ψ (ball 0 1 \ {0}) := hd.congr fun w hw => ite_eq_right hw.2
  have hinf : Tendsto (F K') (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    set c := Real.exp (capOf K')
    have hc : 0 < c := Real.exp_pos _
    have h1 : Tendsto (fun w : ℂ => c/‖w‖ - 5*c) (𝓝[≠] 0) atTop := by
      refine tendsto_atTop_add_const_right _ _ ?_
      have h2 : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hc
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with w hw0 hw1
    have h2 := h'.F_est (w := w) (by simpa using (mem_ball_zero_iff.1 hw1).le) hw0
    have h3 : ‖(c : ℂ)/w‖ = c/‖w‖ := by simp [abs_of_pos hc]
    have h4 := norm_sub_norm_le ((c : ℂ)/w) (F K' w)
    rw [norm_sub_rev] at h2
    linarith
  have hJinf : Tendsto (J K) (cocompact ℂ) (𝓝 0) := by
    obtain ⟨e,he⟩ := h.exists_ray
    obtain ⟨h1,h2,h3⟩ := Hull.ray_eq he
    have := N21_3.tendsto_jCoord (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec)
    rwa [h3] at this
  have hc0 : ContinuousAt ψ 0 := by
    refine continuousAt_iff_punctured_nhds.2 ?_
    rw [hψ0]
    refine (hJinf.comp hinf).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_right (show w ≠ 0 from hw)).symm
  have hdψ : DifferentiableOn ℂ ψ (ball 0 1) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds _ one_pos)).1 ⟨hd',hc0⟩
  have hmaps : MapsTo ψ (ball 0 1) (ball 0 1) := by
    intro w hw
    by_cases h0 : w = 0
    · simp [ψ,h0]
    · have := (h.J_mem (hmem w ⟨hw,h0⟩)).1
      simpa [ψ,h0] using this
  have hw := h'.J_mem hz
  have hs := Complex.norm_le_norm_of_mapsTo_ball hdψ (hmaps.mono_right ball_subset_closedBall) hψ0 (z := J K' z) (by simpa using (mem_punc.1 hw).1)
  simpa [ψ,(mem_punc.1 hw).2,h'.F_J hz] using hs

/-- Uniform collar: near the circle every chart of a hull inside the level lands in a given
neighbourhood of the level. -/
theorem exists_collar {C O : Set ℂ} (hC : Hull C) (hfull : ext C = Cᶜ) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ ρ < 1, 0 < ρ ∧ ∀ K, Hull K → K ⊆ C → ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ ≤ 1 → F K w ∈ O := by
  obtain ⟨ρ,hρ1,hρ0,hρ⟩ : ∃ ρ < 1, 0 < ρ ∧ ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ ≤ 1 → F C w ∈ O := by
    by_contra! hn
    have hseq : ∀ n : ℕ, ∃ w : ℂ, 1-1/((n : ℝ)+2) < ‖w‖ ∧ ‖w‖ ≤ 1 ∧ F C w ∉ O := fun n => by
      have h1 : 0 < 1/((n : ℝ)+2) := by positivity
      have h2 : 1/((n : ℝ)+2) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact hn _ (by linarith) (by linarith)
    choose w hw1 hw2 hw3 using hseq
    obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := w) fun n => by simpa using hw2 n
    have hv1 : ‖v‖ = 1 := by
      refine le_antisymm (by simpa using hv) ?_
      have h1 : Tendsto (fun n => 1-1/((φ n : ℝ)+2)) atTop (𝓝 (1-0)) := by
        refine tendsto_const_nhds.sub ?_
        have h2 : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp h2).comp hφ.tendsto_atTop
      rw [sub_zero] at h1
      exact le_of_tendsto_of_tendsto' h1 hlim.norm fun n => (hw1 (φ n)).le
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    have h3 := (hC.F_cont v ⟨by simp [hv1],hv0⟩).tendsto
    have h4 : Tendsto (w ∘ φ) atTop (𝓝[closedBall 0 1 \ {0}] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hlim,Eventually.of_forall fun n => ⟨by simpa using hw2 (φ n),?_⟩⟩
      rintro (h0 : w (φ n) = 0)
      have := hw1 (φ n)
      rw [h0,norm_zero] at this
      have h2 : 1/((φ n : ℝ)+2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg (φ n) : (0 : ℝ) ≤ φ n)]
      linarith
    obtain ⟨n,hn⟩ := ((h3.comp h4).eventually (hO.mem_nhds (hCO (hC.F_circle hv1)))).exists
    exact hw3 _ hn
  refine ⟨ρ,hρ1,hρ0,fun K hK hs w hw hw1 => ?_⟩
  rcases hw1.lt_or_eq with hl | he
  · by_contra hn
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have hp : w ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨hl,hw0⟩
    have hz : F K w ∈ ext C := by rw [hfull]; exact fun h => hn (hCO h)
    have h1 := hK.norm_J_le hC hs hz
    rw [hK.J_F hp] at h1
    refine hn ?_
    have h2 := hρ (J C (F K w)) (hw.trans_le h1) (mem_punc.1 (hC.J_mem hz)).1.le
    rwa [hC.F_J hz] at h2
  · exact hCO (hs (hK.F_circle he))

/-- A conformal chart of simply connected plane domains, with a lift of the argument of the
derivative of the inverse. -/
structure Ch (U V : Set ℂ) (f g : ℂ → ℂ) (a : ℂ → ℝ) : Prop where
  scU : SC U
  scV : SC V
  zU : (0 : ℂ) ∈ U
  f0 : f 0 = 0
  fd : DifferentiableOn ℂ f U
  bij : BijOn f U V
  inv : InvOn g f U V
  acont : ContinuousOn a V
  arg : ∀ z ∈ V, ArgOf (a z) (deriv g z)

namespace Ch
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a)
include c

theorem oU : IsOpen U := c.scU.isOpen
theorem oV : IsOpen V := c.scV.isOpen
theorem fmem {z : ℂ} (hz : z ∈ U) : f z ∈ V := c.bij.mapsTo hz
theorem gf {z : ℂ} (hz : z ∈ U) : g (f z) = z := c.inv.1 hz
theorem fg {z : ℂ} (hz : z ∈ V) : f (g z) = z := c.inv.2 hz
theorem gmem {z : ℂ} (hz : z ∈ V) : g z ∈ U := by
  obtain ⟨w,hw,rfl⟩ := c.bij.surjOn hz
  rwa [c.gf hw]
theorem zV : (0 : ℂ) ∈ V := c.f0 ▸ c.fmem c.zU
theorem g0 : g 0 = 0 := by have := c.gf c.zU; rwa [c.f0] at this
theorem gd : DifferentiableOn ℂ g V := by
  rw [← c.bij.image_eq]
  exact SmallGammaGeodesics.CC.differentiableOn_leftInv c.oU c.fd c.bij.injOn fun z hz => c.gf hz
theorem gbij : BijOn g V U := by
  refine ⟨fun z hz => c.gmem hz,c.inv.2.injOn,fun z hz => ⟨f z,c.fmem hz,c.gf hz⟩⟩

theorem fderiv {z : ℂ} (hz : z ∈ U) : HasDerivAt f (deriv f z) z :=
  ((c.fd z hz).differentiableAt (c.oU.mem_nhds hz)).hasDerivAt
theorem gderiv {z : ℂ} (hz : z ∈ V) : HasDerivAt g (deriv g z) z :=
  ((c.gd z hz).differentiableAt (c.oV.mem_nhds hz)).hasDerivAt

theorem deriv_mul {z : ℂ} (hz : z ∈ U) : deriv g (f z) * deriv f z = 1 := by
  have h1 := (c.gderiv (c.fmem hz)).comp z (c.fderiv hz)
  exact h1.unique ((hasDerivAt_id z).congr_of_eventuallyEq
    (eventuallyEq_of_mem (c.oU.mem_nhds hz) fun v hv => c.gf hv))

theorem deriv_f_ne {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := right_ne_zero_of_mul_eq_one (c.deriv_mul hz)

theorem symm : Ch V U g f (fun z => -a (f z)) where
  scU := c.scV
  scV := c.scU
  zU := c.zV
  f0 := c.g0
  fd := c.gd
  bij := c.gbij
  inv := ⟨c.inv.2,c.inv.1⟩
  acont := (c.acont.comp c.fd.continuousOn c.bij.mapsTo).neg
  arg := fun z hz => by
    obtain ⟨h1,h2⟩ := c.arg _ (c.fmem hz)
    have h3 := c.deriv_mul hz
    refine ⟨c.deriv_f_ne hz,?_⟩
    set d := deriv g (f z)
    have h4 : deriv f z = d⁻¹ := eq_inv_of_mul_eq_one_right h3
    have h5 : cis (-a (f z)) = (cis (a (f z)))⁻¹ := by
      simp only [cis,← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h4,h5,norm_inv,Complex.ofReal_inv,← mul_inv,← h2]

theorem hull {K : Set ℂ} (h : Hull K) (hK : K ⊆ U) : Hull (f '' K) :=
  h.image (c.fd.continuousOn.mono hK) (c.bij.injOn.mono hK) c.f0

theorem image_sub {K : Set ℂ} (hK : K ⊆ U) : f '' K ⊆ V := (image_mono hK).trans c.bij.image_eq.subset

theorem image_image {K : Set ℂ} (hK : K ⊆ U) : g '' (f '' K) = K := by
  rw [← image_comp]
  exact (image_congr fun z hz => c.gf (hK hz)).trans (image_id K)

omit c in
/-- Outside the exterior domain of the hull nothing leaves a level. -/
theorem _root_.IGBlueprint.Lib.N24_3Fin.Level.compl_ext {U C K : Set ℂ} (hC : Level U C) (hK : K ⊆ C) :
    (ext K)ᶜ ⊆ C := by
  intro z hz
  by_contra hn
  exact hz (ext_anti hK (hC.full.symm ▸ hn))

/-- A swept component goes to a swept component. -/
theorem ext_of_image {K : Set ℂ} (h : Hull K) (hK : K ⊆ U) {z : ℂ} (hz : z ∈ U) (hzK : z ∉ K)
    (hf : f z ∈ ext (f '' K)) : z ∈ ext K := by
  by_contra hn
  obtain ⟨C,hC,hKC⟩ := c.scU.exists_level c.zU h.comp hK
  set P := connectedComponentIn Kᶜ z with hP
  have hPo : IsOpen P := h.comp.isClosed.isOpen_compl.connectedComponentIn
  have hPz : z ∈ P := mem_connectedComponentIn hzK
  have hPK : P ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hPc : IsPreconnected P := isPreconnected_connectedComponentIn
  have hPe : P ⊆ (ext K)ᶜ := by
    intro w hw hwe
    refine hn ?_
    have h1 : unboundedComp K = connectedComponentIn (pt '' K)ᶜ (pt w) := connectedComponentIn_eq hwe
    show pt z ∈ unboundedComp K
    rw [h1]
    refine (hPc.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨w,hw,rfl⟩ ?_ ⟨z,hPz,rfl⟩
    rintro _ ⟨v,hv,rfl⟩ ⟨u,hu,he⟩
    exact hPK hv (OnePoint.coe_injective he ▸ hu)
  have hPC : P ⊆ C := hPe.trans (hC.compl_ext (hKC.trans interior_subset))
  have hcC : closure P ⊆ C := closure_minimal hPC hC.hull.comp.isClosed
  have hfr : frontier P ⊆ K := by
    intro w hw
    by_contra hwK
    have h1 : insert w P ⊆ Kᶜ := insert_subset hwK hPK
    have h2 := (hPc.subset_closure (subset_insert w P)
      (insert_subset (frontier_subset_closure hw) subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem _ hPz) h1
    have : w ∈ interior P := by rw [hPo.interior_eq]; exact h2 (mem_insert _ _)
    exact hw.2 this
  set Q : Set Sph := pt '' (f '' P) with hQ
  have hfPo : IsOpen (f '' P) :=
    isOpen_image hPo (c.fd.mono (hPC.trans hC.sub)) (c.bij.injOn.mono (hPC.trans hC.sub))
  have hQo : IsOpen Q := OnePoint.isOpenEmbedding_coe.isOpenMap _ hfPo
  have hQc : IsPreconnected Q := (hPc.image f (c.fd.continuousOn.mono (hPC.trans hC.sub))).image _
    OnePoint.continuous_coe.continuousOn
  have hcomp : IsCompact (f '' closure P) :=
    (hC.hull.comp.of_isClosed_subset isClosed_closure hcC).image_of_continuousOn
      (c.fd.continuousOn.mono (hcC.trans hC.sub))
  have hQcl : closure Q ⊆ pt '' (f '' closure P) :=
    closure_minimal (image_mono (image_mono subset_closure)) (hcomp.image OnePoint.continuous_coe).isClosed
  have hQf : frontier Q ⊆ pt '' (f '' K) := by
    intro y hy
    obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hQcl hy.1
    refine ⟨f w,⟨w,hfr ⟨hw,fun hi => hy.2 ?_⟩,rfl⟩,rfl⟩
    rw [hQo.interior_eq]
    exact ⟨f w,⟨w,interior_subset hi,rfl⟩,rfl⟩
  have hQs : Q ⊆ (pt '' (f '' K))ᶜ := by
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩ ⟨_,⟨v,hv,rfl⟩,he⟩
    exact hPK hw (c.bij.injOn (hK hv) (hC.sub (hPC hw)) (OnePoint.coe_injective he) ▸ hv)
  have hQe := N20_0.component_eq_of_frontier hQo hQc (p := pt (f z)) ⟨f z,⟨z,hPz,rfl⟩,rfl⟩ hQs hQf
  have h1 : unboundedComp (f '' K) = connectedComponentIn (pt '' (f '' K))ᶜ (pt (f z)) := connectedComponentIn_eq hf
  have h2 : pole ∈ Q := by
    rw [hQe,← h1]
    exact N21_3.pole_mem_unboundedComp _
  obtain ⟨w,-,hw⟩ := h2
  exact OnePoint.coe_ne_infty _ hw

theorem ext_iff {K : Set ℂ} (h : Hull K) (hK : K ⊆ U) {z : ℂ} (hz : z ∈ U) :
    f z ∈ ext (f '' K) ↔ z ∈ ext K := by
  constructor
  · intro hf
    refine c.ext_of_image h hK hz (fun hzK => Hull.ext_disjoint hf ⟨z,hzK,rfl⟩) hf
  · intro he
    refine c.symm.ext_of_image (c.hull h hK) (c.image_sub hK) (c.fmem hz) ?_ ?_
    · rintro ⟨w,hw,hwz⟩
      exact Hull.ext_disjoint he (c.bij.injOn (hK hw) hz hwz ▸ hw)
    · rwa [c.gf hz,c.image_image hK]

end Ch

end IGBlueprint.Lib.N24_3Fin
