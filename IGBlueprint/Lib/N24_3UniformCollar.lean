import IGBlueprint.Lib.N24_3ActualCollar
import IGBlueprint.Lib.N24_3CapacityRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology InteractingSLE

/-- A connected exterior interface containing infinity lies inside
the coordinate disk of radius r whenever the physical radius-r
circle is disjoint from that interface. The statement does not
require continuous convergence of boundary values of the charts. -/
theorem interface_encloses_collar {K : Set ℂ} {s : ℝ} {f : SphereMap}
    (hK : (0:ℂ)∈K) (hf : reciprocalDisk K s f)
    {O : Region} (hO : IsPreconnected Oᶜ) (hp : pole∈Oᶜ)
    (hKO : pt '' K⊆O) {r : ℝ} (hr : 0< r) (hr1 : r<1)
    (hcircle : ∀ z∈sphere (0:ℂ) r,f (pt z)∈O) :
    ∀ z∈D,r≤‖z‖→ f (pt z)∈O := by
  have hExt : Oᶜ⊆unboundedComp K :=
    hO.subset_connectedComponentIn hp (compl_subset_compl.2 hKO)
  let J := fun w : Sph=>value (invert w)
  have hJ (w : Sph) (hw : w∈Oᶜ) : invert (pt (J w))=w :=
    invert_pt_value_invert (fun he=>unboundedComp_subset K (hExt hw) ⟨0,hK,he.symm⟩)
  have hJmaps : MapsTo J Oᶜ (recipDom K) := by
    intro w hw
    change invert (pt (J w))∈unboundedComp K
    rw [hJ w hw]
    exact hExt hw
  have hJc : ContinuousOn J Oᶜ := by
    intro w hw
    have hn : invert w≠pole := by
      intro h
      have he : w=pt 0 := by rw [←invert_invert w,h,invert_pole]
      exact unboundedComp_subset K (hExt hw) ⟨0,hK,he.symm⟩
    exact ((N4_5.continuousAt_value hn).comp continuous_invert.continuousAt).continuousWithinAt
  have hF : SupercriticalConformalCovariance.IsConformalBijection
      (recipChart f) D (recipDom K) := by
    refine ⟨differentiableOn_recipChart hf hK,?_,injOn_recipChart hf hK,?_⟩
    · intro z hz
      rw [←image_recipChart hf hK]
      exact mem_image_of_mem _ hz
    · rw [←image_recipChart hf hK]
      exact surjOn_image _ _
  let G := Function.invFunOn (recipChart f) D
  have hG := isConformalBijection_invFunOn (show IsOpen D from isOpen_ball) hF
  let j := G ∘ J
  have hjc := hG.1.continuousOn.comp hJc hJmaps
  have hjD : MapsTo j Oᶜ D := hG.2.mapsTo.comp hJmaps
  have hjf (w : Sph) (hw : w∈Oᶜ) : f (pt (j w))=w := by
    have he : recipChart f (j w)=J w := hF.2.surjOn.rightInvOn_invFunOn (hJmaps hw)
    have h0 : f (pt (j w))≠pt 0 :=
      fun he'=>unboundedComp_subset K (hf.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hjD hw))) ⟨0,hK,he'.symm⟩
    calc f (pt (j w))=invert (pt (recipChart f (j w))) :=
          (invert_pt_value_invert h0).symm
      _=w := by rw [he,hJ w hw]
  have hj0 : j pole=0 := by
    exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn
      (mem_image_of_mem pt (hjD hp)) (mem_image_of_mem pt (mem_ball_self one_pos))
      ((hjf pole hp).trans hf.2.1.symm))
  let C := j '' Oᶜ
  have hC : IsPreconnected C := hO.image _ hjc
  have hc0 : (0:ℂ)∈C := ⟨pole,hp,hj0⟩
  have hdis : Disjoint C (sphere 0 r) := by
    apply Set.disjoint_left.2
    rintro z ⟨w,hw,rfl⟩ hz
    exact hw ((hjf w hw) ▸ hcircle _ hz)
  have hCI : C⊆ball 0 r := by
    intro z hz
    by_contra hnot
    obtain ⟨w,hwC,hwF⟩ := inter_frontier_nonempty_of_isPreconnected hC hc0
      (mem_ball_self hr) hz hnot
    exact Set.disjoint_left.1 hdis hwC (frontier_ball_subset_sphere hwF)
  intro z hz hzr
  by_contra hn
  have hjz : j (f (pt z))=z := by
    exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn
      (mem_image_of_mem pt (hjD hn)) (mem_image_of_mem pt hz) (hjf _ hn))
  have hmem : z∈C := ⟨f (pt z),hn,hjz⟩
  exact (not_lt_of_ge hzr) (mem_ball_zero_iff.1 (hCI hmem))

/-- Convergence of normalized exterior maps in their genuine
reciprocal coordinate gives uniform clearance of an entire inner
collar, using only one compact interface circle. -/
theorem uniform_interface_clearance {K : ℕ→ Set ℂ} {K₀ : Set ℂ}
    {t : ℕ→ℝ} {t₀ : ℝ} {f : ℕ→ SphereMap} {f₀ : SphereMap}
    (hK : ∀ n,(0:ℂ)∈K n) (hK₀ : (0:ℂ)∈K₀)
    (hKc : IsCompact K₀) (hf : ∀ n,reciprocalDisk (K n) (t n) (f n))
    (hf₀ : reciprocalDisk K₀ t₀ f₀) (hHaus : HConv K K₀)
    {O : Region} (hOo : IsOpen O) (hO : IsPreconnected Oᶜ)
    (hp : pole∈Oᶜ) (hKO : ∀ n,pt '' K n⊆O)
    {r : ℝ} (hr : 0< r) (hr1 : r<1)
    (hcircle : ∀ z∈sphere (0:ℂ) r,f₀ (pt z)∈O) :
    ∀ᶠ n in atTop,∀ z∈D,r≤‖z‖→ f n (pt z)∈O := by
  have hlim := tendstoLocallyUniformlyOn_recipChart hf hf₀ hK hK₀ hKc hHaus
  let A := sphere (0:ℂ) r
  have hAD : A⊆D := sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  have hAc : IsCompact A := isCompact_sphere _ _
  let V := (fun z : ℂ=>invert (pt z)) ⁻¹' O
  have hVo : IsOpen V := hOo.preimage continuous_invPt
  have hAV : recipChart f₀ '' A⊆V := by
    rintro _ ⟨z,hz,rfl⟩
    have hn : f₀ (pt z)≠pt 0 :=
      fun he=>unboundedComp_subset K₀ (hf₀.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hAD hz))) ⟨0,hK₀,he.symm⟩
    change invert (pt (recipChart f₀ z))∈O
    rw [recipChart_apply,invert_pt_value_invert hn]
    exact hcircle z hz
  have hPc := hAc.image_of_continuousOn ((differentiableOn_recipChart hf₀ hK₀).continuousOn.mono hAD)
  obtain ⟨δ,hδ,hδV⟩ := hPc.exists_thickening_subset_open hVo hAV
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hlim A hAD hAc
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) δ hδ] with n hn
  apply interface_encloses_collar (hK n) (hf n) hO hp (hKO n) hr hr1
  intro z hz
  have hn0 : f n (pt z)≠pt 0 :=
    fun he=>unboundedComp_subset (K n) ((hf n).1.1.2.2.1.mapsTo
      (mem_image_of_mem pt (hAD hz))) ⟨0,hK n,he.symm⟩
  have hmem : recipChart (f n) z∈V := hδV (mem_thickening_iff.2
    ⟨recipChart f₀ z,mem_image_of_mem _ hz,by first | exact hn z hz | simpa only [dist_comm] using hn z hz⟩)
  change invert (pt (recipChart (f n) z))∈O at hmem
  rwa [recipChart_apply,invert_pt_value_invert hn0] at hmem

end IGBlueprint.Lib.N24_3
