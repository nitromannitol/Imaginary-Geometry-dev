import IGBlueprint.Lib.N4_1TargetInverse
import IGBlueprint.Lib.N4_1TargetInterval

/-! The actual closed inner cap is a compact, filled, buffered set
for the initial passive-target chart. Thus its inverse is defined on
a uniform relative collar of the exact common observation chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_initial_chart_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x) :
    let a := A.wall x
    let l := A.wall L
    let r := A.wall R
    let E := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    let C := localCoord A.embed '' closure (points N.inner.inside)
    0<a ∧ l≤r ∧ r<a ∧ IsCompact C ∧ C⊆Hbar ∧ fillH C⊆C ∧ 0∈C ∧
      C⊆targetChartDomain a l r E ∧
      ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E := by
  intro a l r E C
  have ha : 0<a := right_anchor_wall_pos hN hA hx
  have hLR : L<R := hLi.trans (hN.1.1.trans (hN.1.2.1.trans hRi))
  have hmid : Icc L x⊆N.middle.flat := fun y hy => ⟨hL.trans hy.1,hy.2.trans hx.2.le⟩
  have hout : ∀ y∈Icc L x, y∈N.outer.flat := fun y hy =>
    Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 (hmid hy))).1
  have hLout := hout L ⟨le_rfl,(hLR.trans hRx).le⟩
  have hRout := hout R ⟨hLR.le,hRx.le⟩
  have hxout := hout x ⟨(hLR.trans hRx).le,le_rfl⟩
  have hlr : l<r := hA.2.2.2.2.2.2.2.2.1 hLout hRout hLR
  have hra : r<a := hA.2.2.2.2.2.2.2.2.1 hRout hxout hRx
  have hC : IsCompact C := (isCompact_closure_cap hN.1).image_of_continuousOn (launch_closed_inner_coordinate hN hA).1
  have hCbase : ∀ z∈closure (points N.inner.inside), 0≤z.im :=
    closure_minimal (fun z hz => (show 0<z.im from inside_le_hWin hN.1 hz).le) (isClosed_le continuous_const continuous_im)
  have hCH : C⊆Hbar := by
    rintro _ ⟨z,hz,rfl⟩
    rcases lt_or_eq_of_le (hCbase z hz) with h|h
    · exact (show 0<(localCoord A.embed z).im from (embed_pt hA (closure_inner_upper_subset_outer hN hz h)).2).le
    · have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using h.symm)
      have hflat := cap_real_mem_flat_of_closure hN.1 (he ▸ hz)
      rw [he,localCoord_real hA (Ioo_subset_Icc_self (flat_mem_outer hN hflat))]
      exact show 0≤((A.wall z.re:ℝ):ℂ).im by simp
  have hzero : 0∈C := by
    refine ⟨0,cap_real_mem_closure hN.1 (show 0∈N.inner.flat from ⟨hN.1.1.le,hN.1.2.1.le⟩),?_⟩
    change value (A.embed (pt 0))=0
    rw [hA.2.1]
    rfl
  let e := affHomeo a ha (-1)
  let D := localCoord A.embed '' points N.outer.inside
  let K := H \ anchorMap a '' D
  have hD : D⊆H := by rintro z ⟨w,hw,rfl⟩; exact (embed_pt hA hw).2
  have hdE : Sec7.targetChange a '' D=e '' (anchorMap a '' D) := by
    rw [image_image e (anchorMap a) D]
    apply EqOn.image_eq
    intro z hz
    exact targetChange_eq_anchor_affine ha (Sec7.ne_ofReal_of_mem_H (hD hz) a)
  have hEe : E=e '' K := by
    change H \ Sec7.targetChange a '' D=_
    rw [hdE]
    exact (image_affHomeo_diff_H (x := -1) ha _).symm
  have hdis := (launch_retarget_closed_inner hN hA hx).2
  have hCU : C⊆targetChartDomain a l r E := by
    rintro _ ⟨z,hz,rfl⟩
    have hn := sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx z hz)
    refine ⟨hn,?_,?_⟩
    · intro hc
      rw [targetChange_eq_anchor_affine ha hn,hEe,← e.image_closure] at hc
      exact disjoint_left.1 hdis (e.injective.mem_set_image.1 hc) ⟨z,hz,rfl⟩
    · rcases lt_or_eq_of_le (hCbase z hz) with hp|hp
      · exact Or.inl (ne_of_gt (embed_pt hA (closure_inner_upper_subset_outer hN hz hp)).2)
      · have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hp.symm)
        have hf := cap_real_mem_flat_of_closure hN.1 (he ▸ hz)
        have hfo := Ioo_subset_Icc_self (flat_mem_outer hN hf)
        rw [he,localCoord_real hA hfo,ofReal_re]
        exact Or.inr ⟨hA.2.2.2.2.2.2.2.2.1 hLout hfo (hLi.trans_le hf.1),
          hA.2.2.2.2.2.2.2.2.1 hfo hRout (hf.2.trans_lt hRi)⟩
  exact ⟨ha,hlr.le,hra,hC,hCH,(launch_inner_fill hN hA).le.trans inter_subset_left,hzero,hCU,
    (target_wall_interval_clear hN hA hx hL hLi hRi hRx).2.2⟩

theorem launch_initial_inverse {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    let C := localCoord A.embed '' closure (points N.inner.inside)
    let f := targetInitialChart (A.wall x) φ
    ∃ (D : Set ℂ) (g : ℂ → ℂ) (ε : ℝ), IsCompact D ∧ 0<ε ∧ f '' C⊆D ∧
      ContinuousOn g D ∧ InjOn g D ∧ MapsTo g (D∩H) H ∧ f 0=0 ∧ g 0=0 ∧
      (∀ y∈C, g (f y)=y) ∧
      (∀ z∈Hbar, ∀ y∈C, dist z (f y)<ε → z∈D) := by
  intro C f
  obtain ⟨ha,hlr,hra,hC,hCH,hfill,hzero,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,hgf,hfg,hcol⟩ :=
    target_initial_inverse hC hCH ha hlr hra hE hφ hclear hCU
  have hR := (targetInitialChart_local ha hlr hra hE hφ hclear).2.2.2 0 (hCU hzero) (by simp)
  have hf0 : f 0=0 := by
    apply Complex.ext
    · simp [f,targetInitialChart,Sec7.targetChange]
    · exact hR.trans (by simp)
  have hg0 : g 0=0 := (congrArg g hf0).symm.trans (hgf 0 hzero)
  exact ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,hf0,hg0,hgf,hcol⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_initial_chart_data
#print axioms IGBlueprint.Lib.N4_1.launch_initial_inverse
