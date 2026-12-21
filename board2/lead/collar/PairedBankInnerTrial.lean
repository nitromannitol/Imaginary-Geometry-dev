import IGBlueprint.Lib.N4_1PairedBankPhysicalRead
import IGBlueprint.Lib.N4_1ClosedInverseRealContact
import IGBlueprint.Lib.N4_1BankCapClassify
import IGBlueprint.Lib.N4_1InnerPhysicalBankInterval
import IGBlueprint.Lib.N4_1Mean

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1300000 in
/-- Combine the two protected-bank zero profiles and the exterior
real-boundary mean comparison. The finitely many original marked real
points are removable for the harmonic common profile. -/
theorem paired_bank_zero_of_inner {N : Nest} {A B : Launch} (hn : N.valid) (ha : A.valid N) (hb : B.valid N)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {W₁ W₂ : ℝ → ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hW₁0 : W₁ 0=0) (hW₂0 : W₂ 0=0)
    {s t : ℝ≥0}
    (hK₁ : fwdHull W₁ s⊆launchClosedCap N A) (hK₂ : fwdHull W₂ t⊆launchClosedCap N B)
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fwdHull W₁ s ↔ localCoord B.embed z∈fwdHull W₂ t)
    {F₁ F₂ J : ℂ → ℂ} (hFe₁ : EqOn F₁ (fwdMapInv W₁ s) H) (hFe₂ : EqOn F₂ (fwdMapInv W₂ t) H)
    (hFc₁ : ContinuousOn F₁ Hbar) (hFc₂ : ContinuousOn F₂ Hbar)
    (hFlost : ∀ x : ℝ, F₁ x∉H\fwdHull W₁ s)
    {O S : Window}
    (hO : points O=H∩F₁ ⁻¹' (localCoord A.embed '' points N.outer.inside))
    (hS : points S=H∩F₁ ⁻¹' (localCoord A.embed '' points N.middle.inside))
    (hJH : MapsTo J (points O) H) (hflat : FlatAt O S J)
    (hJ : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull W₁ s →
      J (fwdMap W₁ s (localCoord A.embed z))=fwdMap W₂ t (localCoord B.embed z))
    {m : ℂ → ℝ} (hMh : InnerProductSpace.HarmonicOnNhd m (points O))
    (hInner : ∀ y y' : ℝ,
      y+W₁ s∈Icc (gmap W₁ s (A.wall L)).re (gmap W₁ s (A.wall R)).re →
      y'+W₂ t∈Icc (gmap W₂ t (B.wall L)).re (gmap W₂ t (B.wall R)).re →
      Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) →
      (∀ᶠ z in 𝓝[H] (y:ℂ), z∈points O) →
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let v := i ∘ F₁
    (∀ y x : ℝ, x∈Ioo N.outer.l N.outer.r → x≠0 →
      A.wall x≠0 → B.wall x≠0 →
      (A.wall x:ℂ)∉closure (fwdHull W₁ s) → (B.wall x:ℂ)∉closure (fwdHull W₂ t) →
      Tendsto v (𝓝[H] (y:ℂ)) (𝓝[points N.outer.inside] (x:ℂ)) →
      Tendsto (f ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall x:ℂ)) →
      Tendsto (g ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (B.wall x:ℂ)) →
      (∃ C : ℝ, ∀ᶠ z in 𝓝[H] (y:ℂ), |m z|≤C) ∧
      (A.wall x∉A.word.marks → Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0))) →
    ∀ x : ℝ, (x:ℂ)∈closure (points S) → ∃ ε>0, ∀ y∈Ioo (x-ε) (x+ε),
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro f g i v hExt x hxS
  have hF₁₀ := isConformalBijection_fwdMapInv hW₁ hW₁0 s.coe_nonneg
  have hF₁ : IsConformalBijection F₁ H (H\fwdHull W₁ s) :=
    ⟨hF₁₀.1.congr hFe₁,hF₁₀.2.congr hFe₁.symm⟩
  have hG₁ := Aux10.isConformalBijection_fwdMap hW₁ hW₁0 s.coe_nonneg
  have hG₂ := Aux10.isConformalBijection_fwdMap hW₂ hW₂0 t.coe_nonneg
  have hFG₁ (z : ℂ) (hz : z∈H\fwdHull W₁ s) : F₁ (fwdMap W₁ s z)=z := by
    rw [hFe₁ (hG₁.2.mapsTo hz)]
    exact RS.fwdMapInv_fwdMap hW₁ hW₁0 s.coe_nonneg hz
  have hFG₂ (z : ℂ) (hz : z∈H\fwdHull W₂ t) : F₂ (fwdMap W₂ t z)=z := by
    rw [hFe₂ (hG₂.2.mapsTo hz)]
    exact RS.fwdMapInv_fwdMap hW₂ hW₂0 t.coe_nonneg hz
  obtain ⟨ε,hε,hread⟩ := paired_bank_physical_read hn ha hb hF₁ hFc₁ hFc₂ hG₁ hFG₁ hFG₂ hfill hO hS hJH hflat hJ x hxS
  obtain ⟨r,hr,hball,-⟩ := hflat x hxS
  let ρ := min ε r
  have hρ : 0<ρ := lt_min hε hr
  have hsub : ball (x:ℂ) ρ∩H⊆points O := fun z hz => hball ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩
  let E := {z : ℝ | z∈N.outer.flat ∧ A.wall z∈A.word.marks}
  have hEf : E.Finite := by
    refine Set.Finite.of_finite_image (f:=A.wall) ((marks_finite A.word).subset ?_) ?_
    · rintro _ ⟨z,hz,rfl⟩; exact hz.2
    · intro y hy z hz he
      exact ha.2.2.2.2.2.2.2.2.1.injOn hy.1 hz.1 he
  let E' := (fun z : ℝ => (fwdMap W₁ s (A.wall z)).re) '' E
  have hE'f : E'.Finite := hEf.image _
  have hball' (y : ℝ) (hy : y∈Ioo (x-ρ) (x+ρ)) : (y:ℂ)∈ball (x:ℂ) ρ := by
    rw [mem_ball,dist_eq_norm,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hcase (y : ℝ) (hy : y∈Ioo (x-ρ) (x+ρ)) :
      (∃ C : ℝ, ∀ᶠ z in 𝓝[H] (y:ℂ), |m z|≤C) ∧
      (y∉E' → Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) := by
    obtain ⟨hvK,hvEdge,hfa,hJreal,hgb,hvlim,hflim,hglim,hJlim⟩ :=
      hread y (ball_subset_ball (min_le_left _ _) (hball' y hy))
    have hnear : ∀ᶠ z in 𝓝[H] (y:ℂ), z∈points O := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hball' y hy)),self_mem_nhdsWithin] with z hz hH
      exact hsub ⟨hz,hH⟩
    by_cases hvC : v y∈closure (points N.inner.inside)
    · have hA := inner_physical_bank_interval hn ha hx hL hLi hRi hRx hlA hrA hW₁ hW₁0 hK₁ hFe₁ hFc₁ hvC hfa.symm
      let y' := (J y).re
      have hey : (y':ℂ)=J y := Complex.ext rfl (by simpa using hJreal.symm)
      have hB := inner_physical_bank_interval hn hb hx hL hLi hRi hRx hlB hrB hW₂ hW₂0 hK₂ hFe₂ hFc₂ hvC
        (by rw [hey]; exact hgb.symm)
      have hJlim' : Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) := by rw [hey]; exact hJlim
      have hlim := hInner y y' ⟨hA.1.le,hA.2.le⟩ ⟨hB.1.le,hB.2.le⟩ hJlim' hnear
      refine ⟨⟨1,?_⟩,fun _ => hlim⟩
      have h := hlim.abs
      rw [abs_zero] at h
      exact (h.eventually (Iio_mem_nhds one_pos)).mono fun _ hz => hz.le
    · obtain ⟨u,hu,hU,hu0,hfa',hgb',hclearA,hclearB,hA0,hB0⟩ :=
        exterior_physical_bank_real hn ha hb hK₁ hK₂ hvK hvEdge (by rw [hfa]; exact hFlost y) hvC
      have hvlim' : Tendsto v (𝓝[H] (y:ℂ)) (𝓝[points N.outer.inside] (u:ℂ)) := by rw [←hu]; exact hvlim
      have hflim' : Tendsto (f ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall u:ℂ)) := by rw [←hfa']; exact hflim
      have hglim' : Tendsto (g ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (B.wall u:ℂ)) := by rw [←hgb']; exact hglim
      obtain ⟨hbd,hlim⟩ := hExt y u hU hu0 hA0 hB0 hclearA hclearB hvlim' hflim' hglim'
      refine ⟨hbd,fun hyE => hlim ?_⟩
      intro hmark
      obtain ⟨w,hw⟩ := Aux10.exists_isForwardSol_of_notMem_closure hW₁ hW₁0 s.coe_nonneg hA0 hclearA
      have hF : Tendsto F₁ (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall u:ℂ)) := by
        refine hflim'.congr' ?_
        filter_upwards [hnear] with z hz
        have hFz : F₁ z∈f '' points N.outer.inside := (hO ▸ hz).2
        obtain ⟨p,hp,he⟩ := hFz
        have hleft := (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn (subset_closure hp)
        change f (i (F₁ z))=F₁ z
        rw [←he]
        change f (Function.invFunOn f (closure (points N.outer.inside)) (f p))=f p
        rw [hleft]
      have h1 := (tendsto_fwdMap_of_isForwardSol_real hW₁ hW₁0 s.coe_nonneg hw).comp hF
      have h2 : Tendsto (fwdMap W₁ s ∘ F₁) (𝓝[H] (y:ℂ)) (𝓝 (y:ℂ)) := by
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        change z=fwdMap W₁ s (F₁ z)
        rw [hFe₁ hz,RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hz]
      have hycl : (y:ℂ)∈closure H := closure_H.symm ▸ mem_Hbar_of_im_eq_zero (ofReal_im y)
      haveI : NeBot (𝓝[H] (y:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hycl
      have he := tendsto_nhds_unique h1 h2
      have hval : (fwdMap W₁ s (A.wall u)).re=y := by
        rw [fwdMap_eq_of_isForwardSol hW₁ hw ⟨s.coe_nonneg,le_rfl⟩,he,ofReal_re]
      exact hyE ⟨u,⟨Ioo_subset_Icc_self hU,hmark⟩,hval⟩
  refine ⟨ρ,hρ,HarmRemovable.tendsto_zero_of_finite hE'f (hMh.mono hsub) ?_ ?_⟩
  · intro y hyE hy
    obtain ⟨C,hC⟩ := (hcase y hy).1
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.1 hC
    exact ⟨r,hr,C,hball⟩
  · intro y hy hye
    exact (hcase y hy).2 hye

/-- The separate one-launch bank limits imply the paired inner boundary condition. -/
theorem paired_bank_zero_wrapper_trial {N : Nest} {A B : Launch} (hn : N.valid) (ha : A.valid N) (hb : B.valid N)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {W₁ W₂ : ℝ → ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hW₁0 : W₁ 0=0) (hW₂0 : W₂ 0=0)
    {s t : ℝ≥0}
    (hK₁ : fwdHull W₁ s⊆launchClosedCap N A) (hK₂ : fwdHull W₂ t⊆launchClosedCap N B)
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fwdHull W₁ s ↔ localCoord B.embed z∈fwdHull W₂ t)
    {F₁ F₂ J : ℂ → ℂ} (hFe₁ : EqOn F₁ (fwdMapInv W₁ s) H) (hFe₂ : EqOn F₂ (fwdMapInv W₂ t) H)
    (hFc₁ : ContinuousOn F₁ Hbar) (hFc₂ : ContinuousOn F₂ Hbar)
    (hFlost : ∀ x : ℝ, F₁ x∉H\fwdHull W₁ s)
    {O S : Window}
    (hO : points O=H∩F₁ ⁻¹' (localCoord A.embed '' points N.outer.inside))
    (hS : points S=H∩F₁ ⁻¹' (localCoord A.embed '' points N.middle.inside))
    (hJH : MapsTo J (points O) H) (hflat : FlatAt O S J)
    (hJ : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull W₁ s →
      J (fwdMap W₁ s (localCoord A.embed z))=fwdMap W₂ t (localCoord B.embed z))
    {m r₁ r₂ : ℂ → ℝ} (hMh : InnerProductSpace.HarmonicOnNhd m (points O))
    (hcompare : ∀ z∈points O, m z=r₁ z-r₂ (J z))
    (hbankA : ∀ y : ℝ, y+W₁ s∈Icc (gmap W₁ s (A.wall L)).re (gmap W₁ s (A.wall R)).re →
      Tendsto r₁ (𝓝[H] (y:ℂ)) (𝓝 0))
    (hbankB : ∀ y : ℝ, y+W₂ t∈Icc (gmap W₂ t (B.wall L)).re (gmap W₂ t (B.wall R)).re →
      Tendsto r₂ (𝓝[H] (y:ℂ)) (𝓝 0)) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let v := i ∘ F₁
    (∀ y x : ℝ, x∈Ioo N.outer.l N.outer.r → x≠0 →
      A.wall x≠0 → B.wall x≠0 →
      (A.wall x:ℂ)∉closure (fwdHull W₁ s) → (B.wall x:ℂ)∉closure (fwdHull W₂ t) →
      Tendsto v (𝓝[H] (y:ℂ)) (𝓝[points N.outer.inside] (x:ℂ)) →
      Tendsto (f ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall x:ℂ)) →
      Tendsto (g ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (B.wall x:ℂ)) →
      (∃ C : ℝ, ∀ᶠ z in 𝓝[H] (y:ℂ), |m z|≤C) ∧
      (A.wall x∉A.word.marks → Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0))) →
    ∀ x : ℝ, (x:ℂ)∈closure (points S) → ∃ ε>0, ∀ y∈Ioo (x-ε) (x+ε),
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0) := by
  refine paired_bank_zero_of_inner hn ha hb hx hL hLi hRi hRx hlA hrA hlB hrB hW₁ hW₂ hW₁0 hW₂0
    hK₁ hK₂ hfill hFe₁ hFe₂ hFc₁ hFc₂ hFlost hO hS hJH hflat hJ hMh ?_
  intro y y' hy hy' hJlim hnear
  have h := (hbankA y hy).sub ((hbankB y' hy').comp hJlim)
  rw [sub_zero] at h
  exact h.congr' (hnear.mono fun z hz => (hcompare z hz).symm)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.paired_bank_zero_of_inner
#print axioms IGBlueprint.Lib.N4_1.paired_bank_zero_wrapper_trial
