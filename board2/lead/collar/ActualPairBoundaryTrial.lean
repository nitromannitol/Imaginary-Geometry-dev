import IGBlueprint.Lib.N4_1PairedBankZero
import IGBlueprint.Lib.N4_1ExteriorPairMean
import IGBlueprint.Lib.N4_1ActualPairWindows

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance Zhan.Retarget ConformalImage
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1000000 in
/-- The common active profile has zero limits along the full real
boundary of the buffered observation, using the two protected
discrepancies and the actual exterior force-word read. -/
theorem actual_pair_mean_boundary {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (haLc : ∀ i, Continuous (a.toDrive.left A.word i)) (haRc : ∀ i, Continuous (a.toDrive.right A.word i))
    (hbLc : ∀ i, Continuous (b.toDrive.left B.word i)) (hbRc : ∀ i, Continuous (b.toDrive.right B.word i))
    (haL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left A.word i r.toNNReal) s)
    (haR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right A.word i r.toNNReal) s)
    (hbL : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.left B.word i r.toNNReal) t)
    (hbR : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.right B.word i r.toNNReal) t)
    (haL0 : ∀ i,a.toDrive.left A.word i 0=A.word.xL i) (haR0 : ∀ i,a.toDrive.right A.word i 0=A.word.xR i)
    (hbL0 : ∀ i,b.toDrive.left B.word i 0=B.word.xL i) (hbR0 : ∀ i,b.toDrive.right B.word i 0=B.word.xR i)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {δ r₁ r₂ : ℂ → ℝ} :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let W₁ := fun r : ℝ => a.W r.toNNReal
    let W₂ := fun r : ℝ => b.W r.toNNReal
    let G₁ := fwdMap W₁ s
    let G₂ := fwdMap W₂ t
    let K₁ := fwdHull W₁ s
    let K₂ := fwdHull W₂ t
    let F := fwdMapInv W₁ s
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let S₀ := H∩F ⁻¹' (f '' points N.middle.inside)
    (K₁⊆launchClosedCap N A) → (K₂⊆launchClosedCap N B) →
    (∀ z∈closure (points N.outer.inside),f z∈K₁ ↔ g z∈K₂) →
    (∀ z∈points N.outer.inside, f z∈H\K₁ →
      δ z=closedLaunchMean q A a s z-closedLaunchMean q B b t z) →
    (∀ z∈points N.outer.inside, f z∈H\K₁ →
      δ z=r₁ (G₁ (f z))-r₂ (G₂ (g z))) →
    (∀ y : ℝ, y+W₁ s∈Icc (gmap W₁ s (A.wall L)).re (gmap W₁ s (A.wall R)).re →
      Tendsto r₁ (𝓝[H] (y:ℂ)) (𝓝 0)) →
    (∀ y : ℝ, y+W₂ t∈Icc (gmap W₂ t (B.wall L)).re (gmap W₂ t (B.wall R)).re →
      Tendsto r₂ (𝓝[H] (y:ℂ)) (𝓝 0)) →
    ∀ x : ℝ, (x:ℂ)∈closure S₀ → ∃ ε>0, ∀ y∈Ioo (x-ε) (x+ε),
      Tendsto (δ ∘ i ∘ F) (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro f g W₁ W₂ G₁ G₂ K₁ K₂ F i S₀ hK₁ hK₂ hfill hδ hcompare hbankA hbankB
  have hW₁ : Continuous W₁ := haw.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbw.comp continuous_real_toNNReal
  have hW₁0 : W₁ 0=0 := by simpa [W₁] using ha0
  have hW₂0 : W₂ 0=0 := by simpa [W₂] using hb0
  obtain ⟨F',hF',hFG,O,S,hO,hS,hOH,hSO,hSc,hclSO,hne,hidflat,J,hJd,hJi,hJm,hJflat,hJ⟩ :=
    actual_pair_windows hn ha hb hag haw hbw ha0 hb0 hs hal hK₁ hfill
  have hFe : EqOn F' F H := by
    intro y hy
    have hFy : F y∈H\K₁ := RS.fwdMapInv_mem_compl_fwdHull hW₁ hW₁0 s.coe_nonneg hy
    have he : G₁ (F y)=y := RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hy
    exact (congrArg F' he.symm).trans (hFG _ hFy)
  have hηa : IsGeneratingTrace a.W s a.η := hal ▸ hag.1
  have hηb : IsGeneratingTrace b.W t b.η := hbl ▸ hbg.1
  obtain ⟨F₁,hFe₁,hFc₁,hFB₁,hFl₁⟩ := closed_record_inverse_extension hs haw ha0 hηa
  obtain ⟨F₂,hFe₂,hFc₂,hFB₂,hFl₂⟩ := closed_record_inverse_extension ht hbw hb0 hηb
  have hFe₁' : EqOn F₁ F H := hFe₁
  have hO' : points O=H∩F₁ ⁻¹' (f '' points N.outer.inside) := by
    ext z
    rw [hO]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F₁ z∈f '' points N.outer.inside; rw [hFe₁' hz.1,←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.outer.inside; rw [hFe hz.1,←hFe₁' hz.1]; exact hz.2
  have hS' : points S=H∩F₁ ⁻¹' (f '' points N.middle.inside) := by
    ext z
    rw [hS]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F₁ z∈f '' points N.middle.inside; rw [hFe₁' hz.1,←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.middle.inside; rw [hFe hz.1,←hFe₁' hz.1]; exact hz.2
  have hP : points O=H∩F ⁻¹' (f '' points N.outer.inside) := by
    ext z
    rw [hO']
    exact ⟨fun hz => ⟨hz.1,by change F z∈f '' points N.outer.inside; rw [←hFe₁' hz.1]; exact hz.2⟩,
      fun hz => ⟨hz.1,by change F₁ z∈f '' points N.outer.inside; rw [hFe₁' hz.1]; exact hz.2⟩⟩
  have hS₀ : points S=S₀ := by
    ext z
    rw [hS']
    exact ⟨fun hz => ⟨hz.1,by change F z∈f '' points N.middle.inside; rw [←hFe₁' hz.1]; exact hz.2⟩,
      fun hz => ⟨hz.1,by change F₁ z∈f '' points N.middle.inside; rw [hFe₁' hz.1]; exact hz.2⟩⟩
  let m := δ ∘ i ∘ F
  let v := i ∘ F₁
  have hMh : InnerProductSpace.HarmonicOnNhd m (points O) := by
    rw [hP]
    exact paired_mean_profile_harmonic hn ha hb haw hbw ha0 hfill q hδ
  have hcompare' : ∀ y∈points O, m y=r₁ y-r₂ (J y) := by
    intro y hy
    have hyH := hOH hy
    obtain ⟨z,hz,hez⟩ := ((hP ▸ hy).2 : F y∈f '' points N.outer.inside)
    have hzi : i (F y)=z := by rw [←hez]; exact (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn (subset_closure hz)
    have hfz : f z∈H\K₁ := hez.symm ▸ RS.fwdMapInv_mem_compl_fwdHull hW₁ hW₁0 s.coe_nonneg hyH
    have hGy : G₁ (f z)=y := by rw [hez]; exact RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hyH
    have hJ' : J (G₁ (f z))=G₂ (g z) := (hJ z hz hfz).2
    rw [hGy] at hJ'
    change δ (i (F y))=_
    rw [hzi,hcompare z hz hfz,hGy,hJ']
  have hJ' : ∀ z∈points N.outer.inside, f z∈H\K₁ → J (G₁ (f z))=G₂ (g z) :=
    fun z hz hz' => (hJ z hz hz').2
  have hbound := paired_bank_zero hn ha hb hx hL hLi hRi hRx hlA hrA hlB hrB hW₁ hW₂ hW₁0 hW₂0
    hK₁ hK₂ hfill hFe₁ hFe₂ hFc₁ hFc₂ (fun x => hFl₁ x (ofReal_im x))
    hO' hS' hJm hJflat hJ' hMh hcompare' hbankA hbankB
  rw [←hS₀]
  refine hbound ?_
  intro y x hx' hx0 hxA hxB hclearA hclearB hv hvA hvB
  obtain ⟨⟨C,hC⟩,hlim⟩ := exterior_pair_mean_comparison ha hb hm hs ht haw hbw ha0 hb0
    haLc haRc hbLc hbRc haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx' hxA hxB hclearA hclearB hv hvA hvB
  have he : m =ᶠ[𝓝[H] (y:ℂ)] (fun z => closedLaunchMean q A a s (v z)-closedLaunchMean q B b t (v z)) := by
    filter_upwards [self_mem_nhdsWithin,(tendsto_nhdsWithin_iff.1 hv).2,
      (tendsto_nhdsWithin_iff.1 hvA).2,(tendsto_nhdsWithin_iff.1 hvA).1.eventually
        (isClosed_closure.isOpen_compl.mem_nhds hclearA)] with z hzH hzO hzA hzC
    change δ (i (F z))=_
    have hev : i (F z)=v z := by change i (F z)=i (F₁ z); rw [hFe₁' hzH]
    rw [hev]
    exact hδ _ hzO ⟨hzA,fun h => hzC (subset_closure h)⟩
  exact ⟨⟨C,by filter_upwards [hC,he] with z hz hz' ; rw [hz']; exact hz⟩,fun hx => (hlim hx).congr' he.symm⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.actual_pair_mean_boundary
