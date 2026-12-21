import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1ReferenceInverse
import IGBlueprint.Lib.N4_1StoppedRecordRead
import IGBlueprint.Lib.N4_1StoppedThrough
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N4_1ClosedCurveMap

/-! Reading a reference observation back through the physical cap and
then the original launch embedding gives the exact inverse generated
stage. In particular its original capacity and control reads exist. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper N4_1Cut

theorem reference_original_stage_clock {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {b : Stage} (hb : b.generated) (hpos : 0<b.life) (hW : Continuous b.W) (hW0 : b.W 0=0) :
    let F := targetPhysicalChart A x φ
    let d := referenceRecord N F b.path
    ∃ (a : Stage) (T : ℝ≥0) (s : ℝ≥0 → ℝ≥0), a.generated ∧ Continuous a.W ∧ a.W 0=0 ∧ 0<a.life ∧ a.life≠⊤ ∧
      (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) ∧
      a.path=launchRecordMap N A d ∧ a.path.trace⊆pt '' launchClosedCap N A ∧
      d.trace⊆closure (onSphere N.outer.inside) ∧
      0<T ∧ (T:ℝ≥0∞)≤b.life ∧
      (∀ t<T, b.η t∉targetInitialChart (A.wall x) φ '' launchCapEdge N A) ∧
      ((T:ℝ≥0∞)=b.life ∨ b.η T∈targetInitialChart (A.wall x) φ '' launchCapEdge N A) ∧
      s 0=0 ∧ (s T:ℝ≥0∞)=a.life ∧ ContinuousOn s (Icc 0 T) ∧ StrictMonoOn s (Icc 0 T) ∧
      ∀ t∈Icc 0 T, a.η (s t)∈launchClosedCap N A ∧
        targetInitialChart (A.wall x) φ (a.η (s t))=b.η t := by
  intro F d
  let f := targetInitialChart (A.wall x) φ
  let K := closure (onSphere N.inner.inside)
  let J := f '' launchCapEdge N A
  obtain ⟨T,hT,hTl,hbefore,hterm,hηC⟩ := reference_image_stop hN hA hx hL hLi hRi hRx hE hφ hb hpos
  obtain ⟨g,a,S,s,hgen,hAc,hA0,hS,hl,hfr,hs0,hsT,hsc,hsm,hηeq,hpath⟩ :=
    reference_inverse_stage hN hA hx hL hLi hRi hRx hE hφ hb hW hW0 hT hTl hηC
  obtain ⟨hFc,hFi,hFK,hFJ⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hE hφ
  let b' := actualStoppedStage b T
  have hb' : b'.generated := generated_actualStoppedStage hb hW hTl
  have hb'path : b'.path=(stopSt (stopF b.η T) T).path := path_congr rfl rfl
  have hfirst : ∀ t<T, pt (b.η t)∉F '' N.inner.edge.trace := by
    intro t ht
    rw [hFJ]
    exact fun h => hbefore t ht (OnePoint.coe_injective.mem_set_image.1 h)
  have hcut : b.path.through (F '' N.inner.edge.trace)=b'.path := by
    rw [hb'path]
    rcases hterm with ht|ht
    · have hfin : b.life≠⊤ := ht.symm ▸ ENNReal.coe_ne_top
      have he := path_stopSt_life hb hfin
      rw [← ht,ENNReal.toNNReal_coe] at he
      rw [←he]
      exact stopped_through_eq (N4_3Start.eta_continuous hb) hT hfirst
    · have ht' : pt (b.η T)∈F '' N.inner.edge.trace := hFJ.symm ▸ ⟨b.η T,ht,rfl⟩
      rw [← through_stopSt hb ht' hfirst le_rfl]
      exact stopped_through_eq (N4_3Start.eta_continuous hb) hT hfirst
  let γ := fun u : ℝ => pt (b.η ((T:ℝ)*u).toNNReal)
  have hγc : Continuous γ := OnePoint.continuous_coe.comp ((N4_3Start.eta_continuous hb).comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hγT : ∀ u∈unitInterval, ((T:ℝ)*u).toNNReal∈Icc 0 T := by
    intro u hu
    exact ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg hu.2)⟩
  have hγK : MapsTo γ unitInterval (F '' K) := by
    intro u hu
    rw [hFK]
    exact ⟨_,hηC ⟨_,hγT u hu,rfl⟩,rfl⟩
  have hraw : b'.path=Curve.ofFun γ := by
    rw [finite_stage_path_raw hb' hT rfl]
    symm
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    change pt (b.η (min T ((T:ℝ)*u).toNNReal))=γ u
    rw [min_eq_right (hγT u u.2).2]
  have hbcut : (b.path.through (F '' N.inner.edge.trace)).trace⊆F '' K := by
    rw [hcut,hraw,trace_ofFun_closed hγc.continuousOn]
    exact image_subset_iff.2 hγK
  let inv := Function.invFunOn F K
  have hK : IsCompact K := isClosed_closure.isCompact
  have hFKc : IsCompact (F '' K) := hK.image_of_continuousOn hFc
  have hic : ContinuousOn inv (F '' K) := LiftedFuture.continuousOn_invFunOn hK hFc hFi
  have hiK : MapsTo inv (F '' K) K := by
    rintro _ ⟨z,hz,rfl⟩
    change inv (F z)∈K
    rw [show inv (F z)=z from hFi.leftInvOn_invFunOn hz]
    exact hz
  have hd : d=(b.path.through (F '' N.inner.edge.trace)).map inv := by
    classical
    simp [d,referenceRecord,compactCurveRead,hbcut,F,K,inv]
  have hdK : d.trace⊆K := by
    rw [hd]
    exact N17_2Comp.trace_map_subset hFKc hbcut hic hiK hK.isClosed
  have hAcont : ContinuousOn A.embed K := hA.2.2.1.mono (closure_inner_subset hN)
  have hpoint (t : ℝ≥0) (ht : t∈Icc 0 T) :
      A.embed (inv (pt (b.η t)))=pt (g (b.η t)) := by
    obtain ⟨_,hgC,hback⟩ := hηeq t ht
    have hp : pt (g (b.η t))∈A.embed '' K := by
      rw [←launchClosedCap_pt hN hA]
      exact ⟨_,hgC,rfl⟩
    obtain ⟨p,hp,he⟩ := hp
    have hFp : F p=pt (b.η t) := by
      change pt (f (value (A.embed p)))=pt (b.η t)
      rw [he]
      change pt (targetInitialChart (A.wall x) φ (g (b.η t)))=pt (b.η t)
      rw [hback]
    rw [←hFp,show inv (F p)=p from hFi.leftInvOn_invFunOn hp,he]
  have heq : launchRecordMap N A d=a.path := by
    classical
    have hdout : d.trace⊆closure (onSphere N.outer.inside) := hdK.trans (closure_inner_subset hN)
    rw [launchRecordMap,if_pos hdout,hd,N17_2Chart.map_map hFKc hK hbcut hic hiK hAcont,hcut,hraw,
      map_ofFun_closed hFKc (hAcont.comp hic hiK) hγc.continuousOn hγK,hpath]
    exact N1_2.ofFun_congr fun u hu => hpoint _ (hγT u hu)
  refine ⟨a,T,s,hgen,hAc,hA0,hl ▸ ENNReal.coe_pos.2 hS,hl ▸ ENNReal.coe_ne_top,hfr,heq.symm,?_,hdK.trans (closure_inner_subset hN),
    hT,hTl,hbefore,hterm,hs0,by rw [hsT,hl],hsc,hsm,?_⟩
  · rw [hpath]
    have hζ : ContinuousOn (fun u : ℝ => pt (g (b.η ((T:ℝ)*u).toNNReal))) unitInterval := by
      have h := (hAcont.comp hic hiK).comp hγc.continuousOn hγK
      exact h.congr fun u hu => (hpoint _ (hγT u hu)).symm
    rw [trace_ofFun_closed hζ]
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,(hηeq _ (hγT u hu)).2.1,rfl⟩

  · intro t ht
    obtain ⟨he,hC,hback⟩ := hηeq t ht
    rw [he]
    exact ⟨hC,hback⟩

theorem reference_original_stage {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {b : Stage} (hb : b.generated) (hpos : 0<b.life) (hW : Continuous b.W) (hW0 : b.W 0=0) :
    let F := targetPhysicalChart A x φ
    let d := referenceRecord N F b.path
    ∃ a : Stage, a.generated ∧ Continuous a.W ∧ a.W 0=0 ∧ 0<a.life ∧ a.life≠⊤ ∧
      (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) ∧
      a.path=launchRecordMap N A d ∧ a.path.trace⊆pt '' launchClosedCap N A := by
  obtain ⟨a,T,s,hgen,hAc,hA0,hpos,hfin,hfr,hpath,htrace,_⟩ :=
    reference_original_stage_clock hN hA hx hL hLi hRi hRx hE hφ hb hpos hW hW0
  exact ⟨a,hgen,hAc,hA0,hpos,hfin,hfr,hpath,htrace⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_original_stage_clock
#print axioms IGBlueprint.Lib.N4_1.reference_original_stage
