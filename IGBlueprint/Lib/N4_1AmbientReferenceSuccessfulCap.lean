import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1ReferenceStopMatch
import IGBlueprint.Lib.N4_1ReferenceSupport

/-! A successful local cap in the original chart is also exactly the
first closed edge-or-lifetime observation in the reference chart. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper ConformalImage

theorem ambient_reference_successful_cap {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {a b : Stage} (ha : a.generated) (hW : Continuous a.W)
    (hb : b.generated) (hV : Continuous b.W)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hbefore : ∀ t<T, pt (a.η t)∉A.embed '' N.inner.edge.trace)
    (hterm : (T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈A.embed '' N.inner.edge.trace)
    {s : ℝ≥0 → ℝ≥0} (hs : ContinuousOn s (Icc 0 T)) (hsm : StrictMonoOn s (Icc 0 T)) (hs0 : s 0=0)
    (hSl : (s T:ℝ≥0∞)≤b.life)
    (himage : ∀ t∈Icc 0 T, b.η (s t)=targetInitialChart (A.wall x) φ (a.η t))
    (hkill : (T:ℝ≥0∞)=a.life → b.life=s T) :
    let G := targetPhysicalChart A x φ
    0<s T ∧ (∀ t<s T, pt (b.η t)∉G '' N.inner.edge.trace) ∧
      ((s T:ℝ≥0∞)=b.life ∨ pt (b.η (s T))∈G '' N.inner.edge.trace) ∧
      (b.path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside) := by
  intro G
  let f := targetInitialChart (A.wall x) φ
  let C := launchClosedCap N A
  let E := launchCapEdge N A
  obtain ⟨_,_,_,hC⟩ := actual_launch_record_stage hN hA ha hW hT hTl hbefore hterm
  obtain ⟨ha0,hlr,hra,_,hCH,_,_,hCU,hclear⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hsub : C⊆targetChartDomain (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))∩Hbar :=
    fun z hz => ⟨hCU hz,hCH hz⟩
  have hfi : InjOn f C := (targetInitialChart_local ha0 hlr hra hK hφ hclear).2.1.mono hsub
  have hbef (t : ℝ≥0) (ht : t<T) : a.η t∉E := by
    intro h
    apply hbefore t ht
    rw [←launchCapEdge_pt hN hA]
    exact ⟨_,h,rfl⟩
  have hspos : 0<s T := hs0 ▸ hsm ⟨bot_le,bot_le⟩ ⟨bot_le,le_rfl⟩ hT
  obtain ⟨_,_,_,hGJ⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hK hφ
  obtain ⟨U,hU,hUl,hUb,hUe,hUC⟩ := reference_image_stop hN hA hx hL hLi hRi hRx hK hφ hb
    ((ENNReal.coe_pos.2 hspos).trans_le hSl)
  have hmatch := reference_stop_matches hs hsm hs0 (launchCapEdge_subset hN hA) hfi hC himage hbef hSl hUl hUb hUe
  have hUeq : U=s T := hmatch.2 (hterm.imp (fun h => (hkill h).symm) (fun h => by
    rw [←launchCapEdge_pt hN hA] at h
    exact OnePoint.coe_injective.mem_set_image.1 h))
  subst U
  refine ⟨hspos,fun t ht h => hUb t ht (OnePoint.coe_injective.mem_set_image.1 (hGJ ▸ h)),?_,
    reference_cut_trace hN hA hx hL hLi hRi hRx hK hφ hb ((ENNReal.coe_pos.2 hspos).trans_le hSl) hV⟩
  refine hUe.imp id (fun h => ?_)
  change pt (b.η (s T))∈G '' N.inner.edge.trace
  rw [show G '' N.inner.edge.trace=pt '' (f '' E) from hGJ]
  exact ⟨_,h,rfl⟩

end IGBlueprint.Lib.N4_1
