import IGBlueprint.Lib.N4_1ReferenceOriginalRead
import IGBlueprint.Lib.N4_1ReferenceStopMatch
import IGBlueprint.Lib.N4_1ReferencePrefixCompare
import IGBlueprint.Lib.N4_1OriginalStageRecord

/-! The physical reference record has the same original driving
prefix through the local comparison stop. If that stop completes
the original observation, the physical directed records coincide. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper ConformalImage N4_1Cut

set_option maxHeartbeats 600000 in
theorem reference_local_record {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {a b : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0=0)
    (hb : b.generated) (hV : Continuous b.W) (hV0 : b.W 0=0)
    {σ τ : ℝ≥0} (hτ : 0<τ) (hle : τ≤σ) (hσl : (σ:ℝ≥0∞)≤a.life)
    (hbefore : ∀ t<σ, pt (a.η t)∉A.embed '' N.inner.edge.trace)
    (hterminal : (σ:ℝ≥0∞)=a.life ∨ pt (a.η σ)∈A.embed '' N.inner.edge.trace)
    {s : ℝ≥0 → ℝ≥0} (hs : ContinuousOn s (Icc 0 τ)) (hsm : StrictMonoOn s (Icc 0 τ))
    (hs0 : s 0=0) (hSl : (s τ:ℝ≥0∞)≤b.life)
    (himage : ∀ t∈Icc 0 τ, b.η (s t)=targetInitialChart (A.wall x) φ (a.η t))
    (hkill : τ=σ → (σ:ℝ≥0∞)=a.life → b.life=s τ) :
    let d := referenceRecord N (targetPhysicalChart A x φ) b.path
    ∃ c : Stage, c.generated ∧ Continuous c.W ∧ c.W 0=0 ∧ 0<c.life ∧ c.life≠⊤ ∧
      (∀ t : ℝ≥0, c.life≤t → c.W t=c.W c.life.toNNReal) ∧
      c.path=launchRecordMap N A d ∧ c.path.trace⊆pt '' launchClosedCap N A ∧
      (τ:ℝ≥0∞)≤c.life ∧ EqOn a.W c.W (Icc 0 τ) ∧ EqOn a.η c.η (Icc 0 τ) ∧
      (τ=σ → c.life=σ ∧ d=A.segment N a.path) := by
  intro d
  let f := targetInitialChart (A.wall x) φ
  let C := launchClosedCap N A
  let E := launchCapEdge N A
  have hσ : 0<σ := hτ.trans_le hle
  obtain ⟨hgen,hpath,htrace,hC⟩ := actual_launch_record_stage hN hA ha hW hσ hσl hbefore hterminal
  have hτC : ∀ t∈Icc 0 τ, a.η t∈C := fun t ht => hC t ⟨ht.1,ht.2.trans hle⟩
  have hbef : ∀ t<τ, a.η t∉E := by
    intro t ht hem
    have hm : pt (a.η t)∈pt '' launchCapEdge N A := ⟨_,hem,rfl⟩
    rw [launchCapEdge_pt hN hA] at hm
    exact hbefore t (ht.trans_le hle) hm
  obtain ⟨ha0,hlr,hra,_,hCH,_,_,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hsub : C⊆targetChartDomain (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))∩Hbar :=
    fun z hz => ⟨hCU hz,hCH hz⟩
  have hfi : InjOn f C := (targetInitialChart_local ha0 hlr hra hE hφ hclear).2.1.mono hsub
  have hsτ : 0<s τ := hs0 ▸ hsm ⟨bot_le,bot_le⟩ ⟨bot_le,le_rfl⟩ hτ
  have hbpos : 0<b.life := (ENNReal.coe_pos.2 hsτ).trans_le hSl
  obtain ⟨c,T,r,hcg,hcW,hc0,hcp,hcf,hcfr,hcpath,hctr,hdtr,hT,hTl,hTb,hTe,hr0,hrT,hrc,hrm,hrback⟩ :=
    reference_original_stage_clock hN hA hx hL hLi hRi hRx hE hφ hb hbpos hV hV0
  obtain ⟨hST,hfull⟩ := reference_stop_matches hs hsm hs0 (launchCapEdge_subset hN hA)
    hfi hτC himage hbef hSl hTl hTb hTe
  obtain ⟨hτr,hτc,hWc,hηc,hcl⟩ := reference_prefix_from_clocks ha hcg hW hcW hW0 hc0 hτ
    ((ENNReal.coe_le_coe.2 hle).trans hσl) hs hsm hs0 hrc hrm hr0 hrT hST hfi hτC himage hrback
  refine ⟨c,hcg,hcW,hc0,hcp,hcf,hcfr,hcpath,hctr,hτc,hWc,hηc,?_⟩
  intro hτσ
  have hterm : (s τ:ℝ≥0∞)=b.life ∨ a.η τ∈E := by
    rcases hterminal with ht|ht
    · exact Or.inl (hkill hτσ ht).symm
    · rw [←launchCapEdge_pt hN hA,←hτσ] at ht
      exact Or.inr (OnePoint.coe_injective.mem_set_image.1 ht)
  have hcl' : c.life=σ := hτσ ▸ hcl (hfull hterm).symm
  have hη : (actualStoppedStage a σ).η=c.η := by
    funext t
    change a.η (min σ t)=c.η t
    by_cases ht : t≤σ
    · rw [min_eq_right ht]
      exact hηc ⟨bot_le,hτσ.symm ▸ ht⟩
    · have ht' := le_of_not_ge ht
      rw [min_eq_left ht',hcg.2.2.1 t (hcl' ▸ ENNReal.coe_le_coe.2 ht'),hcl',ENNReal.toNNReal_coe]
      exact hηc ⟨bot_le,hτσ.symm ▸ le_rfl⟩
  have hpaths := path_congr hη (show (actualStoppedStage a σ).life=c.life from hcl'.symm)
  have heq : launchRecordMap N A d=launchRecordMap N A (A.segment N a.path) := by
    rw [←hcpath,←hpath,hpaths]
  exact ⟨hcl',launchRecordMap_injOn hA hdtr
    (launch_segment_map_spec hN hA (by simpa [realPt] using N4_3Start.path_start ha) (trace_path_subset ha)).1 heq⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_local_record
