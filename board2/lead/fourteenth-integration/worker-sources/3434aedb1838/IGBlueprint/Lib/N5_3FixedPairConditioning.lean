import IGBlueprint.Lib.N5_3FixedPocketConditioning
import IGBlueprint.Lib.N5_3EquivalentInput

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region

def allBranchRead {c : Curve} (side : Side) (y : Curve) (i : AllDisks c) : Curve :=
  if (allRepresentative i).side = side then (allRepresentative i).branch y else default

/-- The active normalized component branches determine the directed pasted
curve, even when read using one chart per physical disk. -/
theorem allBranchRead_injective {c y z : Curve} {side : Side} (hc : c.Simple)
    (hy : Pasted c y side) (hz : Pasted c z side)
    (h : allBranchRead (c := c) side y = allBranchRead side z) : y = z := by
  have htrace : y.trace = z.trace := by
    rw [pasted_trace_components hy,pasted_trace_components hz]
    congr 1
    apply Set.iUnion_congr
    intro p
    apply Set.iUnion_congr
    intro hp
    let i : AllDisks c := ⟨p.dom,p,hp.1,rfl⟩
    let q := allRepresentative i
    have hq : q.ofChord c := (all_rep_info i).1
    have hd : q.dom = p.dom := (all_rep_info i).2
    have hqs : q.side = side :=
      (side_eq_of_pocket_region hq hp.1 (congrArg onSphere hd)).trans hp.2
    have he := congrFun h i
    change (if q.side = side then q.branch y else default) = (if q.side = side then q.branch z else default) at he
    rw [if_pos hqs,if_pos hqs] at he
    obtain ⟨he₀,he₁⟩ := same_ends hq hp.1 hc (congrArg onSphere hd)
    have hY := pasted_chart_trace hy hq hqs
    have hZ := pasted_chart_trace hz hq hqs
    rw [he,he₀,he₁] at hY
    rw [he₀,he₁] at hZ
    exact hY.symm.trans hZ
  have h₀ : y.rep 0 = z.rep 0 := by
    rw [N7_1C.rep_zero,N7_1C.rep_zero]
    exact hy.1.1.trans hz.1.1.symm
  have h₁ : y.rep 1 = z.rep 1 := by
    rw [N7_1C.rep_one,N7_1C.rep_one]
    exact hy.1.2.1.trans hz.1.2.1.symm
  have he := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hy.2.1) (N7_1C.injective_rep hz.2.1)
    (by rw [←N7_1C.trace_eq_range,←N7_1C.trace_eq_range,htrace]) h₀ h₁
  rwa [N17_2Chart.ofRaw_rep,N17_2Chart.ofRaw_rep] at he

/-- Given the entire second path, all initial component fields have the
independent conditional product obtained from their own branch observations. -/
theorem fixed_pair_conditioning {k d b : ℝ} (hk : ordinary k) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c)
    (hb : -2 < b) (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P)
    {F : HField → Curve} (hFm : Measurable F)
    (hPaste : ∀ᵐ H ∂P, Pasted c (F H) side)
    (hBranches : ∀ p : Pocket, p.ofChord c → p.side = side →
      secondPocketPath k d b w p =ᵐ[P] p.branch ∘ F)
    {η : Curve → Measure HField} (hη : Given P F id η) :
    let U (i : AllDisks c) := secondPocketWord k d b w (allRepresentative i)
    let V (i : AllDisks c) (H : HField) :=
      (allRepresentative i).inPocket k (if (allRepresentative i).side = side then shift H (-d) else H)
    ∃ κ : AllDisks c → Kernel Curve HField, ∃ hκ : ∀ i, IsMarkovKernel (κ i),
      letI := hκ
      ∀ᵐ y ∂P.map F,
        (η y).map (fun H i => V i H) =
          Measure.infinitePi (fun i => κ i (allBranchRead side y i)) ∧
        (∀ i, (allRepresentative i).side = side →
          PocketFields k (U i) ((allRepresentative i).branch y) (κ i (allBranchRead side y i))) ∧
        (∀ i, (allRepresentative i).side ≠ side →
          κ i (allBranchRead side y i) = P.map (V i)) := by
  classical
  letI := countable_all_disks hc
  let U (i : AllDisks c) := secondPocketWord k d b w (allRepresentative i)
  let V (i : AllDisks c) (H : HField) :=
    (allRepresentative i).inPocket k (if (allRepresentative i).side = side then shift H (-d) else H)
  let X (H : HField) (i : AllDisks c) :=
    if (allRepresentative i).side = side then graphPath k (U i) (V i H) else default
  let VV (H : HField) (i : AllDisks c) := V i H
  obtain ⟨κ,hκ,hGiven,hactive,hpassive⟩ := fixed_pocket_conditioning hk hw hv hd hc hb hsep hP
  letI := hκ
  have hV (i : AllDisks c) : Measurable (V i) := by
    have hi : (allRepresentative i).eligible w c := ⟨(all_rep_info i).1,Or.inr (Or.inl hw)⟩
    by_cases hs : (allRepresentative i).side = side
    · simp only [V,if_pos hs]
      exact (hP.1 _ hi).1.comp (show Measurable (fun H : HField => shift H (-d)) from N25_2.measurable_add_fld _)
    · simp only [V,if_neg hs]
      exact (hP.1 _ hi).1
  have hVV : Measurable VV := measurable_pi_iff.2 hV
  have hX : AEMeasurable X P := hGiven.1
  let X' := hX.mk X
  have hXm := hX.measurable_mk
  have hread : X =ᵐ[P] (allBranchRead side ∘ F) := by
    have hread' : ∀ i, ∀ᵐ H ∂P, X H i = allBranchRead side (F H) i := by
      intro i
      by_cases hs : (allRepresentative i).side = side
      · filter_upwards [hBranches _ (all_rep_info i).1 hs] with H h
        simpa only [X,U,V,allBranchRead,if_pos hs,secondPocketPath,Function.comp_apply] using h
      · exact ae_of_all _ fun H => by simp [X,allBranchRead,hs]
    exact (ae_all_iff.2 hread').mono fun _ h => funext h
  have hr' : X' =ᵐ[P] (allBranchRead side ∘ F) := hX.ae_eq_mk.symm.trans hread
  obtain ⟨read,hr,hreadAE,hread'⟩ := AeFactor.ae_factor hFm hXm hr'
  let join (x : AllDisks c → Curve) := Classical.epsilon (fun y => Pasted c y side ∧ allBranchRead side y = x)
  have hjoin : F =ᵐ[P] join ∘ X' := by
    filter_upwards [hPaste,hr'] with H hp he
    have hj := Classical.epsilon_spec (show ∃ y, Pasted c y side ∧ allBranchRead side y = X' H from
      ⟨F H,hp,he.symm⟩)
    exact allBranchRead_injective hc.1 hp hj.1 (he.symm.trans hj.2.symm)
  obtain ⟨join',hj,_,hj'⟩ := AeFactor.ae_factor hXm hFm hjoin
  let K := fun x : AllDisks c → Curve => Measure.infinitePi (fun i => κ i (x i))
  have hGiven' : Given P X' VV K := RMk.given_congr hGiven hX.ae_eq_mk EventuallyEq.rfl
  have hCond := given_equivalent_input hGiven' hr hj hread' hj'
  have hη' : Given P F VV (fun y => (η y).map VV) := N29_2.given_comp_output hη hVV
  have hEq := given_kernel_unique hη' hCond
  have ha (i : AllDisks c) : ∀ᵐ H ∂P, (allRepresentative i).side = side →
      PocketFields k (U i) ((allRepresentative i).branch (F H)) (κ i (allBranchRead side (F H) i)) := by
    by_cases hs : (allRepresentative i).side = side
    · have he : ∀ᵐ H ∂P, PocketFields k (U i) (X H i) (κ i (X H i)) :=
        ae_of_ae_map ((measurable_pi_apply i).comp_aemeasurable hX) (hactive i hs)
      filter_upwards [hread,he] with H hread he _
      have h := congrFun hread i
      rw [h] at he
      simpa only [Function.comp_apply,allBranchRead,if_pos hs] using he
    · exact ae_of_all _ fun _ h => (hs h).elim
  have hp (i : AllDisks c) : ∀ᵐ H ∂P, (allRepresentative i).side ≠ side →
      κ i (allBranchRead side (F H) i) = P.map (V i) := by
    by_cases hs : (allRepresentative i).side = side
    · exact ae_of_all _ fun _ h => (h hs).elim
    have he := ae_of_ae_map ((measurable_pi_apply i).comp_aemeasurable hX) (hpassive i hs)
    filter_upwards [hread,he] with H hread he _
    change κ i (X H i) = P.map (V i) at he
    rwa [congrFun hread i] at he
  have ha' : ∀ᵐ y ∂P.map F, ∀ i, (allRepresentative i).side = side →
      PocketFields k (U i) ((allRepresentative i).branch y) (κ i (allBranchRead side y i)) :=
    AeFactor.ae_map_of_ae hFm (ae_all_iff.2 ha)
  have hp' : ∀ᵐ y ∂P.map F, ∀ i, (allRepresentative i).side ≠ side →
      κ i (allBranchRead side y i) = P.map (V i) :=
    AeFactor.ae_map_of_ae hFm (ae_all_iff.2 hp)
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hEq,hreadAE,ha',hp'] with y he hr ha hp
  exact ⟨by simpa only [Function.comp_apply,K,←hr] using he,ha,hp⟩

end IGBlueprint.Lib.N5_3
