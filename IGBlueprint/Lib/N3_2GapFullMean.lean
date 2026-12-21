import IGBlueprint.Lib.N3_2GapAssembly
import IGBlueprint.Lib.N3_2GapComponent
import InteractingSLE.Spec.Sec6.Prop61BExplored

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N4_5J InteractingSLE LocalSets Sec6 LQGMetric
open SupercriticalConformalCovariance
open QuantumZipper.CA (cayleyInv)

/-- Proposition 6.1 applied to the actual two completed adjacent curves:
the physical full-union harmonic mean in every intervening gap is the
explicit normalized gap word plus the composed genuine winding lift. -/
theorem actual_gap_full_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → HField} (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P)
    {R : Fin 2 → Ω → ℝ≥0 → ℂ} {x : Fin 2 → ℝ}
    (hRc : ∀ i ω,Continuous (R i ω)) (hR0 : ∀ i ω,R i ω 0=x i)
    (hRm : ∀ i t,Measurable (fun ω=>R i ω t))
    (hRd : ∀ i (t : ℝ≥0),∃ F : HField → ℂ,Measurable F ∧ (fun ω=>R i ω t)=ᵐ[P] fun ω=>F (h ω))
    (hRl : ∀ i,IsEntranceHistoryLocal (R i) h P)
    (hRim : ∀ i ω t,0≤(R i ω t).im)
    (hRt : ∀ᵐ ω ∂P,∀ i,Tendsto (R i ω) atTop (Bornology.cobounded ℂ))
    {C Y : Ω → Curve}
    (hTrace : ∀ᵐ ω ∂P,
      explored R (fun i _=>(![⊤,0]:Fin 2 → ℝ≥0∞) i) ω=(C ω).finiteTrace∩QuantumZipper.H ∧
      explored R (fun i _=>(![0,⊤]:Fin 2 → ℝ≥0∞) i) ω=(Y ω).finiteTrace∩QuantumZipper.H)
    (hPair : ∀ᵐ ω ∂P,(C ω).Simple ∧ halfChord (C ω) ∧ (Y ω).Simple ∧ halfChord (Y ω) ∧
      SideThin .right (C ω) ∧ SideThin .left (Y ω) ∧ Pasted (C ω) (Y ω) .right ∧ Pasted (Y ω) (C ω) .left)
    {g g₁ g₂ : Ω → HField}
    (hg : IsLocalSetMean (explored R (fun _ _=>⊤)) h P g)
    (hg₁ : IsLocalSetMean (explored R (fun i _=>(![⊤,0]:Fin 2 → ℝ≥0∞) i)) h P g₁)
    (hg₂ : IsLocalSetMean (explored R (fun i _=>(![0,⊤]:Fin 2 → ℝ≥0∞) i)) h P g₂)
    {k a b : ℝ} {F : ℂ → ℝ} (hF : InnerProductSpace.HarmonicOnNhd F QuantumZipper.H)
    (hFb : ∃ M : ℝ,∀ z∈QuantumZipper.H,|F z|≤M) :
    let A := explored R (fun _ _=>⊤)
    let A₁ := explored R (fun i _=>(![⊤,0]:Fin 2 → ℝ≥0∞) i)
    let A₂ := explored R (fun i _=>(![0,⊤]:Fin 2 → ℝ≥0∞) i)
    ∀ᵐ ω ∂P,∀ v v₁ v₂ : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd v (QuantumZipper.H\A ω)  →
      (∀ φ : HTest,tsupport φ⊆QuantumZipper.H\A ω  →  g ω φ=∫ z,v z*φ z)  →
      InnerProductSpace.HarmonicOnNhd v₁ (QuantumZipper.H\A₁ ω)  →
      (∀ φ : HTest,tsupport φ⊆QuantumZipper.H\A₁ ω  →  g₁ ω φ=∫ z,v₁ z*φ z)  →
      InnerProductSpace.HarmonicOnNhd v₂ (QuantumZipper.H\A₂ ω)  →
      (∀ φ : HTest,tsupport φ⊆QuantumZipper.H\A₂ ω  →  g₂ ω φ=∫ z,v₂ z*φ z)  →
      (∀ p : Pocket,p.ofChord (C ω)  →  PointMean k (Word.adjacent a (b+2)) p (fun z=>v₁ z+F z))  →
      (∀ r : Pocket,r.ofChord (Y ω)  →  PointMean k (Word.adjacent (a+b+2) 0) r (fun z=>v₂ z+F z-(b+2)*lam k))  →
      ∀ p q : Pocket,p.ofChord (C ω)  →  p.side=.right  →  q.ofChord (p.branch (Y ω))  →  q.side=p.side.opp  →
        ∀ z∈QuantumZipper.H,v (nestedCoord p q z)+F (nestedCoord p q z)=
          (gapWord .right b).mean k z+chi k*nestedArg p q z := by
  intro A A₁ A₂
  let τ₁ : Fin 2 → ℝ≥0∞ := ![⊤,0]
  let τ₂ : Fin 2 → ℝ≥0∞ := ![0,⊤]
  have hτ : (fun i (_ : Ω)=>max (τ₁ i) (τ₂ i))=(fun _ _=>⊤) := by
    funext i ω; fin_cases i <;> simp [τ₁,τ₂]
  have hg' : IsLocalSetMean (explored R (fun i _=>max (τ₁ i) (τ₂ i))) h P g := by rw [hτ]; exact hg
  have hcmp := ae_eqOn_explored_union_of_tendsto hh hRc (fun i ω=>hR0 i ω)
    (fun i=>Complex.ofReal_im (x i)) hRim hRm hRd hRl hRt τ₁ τ₂ hg' hg₁ hg₂ hF hFb (chi k)
  rw [hτ] at hcmp
  have hAe (ω : Ω) : A ω=A₁ ω∪A₂ ω := by
    change explored R (fun _ _=>⊤) ω=_
    rw [←hτ,←explored_union_eq_max]
  filter_upwards [hcmp,hTrace,hPair] with ω hcmp hTr hP v v₁ v₂ hv hvr hv₁ hvr₁ hv₂ hvr₂ hMP₁ hMP₂ p q hp hs hq hgq z hz
  obtain ⟨hcS,hcH,hyS,hyH,hm,hn,hcy,hyc⟩ := hP
  have hc := And.intro hcS hcH
  have hy := And.intro hyS hyH
  obtain ⟨r,v',hr,hrs,hv',hvg,he⟩ :=
    gap_matches_gap hc hy hcy hyc hp hs hq (by rw [hgq]; cases p.side <;> decide)
  have hvg' : v'.side=r.side.opp := by
    rw [hrs]
    cases hv'' : v'.side
    · exact False.elim (hvg (hv''.trans hrs.symm))
    · rfl
  let U := nestedCoord p q '' IGBlueprint.H
  let G := (gapWord .right b).mean k
  let g' := Function.invFunOn (nestedCoord p q) IGBlueprint.H
  let L := fun z=> -nestedArg p q (g' z)
  let f := nestedCoord p q ∘ cayleyInv
  have hTr₁ : A₁ ω=(C ω).finiteTrace∩QuantumZipper.H := hTr.1
  have hTr₂ : A₂ ω=(Y ω).finiteTrace∩QuantumZipper.H := hTr.2
  have hA : QuantumZipper.H\A ω=IGBlueprint.H\((C ω).finiteTrace∪(Y ω).finiteTrace) := by
    rw [hAe,hTr₁,hTr₂]
    ext w; change (w∈IGBlueprint.H ∧ ¬(w∈(C ω).finiteTrace∩QuantumZipper.H∨w∈(Y ω).finiteTrace∩QuantumZipper.H))↔_
    simp only [mem_inter_iff,mem_diff,mem_union]; tauto
  obtain ⟨hU,hComp⟩ := nested_cell_component hc.1 hcy hp hs hq
  have hzU : nestedCoord p q z∈U := mem_image_of_mem _ hz
  have hCC : U=connectedComponentIn (QuantumZipper.H\A ω) (nestedCoord p q z) := by rw [hA]; exact hComp _ hzU
  have hzA : nestedCoord p q z∈QuantumZipper.H\A ω := connectedComponentIn_subset _ _ (hCC ▸ hzU)
  obtain ⟨hf,hg',hL⟩ := nested_chart_inverse hp hq hU rfl
  have hf' : IsConformalBijection f (ball 0 1) U := isConformalBijection_comp hf isConformalBijection_cayleyInv
  have hG := N4_1.mean_spec' k (gapWord .right b)
  have hbd := actual_gap_boundary_input hc hy hm hn hcy hyc hp hs hq hgq hr hrs hv' hvg' he (hMP₁ p hp) (hMP₂ r hr)
  have hInv (w : ℂ) (hw : w∈ball 0 1) : g' (f w)=cayleyInv w :=
    hf.2.injOn.leftInvOn_invFunOn (isConformalBijection_cayleyInv.2.mapsTo hw)
  have hbd' (w : ℂ) (hw : w∈ball 0 1) :
      G (g' (f w))-chi k*L (f w)=G (cayleyInv w)+chi k*nestedArg p q (cayleyInv w) := by
    dsimp [L]
    rw [hInv w hw]
    ring
  have hL' : ∀ w∈U,deriv g' w=‖deriv g' w‖*Complex.exp (L w*Complex.I) :=
    fun w hw=>(hL.2 w hw).2
  have hA₁ (w : ℂ) (hw : w∈(C ω).finiteTrace) : w∈A₁ ω∪{z : ℂ | z.im=0} := by
    have hbar := N1_1.mem_closure_half (hc.2.2.2 hw)
    by_cases hi : 0<w.im
    · exact Or.inl (hTr₁.symm ▸ ⟨hw,hi⟩)
    · exact Or.inr (le_antisymm (le_of_not_gt hi) hbar)
  have hA₂ (w : ℂ) (hw : w∈(Y ω).finiteTrace) : w∈A₂ ω∪{z : ℂ | z.im=0} := by
    have hbar := N1_1.mem_closure_half (hy.2.2.2 hw)
    by_cases hi : 0<w.im
    · exact Or.inl (hTr₂.symm ▸ ⟨hw,hi⟩)
    · exact Or.inr (le_antisymm (le_of_not_gt hi) hbar)
  have heq := hcmp (nestedCoord p q z) hzA v v₁ v₂ hv hvr hv₁ hvr₁ hv₂ hvr₂ f g' G L {1,-1}
    (hCC ▸ hf') (hCC ▸ hg') hG.1 hG.2.1 (hCC ▸ hL.1)
    (hCC ▸ hL') (finite_singleton (-1:ℂ) |>.insert 1) (by
      intro ζ hζ hζE
      obtain ⟨w,hw,hside⟩ := hbd ζ hζ hζE
      refine ⟨w,hw,?_⟩
      rcases hside with ⟨hwC,⟨ε,hε,hsub⟩,hm⟩ | ⟨hwY,⟨ε,hε,hsub⟩,hm⟩
      · refine Or.inr ⟨hA₁ w hwC,⟨ε,hε,?_⟩,?_⟩
        · change A₂ ω∩ball w ε⊆A₁ ω
          rw [hTr₁,hTr₂]
          exact fun u hu=>⟨hsub ⟨hu.1.1,hu.2⟩,hu.1.2⟩
        · exact hm.congr' (eventually_nhdsWithin_of_forall fun ξ hξ=>by dsimp only [Function.comp_apply]; rw [hbd' ξ hξ]; (simp only [f,G,Function.comp_apply]) <;> ring)
      · refine Or.inl ⟨hA₂ w hwY,⟨ε,hε,?_⟩,?_⟩
        · change A₁ ω∩ball w ε⊆A₂ ω
          rw [hTr₁,hTr₂]
          exact fun u hu=>⟨hsub ⟨hu.1.1,hu.2⟩,hu.1.2⟩
        · exact hm.congr' (eventually_nhdsWithin_of_forall fun ξ hξ=>by dsimp only [Function.comp_apply]; rw [hbd' ξ hξ]; (simp only [f,G,Function.comp_apply]) <;> ring))
      (nestedCoord p q z) (hCC ▸ hzU)
  have he' : g' (nestedCoord p q z)=z := hf.2.injOn.leftInvOn_invFunOn hz
  simpa [L,he',G] using heq

end IGBlueprint.Lib.N3_2
