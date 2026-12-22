import IGBlueprint.Lib.N25_6MaxCutRead
import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1 N21_2

def maxLevelRead {U : Window} (n:ℕ) (x:MaxPair U) : ExitPair U := (x.1 n,x.2)

theorem measurable_maxLevelRead {U : Window} (n:ℕ) : Measurable (maxLevelRead (U:=U) n) :=
  ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd

/-- The exact tested predicate of the given stopped opening law. -/
def cutTested {U : Window} (p : Seed) (V : Window)
    (y : ℝ×PlaneRay) (L : Measure (ExitPair U)) : Prop :=
  ∀ (o : Opening) (N : Nest),o.a=y.2.lifted p.ρ y.1→
    o.usable N→ o.unforced→MapsTo (localCoord (y.2.inv y.1)∘o.f)
      (closure (points N.outer.inside)) (points V)→
    o.tested N p.q (L.map (o.fromExit N p y.1))

/-- On the common strict-survival history of a fixed rational cut,
all subsequent compact opening tests hold for the actual conditional
maximal coupling. The kernel retains a single field and the full
sequence of consistent exit records. -/
theorem maximal_cut_tests {U : Window} {m : ℂ→ℝ} {p : Seed} (hp : p.good)
    (hU : properData U m) (hInt : InteriorTests p.q)
    (hEx : Exhausts U (exhauster U))
    {P : Measure (MaxPair U)} (hMax : Maximal p U m (exhauster U) P)
    (hPres : ∀ j,ExitPrescription p m (exhauster U j) (exitJoint p m (exhauster U j) U))
    (hAd : ∀ᵐ x∂P,∀ j,(x.1 j).admissibleTo (Ray.endTime U x.1 j))
    (hCont : ∀ᵐ x∂P,∀ j,x.1 j∈planeCont)
    (n : ℕ) (s : ℝ) :
    let R := fun x : MaxPair U=>levelCut U s n x.1
    let E := beforeLevel (exhauster U n)
    ∃ K : Kernel (ℝ×PlaneRay) (MaxPair U),∃ _ : IsMarkovKernel K,
      Given P R id K∧
      ∀ᵐ y∂(P.restrict (R ⁻¹' E)).map R,
        ∀ i : ℕ,cutTested p (exhauster U (n+i)) y ((K y).map (maxLevelRead (n+i))) := by
  intro R E
  letI : IsProbabilityMeasure P:=hMax.1
  obtain ⟨K,hK,hKG⟩:=maxPair_given hCont (aemeasurable_levelCut hCont n s)
  letI := hK
  have hCut (i:ℕ) : ∀ᵐ x∂P,
      (R x∈E↔levelCut U s (n+i) x.1∈E)∧
      (R x∈E→R x=levelCut U s (n+i) x.1) := by
    filter_upwards [hMax.2.1,hAd,hCont] with x hCons ha hc
    have h₀:=levelCut_common hEx hCons ha hc (n:=n) (j:=n) le_rfl s
    have h₁:=levelCut_common hEx hCons ha hc (n:=n) (j:=n+i) (Nat.le_add_right _ _) s
    exact ⟨h₀.1.trans h₁.1.symm,fun h=>(h₁.2 (h₀.1.1 h)).symm⟩
  have hOne (i:ℕ) : ∃ L : Kernel (ℝ×PlaneRay) (ExitPair U),∃ _ : IsMarkovKernel L,
      Given (P.restrict (R ⁻¹' E)) R (maxLevelRead (n+i)) L∧
      (∀ᵐ y∂(P.restrict (R ⁻¹' E)).map R,cutTested p (exhauster U (n+i)) y (L y)) := by
    let j:=n+i
    let V:=exhauster U j
    let J:=exitJoint p m V U
    have hJ : ExitPrescription p m V J:=hPres j
    letI : IsProbabilityMeasure J:=hJ.1.1
    let τ (e:PlaneRay):=min s (e.exitTime V)
    let S (x:ExitPair U):=(τ x.1,x.1.absolute (τ x.1))
    have hc:=exit_continuous hJ
    have hGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont∧e.stoppedAt V :=
      ae_ray_of_pair hc (hc.and (hJ.2.1.mono fun _ h=>h.1))
    have hτ : exitStop V J τ:=⟨exit_clock_recordStop hGeom s,ae_of_all _ fun _=>min_le_right _ _⟩
    obtain ⟨L₀,hL₀,hTest₀⟩:=hInt.2 U V m hU (hEx.1 j).1 p hp rfl τ hτ
    obtain ⟨L,hL,hLeq,_⟩:=N1_1.map_pair_eq_compProd hL₀
    letI := hL
    have hL' : Given J S id L:=N20_0.given_kernel_congr hL₀ (Filter.EventuallyEq.symm hLeq)
    have hTest : ∀ᵐ y∂J.map S,cutTested p V y (L y) := by
      filter_upwards [hTest₀,hLeq] with y hy he
      rw [he];exact hy
    let T:=maxLevelRead (U:=U) j
    have hT : P.map T=J:=(hMax.2.2 j).2
    have hTCut : S∘T=fun x:MaxPair U=>levelCut U s j x.1:=rfl
    have hEq := hCut i
    have hLmap : Given (P.map T) S id L:=hT.symm ▸ hL'
    have hCommon:=given_on_common_cut (measurable_maxLevelRead j).aemeasurable hLmap
      (measurableSet_beforeLevel (exhauster U n)) (hEq.mono fun _ h=>h.1)
      (by
        filter_upwards [ae_restrict_of_ae hEq,ae_restrict_mem₀
          ((aemeasurable_levelCut hCont n s).nullMeasurableSet_preimage
            (measurableSet_beforeLevel (exhauster U n)))] with x hx hE
        exact hx.2 hE)
    have hRmap : (P.restrict (R ⁻¹' E)).map R≪J.map S:=by
      have he : R=ᵐ[P.restrict (R ⁻¹' E)] S∘T := by
        filter_upwards [ae_restrict_of_ae hEq,ae_restrict_mem₀
          ((aemeasurable_levelCut hCont n s).nullMeasurableSet_preimage
            (measurableSet_beforeLevel (exhauster U n)))] with x hx hE
        exact hx.2 hE
      rw [Measure.map_congr he]
      have hST : AEMeasurable (S∘T) P:=hLmap.1.comp_aemeasurable
        (measurable_maxLevelRead j).aemeasurable
      have hMap : P.map (S∘T)=J.map S := by
        rw [←AEMeasurable.map_map_of_aemeasurable hLmap.1
          (measurable_maxLevelRead j).aemeasurable,hT]
      rw [←hMap]
      exact Measure.absolutelyContinuous_of_le
        (Measure.map_mono_of_aemeasurable Measure.restrict_le_self hST)
    exact ⟨L,hL,hCommon,hRmap.ae_le hTest⟩
  choose L hL hLgiven hLtested using hOne
  letI : ∀ i,IsMarkovKernel (L i):=hL
  have hSupport : ∀ i,∀ᵐ x∂P.restrict (R ⁻¹' E),maxLevelRead (n+i) x∈
      (Prod.fst ⁻¹' planeCont : Set (ExitPair U)) :=
    fun i=>ae_restrict_of_ae (hCont.mono fun x hc=>hc (n+i))
  have hLevel:=common_cut_level_kernels (measurableSet_beforeLevel (exhauster U n))
    hKG (fun i=>maxLevelRead (n+i)) L hLgiven measurable_planeFieldCode measurable_planeFieldDecode
    (measurable_fst measurableSet_planeCont) (fun x hx=>planeFieldDecode_code hx) hSupport
  refine ⟨K,hK,hKG,?_⟩
  filter_upwards [hLevel,ae_all_iff.2 hLtested] with y hy hTest
  intro i
  rw [(hy i).2]
  exact hTest i

end IGBlueprint.Lib.N25_6
