import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2FiniteHydro
import IGBlueprint.Lib.N59_2MapSimple
import IGBlueprint.Lib.N2_9C
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

theorem simple_slit_run_half {A : Curve} (hopen : A.openTrace⊆half) (hfin : A.finish∈half) :
    MapsTo A.run (Ioc 0 1) half := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with ht'|ht'
  · exact hopen ⟨t,⟨ht.1,ht'⟩,rfl⟩
  · simpa [ht',Curve.finish] using hfin

theorem simple_slit_trace {A : Curve} (h0 : A.start=pt 0)
    (hopen : A.openTrace⊆half) (hfin : A.finish∈half) :
    A.trace⊆closure half\{pole} := by
  have hH := simple_slit_run_half hopen hfin
  rintro _ ⟨t,ht,rfl⟩
  rcases eq_or_lt_of_le ht.1 with ht0|ht0
  · have he : A.run t=pt 0 := by rw [←ht0]; exact h0
    rw [he]
    exact ⟨N2_9.pt_mem_closure_half (by simp),by simp [pt,pole]⟩
  · have htH := hH ⟨ht0,ht.2⟩
    obtain ⟨z,hz,he⟩ := htH
    rw [←he]
    exact ⟨subset_closure ⟨z,hz,rfl⟩,by simp [pt,pole]⟩

theorem simple_slit_exposed {A : Curve} (hA : A.Simple) (h0 : A.start=pt 0)
    (hopen : A.openTrace⊆half) (hfin : A.finish∈half) : A.exposedTip := by
  refine ⟨simple_slit_trace h0 hopen hfin,hfin,?_,1/2,by norm_num,?_,?_,?_⟩
  · ext t
    constructor
    · intro ht
      exact hA ht.1 unitInterval.one_mem ht.2
    · intro ht
      have he : t=1 := ht
      subst t
      exact ⟨unitInterval.one_mem,rfl⟩
  · exact N4_5B.simple_part hA (by norm_num) (by norm_num) le_rfl
  · rw [N15_1.trace_part A (by norm_num : 0≤(1:ℝ)/2) (by norm_num) le_rfl]
    rintro _ ⟨t,ht,rfl⟩
    exact simple_slit_run_half hopen hfin ⟨by linarith [ht.1],ht.2⟩
  · rw [disjoint_left]
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have heq := hA ⟨by linarith [hs.1],hs.2⟩ ⟨ht.1,by linarith [ht.2]⟩ he.symm
    linarith [hs.1,ht.2]

/-- The finite history of a simple slit that stays in the open half-plane
after its initial point has exterior exactly the complement of its trace. -/
theorem simple_slit_exterior {A : Curve} (hA : A.Simple)
    (h0 : A.start=pt 0) (hopen : A.openTrace⊆half) (hfin : A.finish∈half) :
    pt '' A.halfCut.exterior 1=half\A.trace := by
  let ζ (t : ℝ) := value (A.run t)
  have hH := simple_slit_run_half hopen hfin
  have htrace := simple_slit_trace h0 hopen hfin
  have hval (t : ℝ) (ht : t∈Icc 0 1) : pt (ζ t)=A.run t :=
    N4_5.pt_value' (fun he => (htrace ⟨t,ht,rfl⟩).2 (by simp [he]))
  have hc : ContinuousOn ζ (Icc 0 1) := by
    intro t ht
    exact (N4_5.continuousAt_value (fun he => (htrace ⟨t,ht,rfl⟩).2 (by simp [he]))).comp_continuousWithinAt
      (N1_2.continuousOn_run A t ht)
  have hi : InjOn ζ (Icc 0 1) := by
    intro s hs t ht he
    exact hA hs ht (by rw [←hval s hs,←hval t ht,he])
  have hζ0 : (ζ 0).im=0 := by change (value A.start).im=0; rw [h0]; rfl
  have hζH : MapsTo ζ (Ioc 0 1) H := by
    intro t ht
    obtain ⟨z,hz,he⟩ := hH ht
    have hEq : ζ t=z := by change value (A.run t)=z; rw [←he]; rfl
    rwa [hEq]
  have htrack : A.halfCut.track 1=ζ '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,⟨t.property,by exact_mod_cast ht.2⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht.1⟩,⟨zero_le,by exact_mod_cast ht.2⟩,rfl⟩
  rw [finite_halfCut_exterior ⟨0,h0⟩ htrace,htrack,
    YuanCharacterisation.fillH_image_eq zero_le_one hc hi hζ0 hζH]
  ext y
  constructor
  · rintro ⟨z,⟨hz,hzt⟩,rfl⟩
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro ⟨t,ht,he⟩
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · have he0 : A.run t=pt 0 := by rw [←ht0]; exact h0
      rw [he0] at he
      have hz0 : z=0 := OnePoint.coe_injective he.symm
      simpa [hz0,H,QuantumZipper.H] using hz
    · exact hzt ⟨t,⟨ht0,ht.2⟩,OnePoint.coe_injective ((hval t ht).trans he)⟩
  · intro hy
    obtain ⟨z,hz,rfl⟩ := hy.1
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    rintro ⟨t,ht,he⟩
    exact hy.2 ⟨t,⟨ht.1.le,ht.2⟩,(hval t ⟨ht.1.le,ht.2⟩).symm.trans (congrArg pt he)⟩

end IGBlueprint.Lib.N59_2
