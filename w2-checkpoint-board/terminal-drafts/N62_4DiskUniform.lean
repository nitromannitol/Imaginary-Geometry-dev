import IGBlueprint.Lib.N62_4DiskCodeCarrier
import IGBlueprint.Lib.N62_4ReadyCarrier

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4

/-- One jointly Borel full carrier for every ready word and every
countable rational nested launch. The carrier also records readiness of
the samples, so it transfers this property to every stopped observation. -/
theorem exists_disk_uniform {k : ℝ} (hk : 0<k) (h41 : N4_6.Launch41 k)
    {X : Type} [MeasurableSpace X] (γ : Measure X) [IsProbabilityMeasure γ]
    {Good : Set X} (hGood : MeasurableSet Good) {F A : X → ℂ → ℂ}
    (hF : Measurable fun p : X × ℂ=>F p.1 p.2)
    (hA : Measurable fun p : X × ℂ=>A p.1 p.2)
    (hgeom : ∀ x∈Good,F x 0=0 ∧ DifferentiableOn ℂ (F x) (ball 0 1) ∧
      InjOn (F x) (ball 0 1) ∧ DifferentiableOn ℂ (A x) (ball 0 1) ∧
      (∀ z∈ball (0:ℂ) 1,deriv (F x) z=Complex.exp (A x z)) ∧
      (∀ z∈ball (0:ℂ) 1,F x (conj z)=conj (F x z)) ∧
      (∀ z∈ball (0:ℂ) 1,A x (conj z)=conj (A x z))) :
    ∃ G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside → Curve,
    ∃ S : ∀ i : DiskRadii,X × Curve → Curve,
    ∃ E : ∀ i : DiskRadii,X × HField → Fld (diskRadiiNest i).middle.inside,
    ∃ U : Set (Word × (Curve × HField)), MeasurableSet U ∧
      (∀ p∈U,p.1.ready) ∧
      (∀ w,w.ready → ∀ᵐ z ∂paired k w,(w,z)∈U) ∧
      (∀ p∈U,∀ᵐ x ∂γ,∀ i,(p.1,x)∈diskCodeValid Good F i →
        G i (openingWord p.1,E i (x,p.2.2))=S i (x,p.2.1)) ∧
      (∀ i x (L : Launch),L.valid (diskRadiiNest i) →
        EqOn (F x) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
        EqOn (fun z=>(A x z).im) L.arg (points (diskRadiiNest i).middle.inside) →
        (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈QuantumZipper.Hbar ∧
          Tendsto (fun u=>pt (F x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
        (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (x,c)=L.segment (diskRadiiNest i) c) ∧
          ∀ h,E i (x,h)=L.localField (diskRadiiNest i) k h) := by
  have hArg : Measurable fun p : X × ℂ=>(A p.1 p.2).im := Complex.continuous_im.measurable.comp hA
  have hCert := fun (i : DiskRadii) (w : Word) (x : X) (hw : w.ready) (hx : (w,x)∈diskCodeValid Good F i) =>
    let hh := hgeom x hx.1
    disk_code_certificate hw hx k hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2
  obtain ⟨G,S,E,U,hU,hFull,hTest,hCode⟩ := exists_launch_carrier hk h41 γ diskRadiiNest
    diskRadiiNest_valid F (fun x z=>(A x z).im) hF hArg (diskCodeValid Good F)
    (measurableSet_diskCodeValid hGood hF) hCert
  let V := U∩{p : Word × (Curve × HField) | p.1.ready}
  refine ⟨G,S,E,V,hU.inter (measurable_fst measurableSet_ready_word),
    fun p hp=>hp.2,?_,fun p hp=>hTest p hp.1,hCode⟩
  intro w hw
  exact (hFull w hw).mono fun z hz=>⟨hz,hw⟩

end IGBlueprint.Lib.N62_4
