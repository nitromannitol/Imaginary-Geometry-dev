import IGBlueprint.Lib.N62_4ChartLaunch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw

/-- Instantiate the full rational-disk launch carrier with the verified
Gaussian analytic chart law. Every ready word has full paired mass. -/
theorem exists_chart_uniform {k : ℝ} (hk : 0<k) (h41 : N4_6.Launch41 k) :
    ∃ G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside → Curve,
    ∃ S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve → Curve,
    ∃ E : ∀ i : DiskRadii,(ℕ→ℝ) × HField → Fld (diskRadiiNest i).middle.inside,
    ∃ U : Set (Word × (Curve × HField)),MeasurableSet U ∧
      (∀ p∈U,p.1.ready) ∧
      (∀ w,w.ready → ∀ᵐ z ∂paired k w,(w,z)∈U) ∧
      (∀ p∈U,∀ᵐ x ∂gauss,∀ i,(p.1,x)∈diskCodeValid ChartCodeGood primCode i →
        G i (openingWord p.1,E i (x,p.2.2))=S i (x,p.2.1)) ∧
      (∀ i x (L : Launch),L.valid (diskRadiiNest i) →
        EqOn (primCode x) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
        EqOn (fun z=>(logCode x z).im) L.arg (points (diskRadiiNest i).middle.inside) →
        (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈QuantumZipper.Hbar ∧
          Tendsto (fun u=>pt (primCode x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
        (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (x,c)=L.segment (diskRadiiNest i) c) ∧
          ∀ h,E i (x,h)=L.localField (diskRadiiNest i) k h) :=
  exists_disk_uniform hk h41 gauss measurableSet_univGood measurable_primCode measurable_logCode
    (fun _ hx=>chart_code_geometry hx)

end IGBlueprint.Lib.N62_4
