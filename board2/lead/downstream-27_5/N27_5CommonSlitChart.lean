import IGBlueprint.Lib.N27_5SelectedCorridor
import IGBlueprint.Lib.N21_3ExtLog

/-! The entire actual common component, including both continued
compact arcs, lies in the earlier slit exterior of each selected
ordinary record. Thus the original individual opening reads a
genuine analytic coordinate throughout the common chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5CommonSlitChart
open N21_3 N27_5PhysicalOpening N27_5OpeningAccess N29_1

/-- Connectedness and one point of the actual open collar ensure
the whole translated common component lies in the individual
unbounded exterior. -/
theorem subset_exterior {e : PlaneRay} {q ρ : ℝ} {z : ℂ} {S : Set ℂ}
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (P : Protected e q z ρ S)
    (hS : IsConnected S) (hClear : Disjoint ((fun w : ℂ=>w+z) '' e.trace q) S) :
    ∀ w∈S,w-z∈e.exterior q := by
  let C := (fun w : ℂ=>pt (w-z)) '' S
  have hC : IsConnected C := hS.image _ (OnePoint.continuous_coe.comp (continuous_id.sub_const _)).continuousOn
  have hSub : C⊆(pt '' e.trace q)ᶜ := by
    rintro _ ⟨w,hw,rfl⟩
    rintro ⟨v,hv,he⟩
    have he' := OnePoint.coe_injective he
    exact Set.disjoint_left.1 hClear ⟨v,hv,by rw [he'];ring⟩ hw
  let u : ℂ := (P.o.R:ℂ)*I
  have hu : u∈halfDisk (3*P.o.R) := by
    refine ⟨?_,?_⟩
    · change 0<u.im
      simp [u,P.valid.2.1]
    · rw [mem_ball_zero_iff,u,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_pos P.valid.2.1]
      linarith [P.valid.2.1]
  have hZi : 0<P.target.im := by
    rcases P.target_mem with h|h
    · rw [h];simp
    · rw [mem_singleton_iff] at h;rw [h];simp
  have hFull := opening_full_disk (-e.U q) (-(e.U q+e.X q)) ρ P.target
    (N27_5SmallOpening.radius P.index) P.anchor hZi
  have hD : P.o.f u∈D := by
    rw [P.o_eq]
    have h := hFull.2.mapsTo hu.1
    rwa [show points dWin=D from isOpen_ball.interior_eq] at h
  have hNe : P.o.f u≠0 := by
    intro h
    have hz : P.o.z∈H := by change 0<P.o.z.im;rw [P.o_eq];exact hZi
    have hZero : P.o.f P.o.z=0 := by simp [Opening.f]
    have hInj : InjOn P.o.f H := by rw [P.o_eq];exact hFull.2.injOn
    have hEq := hInj hu.1 hz (h.trans hZero.symm)
    have hi := congrArg Complex.im hEq
    change P.o.R=P.o.z.im at hi
    linarith [P.valid.2.2.1,P.valid.2.1]
  let w₀ := physical e q z P.o u
  have hw₀ : w₀∈S := P.maps hu
  have hExt : w₀-z∈e.exterior q := by
    rw [←exterior_eq hf,show w₀-z=chart (e.inv q) (P.o.f u) from add_sub_cancel_right _ _]
    exact mem_image_of_mem _ ⟨hD,hNe⟩
  have hIn : pt (w₀-z)∈C := mem_image_of_mem _ hw₀
  have hDom : pt (w₀-z)∈unboundedComp (e.trace q) := hExt
  have hComp : connectedComponentIn ((pt '' e.trace q)ᶜ) (pt (w₀-z))=unboundedComp (e.trace q) := by
    exact connectedComponentIn_eq hDom
  have hAll : C⊆unboundedComp (e.trace q) := by
    rw [←hComp]
    exact hC.isPreconnected.subset_connectedComponentIn hIn hSub
  exact fun w hw=>hAll (mem_image_of_mem _ hw)

/-- The original individual coordinate of the full common chart.
It is total as a function; its actual analytic properties are
used on H. -/
def slitRead (e : PlaneRay) (q : ℝ) (z : ℂ) (o : Opening) (F : ℂ→ℂ) (u : ℂ) : ℂ :=
  o.inv (e.jCoord q (F u-z))

/-- The full continuation in the common half-plane reads through
the same original reciprocal opening, avoiding its own actual
target and preserving the exact physical chart. -/
theorem slitRead_spec {e : PlaneRay} {q ρ : ℝ} {z : ℂ} {S : Set ℂ}
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (P : Protected e q z ρ S)
    (hS : IsConnected S) (hClear : Disjoint ((fun w : ℂ=>w+z) '' e.trace q) S)
    {F : ℂ→ℂ} (hF : IsConformalBijection F H S) :
    let L := slitRead e q z P.o F
    DifferentiableOn ℂ L H ∧ InjOn L H ∧ MapsTo L H (H\\{P.o.z}) ∧
      EqOn (physical e q z P.o∘L) F H := by
  intro L
  have hExt := subset_exterior hf P hS hClear
  have hz : 0<P.target.im := by
    rcases P.target_mem with h|h
    · rw [h];simp
    · rw [mem_singleton_iff] at h;rw [h];simp
  have hOZ : 0<P.o.z.im := by rw [P.o_eq];exact hz
  have hMapE : MapsTo (fun u=>F u-z) H (e.exterior q) := fun u hu=>hExt (F u) (hF.2.mapsTo hu)
  let d (u : ℂ) := e.jCoord q (F u-z)
  have hD (u : ℂ) (hu : u∈H) : d u∈D\\{0} := jCoord_mem hf (hMapE hu)
  have hDiff : DifferentiableOn ℂ d H :=
    (differentiableOn_jCoord hf).comp (hF.1.sub_const _) hMapE
  have hPole : ‖P.o.poleImage‖=1 := by
    have hZ : P.o.z≠0 := fun h=>by simp [h] at hOZ
    rw [Opening.poleImage,norm_div,norm_mul,IGBlueprint.Lib.norm_cis,norm_star,one_mul,
      div_self (norm_ne_zero_iff.2 hZ)]
  have hDen (u : ℂ) (hu : u∈H) : d u-P.o.poleImage≠0 := by
    intro h
    have hEq := sub_eq_zero.1 h
    have hlt := mem_ball_zero_iff.1 (hD u hu).1
    rw [hEq,hPole] at hlt
    exact lt_irrefl _ hlt
  have hInv (u : ℂ) (hu : u∈H) : L u∈H ∧ P.o.f (L u)=d u := by
    change P.o.inv (d u)∈H ∧ P.o.f (P.o.inv (d u))=d u
    rw [P.o_eq]
    exact inv_inside (-e.U q) (-(e.U q+e.X q)) ρ P.target
      (N27_5SmallOpening.radius P.index) P.anchor hz (hD u hu).1
  have hEq : EqOn (physical e q z P.o∘L) F H := by
    intro u hu
    change chart (e.inv q) (P.o.f (L u))+z=F u
    rw [(hInv u hu).2,chart_jCoord hf (hMapE hu),sub_add_cancel]
  refine ⟨?_,?_,?_,hEq⟩
  · change DifferentiableOn ℂ (fun u=>(d u*star P.o.z-P.o.poleImage*P.o.z)/(d u-P.o.poleImage)) H
    exact ((hDiff.mul_const _).sub_const _).div (hDiff.sub_const _) hDen
  · intro u hu v hv he
    apply hF.2.injOn hu hv
    rw [←hEq hu,←hEq hv,Function.comp_apply,Function.comp_apply,he]
  · intro u hu
    refine ⟨(hInv u hu).1,?_⟩
    intro he
    have hZero : P.o.f P.o.z=0 := by simp [Opening.f]
    have h := (hInv u hu).2
    rw [mem_singleton_iff.1 he,hZero] at h
    exact (hD u hu).2 h.symm

end IGBlueprint.Lib.N27_5CommonSlitChart

#print axioms IGBlueprint.Lib.N27_5CommonSlitChart.subset_exterior
#print axioms IGBlueprint.Lib.N27_5CommonSlitChart.slitRead_spec
