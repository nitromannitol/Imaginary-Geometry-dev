import IGBlueprint.Lib.N59_2ReflectedInverse
import IGBlueprint.Lib.N59_2ReflectedBoundaryTransport
import IGBlueprint.Lib.N4_6FieldRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2

/-- A regular real comparison collar transfers the actual two literal
fresh-tip readings with the common literal correction supplied by the
normalized argument lifts. -/
theorem readsAtTip_reflected_transfer {A B : Curve} {k : ℝ} {P Q : SphereMap} {α β : ℂ→ℝ}
    {h : HField} {b : Side→ℝ} {G : ℂ→ℂ} {δ : ℝ}
    (hA : A.readsAtTip k P α h b) (hB : B.freshChart B.driver) (hδ : 0<δ)
    (hG : DifferentiableOn ℂ G (ball (B.driver:ℂ) δ))
    (href : ∀ z∈ball (B.driver:ℂ) δ,G (conj z)=conj (G z))
    (hm : MapsTo G (ball (B.driver:ℂ) δ∩H) H) (hxy : G B.driver=(A.driver:ℂ))
    {d : ℝ} (hd : 0<d) (hder : deriv G B.driver=(d:ℂ))
    (hF : EqOn (localCoord (Q ∘ B.hydroChart)) (localCoord (P ∘ A.hydroChart) ∘ G)
      (ball (B.driver:ℂ) δ∩H))
    (hL : Lift H (localCoord (Q ∘ B.hydroChart)) (fun z => β (localCoord B.hydroChart z)+B.hydroArg z))
    {e : ℂ→ℝ} {s₀ : ℝ} (he : ContinuousOn e (ball (B.driver:ℂ) δ∩H))
    (heq : ∀ z∈ball (B.driver:ℂ) δ∩H,
      -chi k*(β (localCoord B.hydroChart z)+B.hydroArg z)=
      -chi k*(α (localCoord A.hydroChart (G z))+A.hydroArg (G z))+e z)
    (helim : ∀ y∈Ioo (B.driver-δ) (B.driver+δ),Tendsto e (𝓝[H] (y:ℂ)) (𝓝 s₀)) :
    B.readsAtTip k Q β h (fun s => b s+s₀) := by
  let x := A.driver
  let y := B.driver
  let F := localCoord (P ∘ A.hydroChart)
  let F' := localCoord (Q ∘ B.hydroChart)
  let L := fun z => α (localCoord A.hydroChart z)+A.hydroArg z
  let L' := fun z => β (localCoord B.hydroChart z)+B.hydroArg z
  obtain ⟨hx,ε,hε,hFi,hFm,hFL,hreads⟩ := hA
  let U := win (ball (x:ℂ) ε∩H)
  have hUp : points U=ball (x:ℂ) ε∩H := (isOpen_ball.inter QuantumZipper.isOpen_H).interior_eq
  obtain ⟨ρ,hρ,hρδ,R,hR,hRε,M,hMd,hMi,hMref,hGsmall,hGinj,hMG,hGM,hGpos,hGreal,hGside⟩ :=
    reflected_inverse_collar hδ hε hG href hm hxy hd hder
  let V := win (ball (y:ℂ) ρ∩H)
  have hVp : points V=ball (y:ℂ) ρ∩H := (isOpen_ball.inter QuantumZipper.isOpen_H).interior_eq
  have hVH : points V⊆H := by rw [hVp]; exact inter_subset_right
  have hVball : points V⊆ball (y:ℂ) ρ := by rw [hVp]; exact inter_subset_left
  have hVδ : points V⊆ball (y:ℂ) δ∩H := by rw [hVp]; exact inter_subset_inter_left _ (ball_subset_ball hρδ.le)
  have hGm : MapsTo G (points V) (points U) := by
    intro z hz
    rw [hUp]
    exact ⟨ball_subset_ball hRε.le (hGsmall (hVball hz)),hm (hVδ hz)⟩
  have hGi : InjOn G (points V) := hGinj.mono hVball
  have hGd : DifferentiableOn ℂ G (points V) := hG.mono (hVδ.trans inter_subset_left)
  have hFd : DifferentiableOn ℂ F (points U) := fun z hz => (differentiableAt_of_deriv_ne_zero (hFL.2 z hz).1).differentiableWithinAt
  have hcomp : EqOn F' (F ∘ G) (points V) := hF.mono hVδ
  have hF'i : InjOn F' (points V) := (hFi.comp hGi hGm).congr hcomp.symm
  have hF'm : MapsTo F' (points V) H := (hFm.comp hGm).congr hcomp.symm
  have hfield : coordField V F' L' (chi k) h = pullAdd V G e (coordField U F L (chi k) h) := by
    unfold coordField
    rw [N4_6FieldCompose.pullAdd_comp (a:=fun z => -chi k*L z) (b:=e) hFd hFi
      (show MapsTo F (points U) (points hWin) from hFm) (continuousOn_const.mul hFL.1) hGd hGi hGm (he.mono hVδ)]
    exact N4_6FieldRead.pullAdd_congr_on h hcomp (fun z hz => heq z (hVδ hz))
  refine ⟨hB,ρ,hρ,hF'i,hF'm,⟨hL.1.mono hVH,fun z hz => hL.2 z (hVH hz)⟩,?_⟩
  intro s
  let I := {r : ℝ | s.sign*(r-x)∈Ioo 0 ε}
  let J := {r : ℝ | s.sign*(r-y)∈Ioo 0 ρ}
  have hI : IsOpen I := isOpen_Ioo.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have hJ : J⊆Ioo (y-ρ) (y+ρ) := by
    intro t ht
    cases s <;> change _∈Ioo _ _ at ht <;> simp [Side.sign] at ht <;> constructor <;> linarith [ht.1,ht.2]
  have hJball (t : ℝ) (ht : t∈J) : (t:ℂ)∈ball (y:ℂ) ρ := by
    have hh := hJ ht
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hh.1,hh.2]
  have hIJ (t : ℝ) (ht : t∈J) : (G t).re∈I∩Ioo (x-R) (x+R) := by
    have hh := hGside s t ht
    refine ⟨⟨hh.1,hh.2.trans hRε⟩,?_⟩
    cases s <;> simp [Side.sign] at hh <;> constructor <;> linarith [hh.1,hh.2]
  have hlim (t : ℝ) (ht : t∈J) : Tendsto e (𝓝[H] (t:ℂ)) (𝓝 s₀) :=
    helim t ⟨by linarith [(hJ ht).1],by linarith [(hJ ht).2]⟩
  change boundaryValue (coordField V F' L' (chi k) h) J (b s+s₀)
  rw [hfield]
  exact reflected_boundary_value hρ hVp (hG.mono (ball_subset_ball hρδ.le)) hGinj hGm hMd hMi hMref
    (fun z hz => hMG z (hVball hz)) (fun z hz _ => hGM z hz) hI hJ
    (fun t ht => hGreal _ (hJball t ht) (by simp)) (fun t ht => hGpos _ (hJball t ht)) hIJ (he.mono hVδ) (hreads s) hlim

end IGBlueprint.Lib.N59_2
