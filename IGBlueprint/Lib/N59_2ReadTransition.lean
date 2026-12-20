import IGBlueprint.Lib.N59_2MobiusBoundaryTransport
import IGBlueprint.Lib.N59_2MobiusCollar
import IGBlueprint.Lib.N4_6FieldRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2

/-- Literal fresh-tip readings transfer through a real Möbius transition
whose additive correction has a common real boundary limit. -/
theorem readsAtTip_mobius_transfer {A B : Curve} {k : ℝ} {P Q : SphereMap} {α β : ℂ→ℝ}
    {h : HField} {b : Side→ℝ} {a₁ b₁ c₁ d₁ : ℝ}
    (hdet : 0<a₁*d₁-b₁*c₁)
    (hA : A.readsAtTip k P α h b) (hB : B.freshChart B.driver)
    (hy : -c₁*B.driver+a₁≠0)
    (hxy : (d₁*B.driver-b₁)/(-c₁*B.driver+a₁)=A.driver)
    (hF : EqOn (localCoord (Q ∘ B.hydroChart))
      (localCoord (P ∘ A.hydroChart) ∘ realMobius d₁ (-b₁) (-c₁) a₁) H)
    (hL : Lift H (localCoord (Q ∘ B.hydroChart))
      (fun z => β (localCoord B.hydroChart z)+B.hydroArg z))
    {e : ℂ→ℝ} {s₀ : ℝ}
    (he : ContinuousOn e H)
    (heq : ∀ z∈H,
        -chi k*(β (localCoord B.hydroChart z)+B.hydroArg z)=
          -chi k*(α (localCoord A.hydroChart (realMobius d₁ (-b₁) (-c₁) a₁ z))+
            A.hydroArg (realMobius d₁ (-b₁) (-c₁) a₁ z))+e z)
    {δ₀ : ℝ} (hδ₀ : 0<δ₀)
    (helim : ∀ y∈Ioo (B.driver-δ₀) (B.driver+δ₀),
      Tendsto e (𝓝[H] (y:ℂ)) (𝓝 s₀)) :
    B.readsAtTip k Q β h (fun s => b s+s₀) := by
  let x := A.driver
  let y := B.driver
  let F := localCoord (P ∘ A.hydroChart)
  let G := realMobius d₁ (-b₁) (-c₁) a₁
  let F' := localCoord (Q ∘ B.hydroChart)
  let L := fun z => α (localCoord A.hydroChart z)+A.hydroArg z
  let L' := fun z => β (localCoord B.hydroChart z)+B.hydroArg z
  obtain ⟨hx,ε,hε,hFi,hFm,hFL,hreads⟩ := hA
  let U := win (ball (x:ℂ) ε∩H)
  have hUp : points U=ball (x:ℂ) ε∩H := (isOpen_ball.inter QuantumZipper.isOpen_H).interior_eq
  have hdet' : 0<d₁*a₁-(-b₁)*(-c₁) := by nlinarith
  obtain ⟨δ,hδ,hGmap,hGreal⟩ := mobius_collar_shrink hdet' hε hy hxy
  let ρ := min δ δ₀
  have hρ : 0<ρ := lt_min hδ hδ₀
  let V := win (ball (y:ℂ) ρ∩H)
  have hVp : points V=ball (y:ℂ) ρ∩H := (isOpen_ball.inter QuantumZipper.isOpen_H).interior_eq
  have hVH : points V⊆H := by rw [hVp]; exact inter_subset_right
  have hGm : MapsTo G (points V) (points U) := by
    rw [hVp,hUp]
    exact hGmap.mono_left (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _)))
  have hGi : InjOn G (points V) := (bijOn_realMobius_H hdet').injOn.mono hVH
  have hGd : DifferentiableOn ℂ G (points V) := fun z hz =>
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero hdet' (hVH hz))).differentiableAt.differentiableWithinAt
  have hFd : DifferentiableOn ℂ F (points U) := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hFL.2 z hz).1).differentiableWithinAt
  have hcomp : EqOn F' (F ∘ G) (points V) := hF.mono hVH
  have hF'i : InjOn F' (points V) := (hFi.comp hGi hGm).congr hcomp.symm
  have hF'm : MapsTo F' (points V) H := (hFm.comp hGm).congr hcomp.symm
  have hfield : coordField V F' L' (chi k) h =
      pullAdd V G e (coordField U F L (chi k) h) := by
    unfold coordField
    rw [N4_6FieldCompose.pullAdd_comp (a:=fun z => -chi k*L z) (b:=e) hFd hFi (show MapsTo F (points U) (points hWin) from hFm)
      (continuousOn_const.mul hFL.1) hGd hGi hGm (he.mono hVH)]
    exact N4_6FieldRead.pullAdd_congr_on h hcomp (fun z hz => heq z (hVH hz))
  refine ⟨hB,ρ,hρ,hF'i,hF'm,⟨hL.1.mono hVH,fun z hz => hL.2 z (hVH hz)⟩,?_⟩
  intro s
  let I := {r : ℝ | s.sign*(r-x)∈Ioo 0 ε}
  let J := {r : ℝ | s.sign*(r-y)∈Ioo 0 ρ}
  have hI : IsOpen I := isOpen_Ioo.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have hJ : J⊆Ioo (y-ρ) (y+ρ) := by
    intro r hr
    cases s <;> change _∈Ioo _ _ at hr <;> simp [Side.sign] at hr <;> constructor <;> linarith [hr.1,hr.2]
  have hclear (r : ℝ) (hr : r∈J) : -c₁*r+a₁≠0 :=
    (hGreal s r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩).1
  have hIJ (r : ℝ) (hr : r∈J) : (d₁*r-b₁)/(-c₁*r+a₁)∈I := by
    have hh := (hGreal s r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩).2.1
    change s.sign*((d₁*r-b₁)/(-c₁*r+a₁)-x)∈Ioo 0 ε
    simpa only [x,sub_eq_add_neg] using hh
  have hlim (r : ℝ) (hr : r∈J) : Tendsto e (𝓝[H] (r:ℂ)) (𝓝 s₀) :=
    helim r ⟨by linarith [(hJ hr).1,min_le_right δ δ₀],by linarith [(hJ hr).2,min_le_right δ δ₀]⟩
  change boundaryValue (coordField V F' L' (chi k) h) J (b s+s₀)
  rw [hfield]
  exact mobius_boundary_value hdet hρ hVp hGm (he.mono hVH) hI hJ hclear hIJ (hreads s) hlim

end IGBlueprint.Lib.N59_2
