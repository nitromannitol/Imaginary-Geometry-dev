import IGBlueprint.Lib.N27_5SmallOpening
import IGBlueprint.Lib.N29_1OpeningBase

/-! The countable reciprocal chart is a genuine opening at the
actual inward driver. Its inverse reads the original disk-coordinate
continuation and tends to zero; the whole collar can be shrunk into
any given physical neighborhood of the launch. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5OpeningAccess
open N29_1 N21_3 N27_5SmallOpening

/-- The literal opening Möbius map sends zero to the starting driver. -/
theorem f_at_zero (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0<z.im) :
    (PlaneTurn.before w v ρ z R x).f 0=cis w := by
  have hz0 : z≠0 := fun h=>by simp [h] at hz
  change cis w*star z/z*(0-z)/(0-star z)=cis w
  field_simp [hz0,star_ne_zero.2 hz0] <;> ring

/-- The inverse is analytic and zero at this access. -/
theorem inv_at_driver (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0<z.im) :
    let o := PlaneTurn.before w v ρ z R x
    ContinuousAt o.inv (cis w) ∧ o.inv (cis w)=0 := by
  intro o
  have h := opening_inv_f_real o hz 0
  have hZero := f_at_zero w v ρ z R x hz
  change o.f 0=cis w at hZero
  rw [Complex.ofReal_zero,hZero] at h
  refine ⟨?_,h.2⟩
  exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 h.1)

/-- For every interior disk coordinate the literal rational inverse
lies in H, and composing with the opening gets the same point. -/
theorem inv_inside (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0<z.im) {d : ℂ} (hd : d∈D) :
    let o := PlaneTurn.before w v ρ z R x
    o.inv d∈H ∧ o.f (o.inv d)=d := by
  intro o
  have hf := opening_full_disk w v ρ z R x hz
  have h : d∈points dWin := by rwa [show points dWin=D from isOpen_ball.interior_eq]
  obtain ⟨u,hu,he⟩ := hf.2.surjOn h
  have hu' : u∈H := hu
  rw [←he,(opening_inv_f_inside o hz hu').2]
  exact ⟨hu',rfl⟩

/-- Genuine inward disk observations approaching the driver have an
opening coordinate approaching zero from within H. The exact disk
point is recovered throughout any fixed small half-disk eventually. -/
theorem future_opening {X : Type} {l : Filter X} [NeBot l]
    (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0<z.im) (hR : 0<R)
    {d : X→ℂ} (hD : ∀ᶠ u in l,d u∈D) (hT : Tendsto d l (𝓝 (cis w))) :
    let o := PlaneTurn.before w v ρ z R x
    Tendsto (o.inv∘d) l (𝓝 0) ∧
      ∀ᶠ u in l,o.inv (d u)∈halfDisk R ∧ o.f (o.inv (d u))=d u := by
  intro o
  obtain ⟨hc,h0⟩ := inv_at_driver w v ρ z R x hz
  have hTc := hc.tendsto.comp hT
  change Tendsto (o.inv∘d) l (𝓝 (o.inv (cis w))) at hTc
  rw [h0] at hTc
  refine ⟨hTc,?_⟩
  filter_upwards [hD,hTc.eventually (ball_mem_nhds 0 hR)] with u hu hBall
  exact ⟨⟨(inv_inside w v ρ z R x hz hu).1,hBall⟩,(inv_inside w v ρ z R x hz hu).2⟩

/-- The forward opening and its physical exterior chart approach
the true launch continuously at zero from H. This is the actual
finite boundary value of the stopped reciprocal map. -/
theorem physical_at_launch {e : PlaneRay} {q : ℝ} (hE : e.atTip q)
    (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0<z.im) (hw : cis w=cis (e.w q)) (z₀ : ℂ) :
    let o := PlaneTurn.before w v ρ z R x
    Tendsto (fun u=>chart (e.inv q) (o.f u)+z₀) (𝓝[H] (0:ℂ)) (𝓝 (e.η q+z₀)) := by
  intro o
  have hZero := f_at_zero w v ρ z R x hz
  have hDen : (0:ℂ)-star z≠0 := sub_ne_zero.2 (by intro he;have h:=congrArg Complex.im he; simp at h;linarith)
  have hCont : ContinuousAt o.f 0 := (PlaneTurn.hasDerivAt_f w v ρ z R x hDen).continuousAt
  let f (u : ℂ) := pt (o.f u)
  have hf : ContinuousAt f 0 := OnePoint.continuous_coe.continuousAt.comp hCont
  have hF := opening_full_disk w v ρ z R x hz
  have hMap : MapsTo f H (closure disc) := by
    intro u hu
    apply subset_closure
    refine ⟨o.f u,?_,rfl⟩
    have h := hF.2.mapsTo hu
    rwa [show points dWin=D from isOpen_ball.interior_eq] at h
  have hF0 : f 0=pt (cis (e.w q)) := by change pt (o.f 0)=_;rw [hZero,hw]
  have hf0 : f 0∈closure disc := by
    rw [hF0]
    exact ArcNonconstancy.unitCircle_subset ⟨_,mem_sphere_zero_iff_norm.2 (IGBlueprint.Lib.norm_cis _),rfl⟩
  have hLim := (hE.1.1.2 _ hf0).comp hf.continuousWithinAt hMap
  have hPhys : e.inv q (f 0)=pt (e.η q) := by rw [hF0];exact hE.2
  have hVal : ContinuousAt value (e.inv q (f 0)) := hPhys.symm ▸ SphereRiemann.continuousAt_value _
  have h := (hVal.comp_continuousWithinAt hLim).add continuousWithinAt_const
  change Tendsto (fun u=>chart (e.inv q) (o.f u)+z₀) (𝓝[H] (0:ℂ)) (𝓝 (value (e.inv q (f 0))+z₀)) at h
  rwa [hPhys,N21_3.value_pt] at h

end IGBlueprint.Lib.N27_5OpeningAccess

#print axioms IGBlueprint.Lib.N27_5OpeningAccess.f_at_zero
#print axioms IGBlueprint.Lib.N27_5OpeningAccess.inv_at_driver
#print axioms IGBlueprint.Lib.N27_5OpeningAccess.inv_inside
#print axioms IGBlueprint.Lib.N27_5OpeningAccess.future_opening
#print axioms IGBlueprint.Lib.N27_5OpeningAccess.physical_at_launch
