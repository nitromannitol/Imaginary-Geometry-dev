import IGBlueprint.Lib.N24_3MappedIncrementGenerator
import IGBlueprint.Lib.N24_3RightDerivativeAssembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The unique genuine reciprocal coordinate of a physical point
in the unbounded component, including the pole at infinity. -/
def physicalRadialRead (e : PlaneRay) (s : ℝ) (z : Sph) : ℂ :=
  Function.invFunOn (fun w : ℂ=>e.inv s (pt w)) D z

theorem physicalRadialRead_spec {e : PlaneRay} {s : ℝ}
    (h : reciprocalDisk (e.trace s) s (e.inv s)) {z : Sph} (hz : z∈e.domain s) :
    physicalRadialRead e s z∈D ∧ e.inv s (pt (physicalRadialRead e s z))=z := by
  have hsurj : SurjOn (fun w : ℂ=>e.inv s (pt w)) D (e.domain s) := by
    intro w hw
    obtain ⟨v,⟨u,hu,rfl⟩,he⟩ := h.1.1.2.2.1.surjOn hw
    exact ⟨u,hu,he⟩
  exact ⟨hsurj.mapsTo_invFunOn hz,hsurj.rightInvOn_invFunOn hz⟩

/-- The actual coordinate of an un-swallowed physical point is
continuous along continuously varying compact prefix hulls. -/
theorem physicalRadialRead_continuousOn {e : PlaneRay} {E s t : ℝ}
    (hη : ContinuousOn e.η (Iic E)) (hη₀ : Tendsto e.η atBot (𝓝 0))
    (hrec : ∀ v≤E,reciprocalDisk (e.trace v) v (e.inv v))
    (ht : t≤E) {z : Sph} (hz : z∈e.domain t) :
    ContinuousOn (fun v=>physicalRadialRead e v z) (Icc s t) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_continuousAt.2
  intro v
  apply tendsto_nhds_iff_seq_tendsto.2
  intro u hu
  let w := fun n=>(u n:ℝ)
  let w₀ := (v:ℝ)
  have hw : ∀ n,w n≤E := fun n=>(u n).2.2.trans ht
  have hw₀ : w₀≤E := v.2.2.trans ht
  have hlim : Tendsto w atTop (𝓝 w₀) := continuous_subtype_val.continuousAt.tendsto.comp hu
  have hH := trace_HConv_of_continuous_cut hη hw₀ hw hlim
  have hK := compact_trace_of_continuous_prefix hη₀ hη hw₀
  have hflim := tendstoLocallyUniformlyOn_recipChart (fun n=>hrec _ (hw n)) (hrec _ hw₀)
    (fun n=>mem_insert _ _) (mem_insert _ _) hK hH
  have hz' (a : ℝ) (ha : a≤ t) : z∈e.domain a :=
    unboundedComp_anti (trace_mono e ha) hz
  have read (n : ℕ) := physicalRadialRead_spec (hrec _ (hw n)) (hz' _ (u n).2.2)
  have read₀ := physicalRadialRead_spec (hrec _ hw₀) (hz' _ v.2.2)
  have he (n : ℕ) : recipChart (e.inv (w n)) (physicalRadialRead e (w n) z)=
      recipChart (e.inv w₀) (physicalRadialRead e w₀ z) := by
    rw [recipChart_apply,recipChart_apply,(read n).2,read₀.2]
  have himg : Tendsto (fun n=>recipChart (e.inv (w n)) (physicalRadialRead e (w n) z))
      atTop (𝓝 (recipChart (e.inv w₀) (physicalRadialRead e w₀ z))) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(he n).symm)
  exact moving_conformal_inverse
    (fun n=>differentiableOn_recipChart (hrec _ (hw n)) (mem_insert _ _))
    (fun n=>injOn_recipChart (hrec _ (hw n)) (mem_insert _ _))
    (injOn_recipChart (hrec _ hw₀) (mem_insert _ _)) hflim
    (fun n=>(read n).1) read₀.1 himg

/-- The point-access kernel is exactly the original radial vector
field with the same circle driver. -/
theorem herglotz_radial_field {W : Angle} {t : ℝ} {z : ℂ} :
    z*herglotzRieszKernel 0 z (cis (W t.toNNReal))=radField W t z := by
  let p := cis (W t.toNNReal)
  have hp : p≠0 := Complex.exp_ne_zero _
  have he : cis (-W t.toNNReal)=p⁻¹ := SW.cis_neg _
  unfold radField radQ herglotzRieszKernel
  rw [he]
  simp only [sub_zero]
  change z*((p+z)/(p-z))=z*((1+z*p⁻¹)/(1-z*p⁻¹))
  have he₁ : 1+z*p⁻¹=(p+z)*p⁻¹ := by field_simp
  have he₂ : 1-z*p⁻¹=(p-z)*p⁻¹ := by field_simp
  rw [he₁,he₂,mul_div_mul_right _ _ (inv_ne_zero hp)]

end IGBlueprint.Lib.N24_3
