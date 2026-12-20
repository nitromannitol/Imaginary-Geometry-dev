import IGBlueprint.Lib.N4_1Slab
import IGBlueprint.Lib.N4_1ItoNormalize

/-! The compensated target drift on the old clock. The pointwise
fractions need not extend continuously across the collision set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

def correction (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  chartDrift q b (p.f u) (p.w u) (fun i => p.v u i) (R u)

def drift (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  ((∑ i, b i / (p.w u - p.v u i)) + R u) / Real.sqrt q - p.correction q b R u

def compensator (q : ℝ) (b : ι → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..p.s t, (∑ i, b i / (p.W u - p.V u i)) / Real.sqrt q

def sliceSpeed (q : ℝ) (u v : ℝ) : ℝ :=
  (chartVelocity (p.f u) (p.w u) (p.w v)).re / Real.sqrt q

def curvature (q : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt q * (deriv (deriv (p.f u)) (p.w u)).re / 2

theorem image_compensator {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (R : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    p.compensator q b t = ∫ u in (0 : ℝ)..t,
      p.sliceSpeed q u u + p.a u * p.drift q b R u + p.curvature q u := by
  symm
  refine integral_comp_image hq b p.f p.w p.W p.v p.V R p.a p.s p.clock p.start p.speed
    (fun u hu => p.slope u (Ioo_subset_Icc_self hu))
    (fun u hu => p.positive u (Ioo_subset_Icc_self hu))
    (fun u hu => p.mapped u (Ioo_subset_Icc_self hu))
    (fun u hu => p.marks u (Ioo_subset_Icc_self hu)) ?_ ?_ ?_ ht
  · filter_upwards [ae_all_iff.mpr p.ode] with u hu h i using (hu i h).1
  · intro u hu i h
    have h' := Ioo_subset_Icc_self hu
    exact fun e => h (Complex.ofReal_injective
      (p.inj u h' (p.driver_mem u h') (p.interior _ (p.forces i h')) e))
  · intro u hu
    have h' := Ioo_subset_Icc_self hu
    obtain ⟨r,hr,hb⟩ := isOpen_iff.mp p.opened _ (p.driver_mem u h')
    exact ⟨r,hr,(p.hol u h').mono hb⟩

omit [Fintype ι] in
private theorem slice_velocity_continuous {v : ℝ} (hv : v ∈ Icc 0 (T : ℝ)) :
    ContinuousOn (fun u => chartVelocity (p.f u) (p.w u) (p.w v)) (Icc 0 (T : ℝ)) := by
  let F : ℝ → ℝ × ℂ := fun u => (u,(p.w v : ℂ))
  have hF : Continuous F := continuous_id.prodMk continuous_const
  have hm : MapsTo F (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ) ×ˢ p.O) :=
    fun u hu => ⟨hu,p.driver_mem v hv⟩
  let g : ℝ × ℂ → ℂ := fun z => chartVelocity (p.f z.1) (p.w z.1) z.2
  have hg : ContinuousOn g (Icc 0 (T : ℝ) ×ˢ p.O) := p.velocity
  have h : ContinuousOn (g ∘ F) (Icc 0 (T : ℝ)) := hg.comp hF.continuousOn hm
  have he : g ∘ F = fun u : ℝ => chartVelocity (p.f u) (p.w u) (p.w v) := by
    funext u
    rfl
  rw [← he]
  exact h

omit [Fintype ι] in
theorem slice_increment (q y : ℝ) {v t : ℝ} (hv : v ∈ Icc 0 (T : ℝ))
    (ht : t ∈ Icc 0 (T : ℝ)) :
    ((p.f t (p.w v)).re - y) / Real.sqrt q - ((p.f 0 (p.w v)).re - y) / Real.sqrt q =
      ∫ u in (0 : ℝ)..t, p.sliceSpeed q u v := by
  let F : ℝ → ℂ := fun u => p.f u (p.w v)
  let V : ℝ → ℂ := fun u => chartVelocity (p.f u) (p.w u) (p.w v)
  have hf : ContinuousOn F (Icc 0 (T : ℝ)) ∧
      ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt F (V t) t :=
    chart_flow_reflection p.opened T.coe_nonneg p.driver_mem p.hol p.inj
      p.velocity p.flow _ (p.driver_mem v hv)
  have hV : ContinuousOn V (Icc 0 (T : ℝ)) := p.slice_velocity_continuous hv
  change ((F t).re-y) / Real.sqrt q - ((F 0).re-y) / Real.sqrt q =
    ∫ u in (0 : ℝ)..t, (V u).re / Real.sqrt q
  exact scaled_slice_increments (f := F) (V := V) hf.1 hV hf.2 y (Real.sqrt q) ht

end IGBlueprint.Lib.N4_1.SharedSlab
