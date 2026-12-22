import IGBlueprint.Lib.N27_1_InverseInside

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A connected route from `0` to `y` on which the image stays within distance two of `-i`. -/
def shortRoute (f : ℂ → ℂ) (y : ℝ) : Prop :=
  ∃ S : Set ℂ, IsConnected S ∧ S ⊆ IGBlueprint.H ∧ (0 : ℂ) ∈ closure S ∧
    (y : ℂ) ∈ closure S ∧ ∀ z ∈ S, ‖f z + Complex.I‖ < 2

/-- A connected set in the image pulls back to a short route between the two boundary points (27.1, card 252). -/
theorem InverseRoute {U : Set Sph} {F : SphereMap} (hf : Extended F half U) (hu : U ⊆ half)
    {p : ℂ} {y : ℝ} (hx : F (realPt 0) = pt p) (hy : F (realPt y) = pt 0)
    (hx' : soleFiber F half (pt p)) (hy' : soleFiber F half (pt 0))
    {S : Set ℂ} (hs : IsConnected S) (hb : S ⊆ ball 0 2) (hi : pt '' S ⊆ U)
    (h0 : p ∈ closure S) (h1 : (0 : ℂ) ∈ closure S) :
    shortRoute (fun z => localCoord F z - Complex.I) y := by
  have hbij := hf.1.2.2.1
  set g : Sph → ℂ := value ∘ Function.invFunOn F half
  have hinv : ∀ z ∈ S, ∃ u ∈ IGBlueprint.H, g (pt z) = u ∧ F (pt u) = pt z := by
    intro z hz
    have hzU : pt z ∈ U := hi (mem_image_of_mem pt hz)
    obtain ⟨u, hu', e⟩ := Function.invFunOn_mem (hbij.surjOn hzU)
    have hF := Function.invFunOn_eq (hbij.surjOn hzU)
    refine ⟨u, hu', ?_, ?_⟩
    · show value (Function.invFunOn F half (pt z)) = u
      rw [← e]
      rfl
    · rw [e]
      exact hF
  have hend : ∀ (x : ℝ) (v : ℂ), F (realPt x) = pt v → soleFiber F half (pt v) →
      v ∈ closure S → (x : ℂ) ∈ closure (g '' (pt '' S)) := by
    intro x v hFx hsole hv
    have : (𝓝[S] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
    have hxcl : realPt x ∈ closure half := by
      have h : (x : ℂ) ∈ closure IGBlueprint.H := by
        rw [show IGBlueprint.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
        simp
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt h)
    have hlim := InverseLimit hf hxcl (by rw [hFx]; exact hsole) (l := 𝓝[S] v) (v := pt)
      (by rw [hFx]; exact (OnePoint.continuous_coe.tendsto v).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hi (mem_image_of_mem pt ht))
    have h2 : Tendsto (fun t => g (pt t)) (𝓝[S] v) (𝓝 (x : ℂ)) :=
      (SphereRiemann.continuousAt_value (x : ℂ)).tendsto.comp (hlim.mono_right nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_image_of_mem g (mem_image_of_mem pt ht)
  refine ⟨g '' (pt '' S), ?_, ?_, ?_, hend y 0 hy hy' h1, ?_⟩
  · exact (hs.image pt OnePoint.continuous_coe.continuousOn).image g
      ((InverseInside hf hu).mono hi)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨u, hu', e, -⟩ := hinv z hz
    rw [e]
    exact hu'
  · have h := hend 0 p hx hx' h0
    rwa [Complex.ofReal_zero] at h
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨u, -, e, hF⟩ := hinv z hz
    rw [e]
    have h2 : localCoord F u = z := by
      show value (F (pt u)) = z
      rw [hF]
      rfl
    show ‖localCoord F u - Complex.I + Complex.I‖ < 2
    rw [sub_add_cancel, h2]
    simpa using hb hz

end IGBlueprint.Lib.N27_1
