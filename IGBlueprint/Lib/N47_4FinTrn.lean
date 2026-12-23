import IGBlueprint.Lib.N47_4FinEnd
import IGBlueprint.Lib.N3_2FullBranch

/-!
# Node 47.4: the change of the chart of the last cell

`trans_of`: two strip charts with the same end at infinity and the same sides off a half-disc differ by a map as in `Trans`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The change of the chart. -/
def chg (f f' : SphereMap) (z : ℂ) : ℂ := value (InverseOn f' (closure half) (f (pt z)))

theorem value_far {α : Type} {l : Filter α} {g : α → Sph} (h : Tendsto g l (𝓝 pole)) (hn : ∀ᶠ x in l, g x ≠ pole) :
    Tendsto (fun x => value (g x)) l (cocompact ℂ) := by
  rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
  refine h.congr' ?_
  filter_upwards [hn] with x hx using (N17_2Chart.pt_value hx).symm

variable {f f' : SphereMap} {U U' : Region} {a a' b : Sph} {r : ℝ}

/-- **The change of the chart off a half-disc.** -/
theorem trans_of (hf : StripChart f U a b) (hf' : StripChart f' U' a' b) (hU : pole ∉ U) (hU' : pole ∉ U') (hr : 0 < r)
    (big : ∀ z ∈ H, r < ‖z‖ → f (pt z) ∈ U') (edge : ∀ s : Side, ∀ x ∈ s.ray, r < |x| → f (realPt x) ∈ bank f' s) :
    Trans (chg f f') r ∧ (∀ z ∈ Ann r, f (pt z) = f' (pt (chg f f' z))) ∧ ∀ s : Side, ∀ x ∈ s.ray, r < |x| → (chg f f' x).re ∈ s.ray := by
  obtain ⟨⟨⟨⟨-, -, b1, -, d1⟩, c1⟩, -, p1⟩, i1⟩ := hf
  have hs' := hf'
  obtain ⟨⟨⟨⟨-, -, b2, -, d2⟩, c2⟩, -, p2⟩, i2⟩ := hf'
  have hpt : Continuous pt := OnePoint.continuous_coe
  have cl : ∀ {z}, z ∈ closure H → pt z ∈ closure half := fun hz => N47_2FinLaw.pt_cl hz
  -- the image lies in the image of the second chart
  have hin : ∀ z ∈ Ann r, f (pt z) ∈ f' '' closure half := fun z hz => by
    rcases (clH.1 hz.1).eq_or_lt with h0 | h0
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0.symm)
      have hz' : r < |z.re| := by have := hz.2; rwa [e, Complex.norm_real, Real.norm_eq_abs] at this
      have hne : z.re ≠ 0 := fun h1 => by rw [h1, abs_zero] at hz'; exact absurd hz' (not_lt.2 hr.le)
      obtain ⟨s, hs⟩ : ∃ s : Side, z.re ∈ s.ray := N9_3Fin.sign_pos_or hne
      obtain ⟨_, ⟨y, hy, rfl⟩, e'⟩ := edge s _ hs hz'
      rw [e]; exact ⟨realPt y, N47_2Fin.real_cl y, e'⟩
    · obtain ⟨y, hy, e⟩ := b2.surjOn (big z h0 hz.2)
      exact ⟨y, subset_closure hy, e⟩
  have spec : ∀ z ∈ Ann r, InverseOn f' (closure half) (f (pt z)) ∈ closure half ∧ f' (InverseOn f' (closure half) (f (pt z))) = f (pt z) :=
    fun z hz => N14_1.inverseOn_spec (hin z hz)
  have hne : ∀ z ∈ Ann r, InverseOn f' (closure half) (f (pt z)) ≠ pole := fun z hz e => by
    have h1 := (spec z hz).2
    rw [e, p2, ← p1] at h1
    exact OnePoint.coe_ne_infty _ (i1 (cl hz.1) N17_2Chart.pole_mem h1.symm)
  have hpc : ∀ z ∈ Ann r, pt (chg f f' z) = InverseOn f' (closure half) (f (pt z)) := fun z hz => N17_2Chart.pt_value (hne z hz)
  have hfac : ∀ z ∈ Ann r, f (pt z) = f' (pt (chg f f' z)) := fun z hz => by rw [hpc z hz, (spec z hz).2]
  have hcl : ∀ z ∈ Ann r, chg f f' z ∈ closure H := fun z hz => N47_2FinLaw.cl_of_pt (by rw [hpc z hz]; exact (spec z hz).1)
  have inv_eq : ∀ {z}, z ∈ Ann r → ∀ {y}, y ∈ closure H → f (pt z) = f' (pt y) → chg f f' z = y := fun {z} hz {y} hy e =>
    OnePoint.coe_injective (i2 (cl (hcl z hz)) (cl hy) ((hfac z hz).symm.trans e))
  have up : ∀ z ∈ H, r < ‖z‖ → chg f f' z ∈ H := fun z hz hz' => by
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := b2.surjOn (big z hz hz')
    rw [inv_eq ⟨subset_closure hz, hz'⟩ (subset_closure hy) e.symm]; exact hy
  have ray : ∀ s : Side, ∀ x ∈ s.ray, r < |x| → ∃ y ∈ s.ray, chg f f' x = ((y : ℝ) : ℂ) := fun s x hx hx' => by
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := edge s x hx hx'
    exact ⟨y, hy, inv_eq ⟨N47_2FinLaw.real_cl x, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩ (N47_2FinLaw.real_cl y) e.symm⟩
  have ray0 : ∀ x : ℝ, r < |x| → ∃ s : Side, x ∈ s.ray := fun x hx' =>
    N9_3Fin.sign_pos_or fun h1 => by rw [h1, abs_zero] at hx'; exact absurd hx' (not_lt.2 hr.le)
  have hinvc : ContinuousOn (InverseOn f' (closure half)) (f' '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact c2 i2
  have hcomp : ContinuousOn (fun z => f (pt z)) (closure H) := c1.comp hpt.continuousOn fun z hz => cl hz
  have cont : ContinuousOn (chg f f') (Ann r) := fun z hz =>
    ((N4_5.continuousAt_value (hne z hz)).comp_continuousWithinAt (f := fun z => InverseOn f' (closure half) (f (pt z)))
      ((hinvc.comp (hcomp.mono fun z hz => hz.1) hin) z hz))
  refine ⟨⟨hr, up, fun x hx => ?_, fun z hz h0 => ?_, cont, ?_, fun z hz w hw e => ?_, ?_⟩, hfac, fun s x hx hx' => ?_⟩
  · obtain ⟨s, hs⟩ := ray0 x hx
    obtain ⟨y, -, e⟩ := ray s x hs hx
    rw [e]; exact Complex.ofReal_im y
  · rcases (clH.1 hz.1).eq_or_lt with h1 | h1
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1.symm)
      have hz' : r < |z.re| := by have := hz.2; rwa [e, Complex.norm_real, Real.norm_eq_abs] at this
      obtain ⟨s, hs⟩ := ray0 _ hz'
      obtain ⟨y, hy, e'⟩ := ray s _ hs hz'
      rw [e, e'] at h0
      have h2 : y = 0 := by exact_mod_cast h0
      rw [h2] at hy
      have h3 : 0 < s.sign * (0 : ℝ) := hy
      rw [mul_zero] at h3; exact lt_irrefl _ h3
    · have h2 := up z h1 hz.2
      rw [h0] at h2; exact lt_irrefl (0 : ℝ) h2
  · rintro z ⟨hz, hz'⟩
    have hO : IsOpen (H ∩ {z : ℂ | r < ‖z‖}) := QuantumZipper.isOpen_H.inter (isOpen_lt continuous_const continuous_norm)
    have hA : ∀ {w}, w ∈ H ∩ {z : ℂ | r < ‖z‖} → w ∈ Ann r := fun hw => ⟨subset_closure hw.1, hw.2⟩
    have finf : ∀ w ∈ H, f (pt w) ≠ pole := fun w hw e => hU (e ▸ b1.mapsTo ⟨w, hw, rfl⟩)
    have finf' : ∀ w ∈ H, f' (pt w) ≠ pole := fun w hw e => hU' (e ▸ b2.mapsTo ⟨w, hw, rfl⟩)
    have hd : DifferentiableAt ℂ (localCoord f) z := d1 z ⟨z, hz, rfl⟩ (finf z hz)
    have hd' : DifferentiableOn ℂ (localCoord f') H := fun w hw => (d2 w ⟨w, hw, rfl⟩ (finf' w hw)).differentiableWithinAt
    have hi' : InjOn (localCoord f') H := fun v hv w hw e => by
      have h1 : f' (pt v) = f' (pt w) := by
        rw [← N17_2Chart.pt_value (finf' v hv), ← N17_2Chart.pt_value (finf' w hw)]; exact congrArg pt e
      exact OnePoint.coe_injective (i2 (cl (subset_closure hv)) (cl (subset_closure hw)) h1)
    have hy := up z hz hz'
    have hne' := QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hd' hi' hy
    have hder := (hd'.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hy)).hasDerivAt
    -- the inverse of the second chart in the plane
    let g : ℂ → ℂ := fun w => value (InverseOn f' (closure half) (pt w))
    have hval : pt (localCoord f z) = f (pt z) := N17_2Chart.pt_value (finf z hz)
    have hg0 : g (localCoord f z) = chg f f' z := by show value (InverseOn f' _ (pt (localCoord f z))) = _; rw [hval]; rfl
    have hUo : IsOpen U' := hs'.1.1.1.2.1.1
    have hmem : pt (localCoord f z) ∈ U' := by rw [hval]; exact big z hz hz'
    have hU'cl : U' ⊆ f' '' closure half := fun y hy => by
      obtain ⟨x, hx, e⟩ := b2.surjOn hy; exact ⟨x, subset_closure hx, e⟩
    have hgc : ContinuousAt g (localCoord f z) := by
      have h1 : ContinuousAt (InverseOn f' (closure half)) (pt (localCoord f z)) := (hinvc.mono hU'cl).continuousAt (hUo.mem_nhds hmem)
      refine ContinuousAt.comp (f := fun w => InverseOn f' (closure half) (pt w)) (N4_5.continuousAt_value ?_) (ContinuousAt.comp (f := pt) h1 hpt.continuousAt)
      show InverseOn f' (closure half) (pt (localCoord f z)) ≠ pole
      rw [hval]; exact hne z (hA ⟨hz, hz'⟩)
    have hloc : ∀ᶠ w in 𝓝 (localCoord f z), localCoord f' (g w) = w := by
      filter_upwards [hpt.continuousAt.preimage_mem_nhds (hUo.mem_nhds hmem)] with w hw
      obtain ⟨s1, s2⟩ := N14_1.inverseOn_spec (hU'cl hw)
      have h1 : InverseOn f' (closure half) (pt w) ∈ half := by
        obtain ⟨x, hx, e⟩ := b2.surjOn hw
        rwa [← i2 (subset_closure hx) s1 (e.trans s2.symm)]
      have h2 : pt (g w) = InverseOn f' (closure half) (pt w) := N17_2Chart.pt_value fun e => N17_2Comp.pole_not_mem_half (e ▸ h1)
      show value (f' (pt (g w))) = w
      rw [h2, s2]; rfl
    have hgd : DifferentiableAt ℂ g (localCoord f z) := by
      rw [← hg0] at hder hne'
      exact (HasDerivAt.of_local_left_inverse hgc hder hne' hloc).differentiableAt
    have h3 : DifferentiableAt ℂ (g ∘ localCoord f) z := hgd.comp z hd
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO.mem_nhds ⟨hz, hz'⟩] with w hw
    show chg f f' w = value (InverseOn f' _ (pt (localCoord f w)))
    rw [show pt (localCoord f w) = f (pt w) from N17_2Chart.pt_value (finf w hw.1)]; rfl
  · have h1 : f (pt z) = f (pt w) := by
      rw [hfac z ⟨subset_closure hz.1, hz.2⟩, hfac w ⟨subset_closure hw.1, hw.2⟩, e]
    exact OnePoint.coe_injective (i1 (cl (subset_closure hz.1)) (cl (subset_closure hw.1)) h1)
  · have hev : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 (closure H), z ∈ Ann r := by
      have h1 : ∀ᶠ z in cocompact ℂ, r < ‖z‖ := tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop r)
      filter_upwards [h1.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)] with z hz hz' using ⟨hz', hz⟩
    refine value_far ?_ (hev.mono fun z hz => hne z hz)
    have h1 : Tendsto (fun z : ℂ => f (pt z)) (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝[f' '' closure half] b) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun z hz => hin z hz⟩
      have h2 : Tendsto pt (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty.mono_left inf_le_left
        · filter_upwards [mem_inf_of_right (mem_principal_self (closure H))] with z hz using cl hz
      have h3 := (c1 pole N17_2Chart.pole_mem).tendsto.comp h2
      rwa [p1] at h3
    have h4 := (hinvc b ⟨pole, N17_2Chart.pole_mem, p2⟩).tendsto.comp h1
    have h5 : InverseOn f' (closure half) b = pole := by
      obtain ⟨s1, s2⟩ := N14_1.inverseOn_spec (f := f') (K := closure half) (y := b) ⟨pole, N17_2Chart.pole_mem, p2⟩
      exact i2 s1 N17_2Chart.pole_mem (s2.trans p2.symm)
    rwa [h5] at h4
  · obtain ⟨y, hy, e⟩ := ray s x hx hx'
    rw [e, Complex.ofReal_re]; exact hy

end IGBlueprint.Lib.N47_4Fin
