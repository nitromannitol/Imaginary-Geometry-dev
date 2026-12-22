import IGBlueprint.Lib.N25_6EmbeddedSlitTube

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA N5_4
open InteractingSLE.Foundations.ThetaCurve

/-- An actual simple crossing of the slit domain, with its two endpoint
limits in one finite half-plane coordinate, gives the exact crosscut
for the buffered Jordan-disk construction. -/
theorem finite_crosscut {U : Set ℂ} {γ w : ℝ→ℂ} {f P : ℂ→ℂ}
    {a b : ℝ} (hab : a≠b)
    (hγ : InjOn γ (Icc 0 1)) (hγU : MapsTo γ (Ioo 0 1) U)
    (hγc : ContinuousOn γ (Icc 0 1))
    (hP : SupercriticalConformalCovariance.IsConformalBijection P U H)
    (hPleft : ∀ z∈U,f (P z)=z)
    (hw : ∀ t∈Ioo 0 1,w t=P (γ t))
    (hw₀ : w 0=(a:ℂ)) (hw₁ : w 1=(b:ℂ))
    (hT₀ : Tendsto (P∘γ) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (a:ℂ)))
    (hT₁ : Tendsto (P∘γ) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (b:ℂ))) :
    IsArcFrom w (a:ℂ) (b:ℂ)∧arcInt w⊆H∧f '' arcInt w=γ '' Ioo (0:ℝ) 1 := by
  have hwInt : EqOn w (P∘γ) (Ioo 0 1) := hw
  have hwo : ContinuousOn w (Ioo 0 1) :=
    (hP.1.continuousOn.comp (hγc.mono Ioo_subset_Icc_self) hγU).congr hwInt
  have hT₀' : Tendsto w (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (w 0)) := by
    rw [hw₀]
    exact hT₀.congr' (eventually_nhdsWithin_of_forall (s:=Ioo (0:ℝ) 1) (a:=0) fun x hx=>(hwInt hx).symm)
  have hT₁' : Tendsto w (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (w 1)) := by
    rw [hw₁]
    exact hT₁.congr' (eventually_nhdsWithin_of_forall (s:=Ioo (0:ℝ) 1) (a:=1) fun x hx=>(hwInt hx).symm)
  have hwc : ContinuousOn w (Icc 0 1) := by
    intro t ht
    by_cases h₀ : t=0
    · subst t
      have hf : 𝓝[Icc (0:ℝ) 1] 0≤𝓝[Ioo (0:ℝ) 1∪{0}] 0 := by
        apply le_inf nhdsWithin_le_nhds
        apply le_principal_iff.2
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
          with x hx hx'
        rcases eq_or_lt_of_le hx.1 with h|h
        · exact Or.inr (by simpa using h.symm)
        · exact Or.inl ⟨h,hx'⟩
      apply Tendsto.mono_left _ hf
      rw [nhdsWithin_union]
      exact tendsto_sup.2 ⟨hT₀',by rw [nhdsWithin_singleton];exact tendsto_pure_nhds _ _⟩
    by_cases h₁ : t=1
    · subst t
      have hf : 𝓝[Icc (0:ℝ) 1] 1≤𝓝[Ioo (0:ℝ) 1∪{1}] 1 := by
        apply le_inf nhdsWithin_le_nhds
        apply le_principal_iff.2
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
          with x hx hx'
        rcases eq_or_lt_of_le hx.2 with h|h
        · exact Or.inr (by simpa using h)
        · exact Or.inl ⟨hx',h⟩
      apply Tendsto.mono_left _ hf
      rw [nhdsWithin_union]
      exact tendsto_sup.2 ⟨hT₁',by rw [nhdsWithin_singleton];exact tendsto_pure_nhds _ _⟩
    have ht' : t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩
    exact (hwo.continuousAt (isOpen_Ioo.mem_nhds ht')).continuousWithinAt
  have hwH : ∀ t∈Ioo 0 1,w t∈H := by
    intro t ht;rw [hw t ht];exact hP.2.mapsTo (hγU ht)
  have hcases (t : ℝ) (ht : t∈Icc 0 1) : t=0∨t=1∨t∈Ioo 0 1 := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le ht.2 with h'|h'
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr ⟨h,h'⟩)
  have hwi : InjOn w (Icc 0 1) := by
    intro t ht u hu he
    rcases hcases t ht with rfl|rfl|ht' <;> rcases hcases u hu with rfl|rfl|hu'
    · rfl
    · exact (hab (Complex.ofReal_injective (by simpa [hw₀,hw₁] using he))).elim
    · have h:=hwH u hu';rw [←he,hw₀] at h;exact absurd (show (0:ℝ)<((a:ℝ):ℂ).im from h) (by simp)
    · exact (hab (Complex.ofReal_injective (by simpa [hw₀,hw₁] using he.symm))).elim
    · rfl
    · have h:=hwH u hu';rw [←he,hw₁] at h;exact absurd (show (0:ℝ)<((b:ℝ):ℂ).im from h) (by simp)
    · have h:=hwH t ht';rw [he,hw₀] at h;exact absurd (show (0:ℝ)<((a:ℝ):ℂ).im from h) (by simp)
    · have h:=hwH t ht';rw [he,hw₁] at h;exact absurd (show (0:ℝ)<((b:ℝ):ℂ).im from h) (by simp)
    · rw [hw t ht',hw u hu'] at he
      exact hγ ht hu (hP.2.injOn (hγU ht') (hγU hu') he)
  refine ⟨⟨hwc,hwi,hw₀,hw₁⟩,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩;exact hwH t ht
  · rw [show arcInt w=w '' Ioo (0:ℝ) 1 from rfl,image_image]
    exact (show EqOn (f∘w) γ (Ioo (0:ℝ) 1) from fun t ht=>by
      change f (w t)=γ t;rw [hw t ht,hPleft _ (hγU ht)]).image_eq

end IGBlueprint.Lib.N25_6
