import QuantumZipper.Proofs.Complex.CaraBdryFold
import QuantumZipper.Proofs.Complex.UniformizerBdry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N23_1
open QuantumZipper (H Hbar)
open QuantumZipper.CA

/-- The Cayley compactification of a closed subset of the closed
half-plane is closed after adjoining its possible limit at infinity. -/
theorem isClosed_cayley_compactification {E : Set ℂ} (hE : IsClosed E) (hEH : E ⊆ Hbar) :
    IsClosed (insert 1 (cayley '' E)) := by
  rw [←isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro w hw
  have hw1 : w ≠ 1 := fun he => hw (he ▸ mem_insert _ _)
  have hwi : cayleyInv w ∉ E := fun he => hw (mem_insert_of_mem _ ⟨_,he,cayley_cayleyInv hw1⟩)
  have hc : ContinuousAt cayleyInv w := continuousOn_cayleyInv.continuousAt (isOpen_ne.mem_nhds hw1)
  filter_upwards [isOpen_ne.mem_nhds hw1,(hc.tendsto.eventually (hE.isOpen_compl.mem_nhds hwi))] with z hz hzE
  intro h
  rcases h with h | ⟨v,hv,rfl⟩
  · exact hz h
  · apply hzE
    rwa [cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (hEH hv))]

/-- The fold theorem for a closed half-plane chart with its point at
infinity. If a preconnected deleted portion meets the finite interval
inside a fold, it is bounded and misses the remaining real accesses. -/
theorem cover_fold {F : ℂ → ℂ} {U E : Set ℂ}
    (hc : ContinuousOn F Hbar) (hd : DifferentiableOn ℂ F H) (hb : BijOn F H U)
    (hmap : MapsTo F Hbar Hbar) (hUo : IsOpen U) (hUH : U ⊆ H)
    (hE : IsClosed E) (hEH : E ⊆ Hbar) (hfr : frontier U ⊆ E) (hED : E ⊆ Uᶜ)
    (hInf : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ))
    {x y : ℝ} (hxy : x < y) {q : ℂ} (hx : F x = q) (hy : F y = q)
    {Z : Set ℂ} (hZ : Z ⊆ E \ {q}) (hZc : IsPreconnected Z) :
    (∀ t ∈ Ioo x y, F t ∉ Z) ∨ ((∀ t : ℝ, t ∉ Icc x y → F t ∉ Z) ∧ IsBounded Z) := by
  let G := cayley ∘ F
  let V := cayley '' U
  let A := insert 1 (cayley '' E)
  have hUHb : U ⊆ Hbar := hUH.trans QuantumZipper.H_subset_Hbar
  have hVo : IsOpen V := cayleyOPH.isOpen_image_of_subset_source hUo
    (fun z hz => ne_neg_I_iff.2 (add_I_ne_zero_of_im_nonneg (hUHb hz)))
  have hleft : LeftInvOn cayleyInv cayley U := fun z hz =>
    cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (hUHb hz))
  have hVb : V ⊆ ball (0 : ℂ) 1 := by rintro _ ⟨z,hz,rfl⟩; exact cayley_mem_ball (hUH hz)
  have hAclosed : IsClosed A := isClosed_cayley_compactification hE hEH
  have hAb : A ⊆ closedBall (0 : ℂ) 1 := by
    rintro z (rfl | ⟨v,hv,rfl⟩)
    · exact mem_closedBall_zero_iff.2 (by simp)
    · exact cayley_mem_closedBall (hEH hv)
  have hAV : A ⊆ Vᶜ := by
    rintro w (rfl | ⟨v,hv,rfl⟩) hw
    · have hh := mem_ball_zero_iff.1 (hVb hw)
      simpa using hh
    · obtain ⟨u,hu,he⟩ := hw
      have he' := congrArg cayleyInv he
      rw [hleft hu,cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (hEH hv))] at he'
      exact hED hv (he' ▸ hu)
  have hf : frontier V ⊆ A := by
    rw [hVo.frontier_eq]
    intro w hw
    by_cases hw1 : w = 1
    · exact hw1 ▸ mem_insert _ _
    have hwi : cayleyInv w ∈ closure U := by
      have hh := mem_closure_image (continuousOn_cayleyInv.continuousAt (isOpen_ne.mem_nhds hw1)) hw.1
      rwa [hleft.image_image] at hh
    have hwiU : cayleyInv w ∉ U := fun h => hw.2 ⟨_,h,cayley_cayleyInv hw1⟩
    have hwif : cayleyInv w ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨hwi,hwiU⟩
    exact mem_insert_of_mem _ ⟨_,hfr hwif,cayley_cayleyInv hw1⟩
  have hcar : Car.CarHyp G V A 1 := by
    exact ⟨(differentiableOn_cayley_Hbar.mono hUHb).comp hd hb.mapsTo,
      ((Uniformizer.cayley_injOn_Hbar.mono hUHb).bijOn_image).comp hb,hVo,hVb,hAclosed,hf,hAV,hAb⟩
  have hGc : ContinuousOn G Hbar := (continuousOn_cayley.mono (fun z hz =>
    ne_neg_I_iff.2 (add_I_ne_zero_of_im_nonneg hz))).comp hc hmap
  have hGi : Tendsto G (cobounded ℂ ⊓ 𝓟 H) (𝓝 1) := tendsto_cayley_cobounded.comp hInf
  have hqH : q ∈ Hbar := hx ▸ hmap (show 0 ≤ (x : ℂ).im by simp)
  have hq1 : cayley q ≠ 1 := cayley_ne_one (add_I_ne_zero_of_im_nonneg hqH)
  let C := cayley '' Z ∪ {w : ℂ | w = 1 ∧ ¬ IsBounded Z}
  have hCsub : C ⊆ A \ {cayley q} := by
    rintro w (⟨z,hz,rfl⟩ | ⟨rfl,-⟩)
    · refine ⟨mem_insert_of_mem _ ⟨z,(hZ hz).1,rfl⟩,?_⟩
      intro he
      have hh := congrArg cayleyInv he
      rw [cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (hEH (hZ hz).1)),
        cayleyInv_cayley (add_I_ne_zero_of_im_nonneg hqH)] at hh
      exact (hZ hz).2 hh
    · exact ⟨mem_insert _ _,Ne.symm hq1⟩
  have hZpc : IsPreconnected (cayley '' Z) := hZc.image _
    (continuousOn_cayley.mono (fun z hz => ne_neg_I_iff.2 (add_I_ne_zero_of_im_nonneg (hEH (hZ hz).1))))
  have hCpc : IsPreconnected C := by
    by_cases hZb : IsBounded Z
    · have he : C = cayley '' Z := by ext w; simp [C,hZb]
      rwa [he]
    · haveI hZbot : (cobounded ℂ ⊓ 𝓟 Z).NeBot := by
        refine inf_principal_neBot_iff.2 fun S hS => ?_
        by_contra! hn
        have hsub : Z ⊆ Sᶜ := fun z hz hzS => by
          have hh : z ∈ S ∩ Z := ⟨hzS,hz⟩
          rwa [hn] at hh
        exact hZb ((isBounded_compl_iff.2 hS).subset hsub)
      have h1cl : (1 : ℂ) ∈ closure (cayley '' Z) :=
        mem_closure_of_tendsto (tendsto_cayley_cobounded.mono_left inf_le_left)
          (eventually_inf_principal.2 (Eventually.of_forall fun z hz => mem_image_of_mem cayley hz))
      exact hZpc.subset_closure (fun w hw => Or.inl hw) (fun w hw => by
        rcases hw with hw | ⟨rfl,-⟩
        · exact subset_closure hw
        · exact h1cl)
  have hGx : G x = cayley q := by change cayley (F x) = _; rw [hx]
  have hGy : G y = cayley q := by change cayley (F y) = _; rw [hy]
  obtain havoid | ⟨hout,hbad⟩ := Car.fold hcar (fun _ _ => rfl) hGc hGi hxy hGx hGy hCsub hCpc
  · exact Or.inl fun t ht htz => havoid t ht (Or.inl (mem_image_of_mem cayley htz))
  · refine Or.inr ⟨fun t ht htz => hout t ht (Or.inl (mem_image_of_mem cayley htz)),?_⟩
    by_contra hb
    exact hbad (Or.inr ⟨rfl,hb⟩)

/-- Bounded displacement of the lift implies the actual properness
at infinity needed by the half-plane fold theorem. -/
theorem cover_tendsto_infty_of_near {F : ℂ → ℂ} {C : ℝ}
    (hnear : ∀ z ∈ H, ‖F z-z‖ ≤ C) : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.1
  apply Filter.tendsto_atTop.2
  intro b
  rw [eventually_inf_principal,Filter.hasBasis_cobounded_norm.eventually_iff]
  refine ⟨b+C,trivial,fun z hz hzH => ?_⟩
  have hh := norm_sub_norm_le z (F z)
  rw [norm_sub_rev] at hh
  change b+C ≤ ‖z‖ at hz
  linarith [hnear z hzH]


end IGBlueprint.Lib.N23_1
