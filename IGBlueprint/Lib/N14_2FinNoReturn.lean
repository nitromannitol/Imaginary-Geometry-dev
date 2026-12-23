import IGBlueprint.Lib.N14_2FinReturn

/-! The deterministic exclusion of a return to the start, for a curve read in a chart of a
complementary component of a second curve. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.SphereTopology

local notation "I'" => unitInterval

/-- **No return to the start.** -/
theorem no_return {A C γ : Curve} {U : Region} {f : SphereMap} (hU : IsComp C.traceᶜ U)
    (hf : ChordChart f U (pt 0) pole) (hs : γ.Simple) (hγ : halfChord γ) (hA : A = γ.map f)
    (hC0 : pt 0 ∈ C.trace) (hCp : pole ∈ C.trace) (hAp : pole ∉ A.openTrace)
    (hfar : ∀ p : ℂ, pt p ∈ C.trace → ∀ ε > 0, ∃ p' : ℂ, pt p' ∈ C.trace ∧ ‖p' - p‖ < ε ∧
      Far A p') : pt 0 ∉ A.openTrace := by
  rintro ⟨s0, hs0, h0⟩
  have h0p : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty _
  have hUC : U ⊆ C.traceᶜ := isComp_subset hU
  have hUp : pole ∉ U := fun h => hUC h hCp
  have hbij := hf.1.1.2.2.1
  have hfc := hf.1.2
  obtain ⟨φ, hmono, hφ0, hφ1, hsurj, hφ⟩ := map_time hγ.2.2 hfc
    (by rw [hγ.1, hγ.2.1, hf.2.1, hf.2.2]; exact h0p)
  rw [← hA] at hφ
  have hA0 : A.run 0 = pt 0 := by
    have h := hφ 0
    rw [hφ0] at h
    have h' : γ.run ((0 : I') : ℝ) = pt 0 := hγ.1
    rw [h', hf.2.1] at h
    exact h
  obtain ⟨τ, hτ⟩ := hsurj ⟨s0, hs0.1.le, hs0.2.le⟩
  have hτs : ((φ τ : I') : ℝ) = s0 := congrArg Subtype.val hτ
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    rw [hφ0] at hτs
    exact hs0.1.ne hτs
  have hzero : f (γ.run τ) = pt 0 := by rw [← hφ, hτs]; exact h0
  have hfin (t : I') (ht : t ≤ τ) : f (γ.run t) ≠ pole := by
    intro h
    rw [← hφ] at h
    have hle : ((φ t : I') : ℝ) ≤ s0 := hτs ▸ hmono ht
    have hne : ((φ t : I') : ℝ) ≠ 0 := fun h' => by
      rw [h', hA0] at h
      exact h0p h
    exact hAp ⟨φ t, ⟨lt_of_le_of_ne (φ t).2.1 hne.symm, hle.trans_lt hs0.2⟩, h⟩
  have hγp (t : I') (ht : t ≤ τ) : γ.run t ≠ pole := fun h => hfin t ht (by rw [h, hf.2.2])
  -- the planar map
  let F := localCoord f
  let K : Set ℂ := {z | z ∈ QuantumZipper.Hbar ∧ f (pt z) ≠ pole}
  let T : Set ℂ := pt ⁻¹' C.trace
  have hptF (z : ℂ) (hz : f (pt z) ≠ pole) : pt (F z) = f (pt z) := pt_value_eq hz
  have hfinH (z : ℂ) (hz : z ∈ H) : f (pt z) ≠ pole := fun h =>
    hUp (h ▸ hbij.mapsTo (mem_half_iff.2 hz))
  have hHK : H ⊆ K := fun z hz => ⟨le_of_lt (show (0 : ℝ) < z.im from hz), hfinH z hz⟩
  have hF : DifferentiableOn ℂ F H := fun z hz =>
    (hf.1.1.2.2.2.2 z (mem_half_iff.2 hz) (hfinH z hz)).differentiableWithinAt
  have hi : InjOn F H := fun z hz w hw h => by
    have h' : f (pt z) = f (pt w) := by
      rw [← hptF z (hfinH z hz), ← hptF w (hfinH w hw)]
      exact congrArg pt h
    exact OnePoint.coe_injective (hbij.injOn (mem_half_iff.2 hz) (mem_half_iff.2 hw) h')
  have hFc : ContinuousOn F K := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z : ℂ => f (pt z)) K z :=
      ContinuousWithinAt.comp (t := closure half) (f := pt) (hfc (pt z) (N1_1.pt_mem_cl hz.1))
        OnePoint.continuous_coe.continuousWithinAt fun w hw => N1_1.pt_mem_cl hw.1
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => f (pt z))
      (N4_5.continuousAt_value hz.2) h1
  have hTU (z : ℂ) (hz : z ∈ H) : F z ∉ T := fun h => by
    have h' : pt (F z) ∈ C.trace := h
    rw [hptF z (hfinH z hz)] at h'
    exact hUC (hbij.mapsTo (mem_half_iff.2 hz)) h'
  have hbd (x : ℝ) (hx : (x : ℂ) ∈ K) : F x ∈ T := by
    show pt (F x) ∈ C.trace
    rw [hptF _ hx.2]
    have hcl : f (pt (x : ℂ)) ∈ closure U := by
      have h := hfc.image_closure (mem_image_of_mem f (N1_1.pt_mem_cl hx.1))
      rwa [hbij.image_eq] at h
    have hUo : IsOpen U := hf.1.1.2.1.1
    refine frontier_subset_of_isComp_compl (N37_3.isCompact_trace C).isClosed hU ?_
    rw [hUo.frontier_eq]
    exact ⟨hcl, boundary_notMem hUp hf.1 hx.2⟩
  have hKo (b : ℝ) (hb : (b : ℂ) ∈ K) : ∃ ε > 0, ∀ x : ℝ, |x - b| < ε → (x : ℂ) ∈ K := by
    have h1 : Continuous fun x : ℝ => f (pt (x : ℂ)) :=
      hfc.comp_continuous (OnePoint.continuous_coe.comp continuous_ofReal)
        fun x => N1_1.pt_mem_cl (by simp)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      ((h1.tendsto b).eventually (isOpen_ne.mem_nhds hb.2))
    exact ⟨ε, hε, fun x hx => ⟨show (0 : ℝ) ≤ (x : ℂ).im by simp, h (by rwa [Real.dist_eq])⟩⟩
  -- the crossing path
  let c : ℝ → ℂ := fun t => value (γ.run (τ * t))
  have htt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ t' : I', (t' : ℝ) = τ * t ∧ t' ≤ τ :=
    ⟨⟨τ * t, mul_nonneg τ.2.1 ht.1, (mul_le_of_le_one_right τ.2.1 ht.2).trans τ.2.2⟩, rfl,
      show (τ : ℝ) * t ≤ τ from mul_le_of_le_one_right τ.2.1 ht.2⟩
  have hcp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : pt (c t) = γ.run (τ * t) := by
    obtain ⟨t', h1, h2⟩ := htt t ht
    exact pt_value_eq (h1 ▸ hγp t' h2)
  have hcc : ContinuousOn c (Icc 0 1) := by
    intro t ht
    obtain ⟨t', h1, h2⟩ := htt t ht
    have h3 : ContinuousWithinAt (fun t : ℝ => γ.run (τ * t)) (Icc 0 1) t :=
      ((N17_2Window.continuous_run γ).comp (continuous_const.mul continuous_id)).continuousWithinAt
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun t : ℝ => γ.run (τ * t))
      (N4_5.continuousAt_value (h1 ▸ hγp t' h2)) h3
  have hcK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ K := by
    obtain ⟨t', h1, h2⟩ := htt t ht
    refine ⟨N1_1.mem_closure_half ?_, ?_⟩
    · rw [hcp t ht, ← h1]
      exact hγ.2.2 ⟨t', t'.2, rfl⟩
    · rw [hcp t ht, ← h1]
      exact hfin t' h2
  have hcA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : pt (F (c t)) ∈ A.trace := by
    obtain ⟨t', h1, h2⟩ := htt t ht
    rw [hptF _ (hcK t ht).2, hcp t ht, ← h1, ← hφ]
    exact ⟨φ t', (φ t').2, rfl⟩
  have hc0 : c 0 = 0 := by
    have h : pt (c 0) = pt 0 := by
      rw [hcp 0 mem0, mul_zero]; exact hγ.1
    exact OnePoint.coe_injective h
  have hc1 : pt (c 1) = γ.run τ := by rw [hcp 1 mem1, mul_one]
  have hF0 : F 0 = 0 := by
    show value (f (pt 0)) = 0
    rw [hf.2.1]; rfl
  have hF1 : F (c 1) = 0 := by
    show value (f (pt (c 1))) = 0
    rw [hc1, hzero]; rfl
  -- the crossing ends at a nonzero real point
  have hreal : (c 1).im = 0 := by
    by_contra h
    have h1 : c 1 ∈ H := lt_of_le_of_ne (hcK 1 mem1).1 (Ne.symm h)
    exact hTU _ h1 (by rw [hF1]; exact hC0)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, c 1 = x := ⟨(c 1).re, Complex.ext (by simp) (by simp [hreal])⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h1 : γ.run τ = γ.run ((0 : I') : ℝ) := by
      rw [← hc1, hx]; exact hγ.1.symm
    exact hτ0 (Subtype.ext (hs τ.2 (0 : I').2 h1))
  have hFx : F x = 0 := hx ▸ hF1
  have h0K : ((0 : ℝ) : ℂ) ∈ K := by
    have := hcK 0 mem0
    rwa [hc0, ← ofReal_zero] at this
  have hxK : (x : ℂ) ∈ K := hx ▸ hcK 1 mem1
  have hF0' : F ((0 : ℝ) : ℂ) = 0 := by rw [ofReal_zero]; exact hF0
  have hfar' (c' : ℝ → ℂ) (h1 : ContinuousOn c' (Icc 0 1))
      (h2 : ∀ t ∈ Icc (0 : ℝ) 1, c' t ∈ K) (h3 : F (c' 0) = F (c' 1))
      (h4 : ∀ t ∈ Icc (0 : ℝ) 1, pt (F (c' t)) ∈ A.trace) :
      ∀ p ∈ T, ∀ ε > 0, ∃ p' ∈ T, ‖p' - p‖ < ε ∧
        (∀ t ∈ Icc (0 : ℝ) 1, F (c' t) ≠ p') ∧ Flat fun t => F (c' t) - p' := by
    intro p hp ε hε
    obtain ⟨p', h5, h6, h7⟩ := hfar p hp ε hε
    exact ⟨p', h5, h6, far_flat h7 (c := fun t => F (c' t)) (hFc.comp h1 h2) h3 h4⟩
  rcases hx0.lt_or_gt with hneg | hpos
  · have hrev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    have hcc' : ContinuousOn (fun t => c (1 - t)) (Icc 0 1) :=
      hcc.comp (continuous_const.sub continuous_id).continuousOn hrev
    refine no_loop hF hi hHK (fun z hz => hz.1) hFc hneg hFx hF0' hxK (hKo 0 h0K)
      (c := fun t => c (1 - t)) hcc' (by simpa using hx) (by simpa using hc0)
      (fun t ht => hcK _ (hrev t ht)) hC0 hTU hbd
      (hfar' _ hcc' (fun t ht => hcK _ (hrev t ht)) ?_ fun t ht => hcA _ (hrev t ht))
    simp only [sub_zero, sub_self, hF1, hc0, hF0]
  · exact no_loop hF hi hHK (fun z hz => hz.1) hFc hpos hF0' hFx h0K (hKo x hxK)
      hcc (by simpa using hc0) hx hcK hC0 hTU hbd
      (hfar' _ hcc hcK (by rw [hc0, hF0, hF1]) hcA)

end IGBlueprint.Lib.N14_2Fin
