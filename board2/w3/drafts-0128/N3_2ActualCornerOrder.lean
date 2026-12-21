import IGBlueprint.Lib.N3_2ActualSeparatorGap
import InteractingSLE.Spec.ZhanGT4.DualSeedBoundAnalytic

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The real reflected map preserves the order on the full protected
seed interval, including its possibly coincident initial endpoints. -/
theorem own_interval_strictMono {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {T t r : ℝ} (h : OwnData W K φ T a U) (ht : t∈Icc 0 T)
    (hr : 0<r) {I : Set ℝ} (hI : Convex ℝ I)
    (hclear : ∀ z∈I,Disjoint (ball (z:ℂ) r) ((fun v=>fwdMap W t v+W t) '' K)) :
    StrictMonoOn (fun z : ℝ=>(ownExt W U a φ t z).re) I := by
  have hd (z : ℝ) (hz : z∈I) : DifferentiableAt ℂ (ownExt W U a φ t) z :=
    (h.ownExt_props ht (hclear z hz)).1.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  apply strictMonoOn_of_deriv_pos hI
    (fun z hz=>(hd z hz).hasDerivAt.real_of_complex.continuousAt.continuousWithinAt)
  intro z hz
  rw [(hd z (interior_subset hz)).hasDerivAt.real_of_complex.deriv]
  exact (h.deriv_ownExt_real ht hr (hclear z (interior_subset hz))).2.1

/-- Both transported seed marks remain between the ordered drivers,
and their separation is bounded below uniformly before every
possible pair of explorations inside the protected enclosures. -/
theorem exists_actual_corner_gap {H₁ H₂ : Set ℂ} {δ p q d Tm : ℝ}
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q d) :
    ∃ γ>0,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ},
      OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T →
      IsSeedCoordinate W₁ V₁ S → IsSeedCoordinate W₂ V₂ T →
      (∀ x∈Icc 0 S,W₁ x≤V₁ x) → (∀ y∈Icc 0 T,V₂ y≤W₂ y) →
      ∀ x∈Icc 0 S,∀ y∈Icc 0 T,
        let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let c := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
        c.A≤c.B ∧ γ≤c.C-c.B ∧ c.C≤c.O ∧
          (W₁ x<V₁ x→c.A<c.B) ∧ (V₂ y<W₂ y→c.C<c.O) := by
  have hsep := disjoint_closure_of_le_norm_sub hp.sep_pos hp.sep
  have hHull := hp.hull₁.union_of_disjoint_closure hp.hull₂ hsep
  obtain ⟨r,hr,hcov⟩ := protected_uniform_real_image hHull hp.rad_pos hp.prot
  refine ⟨2*r,by positivity,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ horder₁ horder₂ x hx y hy a U c
  obtain ⟨hs,-⟩ := h.sOwn hy
  obtain ⟨ht,-⟩ := h.tOwn hx
  obtain ⟨r₁,r₂,hr₁,hr₂,hclear₁,hclear₂⟩ := h.both_seed_clearances hV₁ hV₂
  have hmono₁ := own_interval_strictMono hs hx hr₁ (convex_uIcc _ _)
    (fun v hv=>hclear₁ x hx y hy v hv)
  have hmono₂ := own_interval_strictMono ht hy hr₂ (convex_uIcc _ _)
    (fun v hv=>hclear₂ x hx y hy v hv)
  have hswap := h.actual_seed_corner_swap hV₁ hV₂ hx hy
  have hcA : c.A=(ownExt W₁ U a (frzChart W₂ y) x (W₁ x)).re := by simp [c,intermediateCornerAt,frzA]
  have hcB : c.B=(ownExt W₁ U a (frzChart W₂ y) x (V₁ x)).re := rfl
  have hcC := congrArg IntermediateCorner.B hswap
  have hcO := congrArg IntermediateCorner.A hswap
  simp only [IntermediateCorner.swap,intermediateCornerAt,frzA,Function.iterate_zero,id_eq] at hcC hcO
  have hAB : c.A≤c.B := by
    rw [hcA,hcB]
    exact hmono₁.monotoneOn left_mem_uIcc right_mem_uIcc (horder₁ x hx)
  have hAB' : W₁ x<V₁ x→c.A<c.B := by
    intro he;rw [hcA,hcB];exact hmono₁ left_mem_uIcc right_mem_uIcc he
  have hCO : c.C≤c.O := by
    have hle := hmono₂.monotoneOn right_mem_uIcc left_mem_uIcc
      (sub_le_sub_right (horder₂ y hy) (W₂ 0))
    change _≤_ at hle
    rw [hcC,hcO] at hle
    exact sub_le_sub_iff_right.1 hle
  have hCO' : V₂ y<W₂ y→c.C<c.O := by
    intro he
    have hlt := hmono₂ right_mem_uIcc left_mem_uIcc (sub_lt_sub_right he (W₂ 0))
    change _<_ at hlt
    rw [hcC,hcO] at hlt
    exact sub_lt_sub_iff_right.1 hlt
  obtain ⟨hK,hMap⟩ := actual_union_map_out hs hx
  have hKB : fwdHull W₁ x∪fwdHull W₂ y⊆H₁∪H₂ :=
    union_subset_union (((fwdHull_mono).1 hx.2).trans h.K₁) (((fwdHull_mono).1 hy.2).trans h.K₂)
  obtain ⟨G,hGd,-,hGe,hGq,hGreal,hGcov⟩ := hcov hK hKB hMap
  have hsepAll (z : ℝ) (hz : (z:ℂ)∈ball (q:ℂ) d) :
      c.B<(G z).re ∧ (G z).re<c.C :=
    h.real_separator_between_marks hV₁ hV₂ hx hy hGd.continuousOn hGe hz
  have hq := hsepAll q (mem_ball_self hp.rad_pos)
  have hB (z : ℝ) (hz : (z:ℂ)∈ball (q:ℂ) d) : G z≠(c.B:ℂ) := by
    intro he
    have hlt := (hsepAll z hz).1
    rw [he,ofReal_re] at hlt
    exact lt_irrefl _ hlt
  have hC (z : ℝ) (hz : (z:ℂ)∈ball (q:ℂ) d) : G z≠(c.C:ℂ) := by
    intro he
    have hlt := (hsepAll z hz).2
    rw [he,ofReal_re] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hAB,protected_two_bank_gap hr hGq hGcov hGreal ⟨hq.1.le,hq.2.le⟩ hB hC,
    hCO,hAB',hCO'⟩

end IGBlueprint.Lib.N3_2
