import IGBlueprint.Lib.N3_2ActualRawTubeBounds

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- Given positive lower bounds for the own band gap and the frozen
seed gap, all actual driver parameters stay in one compact safe
band across the protected enclosures. -/
theorem exists_protected_column_raw_band {H₁ H₂ : Set ℂ} {δ p q dd Tm g₁ g₂ : ℝ}
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) (hg₁ : 0<g₁) (hg₂ : 0<g₂) :
    ∃ d>0,∃ M : ℝ,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ},
      OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T→
      IsSeedCoordinate W₁ V₁ S→IsSeedCoordinate W₂ V₂ T→
      (∀ x∈Icc 0 S,W₁ x≤V₁ x)→(∀ y∈Icc 0 T,V₂ y≤W₂ y)→
      ∀ x∈Icc 0 S,∀ y∈Ioc 0 T,g₁≤|W₁ x-V₁ x|→g₂≤|W₂ y-V₂ y|→
        let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let Q := originalTargetRead W₁ p
        let J := fun x=>(deriv (fwdMap W₁ x) p).re
        let F (j : ℕ) (t z : ℝ) := (deriv^[j] (ownExt W₁ U a (frzChart W₂ y) t) z).re
        Fin.append (intermediateFixedParameter W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y) x)
          ![F 0 x (W₁ x),F 1 x (W₁ x),W₁ x]∈rawSafeBand d M := by
  obtain ⟨r,hr,hrL⟩ := exists_closedBall_of_isBounded hp.hull₁.2.1
  -- The classical hull-disc bounds control both original coordinates.
  let R₀ := r
  obtain ⟨l,L₀,hl,hL₀,hP⟩ := exists_original_factor_parameters hp.hull₁ hp.sep_pos
    (show 0<2*dd by positivity) (disjoint_ball_of_enclosure_source hp.sep_pos hp.sep hp.src)
    (hp.prot.mono_right subset_union_left) hp.prot_lt.ne' Tm
  obtain ⟨m,M₀,hm,hM₀,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) hp
  obtain ⟨M₁,hM₁,hSize⟩ := exists_actual_corner_size (Tm:=Tm) hp
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) hp
  let μ := min l m
  let M := max (|p|+7*R₀) (max L₀ (max M₀ M₁))
  have hμ : 0<μ := lt_min hl hm
  have hM : 0<M := (by dsimp [R₀];positivity : 0<|p|+7*R₀).trans_le (le_max_left _ _)
  have hL₀M : L₀≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀M : M₀≤M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM₁M : M₁≤M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let d := min g₁ (min μ (min γ (min (μ^2/(2*M)^2)
    (min ((g₁*g₂*μ^2)/(2*M)^2) (γ^2/(2*M)^2)))))
  let M' := max (2*M) (M^2/γ^2)
  have hd : 0<d := by dsimp [d];positivity
  refine ⟨d,hd,M',?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ x hx y hy hgx hgy a U Q J F
  let c := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
  have hK := h.K₁.trans hrL
  have hW0 : |W₁ 0|≤R₀ := by rw [h.zero₁,abs_zero];exact hr.le
  have hWb : |W₁ x|≤M :=
    (by simpa using abs_driver_sub_le h.cont₁ h.pos₁.le (c:=0) hr hK (by simpa using hW0) hx).trans
      ((by dsimp [R₀];linarith [abs_nonneg p] : 7*r≤|p|+7*R₀).trans (le_max_left _ _))
  have hVb : |V₁ x|≤M := (hV₁.abs_le_of_hull_subset_ball h.cont₁ h.pos₁.le hr hK hW0 hx).trans
    ((by dsimp [R₀];linarith [abs_nonneg p] : 7*r≤|p|+7*R₀).trans (le_max_left _ _))
  obtain ⟨u,hu,hPar⟩ := hP h.cont₁ h.pos₁.le h.le₁ (by rw [h.zero₁];exact h0)
    h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact hp.prot_pos,hp.prot_lt⟩)
  have hQb : |Q x|≤M := by
    have hh := (Complex.abs_re_le_norm (u x+W₁ x-(0:ℝ))).trans
      (norm_sol_add_sub_le h.cont₁ hx.1 (c:=0) hr (((fwdHull_mono).1 hx.2).trans hK)
        (QuantumZipper.isForwardSol_restrict hu hx.1 hx.2))
    simp only [Complex.ofReal_zero,sub_zero,Complex.add_re,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs] at hh
    rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu hx] at hh
    exact hh.trans ((by dsimp [R₀];linarith : |p|+5*r≤|p|+7*R₀).trans (le_max_left _ _))
  have hPar' := hPar x hx
  rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu hx] at hPar'
  obtain ⟨hA,hB,hC,hO,hF⟩ := hSize h hV₁ hV₂ hord₁ hord₂ x hx y hy
  obtain ⟨hAB,hBC,hCO,-⟩ := hGap h hV₁ hV₂ hord₁ hord₂ x hx y (Ioc_subset_Icc_self hy)
  obtain ⟨hA1,hB1,hC1,hO1,hλ₁,hλ₂⟩ := hD h hV₁ hV₂ x hx y (Ioc_subset_Icc_self hy)
  obtain ⟨hs₁,hs₂⟩ := actual_seed_gap_slopes h hV₁ hV₂ hx (Ioc_subset_Icc_self hy)
    (hord₁ x hx) (hord₂ y (Ioc_subset_Icc_self hy)) (hm.trans_le hλ₁.1) (hm.trans_le hλ₂.1)
  have hD' {z : ℝ} (hz : z∈Icc m M₀) : z∈Icc μ M := ⟨(min_le_right _ _).trans hz.1,hz.2.trans hM₀M⟩
  have hJ' : J x∈Icc μ M := ⟨(min_le_left _ _).trans hPar'.2.2.1,hPar'.2.2.2.trans hL₀M⟩
  have hh := raw_driver_band_of_corner (D:=c) (x:=W₁ x) (V:=V₁ x) (Q:=Q x) (J:=J x)
    hμ hM hg₁ hγ hgx ((min_le_left _ _).trans hPar'.1.1) ((min_le_left _ _).trans hPar'.2.1.1)
    hJ' hWb hVb hQb hAB hBC hCO
    (hA.trans hM₁M) (hB.trans hM₁M) (hC.trans hM₁M) (hO.trans hM₁M) (hD' hA1) (hD' hB1)
    (hD' hC1) (hD' hO1) (hF.trans hM₁M)
    (g₂:=|W₂ y-V₂ y|) (hg₂.trans_le hgy) (hD' hλ₁).1 (hD' hλ₂).1 hs₁ hs₂
  -- The realized second own gap is at least the prescribed frozen
  -- lower bound. Decreasing the raw guard margin preserves all
  -- compact-band inequalities.
  have hδle : d≤min g₁ (min μ (min γ (min (μ^2/(2*M)^2)
    (min ((g₁*|W₂ y-V₂ y|*μ^2)/(2*M)^2) (γ^2/(2*M)^2))))) := by
    dsimp [d]
    gcongr
  have hmono {d₁ d₂ M : ℝ} (hle : d₁≤d₂) : rawSafeBand d₂ M⊆rawSafeBand d₁ M := by
    intro z hz
    exact ⟨⟨hz.1.1,hle.trans hz.1.2.1,hle.trans hz.1.2.2⟩,
      fun i=>hle.trans (hz.2.1 i),hle.trans hz.2.2.1,hz.2.2.2.trans (sub_le_sub_left hle 1)⟩
  apply hmono hδle
  simpa [M',F,intermediateFixedParameter,c,intermediateCornerAt,frzA,IntermediateCorner.det,Fin.append] using hh.2

end IGBlueprint.Lib.N3_2
