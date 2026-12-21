import IGBlueprint.Lib.N3_2ActualColumnAdapted

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The genuine finite-target one-coordinate field meets the native
positive-restart Itô hypotheses on every band, with radius and
derivative bounds uniform over protected samples. -/
theorem protected_column_unit_fields {H₁ H₂ : Set ℂ} {δ p q dd Tm k ρ g₁ g₂ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) (hg₁ : 0<g₁) (hg₂ : 0<g₂) :
    ∃ R>0,∃ C≥0,∀ {Ω : Type} {B D : ℝ≥0→Ω→ℝ} {ω : Ω}
      {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ}
      (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
      (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
      (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
      (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
      {y : ℝ} (hy : y∈Ioc 0 T) (hgap₂ : g₂≤|W₂ y-V₂ y|)
      {ε s₀ : ℝ≥0} (hε : 0<ε) (hεs : ε≤s₀) (hs₀ : (s₀:ℝ)≤S)
      (hgap₁ : ∀ x∈Icc (ε:ℝ) s₀,g₁≤|W₁ x-V₁ x|)
      (hW : driftDriver (Real.sqrt k) B D ω=W₁)
      (hDD : ∀ t∈Ioc 0 S,HasDerivWithinAt (fun s : ℝ=>D s.toNNReal ω)
        (ρ/(W₁ t-V₁ t)+(k-6-ρ)/(W₁ t-originalTargetRead W₁ p t)) (Ioc 0 S) t),
      let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let Q := originalTargetRead W₁ p
      let J := fun t=>(deriv (fwdMap W₁ t) p).re
      let L := actualFrozenLogField k ρ W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y)
      let β := fun t=>ρ/(W₁ t-V₁ t)+(k-6-ρ)/(W₁ t-Q t)
      IsDriftLogField unitFilt (Real.sqrt k) (3*R/4) C (atPath B ω) (atPath D ω)
        (fun _=>β) ε (fun _=>s₀) (fun _=>L.val) (fun _=>L.dx) (fun _=>L.dxx)
        (fun _=>L.dxxx) (fun _=>L.dt) := by
  obtain ⟨R,hR,K,hK,hboxes⟩ := protected_column_subinterval_boxes (Tm:=Tm) hk hk4 hρ hp h0 hg₁ hg₂
  obtain ⟨l,L₀,hl,-,hRemote⟩ := exists_original_factor_parameters hp.hull₁ hp.sep_pos
    (show 0<2*dd by positivity) (disjoint_ball_of_enclosure_source hp.sep_pos hp.sep hp.src)
    (hp.prot.mono_right subset_union_left) hp.prot_lt.ne' Tm
  let C := max K (|ρ|/g₁+|k-6-ρ|/l)
  have hC : 0≤C := hK.trans (le_max_left _ _)
  refine ⟨R,hR,C,hC,?_⟩
  intro Ω B D ω S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ y hy hg₂' ε s₀ hε hεs hs₀ hg₁' hW hDD U a Q J L β
  have hI : Icc (ε:ℝ) s₀⊆Ioc 0 S := fun t ht=>
    ⟨(show 0<(ε:ℝ) by exact_mod_cast hε).trans_le ht.1,ht.2.trans hs₀⟩
  have hI' := hI.trans Ioc_subset_Icc_self
  obtain ⟨u,hu,hPar⟩ := hRemote h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact hp.prot_pos,hp.prot_lt⟩)
  have hQ : ContinuousOn Q (Icc (0:ℝ) S) := fun t ht=>(source_gmap_rates h.cont₁ hu ht).1.continuousWithinAt
  have hgQ (t : ℝ) (ht : t∈Icc (ε:ℝ) s₀) : l≤|W₁ t-Q t| := by
    have hh := hPar t (hI' ht)
    rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu (hI' ht)] at hh
    exact hh.1.1
  have hβc : ContinuousOn β (Icc (ε:ℝ) s₀) :=
    (continuousOn_const.div ((h.cont₁.continuousOn.sub hV₁.cont).mono hI')
      (fun t ht=>abs_pos.1 (hg₁.trans_le (hg₁' t ht)))).add
      (continuousOn_const.div ((h.cont₁.continuousOn.sub hQ).mono hI')
      (fun t ht=>abs_pos.1 (hl.trans_le (hgQ t ht))))
  have hβb (t : ℝ) (ht : t∈Icc (ε:ℝ) s₀) : |β t|≤C := by
    unfold β
    refine (abs_add_le _ _).trans ?_
    simp only [abs_div]
    exact (add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hg₁ (hg₁' t ht))
      (div_le_div_of_nonneg_left (abs_nonneg _) hl (hgQ t ht))).trans (le_max_right _ _)
  apply actual_drift_path_of_boxes hεs hC (fun t ht=>(hDD t (hI ht)).mono hI) hβc hβb
  · intro t ht
    obtain ⟨b,c,hsub,hn,ht',hF⟩ := hboxes h hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
      (show 0<(ε:ℝ) by exact_mod_cast hε) (NNReal.coe_le_coe.2 hεs) hs₀ hg₁' hg₂' t ht
    rw [hW]
    refine ⟨b,c,hn,ht',?_⟩
    exact { hF with Knonneg := hC,
      bound := fun s hs x hx=>by
        obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hF.bound s hs x hx
        exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
          h₄.trans (le_max_left _ _),h₅.trans (le_max_left _ _)⟩ }
  · intro t ht
    rw [hW,Real.sq_sqrt hk.le]
    exact (protected_column_generator hk hk4 hρ h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy (hI ht)).1

end IGBlueprint.Lib.N3_2
