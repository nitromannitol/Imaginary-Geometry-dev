import IGBlueprint.Lib.N3_2ActualCombinedGenerator
import IGBlueprint.Lib.N3_2TiltedImageDriver

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- The actual combined image chart under the tilted source drift
is a regular unit-probability field on each positive seed band.
The constants are uniform over all samples in the protected region. -/
theorem protected_combined_unit_field {H₁ H₂ : Set ℂ} {δ p q dd Tm k ρ g₁ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) (hg₁ : 0<g₁) :
    ∃ r>0,∃ K≥0,∀ {Ω : Type} {B D : ℝ≥0→Ω→ℝ} {ω : Ω}
      {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ}
      (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
      (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
      (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
      (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y) {y : ℝ} (hy : y∈Ioc 0 T)
      {ε s₀ : ℝ≥0} (hε : 0<ε) (hεs : ε≤s₀) (hs₀ : (s₀:ℝ)≤S)
      (hgap₁ : ∀ x∈Icc (ε:ℝ) s₀,g₁≤|W₁ x-V₁ x|)
      (hW : driftDriver (Real.sqrt k) B D ω=W₁),
      let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let c t := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
      let A t := (c t).A
      let J t := (c t).A1
      let O t := (c t).O
      let α := combinedRetargetAlpha A J O
      let β := combinedRetargetBeta A J O
      let α' t := -2*α t*J t^2/(O t-A t)^2
      let β' t := -2*α t*J t^2/(O t-A t)^3
      let O' t := 2*J t^2/(O t-A t)
      let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W₁ U a (frzChart W₂ y) t) x).re
      let Ft (t x : ℝ) := (dHat (ownExt W₁ U a (frzChart W₂ y) t) (W₁ t) x).re
      let H := combinedRetargetField ⟨F 0,F 1,F 2,F 3,Ft⟩ α β O α' β' O'
      let Q := originalTargetRead W₁ p
      let b t := ρ/(W₁ t-V₁ t)+(k-6-ρ)/(W₁ t-Q t)+frozenExtendedCorrection k ρ W₁ U a V₁ Q
        (frzChart W₂ y) (V₂ y) (W₂ y) t
      (∀ t∈Icc (ε:ℝ) s₀,HasDerivWithinAt (fun s : ℝ=>D s.toNNReal ω) (b t) (Icc (ε:ℝ) s₀) t)→
      IsSeedDriftField (Real.sqrt k) (3*r/4) K (atPath B ω) (atPath D ω)
        (fun _=>b) ε (fun _=>s₀) (fun _=>H.val) (fun _=>H.dx) (fun _=>H.dxx)
        (fun _=>H.dxxx) (fun _=>H.dt) := by
  obtain ⟨r,hr,C,hC,-,-,-,-,hBoxes⟩:=actual_combined_boxes (Tm:=Tm) hp
  obtain ⟨Cq,hCq,hCorr⟩:=protected_column_correction_regular (Tm:=Tm) hk hk4 hρ hp h0
  obtain ⟨l,L₀,hl,-,hRemote⟩:=exists_original_factor_parameters hp.hull₁ hp.sep_pos
    (show 0<2*dd by positivity) (disjoint_ball_of_enclosure_source hp.sep_pos hp.sep hp.src)
    (hp.prot.mono_right subset_union_left) hp.prot_lt.ne' Tm
  let K := max C (|ρ|/g₁+|k-6-ρ|/l+Cq)
  have hK : 0≤K := hC.trans (le_max_left _ _)
  refine ⟨r,hr,K,hK,?_⟩
  intro Ω B D ω S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ hsep₂ y ε s₀ hy hε hεs hs₀ hg hW
    U a c A J O α β α' β' O' F Ft H Q b hDD
  have hI : Icc (ε:ℝ) s₀⊆Icc 0 S := fun t ht=>⟨ε.coe_nonneg.trans ht.1,ht.2.trans hs₀⟩
  obtain ⟨u,hu,hPar⟩:=hRemote h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact hp.prot_pos,hp.prot_lt⟩)
  have hQ : ContinuousOn Q (Icc 0 S) := fun t ht=>(source_gmap_rates h.cont₁ hu ht).1.continuousWithinAt
  have hgQ (t : ℝ) (ht : t∈Icc (ε:ℝ) s₀) : l≤|W₁ t-Q t| := by
    have hh := hPar t (hI ht)
    rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu (hI ht)] at hh
    exact hh.1.1
  obtain ⟨hcorr,hcorrb⟩:=hCorr h hV₁ hV₂ hord₁ hord₂ y hy
  have hbc : ContinuousOn b (Icc (ε:ℝ) s₀) :=
    ((continuousOn_const.div ((h.cont₁.continuousOn.sub hV₁.cont).mono hI)
      (fun t ht=>abs_pos.1 (hg₁.trans_le (hg t ht)))).add
      (continuousOn_const.div ((h.cont₁.continuousOn.sub hQ).mono hI)
        (fun t ht=>abs_pos.1 (hl.trans_le (hgQ t ht))))).add (hcorr.mono hI)
  have hbb (t : ℝ) (ht : t∈Icc (ε:ℝ) s₀) : |b t|≤K := by
    unfold b
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (hcorrb t (hI ht))) |>.trans ?_
    simp only [abs_div]
    exact (add_le_add_right (add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hg₁ (hg t ht))
      (div_le_div_of_nonneg_left (abs_nonneg _) hl (hgQ t ht))) Cq).trans (le_max_right _ _)
  apply actual_image_drift_field_of_boxes hεs hK hDD hbc hbb
  intro t ht
  obtain ⟨b',c',hn,ht',hf⟩ := (hBoxes h hV₁ hV₂ hord₁ hord₂ hsep₂ hy ε.coe_nonneg hs₀).1 t ht
  rw [hW]
  refine ⟨b',c',hn,ht',{hf with Knonneg:=hK,bound:=?_}⟩
  intro s hs x hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩:=hf.bound s hs x hx
  exact ⟨h₀.trans (le_max_left _ _),h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),
    h₃.trans (le_max_left _ _),h₄.trans (le_max_left _ _)⟩

end IGBlueprint.Lib.N3_2
