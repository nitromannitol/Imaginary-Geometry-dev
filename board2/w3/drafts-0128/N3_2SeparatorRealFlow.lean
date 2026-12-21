import IGBlueprint.Lib.N3_2ActualSeedSwap
import IGBlueprint.Lib.N3_2ActualUnionMap
import InteractingSLE.Spec.ZhanGT4.D9Two

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- A real point in the protected separator disc survives both
successive Loewner charts, including either zero-capacity endpoint. -/
theorem protected_real_two_flows {H₁ H₂ : Set ℂ}
    (hH₁ : IsHPHull H₁) (hH₂ : IsHPHull H₂)
    (hsep : Disjoint (closure H₁) (closure H₂))
    {q d z : ℝ} (hd : 0<d) (hqH : Disjoint (ball (q:ℂ) (2*d)) (H₁∪H₂))
    (hz : (z:ℂ)∈ball (q:ℂ) d)
    {W₁ W₂ a U : ℝ→ℝ} {S x y : ℝ}
    (hown : OwnData W₁ (fwdHull W₂ y) (frzChart W₂ y) S a U)
    (hx : x∈Icc 0 S) (hy : 0≤y)
    (hW₂ : Continuous W₂) (hstart₂ : ((W₂ 0:ℝ):ℂ)∈closure H₂)
    (hK₁ : fwdHull W₁ S⊆H₁) (hK₂ : fwdHull W₂ y⊆H₂) (hzW : z≠W₂ 0) :
    ∃ u v,IsForwardSol W₂ (z:ℂ) y u ∧
      IsForwardSol U ((u y).re+W₂ y:ℝ) (a x) v := by
  have hzb : ball (z:ℂ) d⊆ball (q:ℂ) (2*d) := by
    intro w hw
    exact mem_ball.2 ((dist_triangle w (z:ℂ) (q:ℂ)).trans_lt
      (by linarith [mem_ball.1 hw,mem_ball.1 hz]))
  have hzd : Disjoint (ball (z:ℂ) d) (H₁∪H₂) := hqH.mono_left hzb
  obtain ⟨u,hu⟩ := exists_isForwardSol_of_disjoint_ball_gen hW₂ hzW hy hd
    (hzd.mono_right (hK₂.trans subset_union_right))
  have hd2 : 2*(d/2)=d := by ring
  obtain ⟨γ,hγ,hprot⟩ := exists_le_norm_fwdMap_protected hH₁ hH₂ hsep (half_pos hd)
    (by rw [hd2];exact hzd)
  obtain ⟨⟨v,hv⟩,-⟩ := hprot W₁ W₂ y S a U hown.toImgData hW₂ hy hstart₂ hK₁ hK₂ x hx
  rw [fwdMap_eq_of_isForwardSol hW₂ hu ⟨hy,le_rfl⟩] at hv
  exact ⟨u,v,hu,hv⟩

/-- The original real separator disc is strictly between both
original sources, using the genuine positive enclosure clearance. -/
theorem OneSeedViewSetup.separator_real_between {H₁ H₂ : Set ℂ}
    {δ p q d Tm S T : ℝ} {W₁ W₂ : ℝ→ℝ}
    (h : OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T)
    {z : ℝ} (hz : (z:ℂ)∈ball (q:ℂ) d) :
    W₁ 0<z ∧ z<W₂ 0 := by
  have hstart₁ : ((W₁ 0:ℝ):ℂ)∈closure H₁ :=
    closure_mono h.K₁ (start_mem_closure_fwdHull h.cont₁ h.pos₁)
  have hstart₂ : ((W₂ 0:ℝ):ℂ)∈closure H₂ := by rw [h.zero₂];exact h.pp.src
  have hcl := h.pp.prot.closure_right isOpen_ball
  have hne₁ : ((W₁ 0:ℝ):ℂ)∉ball (q:ℂ) (2*d) := fun hb=>
    Set.disjoint_left.1 hcl hb (closure_mono subset_union_left hstart₁)
  have hne₂ : ((W₂ 0:ℝ):ℂ)∉ball (q:ℂ) (2*d) := fun hb=>
    Set.disjoint_left.1 hcl hb (closure_mono subset_union_right hstart₂)
  rw [mem_ball,dist_eq_norm,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonpos
    (by rw [h.zero₁];linarith [h.pp.prot_pos])] at hne₁
  rw [mem_ball,dist_eq_norm,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by rw [h.zero₂];linarith [h.pp.prot_lt])] at hne₂
  rw [mem_ball,dist_eq_norm,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt] at hz
  exact ⟨by linarith [h.pp.rad_pos,hz.1],by linarith [h.pp.rad_pos,hz.2]⟩

/-- Unshifting the second view of the actual union gives the very
same hydrodynamic mapping-out chart as the first view. -/
theorem two_union_maps_eq {W₁ W₂ a U b R : ℝ→ℝ} {S T x y : ℝ}
    (hs : OwnData W₁ (fwdHull W₂ y) (frzChart W₂ y) S a U)
    (ht : OwnData (fun u=>W₂ u-W₂ 0) (fwdHull (fun u=>W₁ u-W₂ 0) x)
      (frzChart (fun u=>W₁ u-W₂ 0) x) T b R)
    (hx : x∈Icc 0 S) (hy : y∈Icc 0 T) :
    EqOn (fun z=>fwdMap U (a x) (frzChart W₂ y z)+U (a x))
      (fun z=>fwdMap R (b y) (frzChart (fun u=>W₁ u-W₂ 0) x (z-W₂ 0))+
        R (b y)+(W₂ 0:ℂ)) (H\(fwdHull W₁ x∪fwdHull W₂ y)) := by
  obtain ⟨hK,hmap₁⟩ := actual_union_map_out hs hx
  obtain ⟨-,hmap₂⟩ := actual_union_map_out ht hy
  have hmap₂' := isMapOut_add_const hmap₂ (W₂ 0)
  have hHull : (fun z : ℂ=>z+(W₂ 0:ℂ)) ''
      (fwdHull (fun u=>W₂ u-W₂ 0) y∪fwdHull (fun u=>W₁ u-W₂ 0) x)=
      fwdHull W₁ x∪fwdHull W₂ y := by
    rw [fwdHull_sub_const,fwdHull_sub_const,←Set.image_union,Set.image_image]
    simp only [ofReal_neg,neg_add_cancel_right,Set.image_id',Set.union_comm]
  rw [hHull] at hmap₂'
  exact hmap₁.eqOn hK hmap₂'

end IGBlueprint.Lib.N3_2
