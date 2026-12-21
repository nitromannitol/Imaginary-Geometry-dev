import IGBlueprint.Lib.N3_2ProtectedBankGap
import InteractingSLE.Spec.ZhanGT4.DualD6

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- Composing the actual two successive mapping-out charts gives the
unique hydrodynamic chart of their physical union hull. -/
theorem actual_union_map_out {W₁ W₂ a W' : ℝ→ℝ} {S s t : ℝ}
    (h : OwnData W₁ (fwdHull W₂ t) (frzChart W₂ t) S a W') (hs : s∈Icc 0 S) :
    IsHPHull (fwdHull W₁ s∪fwdHull W₂ t) ∧
      IsMapOut (fwdHull W₁ s∪fwdHull W₂ t)
        (fun z=>fwdMap W' (a s) (frzChart W₂ t z)+W' (a s)) := by
  have hK := isHPHull_fwdHull h.cont hs.1
  have hA := h.hull
  have hU : IsHPHull (fwdHull W₁ s∪fwdHull W₂ t) :=
    hK.union_of_disjoint_closure hA (h.disj.symm.mono_left (closure_mono ((fwdHull_mono).1 hs.2)))
  have hEq : frzChart W₂ t '' ((fwdHull W₁ s∪fwdHull W₂ t)\fwdHull W₂ t)=fwdHull W' (a s) := by
    rw [h.img s hs]
    congr 1
    ext z
    constructor
    · rintro ⟨hz|hz,hnot⟩
      · exact hz
      · exact (hnot hz).elim
    · intro hz
      exact ⟨Or.inl hz,fun he=>Set.disjoint_left.1 (h.disjoint_A_K hs) he hz⟩
  have hmap : IsMapOut (frzChart W₂ t '' ((fwdHull W₁ s∪fwdHull W₂ t)\fwdHull W₂ t))
      (fun z=>fwdMap W' (a s) z+W' (a s)) := by
    rw [hEq]
    exact isMapOut_fwdMap_gen h.contW' (h.mapsTo_clock hs).1
  exact ⟨hU,IsMapOut.comp hA hU subset_union_right h.mapOut hmap⟩

/-- On the genuine real separator disc, its union-chart reflection
is the actual composed forward flow at the real alive point. Both
image access solutions are taken at their exact physical coordinates. -/
theorem real_union_map_read {W₁ W₂ a W' : ℝ→ℝ} {S s t : ℝ}
    (h : OwnData W₁ (fwdHull W₂ t) (frzChart W₂ t) S a W') (hs : s∈Icc 0 S)
    (hW₂ : Continuous W₂) (ht : 0≤t) {G : ℂ→ℂ} {q d z : ℝ} (hz : (z:ℂ)∈ball (q:ℂ) d)
    (hGc : ContinuousOn G (ball (q:ℂ) d))
    (hG : EqOn G (fun w=>fwdMap W' (a s) (frzChart W₂ t w)+W' (a s)) (ball (q:ℂ) d∩H))
    (hsep : Disjoint (ball (q:ℂ) d) (fwdHull W₁ s∪fwdHull W₂ t))
    {u v : ℝ→ℂ} (hu : IsForwardSol W₂ (z:ℂ) t u)
    (hv : IsForwardSol W' ((u t).re+W₂ t:ℝ) (a S) v) :
    G z=(frzImg W' a ((u t).re+W₂ t) s:ℂ) := by
  have haS := (h.mapsTo_clock ⟨h.pos.le,le_rfl⟩).1
  have hat := h.mapsTo_clock hs
  have huim := im_eq_zero_of_isForwardSol_real hW₂ hu ⟨ht,le_rfl⟩
  have he : u t+(W₂ t:ℂ)=((u t).re+W₂ t:ℝ) := Complex.ext (by simp) (by simp [huim])
  have hl : Tendsto (frzChart W₂ t) (𝓝[H] (z:ℂ)) (𝓝 ((u t).re+W₂ t:ℝ)) := by
    unfold frzChart
    rw [←he]
    exact (tendsto_fwdMap_of_isForwardSol hW₂ ht hu).add_const _
  have hv' := isForwardSol_restrict hv hat.2
  have hf : Tendsto (fun w=>fwdMap W' (a s) w+W' (a s)) (𝓝[H] ((u t).re+W₂ t:ℝ))
      (𝓝 (v (a s)+(W' (a s):ℂ))) := (tendsto_fwdMap_of_isForwardSol h.contW' hat.1 hv').add_const _
  have hl' : Tendsto (frzChart W₂ t) (𝓝[H] (z:ℂ)) (𝓝[H] ((u t).re+W₂ t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hl,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw hb
    exact h.mapOut.1.2.mapsTo ⟨hw,fun hwK=>Set.disjoint_left.1 hsep hb (Or.inr hwK)⟩
  have hcomp := hf.comp hl'
  have hGlim : Tendsto G (𝓝[H] (z:ℂ)) (𝓝 (G z)) :=
    (hGc.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  have hcomp' := hcomp.congr' (by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw hb
    exact (hG ⟨hb,hw⟩).symm)
  letI := FiniteEndpoint.neBot_nhdsWithin_H (z:=(z:ℂ)) (by simp)
  have hEq := tendsto_nhds_unique hGlim hcomp'
  have hvim := im_eq_zero_of_isForwardSol_real h.contW' hv ⟨hat.1,hat.2⟩
  rw [hEq]
  unfold frzImg
  rw [fwdMap_eq_of_isForwardSol h.contW' hv ⟨hat.1,hat.2⟩]
  exact Complex.ext (by simp) (by simp [hvim])

/-- Order of the actual union-image of a protected original real
point relative to a remote seed is inherited from the original
seed-coordinate order and the real image-chain flow. -/
theorem real_image_lt_remote_seed {W V U a : ℝ→ℝ} {T s t z : ℝ}
    (hW : Continuous W) (hV : IsSeedCoordinate W V T) (ht : t∈Icc 0 T)
    (hz : z<W 0) {u v w : ℝ→ℂ} (hu : IsForwardSol W (z:ℂ) t u)
    (hv : IsForwardSol U ((u t).re+W t:ℝ) (a s) v)
    (hw : IsForwardSol U (V t:ℂ) (a s) w) (hU : Continuous U) (ha : 0≤a s) :
    frzImg U a ((u t).re+W t) s<frzImg U a (V t) s := by
  have hlt := (hV.restrict ht.2).gmap_lt hW hz hu ⟨ht.1,le_rfl⟩
  have h := QuantumZipper.F1.isForwardSol_lt_of_lt ha hlt hv hw (a s) ⟨ha,le_rfl⟩
  unfold frzImg
  rw [fwdMap_eq_of_isForwardSol hU hv ⟨ha,le_rfl⟩,fwdMap_eq_of_isForwardSol hU hw ⟨ha,le_rfl⟩]
  linarith

/-- Order of a remote seed relative to the actual union-image of a
protected original real point is inherited from the original
seed-coordinate order and the real image-chain flow. -/
theorem remote_seed_lt_real_image {W V U a : ℝ→ℝ} {T s t z : ℝ}
    (hW : Continuous W) (hV : IsSeedCoordinate W V T) (ht : t∈Icc 0 T)
    (hz : W 0<z) {u v w : ℝ→ℂ} (hu : IsForwardSol W (z:ℂ) t u)
    (hv : IsForwardSol U ((u t).re+W t:ℝ) (a s) v)
    (hw : IsForwardSol U (V t:ℂ) (a s) w) (hU : Continuous U) (ha : 0≤a s) :
    frzImg U a (V t) s<frzImg U a ((u t).re+W t) s := by
  have hlt := (hV.restrict ht.2).lt_gmap hW hz hu ⟨ht.1,le_rfl⟩
  have h := QuantumZipper.F1.isForwardSol_lt_of_lt ha hlt hw hv (a s) ⟨ha,le_rfl⟩
  unfold frzImg
  rw [fwdMap_eq_of_isForwardSol hU hv ⟨ha,le_rfl⟩,fwdMap_eq_of_isForwardSol hU hw ⟨ha,le_rfl⟩]
  linarith

end IGBlueprint.Lib.N3_2
