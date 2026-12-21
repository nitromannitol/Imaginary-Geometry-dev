import IGBlueprint.Lib.N3_2FiniteTargetMarginals
import IGBlueprint.Lib.N3_2OneSeedTwoView
import IGBlueprint.Lib.N3_2ActualSeedSwap
import InteractingSLE.Spec.ZhanGT4.A1CommonRect

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4
open A1Common A1EightSeed A1SeedField

/-- Every good pair of original finite-target one-force samples
gives the genuine protected rectangle and its two integrated
seed coordinates, with no collision before the capped exits. -/
theorem finite_target_rectangle {k ρ p : ℝ} (hρ : 0≤ρ) (hp : 0<p)
    {w₁ w₂ B₁ B₂ : ℝ≥0→ℝ} {L₁ : Fin 0→ℝ≥0→ℝ} {R₁ : Fin 2→ℝ≥0→ℝ}
    {L₂ : Fin 2→ℝ≥0→ℝ} {R₂ : Fin 0→ℝ≥0→ℝ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hP₁ : IsIntegratedSLEPath k (Fin.elim0 : Fin 0→ℝ) ![0,p]
      Fin.elim0 ![ρ,k-6-ρ] w₁ L₁ R₁ B₁ ζ₁)
    (hP₂ : IsIntegratedSLEPath k ![0,-p] (Fin.elim0 : Fin 0→ℝ)
      ![ρ,k-6-ρ] Fin.elim0 w₂ L₂ R₂ B₂ ζ₂)
    (hg₁ : GoodFiniteTargetRight w₁ L₁ R₁ B₁ ζ₁)
    (hg₂ : GoodFiniteTargetLeft w₂ L₂ R₂ B₂ ζ₂)
    (hB₁ : Continuous B₁) (hB₂ : Continuous B₂)
    {H₁ H₂ : ℕ→Set ℂ} {δ q d : ℕ→ℝ} {N : ℕ→ℝ≥0} {Tm : ℕ→ℝ}
    (hF : IsEnclFamily H₁ H₂ δ q d p N Tm) (m : ℕ) :
    let S := lifeExit w₁ ζ₁ (H₁ m) (N m)
    let T := lifeExit (fun t=>w₂ t+p) ζ₂ (H₂ m) (N m)
    let W₁ := A1Ref.stopDrv (Strip.extPath w₁) S
    let W₂ := fun t=>A1Ref.stopDrv (Strip.extPath w₂) T t+p
    let V₁ := Strip.extPath (R₁ 0)
    let V₂ := fun t=>Strip.extPath (L₂ 0) t+p
    (S:ℝ≥0∞)<ζ₁ ∧ (T:ℝ≥0∞)<ζ₂ ∧
    OneSeedViewSetup (H₁ m) (H₂ m) (δ m) p (q m) (d m) (Tm m) W₁ W₂ S T ∧
    IsSeedCoordinate W₁ V₁ S ∧ IsSeedCoordinate W₂ V₂ T ∧
    (∀ s∈Icc (0:ℝ) S,W₁ s≤V₁ s) ∧ (∀ t∈Icc (0:ℝ) T,V₂ t≤W₂ t) ∧
    (∀ s∈Ioc (0:ℝ) S,W₁ s<V₁ s) ∧ (∀ t∈Ioc (0:ℝ) T,V₂ t<W₂ t) := by
  intro S T W₁ W₂ V₁ V₂
  have hSζ : (S:ℝ≥0∞)<ζ₁ := by
    obtain ⟨R,hR,hER⟩ := exists_closedBall_of_isBounded (hF.pp m).hull₁.2.1
    exact finite_target_right_exit hρ hp hP₁ hB₁ hR hER (hF.pp m).hull₁
      (hF.zero_mem_closure₁ m) (hF.pp m).sep_pos (IsProtectedPair.disjoint_ball_src (hF.pp m)) (N m)
  have hTeq : T=lifeExit w₂ ζ₂ (transl (-p) (H₂ m)) (N m) := by
    dsimp [T]
    rw [lifeExit_add_const,transl_neg_eq_preimage]
  have hTζ : (T:ℝ≥0∞)<ζ₂ := by
    rw [hTeq]
    obtain ⟨R,hR,hER⟩ := exists_closedBall_of_isBounded (hF.hull₂ m).2.1
    exact finite_target_left_exit hρ (neg_lt_zero.mpr hp) hP₂ hB₂ hR hER
      (hF.hull₂ m) (hF.zero_mem_closure₂ m) (hF.pp m).sep_pos (hF.disjoint_ball_neg_src m) (N m)
  obtain ⟨ε₁,hε₁,hNb₁⟩ := hF.nbhd₁ m
  obtain ⟨ε₂,hε₂,hNb₂⟩ := hF.nbhd₂' m
  have hthr₁ : ¬ ForceWord.ThresholdCondition (Fin.elim0 : Fin 0→ℝ) ![ρ,k-6-ρ] 0
      Fin.elim0 ![0,p] := finite_target_not_threshold_right hρ _ _ _ (by simpa using hp.ne')
  have hthr₂ : ¬ ForceWord.ThresholdCondition (![ρ,k-6-ρ] : Fin 2→ℝ) Fin.elim0 0
      ![0,-p] Fin.elim0 := finite_target_not_threshold_left hρ _ _ _ (by simp [hp.ne'])
  obtain ⟨-,hSpos,hSle,hK₁⟩ := small_rect_facts hP₁ hthr₁ (hF.pp m).hull₁
    hε₁ hNb₁ (hF.N_pos m) (hF.N_le m) hSζ
  have hP₂' : IsIntegratedSLEPath k ![0,-p] (Fin.elim0 : Fin 0→ℝ)
      ![ρ,k-6-ρ] Fin.elim0 ((fun t (_ : Unit)=>w₂ t) · ()) L₂ R₂ B₂ ζ₂ := hP₂
  obtain ⟨-,hW₂c,⟨hTle,hK₂⟩,hTpos⟩ := large_rect_facts hP₂' hthr₂ (hF.hull₂ m)
    hε₂ hNb₂ (hF.N_pos m) (hF.N_le m) (by rwa [←hTeq])
  have hW₁c := A1Ref.continuousOn_extPath_Icc hP₁.2.2.2.1 (by rwa [ENNReal.ofReal_coe_nnreal])
  have hstop₁ := A1Ref.stopDrv_eqOn (Strip.extPath w₁) S
  have hstop₂ := A1Ref.stopDrv_eqOn (Strip.extPath w₂) T
  have hW₁0 : W₁ 0=0 := by rw [hstop₁ ⟨le_rfl,S.coe_nonneg⟩];simpa [Strip.extPath] using hP₁.1
  have hW₂0 : W₂ 0=p := by dsimp [W₂];rw [hstop₂ ⟨le_rfl,T.coe_nonneg⟩];simp [Strip.extPath,hP₂.1]
  have hV₁ := isSeedCoordinate_vR_of_path hP₁ (0:Fin 2) rfl hSζ
    (fun s hs hsS=>(hg₁.2.1 s hs ((ENNReal.coe_le_coe.2 hsS).trans_lt hSζ) 0).ne') hstop₁
  have hV₂₀ := isSeedCoordinate_vL_of_path hP₂ (0:Fin 2) rfl hTζ
    (fun t ht htT=>(hg₂.2.1 t ht ((ENNReal.coe_le_coe.2 htT).trans_lt hTζ) 0).ne) hstop₂
  have hV₂ : IsSeedCoordinate W₂ V₂ T := by
    simpa [W₂,V₂,sub_neg_eq_add] using seed_coordinate_sub_const (c:= -p) hV₂₀
  have hsep₁ (s : ℝ) (hs : s∈Ioc 0 (S:ℝ)) : W₁ s<V₁ s := by
    rw [hstop₁ (Ioc_subset_Icc_self hs)]
    exact hg₁.2.1 s.toNNReal (Real.toNNReal_pos.2 hs.1)
      (toNNReal_lt_of_mem_Icc hSζ (Ioc_subset_Icc_self hs)) 0
  have hsep₂ (t : ℝ) (ht : t∈Ioc 0 (T:ℝ)) : V₂ t<W₂ t := by
    dsimp [W₂,V₂]
    rw [hstop₂ (Ioc_subset_Icc_self ht)]
    exact add_lt_add_right (hg₂.2.1 t.toNNReal (Real.toNNReal_pos.2 ht.1)
      (toNNReal_lt_of_mem_Icc hTζ (Ioc_subset_Icc_self ht)) 0) _
  refine ⟨hSζ,hTζ,⟨hF.pp m,A1Ref.continuous_stopDrv hW₁c S.coe_nonneg,hW₁0,
    hSpos,hSle,hK₁,(A1Ref.continuous_stopDrv hW₂c T.coe_nonneg).add continuous_const,
    hW₂0,hTpos,hTle,hK₂⟩,hV₁,hV₂,?_,?_,hsep₁,hsep₂⟩
  · intro s hs
    rcases hs.1.eq_or_lt with he|he
    · rw [←he,hV₁.zero]
    · exact (hsep₁ s ⟨he,hs.2⟩).le
  · intro t ht
    rcases ht.1.eq_or_lt with he|he
    · rw [←he,hV₂.zero]
    · exact (hsep₂ t ⟨he,ht.2⟩).le

end IGBlueprint.Lib.N3_2
