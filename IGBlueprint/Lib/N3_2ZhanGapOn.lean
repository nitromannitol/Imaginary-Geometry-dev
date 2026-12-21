import IGBlueprint.Lib.N3_2ZhanTimeGlue

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2

/-- An actual two-gap path on a finite time interval. At the entrance
the first gap may vanish, but the integral equation is required there. -/
structure IntermediateGapOn (k ρ T : ℝ) (B X D : ℝ → ℝ) : Prop where
  contX : ContinuousOn X (Icc 0 T)
  contD : ContinuousOn D (Icc 0 T)
  posX : ∀ t∈Icc (0:ℝ) T,0≤X t
  posD : ∀ t∈Icc (0:ℝ) T,0<D t
  strictX : ∀ t∈Ioc (0:ℝ) T,0<X t
  intX : IntervalIntegrable (fun s=>2/X s-intermediateJ k ρ (X s) (X s+D s)) volume 0 T
  intD : IntervalIntegrable (fun s=>-2*D s/(X s*(X s+D s))) volume 0 T
  eqX : ∀ t∈Icc (0:ℝ) T,X t=X 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/X s-intermediateJ k ρ (X s) (X s+D s)
  eqD : ∀ t∈Icc (0:ℝ) T,D t=D 0+∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s))

theorem IntermediateGapOn.restrict {k ρ T U : ℝ} {B X D : ℝ → ℝ} (h : IntermediateGapOn k ρ T B X D)
    (hU : 0≤U) (hUT : U≤T) : IntermediateGapOn k ρ U B X D := by
  have hs : Icc (0:ℝ) U⊆Icc 0 T := Icc_subset_Icc_right hUT
  have hs' : uIcc (0:ℝ) U⊆uIcc 0 T := by rw [uIcc_of_le hU,uIcc_of_le (hU.trans hUT)]; exact hs
  exact ⟨h.contX.mono hs,h.contD.mono hs,fun t ht=>h.posX t (hs ht),fun t ht=>h.posD t (hs ht),
    fun t ht=>h.strictX t ⟨ht.1,ht.2.trans hUT⟩,h.intX.mono_set hs',h.intD.mono_set hs',
    fun t ht=>h.eqX t (hs ht),fun t ht=>h.eqD t (hs ht)⟩

/-- Translation of the intermediate equation retains the true increments
of the same driver, now at a strictly positive seed. -/
theorem IntermediateGapOn.shift {k ρ T a U : ℝ} {B X D : ℝ → ℝ}
    (h : IntermediateGapOn k ρ T B X D) (ha : 0≤a) (hU : 0≤U) (hT : a+U≤T) :
    IntermediateGapOn k ρ U (fun t=>B (a+t)-B a) (fun t=>X (a+t)) (fun t=>D (a+t)) := by
  have hs : MapsTo (fun t=>a+t) (Icc (0:ℝ) U) (Icc 0 T) := fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hsub : uIcc a (a+U)⊆uIcc 0 T := by
    rw [uIcc_of_le (le_add_of_nonneg_right hU),uIcc_of_le (by linarith)]
    exact Icc_subset_Icc ha hT
  have hIX := (h.intX.mono_set hsub).comp_add_left a
  have hID := (h.intD.mono_set hsub).comp_add_left a
  rw [sub_self,add_sub_cancel_left] at hIX hID
  refine ⟨h.contX.comp (continuous_const.add continuous_id).continuousOn hs,
    h.contD.comp (continuous_const.add continuous_id).continuousOn hs,
    fun t ht=>h.posX _ (hs ht),fun t ht=>h.posD _ (hs ht),
    fun t ht=>h.strictX _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,hIX,hID,?_,?_⟩
  · intro t ht
    have he := translate_integral_equation (σ:= -Real.sqrt k) ha ht.1 (by linarith [ht.2]) h.intX
      (fun u hu=>by simpa [sub_eq_add_neg,neg_mul] using h.eqX u hu)
    simpa [sub_eq_add_neg,neg_mul] using he
  · intro t ht
    have he := translate_integral_equation (σ:=0) (B:=B) ha ht.1 (by linarith [ht.2]) h.intD
      (fun u hu=>by simpa using h.eqD u hu)
    simpa using he

/-- Two strictly separated intermediate trajectories with the same seed
and driver agree on their common finite interval. -/
theorem IntermediateGapOn.unique {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {T : ℝ≥0} {B X D U V : ℝ → ℝ} (hB : Continuous B)
    (h : IntermediateGapOn k ρ T B X D) (h' : IntermediateGapOn k ρ T B U V)
    (hx : X 0=U 0) (hd : D 0=V 0) (h0 : 0<X 0) :
    EqOn X U (Icc (0:ℝ) T) ∧ EqOn D V (Icc (0:ℝ) T) := by
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) T) : 0<X t ∧ 0<D t ∧ 0<U t ∧ 0<V t := by
    rcases ht.1.eq_or_lt with he|he
    · subst t
      exact ⟨h0,h.posD _ ht,hx ▸ h0,h'.posD _ ht⟩
    · exact ⟨h.strictX _ ⟨he,ht.2⟩,h.posD _ ht,h'.strictX _ ⟨he,ht.2⟩,h'.posD _ ht⟩
  exact intermediate_positive_unique hk hk4 hρ hB h.contX h.contD h'.contX h'.contD hp hx hd h.eqX h.eqD h'.eqX h'.eqD

/-- The finite equation only depends on the paths on its own time interval. -/
theorem IntermediateGapOn.congr {k ρ T : ℝ} {B X D U V : ℝ → ℝ}
    (h : IntermediateGapOn k ρ T B X D) (hX : EqOn X U (Icc 0 T)) (hD : EqOn D V (Icc 0 T))
    (hT : 0≤T) : IntermediateGapOn k ρ T B U V := by
  have h0 : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT⟩
  have hF : EqOn (fun s=>2/X s-intermediateJ k ρ (X s) (X s+D s))
      (fun s=>2/U s-intermediateJ k ρ (U s) (U s+V s)) (Icc 0 T) := fun t ht=>by dsimp only; rw [hX ht,hD ht]
  have hG : EqOn (fun s=>-2*D s/(X s*(X s+D s)))
      (fun s=>-2*V s/(U s*(U s+V s))) (Icc 0 T) := fun t ht=>by dsimp only; rw [hX ht,hD ht]
  refine ⟨h.contX.congr hX.symm,h.contD.congr hD.symm,
    fun t ht=>hX ht ▸ h.posX t ht,fun t ht=>hD ht ▸ h.posD t ht,
    fun t ht=>hX (Ioc_subset_Icc_self ht) ▸ h.strictX t ht,
    h.intX.congr (by rw [uIoc_of_le hT]; exact hF.mono Ioc_subset_Icc_self),
    h.intD.congr (by rw [uIoc_of_le hT]; exact hG.mono Ioc_subset_Icc_self),?_,?_⟩
  · intro t ht
    rw [←hX ht,←hX h0,h.eqX t ht]
    congr 1
    exact intervalIntegral.integral_congr (by rw [uIcc_of_le ht.1]; exact hF.mono (Icc_subset_Icc_right ht.2))
  · intro t ht
    rw [←hD ht,←hD h0,h.eqD t ht]
    congr 1
    exact intervalIntegral.integral_congr (by rw [uIcc_of_le ht.1]; exact hG.mono (Icc_subset_Icc_right ht.2))

end IGBlueprint.Lib.N3_2
