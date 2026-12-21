import IGBlueprint.Lib.N3_2ZhanGapOn

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2

/-- Concatenate a prefix and an actual shifted suffix at a deterministic
time. Both drifts are retained on their respective intervals. -/
theorem glue_scalar_equation {X U B f g F : ℝ → ℝ} {a T σ : ℝ}
    (ha : 0≤a) (hT : a≤T) (hX : X a=U 0)
    (hI : IntervalIntegrable f volume 0 a) (hJ : IntervalIntegrable g volume 0 (T-a))
    (hF : EqOn f F (Icc 0 a)) (hG : EqOn (fun t=>g (t-a)) F (Icc a T))
    (hpre : ∀ t∈Icc 0 a,X t=X 0+σ*B t+∫ s in (0:ℝ)..t,f s)
    (hpost : ∀ t∈Icc 0 (T-a),U t=U 0+σ*(B (a+t)-B a)+∫ s in (0:ℝ)..t,g s) :
    IntervalIntegrable F volume 0 T ∧
    ∀ t∈Icc 0 T,(if t≤a then X t else U (t-a))=X 0+σ*B t+∫ s in (0:ℝ)..t,F s := by
  have hI' : IntervalIntegrable F volume 0 a := hI.congr (by rw [uIoc_of_le ha]; exact hF.mono Ioc_subset_Icc_self)
  have hJ' := hJ.comp_sub_right a
  rw [zero_add,sub_add_cancel] at hJ'
  have hJ'' : IntervalIntegrable F volume a T := hJ'.congr (by rw [uIoc_of_le hT]; exact hG.mono Ioc_subset_Icc_self)
  refine ⟨hI'.trans hJ'',fun t ht=>?_⟩
  by_cases ht' : t≤a
  · rw [if_pos ht',hpre t ⟨ht.1,ht'⟩,intervalIntegral.integral_congr (by rw [uIcc_of_le ht.1]; exact hF.mono (Icc_subset_Icc_right ht'))]
  · have hta := le_of_not_ge ht'
    have hpre' := hpre a ⟨ha,le_rfl⟩
    have hpost' := hpost (t-a) ⟨sub_nonneg.mpr hta,sub_le_sub_right ht.2 _⟩
    have h1 : (∫ s in (0:ℝ)..a,f s)=∫ s in (0:ℝ)..a,F s :=
      intervalIntegral.integral_congr (by rw [uIcc_of_le ha]; exact hF)
    have h2 : (∫ s in (0:ℝ)..(t-a),g s)=∫ s in a..t,F s := by
      have H := intervalIntegral.integral_comp_add_left (f:=fun s=>g (s-a)) (a:=0) (b:=t-a) a
      simp only [add_zero,add_sub_cancel_left,show a+(t-a)=t by ring] at H
      rw [H]
      exact intervalIntegral.integral_congr (by rw [uIcc_of_le hta]; exact hG.mono (Icc_subset_Icc_right ht.2))
    have hsplit : (∫ s in (0:ℝ)..a,F s)+(∫ s in a..t,F s)=∫ s in (0:ℝ)..t,F s :=
      intervalIntegral.integral_add_adjacent_intervals hI'
        (hJ''.mono_set (by rw [uIcc_of_le hta,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2))
    rw [if_neg ht',hpost',show a+(t-a)=t by ring,←hX,hpre',h1,h2,←hsplit]
    ring

/-- The actual gap equation survives the splice, with no new stopping
condition at the deterministic strictly positive seed. -/
theorem IntermediateGapOn.glue {k ρ a T : ℝ} {B X D U V : ℝ → ℝ}
    (ha : 0<a) (hT : a≤T) (h : IntermediateGapOn k ρ a B X D)
    (h' : IntermediateGapOn k ρ (T-a) (fun t=>B (a+t)-B a) U V)
    (hx : X a=U 0) (hd : D a=V 0) :
    IntermediateGapOn k ρ T B
      (fun t=>if t≤a then X t else U (t-a)) (fun t=>if t≤a then D t else V (t-a)) := by
  let X' := fun t=>if t≤a then X t else U (t-a)
  let D' := fun t=>if t≤a then D t else V (t-a)
  have h1 (t : ℝ) (ht : t∈Icc 0 a) : X' t=X t ∧ D' t=D t := by simp [X',D',ht.2]
  have h2 (t : ℝ) (ht : t∈Icc a T) : X' t=U (t-a) ∧ D' t=V (t-a) := by
    rcases ht.1.eq_or_lt with he|he
    · subst t; simp [X',D',hx,hd]
    · simp [X',D',not_le.2 he]
  have hUnion : Icc (0:ℝ) a∪Icc a T=Icc 0 T := Icc_union_Icc_eq_Icc ha.le hT
  have hmap : MapsTo (fun t=>t-a) (Icc a T) (Icc 0 (T-a)) :=
    fun t ht=>⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩
  have hXc : ContinuousOn X' (Icc 0 T) := by
    rw [←hUnion,continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨h.contX.congr fun t ht=>(h1 t ht).1,
      (h'.contX.comp (continuous_id.sub continuous_const).continuousOn hmap).congr fun t ht=>(h2 t ht).1⟩
  have hDc : ContinuousOn D' (Icc 0 T) := by
    rw [←hUnion,continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨h.contD.congr fun t ht=>(h1 t ht).2,
      (h'.contD.comp (continuous_id.sub continuous_const).continuousOn hmap).congr fun t ht=>(h2 t ht).2⟩
  have hpos (t : ℝ) (ht : t∈Icc (0:ℝ) T) : 0≤X' t ∧ 0<D' t ∧ (0<t → 0<X' t) := by
    by_cases hta : t≤a
    · simpa [X',D',hta] using ⟨h.posX t ⟨ht.1,hta⟩,h.posD t ⟨ht.1,hta⟩,fun htp=>h.strictX t ⟨htp,hta⟩⟩
    · have hz : t-a∈Ioc (0:ℝ) (T-a) := ⟨by linarith,by linarith [ht.2]⟩
      simpa [X',D',hta] using ⟨(h'.strictX _ hz).le,h'.posD _ (Ioc_subset_Icc_self hz),fun _=>h'.strictX _ hz⟩
  have hX' := glue_scalar_equation (σ:= -Real.sqrt k) (B:=B) (X:=X) (U:=U)
    (F:=fun s=>2/X' s-intermediateJ k ρ (X' s) (X' s+D' s)) ha.le hT hx h.intX h'.intX
    (fun t ht=>by simp only [(h1 t ht).1,(h1 t ht).2])
    (fun t ht=>by simp only [(h2 t ht).1,(h2 t ht).2])
    (fun t ht=>by simpa [sub_eq_add_neg,neg_mul] using h.eqX t ht)
    (fun t ht=>by simpa [sub_eq_add_neg,neg_mul] using h'.eqX t ht)
  have hD' := glue_scalar_equation (σ:=0) (B:=B) (X:=D) (U:=V)
    (F:=fun s=>-2*D' s/(X' s*(X' s+D' s))) ha.le hT hd h.intD h'.intD
    (fun t ht=>by simp only [(h1 t ht).1,(h1 t ht).2])
    (fun t ht=>by simp only [(h2 t ht).1,(h2 t ht).2])
    (fun t ht=>by simpa using h.eqD t ht) (fun t ht=>by simpa using h'.eqD t ht)
  exact ⟨hXc,hDc,fun t ht=>(hpos t ht).1,fun t ht=>(hpos t ht).2.1,
    fun t ht=>(hpos t (Ioc_subset_Icc_self ht)).2.2 ht.1,hX'.1,hD'.1,
    fun t ht=>by simpa [X',D',ha.le,sub_eq_add_neg,neg_mul] using hX'.2 t ht,
    fun t ht=>by simpa [X',D',ha.le] using hD'.2 t ht⟩

end IGBlueprint.Lib.N3_2
