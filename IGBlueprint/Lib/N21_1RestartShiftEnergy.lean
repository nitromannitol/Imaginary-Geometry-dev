import IGBlueprint.Lib.N21_1RestartIntervalSum

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- Translating a half-line integral to a new clock origin. -/
theorem restart_integral_translate (s : ℝ) (f : ℝ → ℝ) :
    (∫ u in Ioi s,f u)=∫ u in Ioi 0,f (s+u) := by
  have hpres : MeasurePreserving (fun u : ℝ => s+u) volume volume := measurePreserving_add_left volume s
  have hme : MeasurableEmbedding (fun u : ℝ => s+u) := (Homeomorph.addLeft s).measurableEmbedding
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,← hpres.integral_comp hme]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    by_cases hu : 0<u
    · simp only [Function.comp_apply,indicator_of_mem (show s+u∈Ioi s by simp [hu]),indicator_of_mem (show u∈Ioi (0:ℝ) from hu)]
    · simp [indicator_of_notMem (show s+u∉Ioi s by simpa using hu),indicator_of_notMem (show u∉Ioi (0:ℝ) from hu)]

/-- Step functions started past the old clock agree with the retained
part of the old grid step function. -/
theorem restart_oldStep (n : ℕ) (g : ℝ → ℝ) (S : ℝ≥0) (u : ℝ) :
    (∑ i : Fin ((n+1)^2), (Ioc (max (S:ℝ) (grid n i)) (max (S:ℝ) (grid n (i+1)))).indicator (fun _ => avgB n g i) u) =
      (Ioi (S:ℝ)).indicator (stepF n g) u := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (Ioc (max (S:ℝ) (grid n i)) (max (S:ℝ) (grid n (i+1)))).indicator (fun _ => avgB n g i) u)]
  by_cases hu : (S:ℝ)<u
  · rw [indicator_of_mem (show u∈Ioi (S:ℝ) from hu)]
    unfold stepF
    apply Finset.sum_congr rfl
    intro i hi
    have he : u∈Ioc (max (S:ℝ) (grid n i)) (max (S:ℝ) (grid n (i+1))) ↔ u∈Ioc (grid n i) (grid n (i+1)) := by
      simp only [mem_Ioc,max_lt_iff,le_max_iff]
      exact ⟨fun h => ⟨h.1.2,h.2.resolve_left (not_le_of_gt hu)⟩,fun h => ⟨⟨hu,h.1⟩,Or.inr h.2⟩⟩
    simp only [indicator,he]
  · rw [indicator_of_notMem (show u∉Ioi (S:ℝ) from hu)]
    apply Finset.sum_eq_zero
    intro i hi
    exact indicator_of_notMem (fun h => hu ((le_max_left _ _).trans_lt h.1)) _

/-- The shifted grid step is the translated relative-clock step,
including the zero extension before the restart. -/
theorem restart_newStep (n : ℕ) (g : ℝ → ℝ) (S : ℝ≥0) (u : ℝ) :
    (∑ i : Fin ((n+1)^2), (Ioc ((S:ℝ)+grid n i) ((S:ℝ)+grid n (i+1))).indicator (fun _ => avgB n g i) u) =
      (Ioi (S:ℝ)).indicator (fun v => stepF n g (v-(S:ℝ))) u := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (Ioc ((S:ℝ)+grid n i) ((S:ℝ)+grid n (i+1))).indicator (fun _ => avgB n g i) u)]
  by_cases hu : (S:ℝ)<u
  · rw [indicator_of_mem (show u∈Ioi (S:ℝ) from hu)]
    unfold stepF
    apply Finset.sum_congr rfl
    intro i hi
    have he : u∈Ioc ((S:ℝ)+grid n i) ((S:ℝ)+grid n (i+1)) ↔ u-(S:ℝ)∈Ioc (grid n i) (grid n (i+1)) := by
      simp only [mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [indicator,he]
  · rw [indicator_of_notMem (show u∉Ioi (S:ℝ) from hu)]
    apply Finset.sum_eq_zero
    intro i hi
    exact indicator_of_notMem (fun h => hu ((le_add_of_nonneg_right (grid_nonneg n i)).trans_lt h.1)) _

/-- Translate square-integrability along the new clock origin. -/
theorem restart_integrable_translate {s : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun u => f (u-s)) (Ioi s) := by
  have hp : MeasurePreserving (fun u : ℝ => -s+u) volume volume := measurePreserving_add_left volume (-s)
  have he : MeasurableEmbedding (fun u : ℝ => -s+u) := (Homeomorph.addLeft (-s)).measurableEmbedding
  have h := (hp.integrableOn_comp_preimage he (f := f) (s := Ioi 0)).2 hf
  have hpre : (fun u : ℝ => -s+u) ⁻¹' Ioi 0=Ioi s := by ext u; simp
  rw [hpre] at h
  exact h.congr_fun (fun u _ => congrArg f (by ring)) measurableSet_Ioi

/-- The difference of the two shifted step approximations is bounded by
both approximation errors on the positive half-line. -/
theorem restart_step_error {g k : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioi 0)))
    (hk : MemLp k 2 (volume.restrict (Ioi 0))) (S : ℝ≥0) (he : ∀ u>0,k u=g ((S:ℝ)+u)) (n : ℕ) (A : Set ℝ) (_hA : MeasurableSet A) :
    (∫ u in A, ((Ioi (S:ℝ)).indicator (fun v => stepF n g v-stepF n k (v-(S:ℝ))) u)^2)≤
      2*(∫ u in Ioi 0,(stepF n g u-g u)^2)+2*∫ u in Ioi 0,(stepF n k u-k u)^2 := by
  have hgS : MemLp (stepF n g) 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq (measurable_stepF n g).aestronglyMeasurable).2 (integrable_stepF_sq n g).integrableOn
  have hkS : MemLp (stepF n k) 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq (measurable_stepF n k).aestronglyMeasurable).2 (integrable_stepF_sq n k).integrableOn
  have hsub : Ioi (S:ℝ)⊆Ioi 0 := fun _ hu => S.2.trans_lt hu
  let f (u : ℝ) := stepF n g u-g u
  let l (u : ℝ) := stepF n k u-k u
  have hf0 : IntegrableOn (fun u => f u^2) (Ioi 0) := (hgS.sub hg).integrable_sq
  have hfi : IntegrableOn (fun u => f u^2) (Ioi (S:ℝ)) := hf0.mono_set hsub
  have hli : IntegrableOn (fun u => l (u-(S:ℝ)) ^2) (Ioi (S:ℝ)) := restart_integrable_translate (hkS.sub hk).integrable_sq
  have hm : MemLp (fun u => stepF n g u-stepF n k (u-(S:ℝ))) 2 (volume.restrict (Ioi (S:ℝ))) := by
    have h1 := hgS.mono_measure (Measure.restrict_mono hsub le_rfl)
    have h2 : MemLp (fun u => stepF n k (u-(S:ℝ))) 2 (volume.restrict (Ioi (S:ℝ))) :=
      (memLp_two_iff_integrable_sq ((measurable_stepF n k).comp (measurable_id.sub_const _)).aestronglyMeasurable).2
        (restart_integrable_translate hkS.integrable_sq)
    exact h1.sub h2
  have hm' := ((memLp_indicator_iff_restrict measurableSet_Ioi).2 hm).integrable_sq
  have hd : ∫ u in Ioi (S:ℝ),(stepF n g u-stepF n k (u-(S:ℝ)))^2≤
      2*(∫ u in Ioi (S:ℝ),f u^2)+2*∫ u in Ioi (S:ℝ),l (u-(S:ℝ))^2 := by
    rw [← integral_two_add hfi hli]
    apply setIntegral_mono_on hm.integrable_sq ((hfi.const_mul 2).add (hli.const_mul 2)) measurableSet_Ioi
    intro u hu
    have h : k (u-(S:ℝ))=g u := by
      have hp : 0<u-(S:ℝ) := sub_pos.2 hu
      simpa only [add_sub_cancel] using he _ hp
    dsimp [f,l]
    rw [h]
    nlinarith [sq_nonneg (stepF n g u + stepF n k (u-(S:ℝ))-2*g u)]
  calc _ ≤ ∫ u, ((Ioi (S:ℝ)).indicator (fun v => stepF n g v-stepF n k (v-(S:ℝ))) u)^2 :=
        setIntegral_le_integral hm' (ae_of_all _ fun _ => sq_nonneg _)
    _ = ∫ u in Ioi (S:ℝ),(stepF n g u-stepF n k (u-(S:ℝ)))^2 := by
      rw [← integral_indicator measurableSet_Ioi];apply integral_congr_ae
      exact ae_of_all _ fun u => by by_cases hu : u∈Ioi (S:ℝ) <;> simp [hu]
    _ ≤ _ := by
      apply hd.trans
      have hle : (∫ u in Ioi (S:ℝ),f u^2)≤∫ u in Ioi 0,f u^2 :=
        setIntegral_mono_set (hgS.sub hg).integrable_sq (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub)
      have he' : (∫ u in Ioi (S:ℝ),l (u-(S:ℝ))^2)=∫ u in Ioi 0,l u^2 := by
        rw [restart_integral_translate]
        apply integral_congr_ae
        exact ae_of_all _ fun u => by change l ((S:ℝ)+u-(S:ℝ))^2=l u^2; rw [add_sub_cancel_left]
      dsimp [f,l] at hle he' ⊢
      linarith

end IGBlueprint.Lib.N21_1Pair
