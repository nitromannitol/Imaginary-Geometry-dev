import IGBlueprint.Lib.N3_2OwnSeedBand

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- The time derivative of the fixed physical parameters is a
rational read of the actual driver parameter record and the two
higher own derivatives entering its Schwarzian rate. -/
def rawFixedTimeRead (z : Fin 13→ℝ) (A2 A3 : ℝ) : Fin 10→ℝ :=
  ![2/(z 0-z 12),2/(z 1-z 12),-2*z 2/((z 0-z 12)*(z 1-z 12)),
    -2*z 3/(z 1-z 12)^2,
    z 4*(-2*(z 11/(z 10-z 8)-z 11/(z 10-z 7))^2+2/(z 0-z 12)^2),
    2*(z 11)^2/(z 5-z 10),-2*(z 11)^2*z 6/(z 5-z 10)^2,
    2*(z 11)^2/(z 7-z 10),2*(z 11)^2/(z 8-z 10),
    1/4*(A2/z 11)^2-1/6*(A3/z 11)]

/-- All denominators of the positive-time variational read are
nonzero on the raw safe-domain, including the image seed gap by
the strict positive cross-ratio. -/
theorem rawFixedTimeRead_continuousOn :
    ContinuousOn (fun v : (Fin 13→ℝ)×ℝ×ℝ=>rawFixedTimeRead v.1 v.2.1 v.2.2)
      (safeRawLog×ˢ(univ : Set (ℝ×ℝ))) := by
  let K := safeRawLog×ˢ(univ : Set (ℝ×ℝ))
  have h (i : Fin 13) : ContinuousOn (fun v : (Fin 13→ℝ)×ℝ×ℝ=>v.1 i) K :=
    ((continuous_apply i).comp continuous_fst).continuousOn
  have hn (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) :
      v.1 0-v.1 12≠0 ∧ v.1 1-v.1 12≠0 ∧ v.1 10-v.1 8≠0 ∧
      v.1 10-v.1 7≠0 ∧ v.1 5-v.1 10≠0 ∧ v.1 11≠0 := by
    have hz := hv.1.2.2
    have hX := hv.1.2.1 (0:Fin 9)
    have hY := hv.1.2.1 (1:Fin 9)
    have hJ := hv.1.2.1 (6:Fin 9)
    have hAO := hv.1.2.1 (8:Fin 9)
    have hR : intermediateCross (v.1 10) (v.1 8) (v.1 7) (v.1 5)≠0 := by
      have h := hz.1
      simpa [rawToPrimitive] using h.ne'
    have hAB : v.1 10-v.1 8≠0 := by
      intro h
      apply hR
      simp [intermediateCross,h]
    exact ⟨sub_ne_zero.2 (sub_ne_zero.1 (by simpa [rawToPrimitive] using hX)).symm,
      sub_ne_zero.2 (sub_ne_zero.1 (by simpa [rawToPrimitive] using hY)).symm,hAB,
      sub_ne_zero.2 hv.1.1,
      sub_ne_zero.2 (sub_ne_zero.1 (by simpa [rawToPrimitive] using hAO)).symm,
      by simpa [rawToPrimitive] using hJ⟩
  have hX (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := (hn v hv).1
  have hY (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := (hn v hv).2.1
  have hAB (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := (hn v hv).2.2.1
  have hAC (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := (hn v hv).2.2.2.1
  have hOA (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := (hn v hv).2.2.2.2.1
  have hJ (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := (hn v hv).2.2.2.2.2
  have hCA (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := sub_ne_zero.2 (sub_ne_zero.1 (hAC v hv)).symm
  have hBA (v : (Fin 13→ℝ)×ℝ×ℝ) (hv : v∈K) := sub_ne_zero.2 (sub_ne_zero.1 (hAB v hv)).symm
  apply continuousOn_pi.2
  intro i
  fin_cases i <;> simp only [rawFixedTimeRead,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  · exact continuousOn_const.div ((h 0).sub (h 12)) hX
  · exact continuousOn_const.div ((h 1).sub (h 12)) hY
  · exact ((h 2).const_mul (-2)).div (((h 0).sub (h 12)).mul ((h 1).sub (h 12)))
      (fun v hv=>mul_ne_zero (hX v hv) (hY v hv))
  · exact ((h 3).const_mul (-2)).div (((h 1).sub (h 12)).pow 2) (fun v hv=>pow_ne_zero _ (hY v hv))
  · exact (h 4).mul (((((h 11).div ((h 10).sub (h 8)) hAB).sub
      ((h 11).div ((h 10).sub (h 7)) hAC)).pow 2).const_mul (-2)).add
      (continuousOn_const.div (((h 0).sub (h 12)).pow 2) (fun v hv=>pow_ne_zero _ (hX v hv))))
  · exact (((h 11).pow 2).const_mul 2).div ((h 5).sub (h 10)) hOA
  · exact ((((h 11).pow 2).const_mul (-2)).mul (h 6)).div (((h 5).sub (h 10)).pow 2)
      (fun v hv=>pow_ne_zero _ (hOA v hv))
  · exact (((h 11).pow 2).const_mul 2).div ((h 7).sub (h 10)) hCA
  · exact (((h 11).pow 2).const_mul 2).div ((h 8).sub (h 10)) hBA
  · exact ((((continuous_fst.comp continuous_snd).continuousOn.div (h 11) hJ).pow 2).const_mul (1/4)).sub
      (((continuous_snd.comp continuous_snd).continuousOn.div (h 11) hJ).const_mul (1/6))

/-- Compact driver bands and the native derivative bounds therefore
control the fixed time vector by one deterministic number. -/
theorem raw_fixed_time_uniform_bound {δ M C : ℝ} (hδ : 0<δ) :
    ∃ L≥0,∀ z∈rawSafeBand δ M,∀ u v : ℝ,|u|≤C→|v|≤C→‖rawFixedTimeRead z u v‖≤L := by
  let K := rawSafeBand δ M×ˢ(Icc (-C) C×ˢIcc (-C) C)
  have hK : IsCompact K := (rawSafeBand_isCompact hδ).prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K⊆safeRawLog×ˢ(univ : Set (ℝ×ℝ)) := fun z hz=>⟨rawSafeBand_subset hδ hz.1,mem_univ _⟩
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn (rawFixedTimeRead_continuousOn.mono hsub)
  exact ⟨|L|,abs_nonneg L,fun z hz u v hu hv=>(hL (z,u,v) ⟨hz,abs_le.1 hu,abs_le.1 hv⟩).trans (le_abs_self L)⟩

end IGBlueprint.Lib.N3_2
