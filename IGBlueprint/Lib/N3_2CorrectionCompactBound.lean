import IGBlueprint.Lib.N3_2SecondSlopeRegularity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open scoped Classical

/-- The extended correction has a uniform deterministic bound
when its ten actual parameters are bounded and the five genuine
denominators stay separated from zero. The own seed gap is absent
from this denominator list. -/
theorem intermediate_correction_compact_bound {k ρ l M Rmax : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hl : 0<l) (hR0 : 0≤Rmax) (hR1 : Rmax<1) :
    ∃ C≥0,∀ R A1 A2 E0 Ejk Ekj Ekk Y D1 D2 : ℝ,
      R∈Icc 0 Rmax→
      |A1|≤M→|A2|≤M→|E0|≤M→|Ejk|≤M→|Ekj|≤M→|Ekk|≤M→|Y|≤M→|D1|≤M→|D2|≤M→
      l≤|A1|→l≤|E0|→l≤|Ejk|→l≤|Ekj|→l≤|Y|→l≤|D1|→
      |intermediateCorrectionExt k ρ R A1 A2 E0 Ejk Ekj Ekk Y D1 D2|≤C := by
  let I : Finset (Fin 10) := {1,3,4,5,7,8}
  let K : Set (Fin 10→ℝ) := Set.pi univ (fun i=>if i=0 then Icc 0 Rmax else
    if i∈I then Icc (-M) M∩{x|l≤|x|} else Icc (-M) M)
  have hK : IsCompact K := isCompact_pi_infinite fun i=>by
    split_ifs
    · exact isCompact_Icc
    · exact isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    · exact isCompact_Icc
  have hR : MapsTo (fun v : Fin 10→ℝ=>v 0) K (Ico 0 1) := by
    intro v hv
    have hh := hv 0 (mem_univ _)
    rw [if_pos rfl] at hh
    exact ⟨hh.1,hh.2.trans_lt hR1⟩
  have hn (i : Fin 10) (hi : i∈I) (hi0 : i≠0) (v : Fin 10→ℝ) (hv : v∈K) : v i≠0 := by
    have h := hv i (mem_univ _)
    rw [if_neg hi0,if_pos hi] at h
    exact abs_pos.1 (hl.trans_le h.2)
  let f (v : Fin 10→ℝ) := intermediateCorrectionExt k ρ (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  have hf : ContinuousOn f K := intermediateCorrectionExt_continuousOn hk hk4 hρ
    (continuous_apply 0).continuousOn (continuous_apply 1).continuousOn (continuous_apply 2).continuousOn
    (continuous_apply 3).continuousOn (continuous_apply 4).continuousOn (continuous_apply 5).continuousOn
    (continuous_apply 6).continuousOn (continuous_apply 7).continuousOn (continuous_apply 8).continuousOn
    (continuous_apply 9).continuousOn hR
    (hn 1 (by decide) (by decide)) (hn 3 (by decide) (by decide))
    (hn 4 (by decide) (by decide)) (hn 5 (by decide) (by decide))
    (hn 7 (by decide) (by decide)) (hn 8 (by decide) (by decide))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨|C|,abs_nonneg C,?_⟩
  intro R A1 A2 E0 Ejk Ekj Ekk Y D1 D2 hR' hA1 hA2 hE0 hEjk hEkj hEkk hY hD1 hD2
    hlA1 hlE0 hlEjk hlEkj hlY hlD1
  let v : Fin 10→ℝ := ![R,A1,A2,E0,Ejk,Ekj,Ekk,Y,D1,D2]
  have hv : v∈K := by
    intro i hi
    fin_cases i <;> simp [v,I,hR',abs_le.1 hA1,abs_le.1 hA2,abs_le.1 hE0,
      abs_le.1 hEjk,abs_le.1 hEkj,abs_le.1 hEkk,abs_le.1 hY,abs_le.1 hD1,abs_le.1 hD2,
      hlA1,hlE0,hlEjk,hlEkj,hlY,hlD1]
  exact (by simpa [f,v,Real.norm_eq_abs] using hC v hv).trans (le_abs_self C)

end IGBlueprint.Lib.N3_2
