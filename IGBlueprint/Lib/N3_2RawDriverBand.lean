import IGBlueprint.Lib.N3_2RawSafeBand
import IGBlueprint.Lib.N3_2ZhanFixedParameter
import IGBlueprint.Lib.N3_2CornerScalarBounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2

/-- The positive frozen-time driver raw parameters lie in a single
closed safe band when the two actual seed gaps are bounded below.
The cross-ratio bound is obtained from the actual seed slopes,
so its distance from zero survives the own positive-time band. -/
theorem raw_driver_band_of_corner {D : IntermediateCorner}
    {x V Q J l M g γ : ℝ}
    (hl : 0<l) (hM : 0<M) (hg : 0<g) (hγ : 0<γ)
    (hX : g≤|x-V|) (hY : l≤|x-Q|) (hZ : l≤|V-Q|) (hJ : J∈Icc l M)
    (hx : |x|≤M) (hV : |V|≤M) (hQ : |Q|≤M)
    (hAB : D.A≤D.B) (hBC : γ≤D.C-D.B) (hCO : D.C≤D.O)
    (hA : |D.A|≤M) (hB : |D.B|≤M) (hC : |D.C|≤M) (hO : |D.O|≤M)
    (hA1 : D.A1∈Icc l M) (hB1 : D.B1∈Icc l M)
    (hC1 : D.C1∈Icc l M) (hO1 : D.O1∈Icc l M) (hF : |D.logF|≤M)
    {g₂ L₁ L₂ : ℝ} (hg₂ : 0<g₂) (hL₁ : l≤L₁) (hL₂ : l≤L₂)
    (hs₁ : |D.A-D.B|=|x-V|*L₁) (hs₂ : |D.O-D.C|=g₂*L₂) :
    let δ := min g (min l (min γ (min (l^2/(2*M)^2)
      (min ((g*g₂*l^2)/(2*M)^2) (γ^2/(2*M)^2)))))
    let L := max (2*M) (M^2/γ^2)
    0<δ ∧ ![V,Q,V-Q,J,D.det,D.O,D.O1,D.C,D.B,D.logF,D.A,D.A1,x]∈rawSafeBand δ L := by
  intro δ L
  have hδ : 0<δ := by dsimp [δ];positivity
  have hlδ : δ≤l := (min_le_right _ _).trans (min_le_left _ _)
  have hgδ : δ≤g := min_le_left _ _
  have hγδ : δ≤γ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdetδ : δ≤l^2/(2*M)^2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRδ : δ≤g*g₂*l^2/(2*M)^2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hRδ' : δ≤γ^2/(2*M)^2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hdet,hnoise,hE,hR,hExp⟩ := protected_corner_scalar_bounds hl hM hγ hAB hBC hCO
    hA hB hC hO hA1 hB1 hC1 hO1 hF
  have hBC' : D.B<D.C := by linarith
  have hcross := intermediate_cross_eq_slopes hAB hBC' hCO hs₁ hs₂
  have hRlo : g*g₂*l^2/(2*M)^2≤D.cross := by
    rw [hcross]
    have hnum : g*g₂*l^2≤(|x-V|*L₁)*(g₂*L₂) := by
      have h1 := mul_le_mul hX hL₁ hl.le ((hg.trans_le hX).le)
      have h2 := mul_le_mul_of_nonneg_left hL₂ hg₂.le
      nlinarith only [mul_le_mul h1 h2 (by positivity : 0≤g₂*l)
        (show 0≤|x-V|*L₁ from mul_nonneg (abs_nonneg _) (hl.trans_le hL₁).le)]
    exact div_le_div₀ (by positivity) hnum ((sq_pos_of_pos hγ).trans_le hE.1) hE.2
  let z : Fin 13→ℝ := ![V,Q,V-Q,J,D.det,D.O,D.O1,D.C,D.B,D.logF,D.A,D.A1,x]
  have hAC : δ≤|D.A-D.C| := by rw [abs_of_neg (sub_neg.2 (hAB.trans_lt hBC'))];linarith
  have hOB : δ≤|D.O-D.B| := by rw [abs_of_pos (sub_pos.2 (hBC'.trans_le hCO))];linarith
  have hAO : δ≤|D.A-D.O| := by rw [abs_of_neg (sub_neg.2 (hAB.trans_lt (hBC'.trans_le hCO)))];linarith
  have hL : M≤L := by dsimp [L];exact (by linarith : M≤2*M).trans (le_max_left _ _)
  have hz : z∈closedBall 0 L := by
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (show 0≤L from hM.le.trans hL)]
    intro i
    fin_cases i <;> simp [z,Real.norm_eq_abs]
    · exact hV.trans hL
    · exact hQ.trans hL
    · exact ((by simpa [sub_eq_add_neg] using abs_add_le V (-Q)) : |V-Q|≤|V|+|Q|).trans
        ((by linarith : |V|+|Q|≤2*M).trans (le_max_left _ _))
    · rw [abs_of_pos (hl.trans_le hJ.1)];exact hJ.2.trans hL
    · rw [abs_of_pos ((by positivity : 0<l^2/(2*M)^2).trans_le hdet.1)]
      exact hdet.2.trans (le_max_right _ _)
    · exact hO.trans hL
    · rw [abs_of_pos (hl.trans_le hO1.1)];exact hO1.2.trans hL
    · exact hC.trans hL
    · exact hB.trans hL
    · exact hF.trans hL
    · exact hA.trans hL
    · rw [abs_of_pos (hl.trans_le hA1.1)];exact hA1.2.trans hL
    · exact hx.trans hL
  refine ⟨hδ,⟨⟨hz,by simpa [z] using And.intro hAC hOB⟩,?_⟩⟩
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i <;> simp [rawToPrimitive,z,IntermediateCorner.cross]
    · exact hgδ.trans hX
    · exact hlδ.trans hY
    · exact hlδ.trans hZ
    · rw [abs_of_pos (hl.trans_le hJ.1)];exact hlδ.trans hJ.1
    · rw [abs_of_pos ((by positivity : 0<l^2/(2*M)^2).trans_le hdet.1)]
      exact hdetδ.trans hdet.1
    · rw [abs_of_nonneg hR.1];exact hRδ.trans hRlo
    · rw [abs_of_pos (hl.trans_le hA1.1)];exact hlδ.trans hA1.1
    · rw [abs_of_pos (hl.trans_le hO1.1)];exact hlδ.trans hO1.1
    · exact hAO
  · change D.cross∈Icc δ (1-δ)
    exact ⟨hRδ.trans hRlo,hR.2.trans (sub_le_sub_left hRδ' 1)⟩

end IGBlueprint.Lib.N3_2
