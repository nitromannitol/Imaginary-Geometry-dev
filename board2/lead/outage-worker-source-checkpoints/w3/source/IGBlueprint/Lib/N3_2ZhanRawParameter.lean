import IGBlueprint.Lib.N3_2ZhanParameterBox

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- Raw own-coordinate parameters: the two original marks, their
separation, original target derivative, determinant, remote driver and
its derivative, the two image force marks, integrated Schwarzian,
actual own-chart value and derivative, and the free physical driver. -/
def intermediateRawLog (k ρ : ℝ) (z : Fin 13→ℝ) : ℝ :=
  intermediateLogField k ρ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)
    (z 7) (z 8) (z 9) (z 10) (z 11) (z 12)

def rawToPrimitive (z : Fin 13→ℝ) : Fin 10→ℝ :=
  ![z 12-z 0,z 12-z 1,z 2,z 3,z 4,intermediateCross (z 10) (z 8) (z 7) (z 5),
    z 11,z 6,z 10-z 5,z 9]

def safeRawLog : Set (Fin 13→ℝ) :=
  {z|z 10≠z 7 ∧ z 5≠z 8 ∧ rawToPrimitive z∈safeLogPrimitive}

theorem intermediateRawLog_eq {k ρ : ℝ} (z : Fin 13→ℝ) :
    intermediateRawLog k ρ z=intermediateLogPrimitive k ρ (rawToPrimitive z) := by
  exact intermediateLogPrimitive_eq.symm

/-- On the open set with the actual nonzero determinant gaps the raw
parameter vector has a smooth primitive read. -/
theorem rawToPrimitive_smooth :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rawToPrimitive {z|z 10≠z 7 ∧ z 5≠z 8} := by
  have hcoord (i : Fin 13) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin 13→ℝ=>z i) :=
    (ContinuousLinearMap.proj i).contDiff
  have hcross : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Fin 13→ℝ=>intermediateCross (z 10) (z 8) (z 7) (z 5)) {z|z 10≠z 7 ∧ z 5≠z 8} := by
    unfold intermediateCross
    exact (((hcoord 10).sub (hcoord 8)).mul ((hcoord 5).sub (hcoord 7))).contDiffOn.div
      (((hcoord 10).sub (hcoord 7)).mul ((hcoord 5).sub (hcoord 8))).contDiffOn
      (fun z hz=>mul_ne_zero (sub_ne_zero.mpr hz.1) (sub_ne_zero.mpr hz.2))
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact ((hcoord 12).sub (hcoord 0)).contDiffOn
  · exact ((hcoord 12).sub (hcoord 1)).contDiffOn
  · exact (hcoord 2).contDiffOn
  · exact (hcoord 3).contDiffOn
  · exact (hcoord 4).contDiffOn
  · exact hcross
  · exact (hcoord 11).contDiffOn
  · exact (hcoord 6).contDiffOn
  · exact ((hcoord 10).sub (hcoord 5)).contDiffOn
  · exact (hcoord 9).contDiffOn

theorem isOpen_safeRawLog : IsOpen safeRawLog := by
  let U : Set (Fin 13→ℝ) := {z|z 10≠z 7 ∧ z 5≠z 8}
  have hU : IsOpen U := (isOpen_ne_fun (continuous_apply _) (continuous_apply _)).inter
    (isOpen_ne_fun (continuous_apply _) (continuous_apply _))
  have he : safeRawLog=U∩rawToPrimitive⁻¹' safeLogPrimitive := by ext z;simp [safeRawLog,U,and_assoc]
  rw [he]
  apply isOpen_iff_mem_nhds.2
  intro z hz
  exact inter_mem (hU.mem_nhds hz.1)
    ((rawToPrimitive_smooth.continuousOn.continuousAt (hU.mem_nhds hz.1)).eventually
      (isOpen_safeLogPrimitive.mem_nhds hz.2))

theorem intermediateRawLog_smooth {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (intermediateRawLog k ρ) safeRawLog := by
  have h := (intermediateLogPrimitive_smooth hk hk4 hρ).comp
    (rawToPrimitive_smooth.mono (fun _ hz=>⟨hz.1,hz.2.1⟩)) (fun _ hz=>hz.2.2)
  exact h.congr (fun z _=>intermediateRawLog_eq z)

end IGBlueprint.Lib.N3_2
