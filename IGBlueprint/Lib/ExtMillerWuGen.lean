import IGBlueprint.Lib.ExtMillerWuGrow
import InteractingSLE.Spec.Ito.Localize
import InteractingSLE.Spec.Ito.Observable

/-!
# Miller–Wu, boundary dimension: generator of the power functions

The test functions are `exp ℓ · b^p · A^e` with `b = z - r β`, `A = z' - r β`, where `ℓ, z, z'` have
finite variation and `β` is the Brownian motion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE.Ito

namespace IGBlueprint.Lib.ExtMillerWu

/-- The space of finite variation coordinates `(ℓ, z, z')`. -/
abbrev Co := ℝ × ℝ × ℝ

/-- `exp ℓ · (z - r β)^p · (z' - r β)^e`. -/
def Phi (r p e : ℝ) (P : Co × ℝ) : ℝ :=
  Real.exp (P.1.1 + p * Real.log (P.1.2.1 - r * P.2) + e * Real.log (P.1.2.2 - r * P.2))

/-- The region where both distances are positive. -/
def Upos (r : ℝ) : Set (Co × ℝ) := {P | 0 < P.1.2.1 - r * P.2 ∧ 0 < P.1.2.2 - r * P.2}

theorem isOpen_Upos (r : ℝ) : IsOpen (Upos r) := by
  have h1 : Continuous fun P : Co × ℝ => P.1.2.1 - r * P.2 := by fun_prop
  have h2 : Continuous fun P : Co × ℝ => P.1.2.2 - r * P.2 := by fun_prop
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)

theorem contDiffOn_Phi (r p e : ℝ) : ContDiffOn ℝ 3 (Phi r p e) (Upos r) := by
  refine ContDiffOn.exp ?_
  refine ContDiffOn.add (ContDiffOn.add ?_ ?_) ?_
  · exact (contDiff_fst.comp contDiff_fst).contDiffOn
  · refine contDiffOn_const.mul (ContDiffOn.log ?_ fun P hP => (hP.1).ne')
    exact (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).sub
      (contDiff_const.mul contDiff_snd)).contDiffOn
  · refine contDiffOn_const.mul (ContDiffOn.log ?_ fun P hP => (hP.2).ne')
    exact (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).sub
      (contDiff_const.mul contDiff_snd)).contDiffOn

theorem itoGen_Phi {r p e : ℝ} {P : Co × ℝ} (hP : P ∈ Upos r) (v : Co) :
    itoGen (Phi r p e) P v = Phi r p e P * (v.1 + p * v.2.1 / (P.1.2.1 - r * P.2) +
      e * v.2.2 / (P.1.2.2 - r * P.2) + r ^ 2 / 2 * (p * (p - 1) / (P.1.2.1 - r * P.2) ^ 2 +
      2 * p * e / ((P.1.2.1 - r * P.2) * (P.1.2.2 - r * P.2)) +
      e * (e - 1) / (P.1.2.2 - r * P.2) ^ 2)) := by
  obtain ⟨⟨l, z, z'⟩, β⟩ := P
  obtain ⟨v1, v2, v3⟩ := v
  have hU : Upos r ∈ 𝓝 (((l, z, z'), β) : Co × ℝ) := (isOpen_Upos r).mem_nhds hP
  have hC := (contDiffOn_Phi r p e).contDiffAt hU
  obtain ⟨h1, h2⟩ := hP
  simp only at h1 h2
  have dlin : ∀ y : ℝ, HasDerivAt (fun y : ℝ => z - r * y) (-r) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul r).const_sub z
  have dlin' : ∀ y : ℝ, HasDerivAt (fun y : ℝ => z' - r * y) (-r) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul r).const_sub z'
  have hfst : partialFst (Phi r p e) ((l, z, z'), β) (v1, v2, v3) =
      Phi r p e ((l, z, z'), β) * (v1 + p * v2 / (z - r * β) + e * v3 / (z' - r * β)) := by
    refine partialFst_eq_of_hasDerivAt (hC.differentiableAt (by norm_num)) ?_
    have a1 : HasDerivAt (fun t : ℝ => l + t * v1) v1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v1).const_add l
    have a2 : HasDerivAt (fun t : ℝ => z + t * v2 - r * β) v2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v2).const_add z).sub_const (r * β)
    have a3 : HasDerivAt (fun t : ℝ => z' + t * v3 - r * β) v3 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v3).const_add z').sub_const (r * β)
    have b2 := (a2.log (by simpa using h1.ne')).const_mul p
    have b3 := (a3.log (by simpa using h2.ne')).const_mul e
    have := ((a1.add b2).add b3).exp
    simp only [zero_mul, add_zero, Pi.add_apply] at this
    refine this.congr_deriv ?_
    simp only [Phi]
    ring
  have hsnd1 : ∀ y : ℝ, 0 < z - r * y → 0 < z' - r * y →
      partialSnd (Phi r p e) ((l, z, z'), y) =
        Phi r p e ((l, z, z'), y) * (-r * (p / (z - r * y) + e / (z' - r * y))) := by
    intro y hy1 hy2
    have hC' := (contDiffOn_Phi r p e).contDiffAt
      ((isOpen_Upos r).mem_nhds (show ((l, z, z'), y) ∈ Upos r from ⟨hy1, hy2⟩))
    refine partialSnd_eq_of_hasDerivAt (hC'.differentiableAt (by norm_num)) ?_
    have b2 := ((dlin y).log hy1.ne').const_mul p
    have b3 := ((dlin' y).log hy2.ne').const_mul e
    have := (((hasDerivAt_const y l).add b2).add b3).exp
    simp only [Pi.add_apply] at this
    refine this.congr_deriv ?_
    simp only [Phi]
    ring
  have hsnd : partialSndSnd (Phi r p e) ((l, z, z'), β) = Phi r p e ((l, z, z'), β) * (r ^ 2 *
      (p * (p - 1) / (z - r * β) ^ 2 + 2 * p * e / ((z - r * β) * (z' - r * β)) +
        e * (e - 1) / (z' - r * β) ^ 2)) := by
    refine partialSndSnd_eq_of_hasDerivAt (hC.of_le (by norm_num))
      (g := fun y => Phi r p e ((l, z, z'), y) * (-r * (p / (z - r * y) + e / (z' - r * y)))) ?_ ?_
    · have e1 : ∀ᶠ y in 𝓝 β, 0 < z - r * y :=
        (dlin β).continuousAt.eventually (lt_mem_nhds h1)
      have e2 : ∀ᶠ y in 𝓝 β, 0 < z' - r * y :=
        (dlin' β).continuousAt.eventually (lt_mem_nhds h2)
      filter_upwards [e1, e2] with y hy1 hy2 using hsnd1 y hy1 hy2
    · have b2 := ((dlin β).log h1.ne').const_mul p
      have b3 := ((dlin' β).log h2.ne').const_mul e
      have c1 := (((hasDerivAt_const β l).add b2).add b3).exp
      have c2 := ((hasDerivAt_const β p).div (dlin β) h1.ne').add
        ((hasDerivAt_const β e).div (dlin' β) h2.ne')
      have := c1.mul (c2.const_mul (-r))
      simp only [Pi.add_apply, Pi.div_apply] at this
      refine this.congr_deriv ?_
      simp only [Phi]
      field_simp
      ring
  rw [itoGen, hfst, hsnd]
  ring

end IGBlueprint.Lib.ExtMillerWu
