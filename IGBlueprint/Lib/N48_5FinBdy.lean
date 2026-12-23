import IGBlueprint.Lib.N48_5FinExt
import IGBlueprint.Lib.N49_1FinSur
import IGBlueprint.Lib.N49_1FinMrk
import IGBlueprint.Lib.N49_1FinSam
import IGBlueprint.Lib.N49_3FinHlf
import IGBlueprint.Lib.N51_3FinSep

/-!
# Node 48.5: the angles of the boundary points

`bA v s = 2π + 2 arg (1 + s v)` is the angle of the boundary point with the coordinate `s` (`N51_3Fin.sg`), seen from `v`. It increases with `s`, the pole has
the angle `2π`, and all angles are between `2 arg v` and `2 arg v + 2π`.
`av_free`: a boundary point is in reach of the target iff its angle is free.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ComplexConjugate

namespace IGBlueprint.Lib.N48_5Fin.Bdy

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N33_1Fin (dh diskToHalf_pt)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N51_3Fin (bd sg)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_iff)

/-- The angle of the boundary point with the coordinate `s`. -/
def bA (v : ℂ) (s : ℝ) : ℝ := 2 * π + 2 * (1 + s * v).arg

variable {v : ℂ}

theorem slit (hv : v ∈ H) (s : ℝ) : 1 + (s : ℂ) * v ∈ Complex.slitPlane := by
  have hv' : 0 < v.im := hv
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · refine Or.inr ?_
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
    exact mul_ne_zero hs hv'.ne'

theorem bA_strict (hv : v ∈ H) : StrictMono (bA v) := by
  have hv' : 0 < v.im := hv
  have hd : ∀ s : ℝ, HasDerivAt (bA v) (2 * (v / (1 + (s : ℂ) * v)).im) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * v) v s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const v).const_add 1
      simpa using this
    have h2 := (N49_1Fin.deriv_arg h1.hasDerivWithinAt (S := univ) (slit hv s)).hasDerivAt univ_mem
    exact (h2.const_mul 2).const_add _
  refine strictMono_of_hasDerivAt_pos hd fun s => ?_
  have h0 : 1 + (s : ℂ) * v ≠ 0 := Complex.slitPlane_ne_zero (slit hv s)
  have h1 : 0 < Complex.normSq (1 + (s : ℂ) * v) := Complex.normSq_pos.2 h0
  have h2 : (v / (1 + (s : ℂ) * v)).im = v.im / Complex.normSq (1 + (s : ℂ) * v) := by
    rw [Complex.div_im]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re, Complex.mul_re]
    field_simp; ring
  rw [h2]; positivity

theorem bA_zero : bA v 0 = 2 * π := by simp [bA]

theorem arg_anti (hv : v ∈ H) {a : ℝ} (ha : 0 < a) : (v + a).arg < v.arg := by
  have hv' : 0 < v.im := hv
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (v + (s : ℂ)).arg) (1 / (v + (s : ℂ))).im s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => v + (s : ℂ)) 1 s := by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_add v
    exact (N49_1Fin.deriv_arg h1.hasDerivWithinAt (S := univ) (Or.inr (by simpa using hv'.ne'))).hasDerivAt univ_mem
  have h := strictAnti_of_hasDerivAt_neg hd (fun s => by
    have h0 : v + (s : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; exact hv'.ne' this
    have h1 : 0 < Complex.normSq (v + (s : ℂ)) := Complex.normSq_pos.2 h0
    rw [one_div, Complex.inv_im]
    simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hv') h1) ha
  simpa using h

theorem arg_Ioo (hv : v ∈ H) : v.arg ∈ Ioo 0 π := N49_1Fin.arg_mem hv

theorem bA_mem (hv : v ∈ H) (s : ℝ) : bA v s - 2 * v.arg ∈ Ioo 0 (2 * π) := by
  have hv' : 0 < v.im := hv
  obtain ⟨h1, h2⟩ := arg_Ioo hv
  have key : (1 + (s : ℂ) * v).arg < v.arg ∧ v.arg - π < (1 + (s : ℂ) * v).arg := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have e : 1 + (s : ℂ) * v = ((-s : ℝ) : ℂ) * -(v + ((s⁻¹ : ℝ) : ℂ)) := by
        have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne
        push_cast; field_simp; ring
      have him : 0 < (v + ((s⁻¹ : ℝ) : ℂ)).im := by simpa using hv'
      rw [e, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
      have hs' : s⁻¹ < 0 := inv_lt_zero.2 hs
      have h3 := arg_anti (v := v + ((s⁻¹ : ℝ) : ℂ)) him (a := -s⁻¹) (by linarith)
      rw [show v + ((s⁻¹ : ℝ) : ℂ) + ((-s⁻¹ : ℝ) : ℂ) = v by push_cast; ring] at h3
      exact ⟨by linarith [(arg_Ioo (v := v + ((s⁻¹ : ℝ) : ℂ)) him).2], by linarith⟩
    · simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.arg_one]; exact ⟨h1, by linarith⟩
    · have e : 1 + (s : ℂ) * v = (s : ℂ) * (v + ((s⁻¹ : ℝ) : ℂ)) := by
        have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
        push_cast; field_simp; ring
      have him : 0 < (v + ((s⁻¹ : ℝ) : ℂ)).im := by simpa using hv'
      rw [e, Complex.arg_real_mul _ hs]
      exact ⟨arg_anti hv (inv_pos.2 hs), by linarith [(arg_Ioo (v := v + ((s⁻¹ : ℝ) : ℂ)) him).1]⟩
  unfold bA
  constructor <;> linarith [key.1, key.2]

/-- The circle point at the angle is the boundary point. -/
theorem toH_bA (hv : v ∈ H) (s : ℝ) : toH v (cis (bA v s)) = bd s := by
  have hv' : 0 < v.im := hv
  have h0 : 1 + (s : ℂ) * v ≠ 0 := Complex.slitPlane_ne_zero (slit hv s)
  have hc0 : 1 + (s : ℂ) * conj v ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).2 h0; simpa using this
  have e : cis (bA v s) = (1 + s * v) / (1 + s * conj v) := by
    have h1 : cis (bA v s) = cis (2 * (1 + (s : ℂ) * v).arg) := by
      unfold bA; rw [← cis_mul_cis, N49_1Fin.cis_two_pi, one_mul]
    rw [h1, N49_1Fin.cis_two_arg h0]; simp
  unfold toH
  rcases eq_or_ne s 0 with rfl | hs
  · rw [e]; simp only [Complex.ofReal_zero, zero_mul, add_zero, div_one]
    rw [N51_3Fin.bd_zero]; exact ite_eq_left rfl
  · have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    have hvv : v - conj v ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; exact hv'.ne' (by linarith)
    have h1 : 1 - (1 + (s : ℂ) * v) / (1 + s * conj v) = -(s * (v - conj v)) / (1 + s * conj v) := by field_simp; ring
    have hne : (1 + (s : ℂ) * v) / (1 + s * conj v) ≠ 1 := fun h => by
      rw [h, sub_self] at h1
      exact (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hsC hvv)) hc0) h1.symm
    rw [e, diskToHalf_pt hne]
    unfold bd
    rw [DefectA03.exchange_realPt hs]
    show pt _ = pt _
    congr 1
    unfold dh
    rw [h1]
    show (v - (1 + (s : ℂ) * v) / (1 + s * conj v) * conj v) / _ = _
    have h2 : v - (1 + (s : ℂ) * v) / (1 + s * conj v) * conj v = (v - conj v) / (1 + s * conj v) := by field_simp; ring
    rw [h2]
    push_cast
    have hc1 : 1 + conj v * (s : ℂ) ≠ 0 := by rw [mul_comm]; exact hc0
    field_simp

variable {W : Angle}

/-- The component of the target is the image of the domain. -/
theorem cell_eq (hA : AllGen W) (hv : v ∈ H) {t : ℝ≥0} {B : Curve} (hB : B.trace = toH v '' (radialTip W '' Icc 0 t)) :
    B.atPoint v = toH v '' radialDomain W t ∧ pt v ∉ B.trace := by
  have hE : ∀ z ∈ radialTip W '' Icc 0 t, ‖z‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact norm_tip hA s
  have hdom : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := (hA.gen0 t).2.2.2.2.2
  have hne : (radialDomain W t).Nonempty := ⟨_, (hA.gen0 t).2.2.1.mapsTo (show (0 : ℂ) ∈ D from Metric.mem_ball_self one_pos)⟩
  have h0 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
    rw [hdom] at hne; exact connectedComponentIn_nonempty_iff.1 hne
  have hu0 : toH v 0 = pt v := by
    unfold toH
    rw [N33_1Fin.diskToHalf_pt zero_ne_one]
    simp [N33_1Fin.dh]
  have hem : Topology.IsEmbedding (toH v) := N49_1Fin.isEmb hv
  constructor
  · unfold Curve.atPoint
    rw [hB, ← hu0, ← comp_toH hv hE h0, ← hdom]
  · rw [hB, ← hu0, hem.injective.mem_set_image]; exact h0.2

/-- **A boundary point is in reach of the target iff its angle is free.** -/
theorem av_free (hA : AllGen W) (hv : v ∈ H) {t : ℝ≥0} {B : Curve} (hB : B.trace = toH v '' (radialTip W '' Icc 0 t)) (α : ℝ) :
    Av (toH v (cis α)) (pt v) B ↔ Free W t α := by
  obtain ⟨hcell, hoff⟩ := cell_eq hA hv hB
  have hem : Topology.IsEmbedding (toH v) := N49_1Fin.isEmb hv
  have hcl : toH v (cis α) ∈ closure (toH v '' radialDomain W t) ↔ cis α ∈ closure (radialDomain W t) := by
    rw [hem.closure_eq_preimage_closure_image]; exact Iff.rfl
  rw [av_iff hv hoff, hcell, hB, hem.injective.mem_set_image, hcl]
  refine and_congr ⟨fun h s hs e => h ⟨s, ⟨zero_le, hs⟩, e⟩, ?_⟩ Iff.rfl
  rintro h ⟨s, hs, e⟩; exact h s hs.2 e

end IGBlueprint.Lib.N48_5Fin.Bdy
