import IGBlueprint.Lib.N62_3FinAsm
import IGBlueprint.Lib.N62_3FinMir
import IGBlueprint.Lib.N43_3FinMir
import IGBlueprint.Lib.N63_6FinSde
import IGBlueprint.Lib.N62_2FinAsm
import IGBlueprint.Lib.N63_7FinRay
import IGBlueprint.Lib.N63_7FinNrm
import IGBlueprint.Lib.N64_3FinRoot
import IGBlueprint.Lib.N43_2FinTal

/-!
# Node 62.3: the almost sure steps

`mirrorStep`: the mirror symmetry at the constant height (43.3: the ray in the mirrored field is the mirrored ray, of angle `-π/2`; two periods
more in the field give the angle `π/2` back). `landedStep` (from 25.6), `knownStep`, `pointStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip)

/-- The constant height of the field. -/
def c₀ : ℝ := lam (16/3)

/-- The angle of the ray. -/
def θ₀ : ℝ := Side.right.θ + π

theorem θ₀_eq : θ₀ = π/2 := by show -(1:ℝ) * π/2 + π = _; ring

theorem law_c : cornerLaw = (StepConstant c₀).law :=
  (N15_6.gffLaw_congr fun _ hz => N43_2Fin.flat_mean' (k := 3) (by norm_num) c₀ hz).symm

theorem flowd : flowing (dual (16/3)) := by rw [dual_c]; exact flow3

theorem val_c (c : ℝ) : (StepConstant c).valid := N64_3Fin.const_valid c

/-- **The mirror symmetry.** -/
theorem mirrorStep : MirrorStep := by
  obtain ⟨hl, hP, hc, hx⟩ := nums
  have hI := N64_3Fin.I_H
  have hsI : -star Complex.I = Complex.I := by rw [Complex.star_def, Complex.conj_I, neg_neg]
  have hmir := N43_3Fin.mirrorStep (dual (16/3)) θ₀ (StepConstant c₀) (StepConstant (-c₀)) Complex.I flowd (val_c _) (val_c _) hI
    (fun x => by simp [StepConstant]) fun x _ => rfl
  rw [hsI] at hmir
  obtain ⟨r1, r2⟩ := N63_7Fin.rayStep (dual (16/3)) (-θ₀) θ₀ (StepConstant (-c₀)) (StepConstant c₀) Complex.I (-2) flowd (val_c _) (val_c _) hI
    fun x _ _ => by
      show -lam (16/3) + -θ₀ * chi (dual (16/3)) = lam (16/3) + θ₀ * chi (dual (16/3)) + ((-2:ℤ):ℝ) * period (dual (16/3))
      rw [dual_c, hP, hc, θ₀_eq]; push_cast; linarith
  have hS : ∀ h : HField, shift h (-θ₀ * chi (dual (16/3)) - θ₀ * chi (dual (16/3)) - ((-2:ℤ):ℝ) * period (dual (16/3))) = shift h (3/2*lam 3) :=
    fun h => by congr 1; rw [dual_c, hP, θ₀_eq]; push_cast; linarith
  simp only [hS] at r1 r2
  have hflip : (StepConstant c₀).law.map flip = (StepConstant (-c₀)).law := N43_3Fin.law_flip (val_c _) (val_c _) fun x _ => rfl
  have hm : Measurable (flip : HField → HField) := N43_3Fin.meas_flip
  rw [← hflip] at r2
  refine ⟨?_, ?_⟩
  · rw [law_c]
    refine ⟨((N14_1.measurable_shift_c _).comp hm).aemeasurable, ?_⟩
    show (StepConstant c₀).law.map ((fun h => shift h (3/2*lam 3)) ∘ flip) = _
    rw [← Measure.map_map (N14_1.measurable_shift_c _) hm, hflip]
    exact r1.2
  · rw [law_c]
    filter_upwards [hmir, ae_of_ae_map hm.aemeasurable r2] with h h1 ⟨h2, h3⟩ n hn
    have hs : (cornerTest (turnover h)).stem = (cornerTest h).stem.map mirror := h2.symm.trans h1
    have hx' : (cornerTest (turnover h)).x = -(cornerTest h).x := by
      show (value (cornerTest (turnover h)).stem.finish).re = _
      rw [hs, show ((cornerTest h).stem.map mirror).finish = mirror (cornerTest h).stem.finish from N43_3Fin.sym_mirror.run _ 1,
        N44_2Fin.value_mirror]
      rfl
    have hland := hn.1.1
    have hr : (cornerTest (turnover h)).regularHit := by
      refine ⟨⟨h3, ?_, ?_⟩, by show _ ∉ (∅ : Finset ℝ); simp⟩
      · rw [hs, N43_3Fin.sym_mirror.openTrace]
        rintro _ ⟨p, hp, rfl⟩
        exact (N5_4.mirror_mem_half_iff p).2 (hland.2.1 hp)
      · rw [hs, hx', show ((cornerTest h).stem.map mirror).finish = mirror (cornerTest h).stem.finish from N43_3Fin.sym_mirror.run _ 1,
          hland.2.2, N43_3Fin.mirror_realPt]
    refine mark_mir (d := 2 * lam 3) hI hs rfl ?_ hx' hr (by rw [c_eq, c_eq]; ring) (fun s => ?_) hn
    · show shift (shift (flip h) (3/2*lam 3)) (θ₀ * chi (dual (16/3))) = shift (flip (shift h (θ₀ * chi (dual (16/3))))) (2 * lam 3)
      rw [N63_6Fin.flip_shift, N21_2.shift_shift_window, N21_2.shift_shift_window]
      congr 1; rw [dual_c, θ₀_eq]; linarith
    · rw [k_eq]
      cases s
      · show lam 3 - period 3 + ((3 - n : ℤ) : ℝ) * period 3 = 2 * lam 3 - (-lam 3 + n * period 3)
        rw [hP]; push_cast; ring
      · show -lam 3 + ((3 - n : ℤ) : ℝ) * period 3 = 2 * lam 3 - (lam 3 - period 3 + n * period 3)
        rw [hP]; push_cast; ring

/-- **The ray lands.** -/
theorem landedStep (h25_6 : N43_2Fin.R25.Repaired25_6) : LandedStep := by
  unfold LandedStep
  rw [law_c]
  exact N62_2Fin.level_landed h25_6 (k := dual (16/3)) (θ := θ₀) (by rw [dual_c]; constructor <;> norm_num) N64_3Fin.I_H (val_c c₀)
    N62_2Fin.endStep ⟨c₀, fun _ _ => rfl⟩

theorem known : ∀ᵐ h ∂cornerLaw, (cornerTest h).regularHit → N62_5Fin.Known (cornerTest h) := by
  rw [law_c]
  exact N62_5Fin.known_ae N62_1Fin.statement N62_5Fin.seamStep (θ := θ₀) narrow_c (val_c c₀) N64_3Fin.I_H

theorem reg_of {h : HField} (hl : (cornerTest h).landed) : (cornerTest h).regularHit := ⟨hl, by show _ ∉ (∅ : Finset ℝ); simp⟩

/-- **The data at a landing.** -/
theorem knownStep : KnownStep := by
  refine ⟨known.mono fun h hh hl => ⟨(hh (reg_of hl)).law, (hh (reg_of hl)).slit⟩, fun hL => ?_⟩
  have hkn := known
  unfold LandedStep at hL
  rw [law_c] at hkn hL ⊢
  obtain ⟨-, hG⟩ := N62_5Fin.lawStep (dual (16/3)) θ₀ (StepConstant c₀) Complex.I flowd (by rw [dual_c]; norm_num) (val_c c₀) N64_3Fin.I_H hkn
  have h1 : AEMeasurable (fun h => (cornerTest h).record) ((StepConstant c₀).law.restrict {h | (cornerTest h).regularHit}) := hG.1
  have h2 : (StepConstant c₀).law.restrict {h | (cornerTest h).regularHit} = (StepConstant c₀).law :=
    Measure.restrict_eq_self_of_ae_mem (hL.mono fun h hh => reg_of hh)
  have h1 := h2 ▸ h1
  exact (measurable_fst.comp measurable_snd).comp_aemeasurable h1

/-- **A given point is not the landing point.** -/
theorem pointStep : PointStep := fun x => by
  rw [law_c]
  filter_upwards [N43_2Fin.nullStep N31_2Fin.n31_2 (dual (16/3)) θ₀ (StepConstant c₀) Complex.I flowd (val_c c₀) N64_3Fin.I_H {x}
    (by show Disjoint _ ((∅ : Finset ℝ) : Set ℝ); simp) (by simp)] with h h1 hl hx
  refine h1 x rfl ?_
  have h2 := hl.1.2.1
  rw [hl.2.2, hx] at h2
  exact h2

end IGBlueprint.Lib.N62_3Fin
