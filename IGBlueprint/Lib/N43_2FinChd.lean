import IGBlueprint.Lib.N43_2FinFoot
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N43_2FinCtc
import IGBlueprint.Lib.N43_2FinSep
import IGBlueprint.Lib.N40_1FinPre
import IGBlueprint.Lib.N5_2FinL

/-!
# Node 43.2: boundary chords

`chordStep`: the step `ChordStep`. The field is translated to the midpoint of the interval; an angle `θ + nπ` is chosen for which the
heights at the root are flow heights of both signs; the conditional clause of 43.1 for the translation represents the stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (Fol)
open IGBlueprint.Lib.N43_1Fin (half_version half_fits half_greenian cell version_of)

variable {k : ℝ}

/-- An integer angle which brings the height into the open window. -/
theorem exists_turn (hk : flowing k) (H₀ : ℝ) : ∃ n : ℤ, |H₀ + n * π * chi k| < lam k := by
  have h0 := hk.1
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 h0
  have hl := N4_3.lam_pos h0
  have hc : π * chi k = (4 - k) / 2 * lam k := by
    show π * (2 / Real.sqrt k - Real.sqrt k / 2) = (4 - k) / 2 * (π / Real.sqrt k)
    have h1 : Real.sqrt k ^ 2 = k := Real.sq_sqrt h0.le
    field_simp
    rw [h1]
    ring
  have hp : 0 < π * chi k := by rw [hc]; exact mul_pos (by linarith [hk.2]) hl
  have hlt : π * chi k < 2 * lam k := by rw [hc]; nlinarith
  refine ⟨-round (H₀ / (π * chi k)), ?_⟩
  have h2 := abs_sub_round (H₀ / (π * chi k))
  have h3 : H₀ + ((-round (H₀ / (π * chi k)) : ℤ) : ℝ) * π * chi k =
      (H₀ / (π * chi k) - round (H₀ / (π * chi k))) * (π * chi k) := by
    push_cast
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    ring
  rw [h3, abs_mul, abs_of_pos hp]
  nlinarith

theorem law_stepsOf (w : Word) : (N7_1H.stepsOf k w).law = w.field k := by
  have h : (N7_1H.stepsOf k w).mean = w.mean k := by
    show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights k) (N7_1H.marksF w : Set ℝ)) = _
    rw [N7_1H.coe_marksF]
    rfl
  show gffLaw hWin _ = gffLaw hWin _
  rw [h]

section Root

variable {b : Steps} {x₀ : ℝ}

/-- Near the new root the heights are constant. -/
theorem heights_near (hk : flowing k) (hb : b.valid) (hx : x₀ ∉ (b.changes : Set ℝ)) :
    ∀ᶠ y in 𝓝[≠] (0 : ℝ), (b.word k x₀ 0).heights k y = b.value x₀ := by
  have h1 : ∀ᶠ y in 𝓝 x₀, b.value y = b.value x₀ := hb x₀ hx
  have h2 : ∀ᶠ y in 𝓝 x₀, y ∉ (b.changes : Set ℝ) := b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
  have h3 : Tendsto (fun y : ℝ => y + x₀) (𝓝 0) (𝓝 x₀) := by
    have : Continuous fun y : ℝ => y + x₀ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [nhdsWithin_le_nhds (h3.eventually h1), nhdsWithin_le_nhds (h3.eventually h2), self_mem_nhdsWithin]
    with y a1 a2 a3
  rw [N5_2Fin.heights_value hk.1 hb x₀ 0 a3 a2, a1, zero_mul, add_zero]

/-- The word at the new root is ready. -/
theorem ready_root (hk : flowing k) (hb : b.valid) (hx : x₀ ∉ (b.changes : Set ℝ)) {φ : ℝ}
    (hφ : |b.value x₀ + φ * chi k| < lam k) :
    ((N7_1H.stepsOf k (b.word k x₀ 0)).word k 0 φ).ready := by
  have hv := N7_1H.stepsOf_valid k (b.word k x₀ 0)
  have hn := heights_near hk hb hx
  refine N42_1Fin.ready_iff.2 ⟨N5_2.word_ordered _ _ _ _, fun s => ?_⟩
  have h1 := N5_2Fin.cum_out hk.1 hv 0 φ s le_rfl
  have h2 : N5_2Fin.outL (N7_1H.stepsOf k (b.word k x₀ 0)).value s (s.sign * 0 + 0) = b.value x₀ := by
    rw [mul_zero, add_zero]
    cases s
    · exact N5_2Fin.limL_eq (hn.filter_mono (nhdsWithin_mono _ fun y (hy : y < 0) => hy.ne))
    · exact N5_2Fin.limR_eq (hn.filter_mono (nhdsWithin_mono _ fun y (hy : 0 < y) => hy.ne'))
  rw [h2] at h1
  rw [← h1, abs_lt] at hφ
  have hl := N4_3.lam_pos hk.1
  cases s
  · have e : (Side.left).sign = -1 := rfl
    rw [e] at hφ
    by_contra hc
    nlinarith [hφ.2]
  · have e : (Side.right).sign = 1 := rfl
    rw [e] at hφ
    by_contra hc
    nlinarith [hφ.1]

end Root

/-- **Boundary chords represented by rays.** -/
theorem chordStep : ChordStep := by
  intro k θ b p q hk hb hpq hdis
  set x₀ := (p + q) / 2 with hx₀
  have hmem : x₀ ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hx : x₀ ∉ (b.changes : Set ℝ) := disjoint_left.1 hdis hmem
  obtain ⟨n, hn⟩ := exists_turn hk (b.value x₀ + θ * chi k)
  refine ⟨n, fun d hd => ?_⟩
  set φ := θ + n * π with hφ
  have hφ1 : |b.value x₀ + φ * chi k| < lam k := by
    rw [show b.value x₀ + φ * chi k = b.value x₀ + θ * chi k + n * π * chi k by rw [hφ]; ring]; exact hn
  have hr := ready_root hk hb hx hφ1
  set b' := N7_1H.stepsOf k (b.word k x₀ 0) with hb'
  have hv : b'.valid := N7_1H.stepsOf_valid _ _
  have hP := isProb_law hk hb
  let Y : HField → HField := pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => 0)
  have hYm : Measurable Y := (N42_1Fin.conf_shift x₀).meas_pull continuousOn_const
  have hY : b.law.map Y = b'.law := (N40_1Fin.map_start hk.1 hb x₀).trans (law_stepsOf _).symm
  -- the pieces
  have hpc : ∀ᵐ h ∂b.law, (boundarySample k φ b' (Y h)).interiorPieces (translate x₀)
      (geometries hWin d fun i => halfRay k φ b (d i) h) := by
    have hC : conditionalHelpers k φ := cell hk (frozen27_3 k hk).1 (version_of frozen28_3 hk) φ
    have hHt := half_greenian.2.1
    have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
    have hSF : SameField (.proper hWin b.mean) k b.law d (fun _ => φ) id fun h i => halfRay k φ b (d i) h :=
      ⟨hk, half_fits hb, hP, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun i =>
        (version hk hb (hd.1 ⟨i, rfl⟩)).2⟩
    have hG : Given b.law (fun _ => ()) id fun _ => b.law := by
      refine ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, ae_of_all _ fun _ => hP, fun A S _ _ => ?_⟩
      by_cases hA : () ∈ A
      · have e : (fun _ : HField => ()) ⁻¹' A = univ := eq_univ_of_forall fun _ => hA
        rw [e, Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
        congr 1
        ext h; simp [hA]
      · have e : (fun _ : HField => ()) ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun _ => hA
        rw [e, Measure.restrict_empty, lintegral_zero_measure]
        have : {h : HField | () ∈ A ∧ id h ∈ S} = ∅ := eq_empty_of_forall_notMem fun h hh => hA hh.1
        rw [this, measure_empty]
    have e0 : localCoord (translate (x₀ : ℂ)) = fun z => z + (x₀ : ℂ) := rfl
    have e2 : translate (x₀ : ℂ) '' half = half := by
      show translate (x₀ : ℂ) '' (pt '' H) = pt '' H
      rw [image_image]
      show (fun z => pt (z + (x₀ : ℂ))) '' H = _
      rw [← image_image pt (fun z : ℂ => z + (x₀ : ℂ)), N42_1Fin.image_shift]
    have h1 := hC b.law (.proper hWin b.mean) id d (fun h i => halfRay k φ b (d i) h) (fun _ => ())
      (fun _ => b.law) (fun _ => b') (fun _ => translate x₀) (fun _ _ => 0) Y hSF hd hG hYm.aemeasurable
      (ae_of_all _ fun _ => by
        refine ⟨?_, ?_, ⟨continuousOn_const, fun x _ => ?_⟩, hv, hr, ⟨hYm.aemeasurable, hY⟩, ae_of_all _ fun h => ?_⟩
        · rw [e2]
          refine ⟨N1_2.isRegion_half, N1_2.isRegion_half, ⟨fun x hx => e2 ▸ mem_image_of_mem _ hx, ?_, ?_⟩,
            (N5_2.continuous_translate _).continuousOn, fun x _ _ => ?_⟩
          · exact (Function.LeftInverse.injective (g := translate (-(x₀ : ℂ))) fun q => congrFun (N15_4Fin.translate_back (x₀ : ℂ)) q).injOn
          · exact fun x hx => by rw [e2]; exact hx
          · rw [e0]; fun_prop
        · rw [e2]; exact subset_rfl
        · rw [e0]
          have : deriv (fun z : ℂ => z + (x₀ : ℂ)) x = 1 := by simp
          refine ⟨by rw [this]; exact one_ne_zero, ?_⟩
          rw [this]; simp [cis]
        · show Y h = pullAdd hWin (localCoord (translate (x₀ : ℂ))) (fun _ => -chi k * 0) h
          rw [e0]
          simp only [mul_zero]
          rfl)
    have hne : NeZero (b.law.map fun _ => ()) := ⟨fun h => by
      have h2 := ((Measure.isProbabilityMeasure_map_iff (μ := b.law) (f := fun _ : HField => ())
        aemeasurable_const).2 hP).measure_univ
      rw [h] at h2; simp at h2⟩
    obtain ⟨_, h2⟩ := h1.exists
    exact h2
  -- the stage
  have hst : ∀ᵐ h ∂b.law, N42_1Fin.Reg (b'.word k 0 φ) (boundarySample k φ b' (Y h)) ∧
      0 < (boundarySample k φ b' (Y h)).life := by
    have h1 := N40_1Fin.ae_reg hk hr
    rw [← N15_6.coupled_fst hk.1 hr.1] at h1
    have h2 := N43_1Fin.ae_sample hk hv hr
      (Q := fun p => N42_1Fin.Reg (b'.word k 0 φ) p.1 ∧ 0 < p.1.life) (ae_of_ae_map measurable_fst.aemeasurable h1)
    rw [← hY] at h2
    exact ae_of_ae_map hYm.aemeasurable h2
  have hfi : ∀ᵐ h ∂b.law, ∀ i, N28_2Fin.Fine (around hWin (d i)) (halfRay k φ b (d i) h) :=
    ae_all_iff.2 fun i => ae_fine_half hk hb (hd.1 ⟨i, rfl⟩)
  have hrg : ∀ᵐ h ∂b.law, ∀ i, N25_1Fin.Rg (N28_4Fin.sd k) (around hWin (d i)) (halfRay k φ b (d i) h) :=
    ae_all_iff.2 fun i => ae_rg_half hk hb (hd.1 ⟨i, rfl⟩)
  filter_upwards [hpc, hst, hfi, hrg] with h h1 h2 h3 h4
  obtain ⟨β, x, h5, h6, h7⟩ := foot_of_stage h2.1 h2.2 x₀ h3 h4 h1 (ε := (q - p) / 2) (by linarith)
  refine ⟨β, x, ?_, h6, h7⟩
  rw [abs_lt] at h5
  constructor <;> linarith [h5.1, h5.2]

/-- **The ray lands**, from the frozen statement of node 31.2. -/
theorem landStep (hE : Frozen31_2) : LandStep := landStep_of hE contactStep chordStep barrierStep

end IGBlueprint.Lib.N43_2Fin
