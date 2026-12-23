import IGBlueprint.Lib.N79_1RulBasOrd
import IGBlueprint.Lib.N79_1RulBasSid
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N15_8FinOut

/-!
# Step 1b of 79.1, `BaseStep`: a line of the edge as a piece of a line of the half-plane

`Rep R L d`: the curve `R` of the strip, turned back and shifted by `d`, runs along `L`. `rep_of`: this holds for the quarter turn of a shifted line stopped
at its exit from a half disc. `EFits.of`: so `R` runs along a proper curve too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N79_1Clo (InHalf)
open IGBlueprint.Lib.N79_1Edge (rot halfD)

/-- The clock of the image of a simple curve. -/
theorem map_clock {L : Curve} (hL : L.Simple) {f : SphereMap} (hf : Continuous f) (hi : Function.Injective f) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ g 1 = 1 ∧ StrictMonoOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧ ∀ x ∈ Icc (0:ℝ) 1, (L.map f).run x = f (L.run (g x)) := by
  obtain ⟨h1, h2, -⟩ := ExtWangWuLevel.map_simple hL hf hi
  obtain ⟨g, g0, g1, -, gm, gt, gr, -⟩ := N79_1Nest.change_of_time (F := (L.map f).run) (G := f ∘ L.run) zero_le_one zero_le_one
    (N79_1Nest.continuousOn_run _ _) h1 (hf.comp_continuousOn (N79_1Nest.continuousOn_run L _)) (fun x hx y hy e => hL hx hy (hi e))
    (by rw [image_comp]; exact N30_2Trace.trace_map L hf) h2
  exact ⟨g, g0, g1, gm, gt, fun x hx => (gr x hx).symm⟩

/-- `R`, turned back and shifted by `d`, runs along `L`. -/
def Rep (R L : Curve) (d : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, StrictMonoOn g (Ico 0 1) ∧ MapsTo g (Ico 0 1) (Ico 0 1) ∧ ∀ t ∈ Ico (0:ℝ) 1, back d (value (R.run t)) = value (L.run (g t))

theorem rep_of {L : Curve} {c ε y d : ℝ} (hL : L.Simple) (hin : InHalf c ε y ((L.map (translate ((-d : ℝ) : ℂ))).through (halfD c ε)ᶜ)) :
    Rep (((L.map (translate ((-d : ℝ) : ℂ))).through (halfD c ε)ᶜ).map rot) L d := by
  set L' := L.map (translate ((-d : ℝ) : ℂ)) with hL'
  set M := L'.through (halfD c ε)ᶜ with hM
  set T := L'.firstTime (halfD c ε)ᶜ with hT
  have hTI : T ∈ unitInterval := N37_3.firstTime_mem L' (halfD c ε)ᶜ
  have hrun : ∀ s ∈ unitInterval, M.run s = L'.run (T * s) := fun s hs => N1_1.part_run L' hTI hs
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTI.1 fun h => ?_
    have h1 : M.run 0 = M.run 1 := by rw [hrun 0 ⟨le_rfl, zero_le_one⟩, hrun 1 ⟨zero_le_one, le_rfl⟩, ← h, zero_mul, zero_mul]
    exact zero_ne_one (hin.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
  obtain ⟨g₁, -, a1, am, at', ar⟩ := map_clock hin.simple N79_1Edge.continuous_rot N79_1Edge.injective_rot
  obtain ⟨g₂, -, b1, bm, bt, br⟩ := map_clock hL (N30_2Trace.continuous_translate _) (HalfDiscLine.translate_injective ((-d : ℝ) : ℂ))
  have i1 : MapsTo g₁ (Ico 0 1) (Ico 0 1) := fun t ht => ⟨(at' ⟨ht.1, ht.2.le⟩).1, a1 ▸ am ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have i2 : MapsTo g₂ (Ico 0 1) (Ico 0 1) := fun t ht => ⟨(bt ⟨ht.1, ht.2.le⟩).1, b1 ▸ bm ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have i3 : MapsTo (fun t => T * g₁ t) (Ico 0 1) (Ico 0 1) := fun t ht =>
    ⟨mul_nonneg hTI.1 (i1 ht).1, (mul_le_of_le_one_left (i1 ht).1 hTI.2).trans_lt (i1 ht).2⟩
  refine ⟨fun t => g₂ (T * g₁ t), fun t ht u hu htu => ?_, fun t ht => i2 (i3 ht), fun t ht => ?_⟩
  · exact bm (Ico_subset_Icc_self (i3 ht)) (Ico_subset_Icc_self (i3 hu))
      (mul_lt_mul_of_pos_left (am ⟨ht.1, ht.2.le⟩ ⟨hu.1, hu.2.le⟩ htu) hT0)
  · have h1 := hin.live _ (i1 ht)
    have h2 := (hrun _ (Ico_subset_Icc_self (i1 ht))).trans (br _ (Ico_subset_Icc_self (i3 ht)))
    obtain ⟨z, -, hz⟩ := h1
    rw [ar t ⟨ht.1, ht.2.le⟩, ← hz]
    rw [← hz] at h2
    generalize L.run (g₂ (T * g₁ t)) = q at h2 ⊢
    induction q using OnePoint.rec with
    | infty => exact absurd h2 (OnePoint.coe_ne_infty z)
    | coe w =>
      have h3 : z = w + ((-d : ℝ) : ℂ) := OnePoint.coe_injective h2
      show Complex.I * (-Complex.I * z) + d = w
      rw [h3]; push_cast
      linear_combination (-(w - d)) * Complex.I_mul_I

/-- Up to the time `a` the curve `R`, turned back and shifted by `d`, runs along the proper curve `γ`, which starts at `-y`. -/
def EFits (R : Curve) (y d a : ℝ) (γ : ℝ≥0 → ℂ) : Prop :=
  IsProperCurve γ ∧ γ 0 = ((-y : ℝ) : ℂ) ∧ ∃ τ : ℝ → ℝ≥0, StrictMonoOn τ (Ico 0 1) ∧ ∀ t ∈ Icc (0:ℝ) a, back d (value (R.run t)) = γ (τ t)

/-- Both curves of a pair. -/
theorem Rep.time {R L : Curve} {d : ℝ} (h : Rep R L d) {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) : ∃ a' ∈ Ico (0:ℝ) 1, ∀ a'' : ℝ, a' ≤ a'' → ∀ (y : ℝ) (γ : ℝ≥0 → ℂ),
    Fits L (-y) a'' γ → EFits R y d a γ := by
  obtain ⟨g, gm, gt, gr⟩ := h
  refine ⟨g a, gt ha, fun a'' h1 y γ ⟨f1, f2, τ, f3, f4⟩ => ⟨f1, f2, τ ∘ g, f3.comp gm gt, fun t ht => ?_⟩⟩
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt ha.2⟩
  rw [gr t ht', f4 _ ⟨(gt ht').1, ((gm.le_iff_le ht' ha).2 ht.2).trans h1⟩]
  rfl

end IGBlueprint.Lib.N79_1RulBas
