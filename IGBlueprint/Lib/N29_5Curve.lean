import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N15_1Same

/-! # The curve of an injective continuous path: its own clock is a change of parameter. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open IGBlueprint IGBlueprint.Lib.N4_3Rep

namespace IGBlueprint.Lib.N29_5

/-- A strictly increasing change of parameter carries an injective path to the clock of its curve. -/
theorem exists_clock {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Icc 0 1) ∧ τ '' Icc 0 1 = Icc 0 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).run (τ u) = F u) := by
  set R := N5_2.rawOf F with hR
  have h1 : ∀ u : unitInterval, R u = F u := N1_2.ofFun_spec hF
  have h01 : F 0 ≠ F 1 := fun h => zero_ne_one (hi (by simp) (by simp) h)
  have hL : 0 < Curve.clock R 1 := by
    refine N5_2.clock_pos_of_ne R (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) ?_
    intro h
    exact h01 ((h1 _).symm.trans (h.trans (h1 _)))
  set τ : ℝ → ℝ := fun u => (Phi R (projIcc 0 1 zero_le_one u) : ℝ) with hτ
  have hτu : ∀ u : ℝ, ∀ hu : u ∈ Icc (0 : ℝ) 1, τ u = (Phi R ⟨u, hu⟩ : ℝ) := fun u hu => by
    simp only [hτ, projIcc_of_mem zero_le_one hu]
  have hinj : Function.Injective (Phi R) := fun a b h => by
    have h2 := eq_of_Phi_eq R hL h
    rw [h1, h1] at h2
    exact Subtype.ext (hi a.2 b.2 h2)
  have hmono : StrictMono (Phi R) := (Phi_mono R).strictMono_of_injective hinj
  refine ⟨τ, fun a ha b hb hab => ?_, ?_, fun u hu => ?_⟩
  · rw [hτu a ha, hτu b hb]
    exact hmono (show (⟨a, ha⟩ : unitInterval) < ⟨b, hb⟩ from hab)
  · apply Subset.antisymm
    · rintro x ⟨u, hu, rfl⟩
      rw [hτu u hu]
      exact (Phi R ⟨u, hu⟩).2
    · intro x hx
      obtain ⟨u, hu⟩ := Phi_surj R hL ⟨x, hx⟩
      refine ⟨u, u.2, ?_⟩
      rw [hτu u u.2]
      exact congrArg Subtype.val hu
  · rw [hτu u hu]
    exact N5_2.run_Phi hF hL ⟨u, hu⟩

/-- All that precedence and sub-arcs need of the curve of an injective path. -/
theorem curve_facts {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval) :
    (Curve.ofFun F).Simple ∧ (Curve.ofFun F).trace = F '' Icc 0 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        ((Curve.ofFun F).precedes (F u) (F v) ↔ u ≤ v)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v →
        ((Curve.ofFun F).between (F u) (F v)).trace = F '' Icc u v) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v →
        ((Curve.ofFun F).between (F u) (F v)).openTrace = F '' Ioo u v) := by
  obtain ⟨τ, hmono, himg, hrun⟩ := exists_clock hF hi
  set c := Curve.ofFun F with hc
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1 := fun u hu => himg ▸ mem_image_of_mem τ hu
  have hsurj : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, τ u = s := fun s hs => by
    rw [← himg] at hs; exact hs
  have hsimple : c.Simple := by
    intro s hs s' hs' h
    obtain ⟨u, hu, rfl⟩ := hsurj s hs
    obtain ⟨u', hu', rfl⟩ := hsurj s' hs'
    rw [hrun u hu, hrun u' hu'] at h
    rw [hi hu hu' h]
  have htrace : c.trace = F '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro z ⟨s, hs, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hsurj s hs
      exact ⟨u, hu, (hrun u hu).symm⟩
    · rintro z ⟨u, hu, rfl⟩
      exact ⟨τ u, hmem u hu, hrun u hu⟩
  have hft : ∀ u ∈ Icc (0 : ℝ) 1, c.firstTime {F u} = τ u := fun u hu => by
    rw [← hrun u hu]
    exact N15_1.firstTime_run hsimple (hmem u hu)
  have himage : ∀ (s : Set ℝ), s ⊆ Icc 0 1 → c.run '' (τ '' s) = F '' s := by
    intro s hs
    rw [image_image]
    exact image_congr fun u hu => hrun u (hs hu)
  have hIcc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      τ '' Icc u v = Icc (τ u) (τ v) := by
    intro u hu v hv
    have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
    apply Subset.antisymm
    · rintro x ⟨w, hw, rfl⟩
      exact ⟨hmono.monotoneOn hu (hsub hw) hw.1, hmono.monotoneOn (hsub hw) hv hw.2⟩
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hsurj x ⟨(hmem u hu).1.trans hx.1, hx.2.trans (hmem v hv).2⟩
      exact ⟨w, ⟨(hmono.le_iff_le hu hw).1 hx.1, (hmono.le_iff_le hw hv).1 hx.2⟩, rfl⟩
  have hIoo : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      τ '' Ioo u v = Ioo (τ u) (τ v) := by
    intro u hu v hv
    have hsub : Ioo u v ⊆ Icc (0 : ℝ) 1 := fun w hw => ⟨hu.1.trans hw.1.le, hw.2.le.trans hv.2⟩
    apply Subset.antisymm
    · rintro x ⟨w, hw, rfl⟩
      exact ⟨hmono hu (hsub hw) hw.1, hmono (hsub hw) hv hw.2⟩
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hsurj x
        ⟨(hmem u hu).1.trans hx.1.le, hx.2.le.trans (hmem v hv).2⟩
      exact ⟨w, ⟨(hmono.lt_iff_lt hu hw).1 hx.1, (hmono.lt_iff_lt hw hv).1 hx.2⟩, rfl⟩
  refine ⟨hsimple, htrace, fun u hu v hv => ?_, fun u hu v hv huv => ?_,
    fun u hu v hv huv => ?_⟩
  · unfold Curve.precedes
    rw [hft u hu, hft v hv, htrace, hmono.le_iff_le hu hv]
    exact ⟨fun h => h.2.2, fun h => ⟨mem_image_of_mem F hu, mem_image_of_mem F hv, h⟩⟩
  · unfold Curve.between
    rw [hft u hu, hft v hv, N15_1.trace_part c (hmem u hu).1 (hmono.monotoneOn hu hv huv)
      (hmem v hv).2, ← hIcc u hu v hv]
    exact himage _ (Icc_subset_Icc hu.1 hv.2)
  · unfold Curve.between
    rw [hft u hu, hft v hv, N15_1.openTrace_part' hsimple (hmem u hu).1 (hmono hu hv huv)
      (hmem v hv).2, ← hIoo u hu v hv]
    exact himage _ fun w hw => ⟨hu.1.trans hw.1.le, hw.2.le.trans hv.2⟩

end IGBlueprint.Lib.N29_5
