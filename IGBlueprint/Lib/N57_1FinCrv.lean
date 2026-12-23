import IGBlueprint.Lib.N57_1FinDefs
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N16_1FinThr
import IGBlueprint.Lib.N17_2Window

/-!
# Node 57.1: separating cuts in any parametrization

`Cut F t`: past and future of `F` at `t` have only the time `t` in common. `cut_iff`: for the clock of a curve this is `separatingCut`.
`early_ofFun`, `leaves_ofFun`: the claims for `ofFun F` from those for `F`. `rootCuts_of`: the claim from `Early` and `Leaves`. `mapStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)

local notation "I" => unitInterval

variable {F : ℝ → Sph} {X : Curve} {t : ℝ}

/-- Past and future have only the time `t` in common. -/
def Cut (F : ℝ → Sph) (t : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ ∀ a ∈ Icc (0 : ℝ) t, ∀ b ∈ Icc t 1, F a = F b → a = t ∧ b = t

theorem cut_iff : X.separatingCut t ↔ Cut X.run t := by
  constructor
  · rintro ⟨ht, h1, h2⟩
    rw [N15_1.trace_part X le_rfl ht.1.le ht.2.le, N15_1.trace_part X ht.1.le ht.2.le le_rfl] at h2
    refine ⟨ht, fun a ha b hb he => ?_⟩
    have h3 : X.run a ∈ ({X.run t} : Set Sph) := h2 ▸ ⟨mem_image_of_mem _ ha, he ▸ mem_image_of_mem _ hb⟩
    have h3 : X.run a = X.run t := h3
    have h4 : ∀ x ∈ I, X.run x = X.run t → x = t := fun x hx hxt => by
      have h5 : x ∈ X.times (X.run t) := ⟨hx, hxt⟩
      rw [h1] at h5; exact h5
    exact ⟨h4 a ⟨ha.1, ha.2.trans ht.2.le⟩ h3, h4 b ⟨ht.1.le.trans hb.1, hb.2⟩ (he ▸ h3)⟩
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_, ?_⟩
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨hx, he⟩
        rcases le_total x t with h1 | h1
        · exact (h x ⟨hx.1, h1⟩ t ⟨le_rfl, ht.2.le⟩ he).1
        · exact (h t ⟨ht.1.le, le_rfl⟩ x ⟨h1, hx.2⟩ he.symm).2
      · rintro _ rfl; exact ⟨⟨ht.1.le, ht.2.le⟩, rfl⟩
    · rw [N15_1.trace_part X le_rfl ht.1.le ht.2.le, N15_1.trace_part X ht.1.le ht.2.le le_rfl]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, he⟩
        rw [(h a ha b hb he.symm).1]; rfl
      · rintro _ rfl; exact ⟨⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩, t, ⟨le_rfl, ht.2.le⟩, rfl⟩

theorem Cut.clock (hF : ContinuousOn F I) (h : Cut F t) : 0 < Curve.clock (rawOf F) 1 := by
  refine N16_1Fin.clock_of_ne hF (s := 0) (t := t) ⟨le_rfl, zero_le_one⟩ ⟨h.1.1.le, h.1.2.le⟩ fun he => ?_
  exact h.1.1.ne (h.2 0 ⟨le_rfl, h.1.1.le⟩ t ⟨le_rfl, h.1.2.le⟩ he).1

/-- A cut in the clock of the curve. -/
theorem Cut.ofFun (hF : ContinuousOn F I) (h : Cut F t) (hL : 0 < Curve.clock (rawOf F) 1) :
    Cut (Curve.ofFun F).run (Phi (rawOf F) ⟨t, h.1.1.le, h.1.2.le⟩) := by
  set u : I := ⟨t, h.1.1.le, h.1.2.le⟩ with hu
  have he : ∀ a b : I, Phi (rawOf F) a = Phi (rawOf F) b → F a = F b := fun a b hab => by
    rw [← run_Phi hF hL a, ← run_Phi hF hL b, hab]
  have h0 : Phi (rawOf F) u ≠ 0 := fun h0 => by
    have h1 := he 0 u ((Phi_zero _ hL).trans h0.symm)
    exact h.1.1.ne (h.2 0 ⟨le_rfl, h.1.1.le⟩ t ⟨le_rfl, h.1.2.le⟩ h1).1
  have h1 : Phi (rawOf F) u ≠ 1 := fun h0 => by
    have h1 := he u 1 (h0.trans (Phi_one _ hL).symm)
    exact h.1.2.ne' (h.2 t ⟨h.1.1.le, le_rfl⟩ 1 ⟨h.1.2.le, le_rfl⟩ h1).2
  refine ⟨⟨lt_of_le_of_ne (Phi _ u).2.1 fun h2 => h0 (Subtype.ext h2.symm), lt_of_le_of_ne (Phi _ u).2.2 fun h2 => h1 (Subtype.ext h2)⟩,
    fun a ha b hb hab => ?_⟩
  obtain ⟨a', ha'⟩ : ∃ a' : I, a' ≤ u ∧ (Phi (rawOf F) a' : ℝ) = a := by
    obtain ⟨a', h2⟩ := Phi_surj _ hL ⟨a, ha.1, ha.2.trans (Phi _ u).2.2⟩
    rcases le_total a' u with h3 | h3
    · exact ⟨a', h3, by rw [h2]⟩
    · refine ⟨u, le_rfl, le_antisymm ?_ ha.2⟩
      have h4 : (Phi (rawOf F) u : ℝ) ≤ Phi (rawOf F) a' := Phi_mono _ h3
      rwa [h2] at h4
  obtain ⟨b', hb'⟩ : ∃ b' : I, u ≤ b' ∧ (Phi (rawOf F) b' : ℝ) = b := by
    obtain ⟨b', h2⟩ := Phi_surj _ hL ⟨b, (Phi _ u).2.1.trans hb.1, hb.2⟩
    rcases le_total u b' with h3 | h3
    · exact ⟨b', h3, by rw [h2]⟩
    · refine ⟨u, le_rfl, le_antisymm hb.1 ?_⟩
      have h4 : (Phi (rawOf F) b' : ℝ) ≤ Phi (rawOf F) u := Phi_mono _ h3
      rwa [h2] at h4
  rw [← ha'.2, ← hb'.2, run_Phi hF hL, run_Phi hF hL] at hab
  obtain ⟨h2, h3⟩ := h.2 a' ⟨a'.2.1, ha'.1⟩ b' ⟨hb'.1, b'.2.2⟩ hab
  exact ⟨by rw [← ha'.2, show a' = u from Subtype.ext h2], by rw [← hb'.2, show b' = u from Subtype.ext h3]⟩

/-- **Early cuts pass to the clock of the curve.** -/
theorem early_ofFun (hF : ContinuousOn F I) (h : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) ε, Cut F t) : Early (Curve.ofFun F) := by
  intro ε hε
  obtain ⟨t₁, -, h1⟩ := h 1 one_pos
  have hL := h1.clock hF
  have hc : ContinuousAt (fun u : I => (Phi (rawOf F) u : ℝ)) 0 := (continuous_subtype_val.comp (Phi_continuous _)).continuousAt
  have h2 : ∀ᶠ u : I in 𝓝 0, (Phi (rawOf F) u : ℝ) < ε := hc.eventually_lt_const (show (Phi (rawOf F) 0 : ℝ) < ε by
    rw [Phi_zero _ hL]; exact hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨t, ht, h3⟩ := h δ hδ
  have h4 := h3.ofFun hF hL
  refine ⟨_, ⟨h4.1.1, hb ?_⟩, cut_iff.2 h4⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  show |t - 0| < δ
  rw [sub_zero, abs_of_pos ht.1]; exact ht.2

/-- **No return to the start** in the clock of the curve. -/
theorem leaves_ofFun (hF : ContinuousOn F I) (h : ∀ t ∈ Ioc (0 : ℝ) 1, F t ≠ F 0) : Leaves (Curve.ofFun F) := by
  have hL : 0 < Curve.clock (rawOf F) 1 := N16_1Fin.clock_of_ne hF (s := 1) (t := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    (h 1 ⟨one_pos, le_rfl⟩)
  rintro t ht ⟨b, hb, he⟩
  obtain ⟨u, hu⟩ := Phi_surj _ hL ⟨b, ht.1.le.trans hb.1, hb.2⟩
  have h0 : (Curve.ofFun F).start = F 0 := by
    have h1 := run_Phi hF hL 0
    rw [Phi_zero _ hL] at h1; exact h1
  have h1 : b = Phi (rawOf F) u := by rw [hu]
  rw [h0, h1, run_Phi hF hL] at he
  refine h u ⟨lt_of_le_of_ne u.2.1 fun h2 => ?_, u.2.2⟩ he
  have h3 : u = 0 := Subtype.ext h2.symm
  rw [h3, Phi_zero _ hL] at h1
  exact (ht.1.trans_le hb.1).ne' h1

theorem Leaves.ne (h : Leaves X) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : X.run t ≠ X.run 0 := fun he =>
  h t ht ⟨t, ⟨le_rfl, ht.2⟩, he⟩

/-- **The claim** from its two halves. -/
theorem rootCuts_of (h1 : Early X) (h2 : Leaves X) : X.rootCuts := by
  constructor
  · set S := {t : ℝ | X.separatingCut t} with hS
    have h0 : IsGLB S 0 := by
      refine ⟨fun t ht => ht.1.1.le, fun b hb => ?_⟩
      by_contra hn
      obtain ⟨t, ht, h3⟩ := h1 b (not_le.1 hn)
      exact absurd (hb h3) (not_le.2 ht.2)
    obtain ⟨t, -, h3⟩ := h1 1 one_pos
    obtain ⟨u, a, -, b, c⟩ := h0.exists_seq_strictAnti_tendsto_of_notMem (fun h : X.separatingCut 0 => lt_irrefl _ h.1.1) ⟨t, h3⟩
    exact ⟨u, a, b, c⟩
  · intro t ht
    refine ⟨(X.run '' Icc t 1)ᶜ, ?_, ?_⟩
    · exact (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed.isOpen_compl.mem_nhds (h2 t ht)
    · rw [N15_1.trace_part X ht.1.le ht.2 le_rfl]
      exact disjoint_compl_left

/-- **Early cuts pass through an injective map.** -/
theorem early_map {G : SphereMap} (hG : ContinuousOn G X.trace) (hi : InjOn G X.trace) (h1 : Early X) : Early (X.map G) := by
  have hm : ∀ a ∈ I, X.run a ∈ X.trace := fun a ha => ⟨a, ha, rfl⟩
  have hc : ContinuousOn (G ∘ X.run) I := hG.comp (N17_2Window.continuous_run X).continuousOn hm
  refine early_ofFun hc fun ε hε => ?_
  obtain ⟨t, ht, h3⟩ := h1 ε hε
  obtain ⟨h4, h5⟩ := cut_iff.1 h3
  exact ⟨t, ht, h4, fun a ha b hb he => h5 a ha b hb
    (hi (hm a ⟨ha.1, ha.2.trans h4.2.le⟩) (hm b ⟨h4.1.le.trans hb.1, hb.2⟩) he)⟩

/-- **`MapStep`.** -/
theorem mapStep : MapStep := by
  intro X F hF hi hX h1 h2
  have hm : ∀ a ∈ I, X.run a ∈ closure half := fun a ha => hX ⟨a, ha, rfl⟩
  have hc : ContinuousOn (F ∘ X.run) I := hF.comp (N17_2Window.continuous_run X).continuousOn hm
  refine rootCuts_of (early_map (hF.mono hX) (hi.mono hX) h1) (leaves_ofFun hc fun t ht he => ?_)
  exact h2.ne ht (hi (hm t ⟨ht.1.le, ht.2⟩) (hm 0 ⟨le_rfl, zero_le_one⟩) he)

end IGBlueprint.Lib.N57_1Fin
