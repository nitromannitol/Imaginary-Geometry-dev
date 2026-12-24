import IGBlueprint.Lib.N72_8FinTtlSam
import IGBlueprint.Lib.N66_1FinRSid
import IGBlueprint.Lib.N59_2FinCurve
import IGBlueprint.Lib.N17_2Window

/-!
# Node 72.8, `TurnPlane`: a path which follows another path in a chart

`fol_upto`: if the path of `Y` follows the path of `X` through `Φ` at the beginning, and can always be continued a little, then it follows it as long as `X` stays in the set `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol FullS StS)

variable {k : ℝ} {w v : Word} {X Y : Stage} {g h : HField} {Φ : ℂ → ℂ} {W : Set ℂ} {T : ℝ} {σ σ' : ℝ → ℝ} {I J : Set ℝ}

/-- The point of the path. -/
def tr (X : Stage) (t : ℝ) : ℂ := value (X.path.run t)

theorem tr_pt {t : ℝ} {z : ℂ} (e : X.path.run t = pt z) : tr X t = z := by unfold tr; rw [e]; rfl

theorem Nice.pt_tr (hX : Nice k w X h) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : X.path.run t = pt (tr X t) ∧ 0 ≤ (tr X t).im := by
  obtain ⟨z, h1, h2⟩ := hX.up t ht
  rw [tr_pt h2]; exact ⟨h2, h1⟩

theorem run_cont (X : Stage) : Continuous X.path.run := N17_2Window.continuous_run X.path

theorem Nice.tr_cont (hX : Nice k w X h) : ContinuousOn (tr X) (Ico 0 1) := fun t ht => by
  have h1 : ContinuousAt value (X.path.run t) := by rw [(hX.pt_tr ht).1]; exact N59_2Fin.continuousAt_value' (OnePoint.coe_ne_infty _)
  exact (ContinuousAt.comp (g := value) (f := X.path.run) h1 (run_cont X).continuousAt).continuousWithinAt

theorem Nice.inj_all (hX : Nice k w X h) (h1 : X.path.run 1 = pole) : InjOn X.path.run (Icc 0 1) := by
  have key : ∀ t ∈ Ico (0 : ℝ) 1, X.path.run t ≠ X.path.run 1 := fun t ht => by
    rw [h1, (hX.pt_tr ht).1]; exact OnePoint.coe_ne_infty _
  intro s hs t ht e
  rcases hs.2.eq_or_lt with rfl | hs' <;> rcases ht.2.eq_or_lt with rfl | ht'
  · rfl
  · exact absurd e.symm (key t ⟨ht.1, ht'⟩)
  · exact absurd e (key s ⟨hs.1, hs'⟩)
  · exact hX.inj ⟨hs.1, hs'⟩ ⟨ht.1, ht'⟩ e

theorem _root_.IGBlueprint.Lib.N72_8Fin.Tsn.Fol.mono (h : Fol Φ W X Y σ I) (hJ : J ⊆ I) : Fol Φ W X Y σ J :=
  ⟨h.1.mono hJ, h.2.1.mono hJ, h.2.2.1.mono_left hJ, fun u hu => h.2.2.2 u (hJ hu)⟩

theorem _root_.IGBlueprint.Lib.N72_8Fin.Tsn.Fol.congr (h : Fol Φ W X Y σ I) (e : EqOn σ' σ I) : Fol Φ W X Y σ' I := by
  refine ⟨h.1.congr e, h.2.1.congr e.symm, fun u hu => by rw [e hu]; exact h.2.2.1 hu, fun u hu => ?_⟩
  rw [e hu]; exact h.2.2.2 u hu

/-- The clock is determined by the paths. -/
theorem fol_unique (hY : Nice k v Y g) (h : Fol Φ W X Y σ I) (h' : Fol Φ W X Y σ' I) : EqOn σ σ' I := fun u hu => by
  obtain ⟨z, -, h1, h2⟩ := h.2.2.2 u hu
  obtain ⟨z', -, h3, h4⟩ := h'.2.2.2 u hu
  have e : z = z' := OnePoint.coe_injective (h1.symm.trans h3)
  exact hY.inj (h.2.2.1 hu) (h'.2.2.1 hu) (by rw [h2, h4, e])

/-- **Following up to a time.** -/
theorem fol_upto (hX : Nice k w X h) (hY : Nice k v Y g) (hY1 : Y.path.run 1 = pole) (hT : T ∈ Ioo (0 : ℝ) 1) (hin : ∀ u ∈ Icc 0 T, tr X u ∈ W)
    (hΦ : ContinuousOn Φ W) (hst : ∃ o ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = 0 ∧ Fol Φ W X Y σ (Icc 0 o))
    (hgo : ∀ o ∈ Ioo 0 T, ∀ σ, σ 0 = 0 → Fol Φ W X Y σ (Icc 0 o) → ∃ o₂ > o, ∃ σ', σ' 0 = 0 ∧ Fol Φ W X Y σ' (Icc 0 o₂)) :
    ∃ σ, σ 0 = 0 ∧ Fol Φ W X Y σ (Icc 0 T) := by
  have hTI : Icc 0 T ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hT.2⟩
  have hYi := hY.inj_all hY1
  set f : ℝ → Sph := fun u => pt (Φ (tr X u)) with hf
  have hfc : ContinuousOn f (Icc 0 T) := OnePoint.continuous_coe.comp_continuousOn (hΦ.comp (hX.tr_cont.mono hTI) hin)
  set σ₀ : ℝ → ℝ := fun u => Function.invFunOn Y.path.run (Icc 0 1) (f u) with hσ₀
  -- each clock is `σ₀`
  have huni : ∀ {o : ℝ} {σ : ℝ → ℝ}, Fol Φ W X Y σ (Icc 0 o) → EqOn σ σ₀ (Icc 0 o) := fun {o σ} hF u hu => by
    obtain ⟨z, -, h1, h2⟩ := hF.2.2.2 u hu
    have h3 : Y.path.run (σ u) = f u := by rw [h2, hf]; show _ = pt (Φ (tr X u)); rw [tr_pt h1]
    have h4 : σ u ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (hF.2.2.1 hu)
    have h5 : f u ∈ Y.path.run '' Icc 0 1 := ⟨_, h4, h3⟩
    exact hYi h4 (Function.invFunOn_mem h5) (h3.trans (Function.invFunOn_eq h5).symm)
  set S : Set ℝ := {o | o ∈ Ioc 0 T ∧ ∃ σ, σ 0 = 0 ∧ Fol Φ W X Y σ (Icc 0 o)} with hS
  obtain ⟨o₀, ho₀, σ₁, z₁, F₁⟩ := hst
  have hne : min o₀ T ∈ S := ⟨⟨lt_min ho₀.1 hT.1, min_le_right _ _⟩, σ₁, z₁, F₁.mono (Icc_subset_Icc le_rfl (min_le_left _ _))⟩
  have hbd : BddAbove S := ⟨T, fun o ho => ho.1.2⟩
  set s := sSup S with hs
  have hs0 : 0 < s := lt_of_lt_of_le hne.1.1 (le_csSup hbd hne)
  have hsT : s ≤ T := csSup_le ⟨_, hne⟩ fun o ho => ho.1.2
  have hlow : ∀ u ∈ Ico 0 s, ∃ o ∈ S, u < o := fun u hu => exists_lt_of_lt_csSup ⟨_, hne⟩ hu.2
  have hz : σ₀ 0 = 0 := by
    obtain ⟨⟨h1, -⟩, σ, h2, h3⟩ := hne
    rw [← huni h3 ⟨le_rfl, h1.le⟩, h2]
  have hF : ∀ u ∈ Ico 0 s, σ₀ u ∈ Ico (0 : ℝ) 1 ∧ Y.path.run (σ₀ u) = f u := fun u hu => by
    obtain ⟨o, ⟨-, σ, -, h3⟩, h4⟩ := hlow u hu
    have hu' : u ∈ Icc 0 o := ⟨hu.1, h4.le⟩
    obtain ⟨z, -, h5, h6⟩ := h3.2.2.2 u hu'
    rw [← huni h3 hu']
    exact ⟨h3.2.2.1 hu', by rw [h6, hf]; show _ = pt (Φ (tr X u)); rw [tr_pt h5]⟩
  have hm : StrictMonoOn σ₀ (Ico 0 s) := fun u hu u' hu' huu => by
    obtain ⟨o, ⟨-, σ, -, h3⟩, h4⟩ := hlow u' hu'
    have h5 : u ∈ Icc 0 o := ⟨hu.1, (huu.trans h4).le⟩
    have h6 : u' ∈ Icc 0 o := ⟨hu'.1, h4.le⟩
    rw [← huni h3 h5, ← huni h3 h6]; exact h3.2.1 h5 h6 huu
  -- the values are on the path, also at the end
  have hcpt : IsCompact (Y.path.run '' Icc 0 1) := isCompact_Icc.image (run_cont Y)
  have hsI : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hsT
  have hval : ∀ u ∈ Icc 0 s, f u ∈ Y.path.run '' Icc 0 1 := by
    have h1 : closure (Ico 0 s) = Icc 0 s := closure_Ico hs0.ne
    have h2 : ContinuousOn f (closure (Ico 0 s)) := by rw [h1]; exact hfc.mono hsI
    intro u hu
    refine closure_minimal ?_ hcpt.isClosed (h2.image_closure ⟨u, by rw [h1]; exact hu, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, Ico_subset_Icc_self (hF u hu).1, (hF u hu).2⟩
  have hc : ContinuousOn σ₀ (Icc 0 s) := (N66_1Fin.cont_inv isCompact_Icc (run_cont Y).continuousOn hYi).comp (hfc.mono hsI) hval
  have hr : ∀ u ∈ Icc 0 s, σ₀ u ∈ Ico (0 : ℝ) 1 ∧ Y.path.run (σ₀ u) = f u := fun u hu => by
    have h1 := Function.invFunOn_mem (hval u hu)
    have h2 := Function.invFunOn_eq (hval u hu)
    refine ⟨⟨h1.1, lt_of_le_of_ne h1.2 fun h3 => ?_⟩, h2⟩
    have h4 : Y.path.run (σ₀ u) = f u := h2
    rw [h3, hY1] at h4
    exact OnePoint.infty_ne_coe _ h4
  have hm' : StrictMonoOn σ₀ (Icc 0 s) := fun u hu u' hu' huu => by
    rcases hu'.2.eq_or_lt with e | hlt
    · have hs' : ∀ x, x < u' → x < s := fun x hx => hx.trans_eq e
      set m := (u + u') / 2 with hmd
      have a1 : u < m := by linarith
      have a2 : m < u' := by linarith
      have a0 : 0 ≤ m := by linarith [hu.1]
      refine (hm ⟨hu.1, hs' _ huu⟩ ⟨a0, hs' _ a2⟩ a1).trans_le ?_
      have h1 : Tendsto σ₀ (𝓝[Ioo m u'] u') (𝓝 (σ₀ u')) := (hc u' hu').mono_left (nhdsWithin_mono _ fun x hx => ⟨a0.trans hx.1.le, (hs' _ hx.2).le⟩)
      have : (𝓝[Ioo m u'] u').NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo a2.ne]; exact ⟨a2.le, le_rfl⟩)
      refine ge_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hm ⟨a0, hs' _ a2⟩ ⟨a0.trans hx.1.le, hs' _ hx.2⟩ hx.1).le
    · exact hm ⟨hu.1, huu.trans hlt⟩ ⟨hu'.1, hlt⟩ huu
  have hFs : Fol Φ W X Y σ₀ (Icc 0 s) := ⟨hc, hm', fun u hu => (hr u hu).1, fun u hu =>
    ⟨tr X u, hin u (hsI hu), (hX.pt_tr (hTI (hsI hu))).1, (hr u hu).2⟩⟩
  rcases hsT.eq_or_lt with e | hlt
  · rw [← e]; exact ⟨σ₀, hz, hFs⟩
  · obtain ⟨o₂, ho₂, σ', z', F'⟩ := hgo s ⟨hs0, hlt⟩ σ₀ hz hFs
    have : min o₂ T ∈ S := ⟨⟨lt_min (hs0.trans ho₂) hT.1, min_le_right _ _⟩, σ', z', F'.mono (Icc_subset_Icc le_rfl (min_le_left _ _))⟩
    exact absurd (le_csSup hbd this) (not_le.2 (lt_min ho₂ hlt))

end IGBlueprint.Lib.N72_8Fin.Ttl
