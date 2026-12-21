import IGBlueprint.Lib.N4_1ImageTrace
import IGBlueprint.Lib.N4_1StoppedRecordRead

/-! The first reference edge-or-killing horizon contains the common
image prefix. At a true terminal observation the horizons coincide. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem reference_stop_matches {a b : Stage} {τ T : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
    (hs : ContinuousOn s (Icc 0 τ)) (hsm : StrictMonoOn s (Icc 0 τ)) (hs0 : s 0=0)
    {C E : Set ℂ} (hE : E⊆C) {f : ℂ → ℂ} (hfi : InjOn f C)
    (hC : ∀ t∈Icc 0 τ, a.η t∈C)
    (he : ∀ t∈Icc 0 τ, b.η (s t)=f (a.η t))
    (hbefore : ∀ t<τ, a.η t∉E)
    (hl : (s τ:ℝ≥0∞)≤b.life) (hTl : (T:ℝ≥0∞)≤b.life)
    (hb : ∀ t<T, b.η t∉f '' E)
    (ht : (T:ℝ≥0∞)=b.life ∨ b.η T∈f '' E) :
    s τ≤T ∧ (((s τ:ℝ≥0∞)=b.life ∨ a.η τ∈E) → T=s τ) := by
  have hle : s τ≤T := by
    by_contra! h
    have hmem : T∈Icc 0 (s τ) := ⟨bot_le,h.le⟩
    obtain ⟨t,ht',hts⟩ := (clock_bij hs hsm hs0 rfl).surjOn hmem
    have hlt : t<τ := (hsm.lt_iff_lt ht' ⟨bot_le,le_rfl⟩).1 (hts ▸ h)
    rcases ht with hh|hh
    · exact (not_le_of_gt (ENNReal.coe_lt_coe.2 h)) (hh ▸ hl)
    · rw [←hts,he t ht'] at hh
      obtain ⟨z,hz,hez⟩ := hh
      exact hbefore t hlt (hfi (hE hz) (hC t ht') hez ▸ hz)
  refine ⟨hle,?_⟩
  intro h
  rcases h with h|h
  · exact le_antisymm (ENNReal.coe_le_coe.1 (h ▸ hTl)) hle
  · by_contra! hn
    exact hb (s τ) (lt_of_le_of_ne hle (Ne.symm hn)) ⟨_,h,(he τ ⟨bot_le,le_rfl⟩).symm⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_stop_matches
