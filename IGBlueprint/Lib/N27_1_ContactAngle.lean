import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_1_ExpDiagonal

/-! 27.1: the position and the correction at the contact. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ContactAngle {b : Passage} {s : ℝ} (hs : s ∈ b.I)
    {x' : ℝ} {c : ℝ → ℂ} (hcH : ∀ r ∈ b.I ∩ Ioi s, c r ∈ IGBlueprint.H)
    {V : ℂ → ℂ} (hV : ContinuousOn V (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (he : ∀ r ∈ b.I ∩ Ici s, b.pos r = V (c r))
    {T : ℂ × ℂ → ℝ} (hT : ContinuousOn T ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (x' : ℂ) IGBlueprint.H)) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (x' : ℂ) IGBlueprint.H), z ≠ w →
        ArgOf (T (z,w)) ((V w - V z) / (w-z)))
    {l : Filter ℝ} (htail : ∀ u ∈ b.I, b.I ∩ Ioi u ∈ l)
    (hc : Tendsto c l (𝓝 (x' : ℂ)))
    {Δ : ℝ → ℝ} (hΔ : ∀ r, Δ r = T (c r,x') + expTurn (b.pos r) (V x')) :
    Tendsto b.pos l (𝓝 (V x')) ∧
      Tendsto Δ l (𝓝 (T (x',x') + (V x').im)) := by
  have hH : ∀ᶠ r in l, c r ∈ IGBlueprint.H := by
    filter_upwards [htail s hs] with r hr
    exact hcH r hr
  have hxJ : (x' : ℂ) ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) := Or.inr (Or.inl rfl)
  have hcJ : Tendsto c l (𝓝[insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)] (x' : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hc, hH.mono fun r hr => Or.inr (Or.inr hr)⟩
  have hpos : Tendsto b.pos l (𝓝 (V x')) := by
    refine ((hV _ hxJ).tendsto.comp hcJ).congr' ?_
    filter_upwards [htail s hs] with r hr
    exact (he r ⟨hr.1, mem_Ici.2 (le_of_lt (mem_Ioi.1 hr.2))⟩).symm
  have hmem : ((x' : ℂ), (x' : ℂ)) ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) ×ˢ
      insert (x' : ℂ) IGBlueprint.H := ⟨hxJ, Or.inl rfl⟩
  have h2 : Tendsto (fun r => T (c r, (x' : ℂ))) l (𝓝 (T ((x' : ℂ), (x' : ℂ)))) := by
    refine (hT.1 _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hc.prodMk_nhds tendsto_const_nhds, ?_⟩)
    exact hH.mono fun r hr => ⟨Or.inr (Or.inr hr), Or.inl rfl⟩
  have hcont := ((ExpDiagonal (V x')).self_of_nhds).1
  have h3 : Tendsto (fun r => expTurn (b.pos r) (V x')) l (𝓝 (expTurn (V x') (V x'))) :=
    hcont.tendsto.comp (hpos.prodMk_nhds tendsto_const_nhds)
  have e : expTurn (V x') (V x') = (V x').im := by
    unfold expTurn
    rw [if_pos rfl, add_zero]
  rw [e] at h3
  exact ⟨hpos, (h2.add h3).congr fun r => (hΔ r).symm⟩

end IGBlueprint.Lib.N27_1
