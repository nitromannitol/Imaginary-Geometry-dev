import IGBlueprint.Lib.N72_2FinWrd
import IGBlueprint.Lib.N72_2FinFus

/-!
# Node 72.2: no full fusion from `K/2-2` on

`fuseStep`: **`FuseStep`**.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N35_2Fin IGBlueprint.Lib.N47_2Fin

/-- **`FuseStep`.** -/
theorem fuseStep : FuseStep := by
  intro p hp hc
  set K := p.K with hKdef
  set μ := drift p
  set a := markedWord p with ha
  have hK : 4 < K := hp.1
  have hc2 : -2 < p.c := by have h : K / 2 - 2 ≤ p.c := hc; linarith
  obtain ⟨ε, hε, hcl⟩ := exists_cls (marked_legal hp hc2)
  have hq : (1 : ℝ) ≤ K := by linarith
  have hq0 : 0 < K := by linarith
  have htot : K / 2 - 2 ≤ a.total := by rw [ha, marked_total]; exact hc
  have hsq := Real.sq_sqrt hq0.le
  have hy := y₀_pos a.ρ
  have hstart : ∀ (r r' : Radial) (s : ℝ≥0) (i : a.Idx), r'.atCut a 0 = r.atCut a s → r'.gap a i 0 = r.gap a i s :=
    fun r r' s i h => by
      have h1 := cut_gap (r := r') (t := 0) (sib_atCut (sib_refl a) r' 0) i
      have h2 := cut_gap (r := r) (t := s) (sib_atCut (sib_refl a) r s) i
      rw [← h1, ← h2]
      have key : ∀ (c d : CircleWord) (hc : Sib a c) (hd : Sib a d), c = d → c.gap (hc.lab i) = d.gap (hd.lab i) := by
        rintro c d hc hd rfl; rfl
      exact key _ _ _ _ h
  have hgood := ae_good (μ := μ) hq0 hε hcl
  -- the last gap stays positive
  have h1 : ∀ᵐ r ∂radial K μ a, ∀ t, 0 < r.gap a (last p) t := by
    refine ae_never' (f := fun r => r.gap a (last p)) hq0 hε hcl (obs_gap a _) (fun r hr => hr.gap_cont _) (fun _ _ _ => rfl)
      (fun r r' s h => hstart r r' s _ h) (fun r hr t => ?_) hy (fun b hb => ?_) ?_
    · obtain ⟨B, -, -, h, -⟩ := hr.run; exact (h.mem _ t).1
    · exact ae_start' (X := fun i r => r.gap a i) (e := -Real.sqrt K) (m := last p) (i₀ := first p) (s := b.gap (hb.sib.lab (last p))) hq hε hb htot (by rw [neg_sq]; exact hsq) rfl
        (fun i => obs_gap a i) (fun i r hW hV => ((hV _).add continuous_const).sub hW) (fun r hr => gap_start hr hb.sib _)
        fun r B h hc => sys_top' hq0.le h hc le_last first_le
    · filter_upwards [hgood] with r hr
      show 0 < r.gap a _ 0
      rw [gap_start hr.2 hcl.sib]
      exact lt_of_lt_of_eq (by positivity : 0 < 2 * π) gap_last.symm
  -- the first gap stays below a full turn
  have h2 : ∀ᵐ r ∂radial K μ a, ∀ t, 0 < 2 * π - r.gap a (first p) t := by
    refine ae_never' (f := fun r t => 2 * π - r.gap a (first p) t) hq0 hε hcl (fun v t hv => ?_)
      (fun r hr => continuous_const.sub (hr.gap_cont _)) (fun _ _ _ => rfl)
      (fun r r' s h => by show 2 * π - _ = 2 * π - _; rw [hstart r r' s _ h]) (fun r hr t => ?_) hy (fun b hb => ?_) ?_
    · obtain ⟨F, hF, e⟩ := obs_gap a (first p) v t hv
      exact ⟨fun h => 2 * π - F h, measurable_const.sub hF, fun r => by simp only [← e]⟩
    · obtain ⟨B, -, -, h, -⟩ := hr.run; linarith [(h.mem (first p) t).2]
    · exact ae_start' (X := fun i r t => 2 * π - r.gap a i t) (e := Real.sqrt K) (m := first p) (i₀ := last p) (s := 2 * π - b.gap (hb.sib.lab (first p))) hq hε hb htot hsq rfl
        (fun i u t hu => by
          obtain ⟨F, hF, e⟩ := obs_gap a i u t hu
          exact ⟨fun h => 2 * π - F h, measurable_const.sub hF, fun r => by simp only [← e]⟩)
        (fun i r hW hV => continuous_const.sub (((hV _).add continuous_const).sub hW))
        (fun r hr => by show 2 * π - _ = _; rw [gap_start hr hb.sib])
        fun r B h hc => sys_bot' hq0.le h hc le_last first_le
    · filter_upwards [hgood] with r hr
      show 0 < 2 * π - r.gap a _ 0
      rw [gap_start hr.2 hcl.sib]
      have : a.gap (hcl.sib.lab (first p)) = 0 := gap_first
      rw [this]; linarith [Real.pi_pos]
  refine ae_of_radial (Q := fun r => ∀ t, ¬r.allFused a t) hp ?_
  filter_upwards [h1, h2] with r h1 h2 t
  rintro (h | h)
  · exact (h1 t).ne' (h _)
  · have := h (first p)
    have h3 := h2 t
    rw [this] at h3
    unfold fullTurn at h3; linarith

end IGBlueprint.Lib.N72_2Fin
