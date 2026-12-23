import IGBlueprint.Lib.N44_3FinDefs
import IGBlueprint.Lib.N44_1Fin
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 44.3 from the steps

`filling_two`, `filling_compl`, `nonneg_compl`: the band is inside the window of 44.2 and is preserved by the exchange of ends.
`between`: the clause on the arms. `of_steps`: the node, from 43.3, 43.4 and 44.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_3Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (flip)

variable {K : ℝ} {w : Word}

theorem filling_two (hw : w.filling K) : w.twoEnded K := by
  refine ⟨hw.1, fun e r hr => (hw.2 e r hr).trans_lt ?_⟩
  unfold crit avoid; linarith

theorem cum_compl' (K : ℝ) (w : Word) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s, 0 ≤ s ∧ (w.complement K).cum t r = crit K - w.cum t.opp s := by
  obtain ⟨s, h0, h1⟩ := N43_3Fin.cum_compl K w t.opp hr
  have e : t.opp.opp = t := by cases t <;> rfl
  rw [e] at h1
  exact ⟨s, h0, h1⟩

theorem filling_compl (hw : w.filling K) (hn : w.nonneg) : (w.complement K).filling K := by
  refine ⟨(N43_3Fin.compl_twoEnded (filling_two hw)).1, fun t r hr => ?_⟩
  obtain ⟨s, h0, h1⟩ := cum_compl' K w t hr
  rw [h1]; linarith [hn t.opp s h0]

theorem nonneg_compl (hw : w.filling K) : (w.complement K).nonneg := fun t r hr => by
  obtain ⟨s, h0, h1⟩ := cum_compl' K w t hr
  rw [h1]; linarith [hw.2 t.opp s h0]

/-- **The clause on the arms.** -/
theorem between (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K) (hw : w.filling K)
    (hn : w.nonneg) {v : ℂ} (hv : v ∈ H) : ∀ᵐ h ∂w.field K, betweenArms K w v h := by
  obtain ⟨z, hz, m, rfl⟩ := N44_1Fin.list_through hv
  filter_upwards [(N44_1Fin.highFill_spec N44_1Fin.steps h43 h44 hK (filling_two hw)).2 z hz, S.band h43 K w (z m) hK hw hn hv]
    with h ⟨L, F⟩ hin
  obtain ⟨p1, p2, -⟩ := F.past m
  have hc := S.cross z _ m L hin
  obtain ⟨d1, d2⟩ := S.disk z _ m L hin
  have hl := L.finish .left m
  have hr := L.finish .right m
  refine ⟨fun e => ?_, hl, hr, L.simple .left m, L.simple .right m, hc.1, hc, d1, d2, p2, ?_⟩
  · have h1 := N44_1Fin.im_shore hl
    have h2 := N44_1Fin.im_shore hr
    have e' : (N44_1Fin.legs K w z h .left m).finish = (N44_1Fin.legs K w z h .right m).finish := e
    rw [e'] at h1
    simp only [Side.sign] at h1 h2
    linarith
  · refine ⟨(highFill K w h).firstTime {pt (z m)}, ?_, fun t ht => ?_⟩
    · show _ ∈ (highFill K w h).times (pt (z m))
      exact (congrArg (fun T => (highFill K w h).firstTime {pt (z m)} ∈ T) p1).mpr rfl
    · have h1 : t ∈ ({(highFill K w h).firstTime {pt (z m)}} : Set ℝ) := (congrArg (fun T => t ∈ T) p1).mp ht
      exact h1

/-- **Node 44.3 from the steps**, 43.3, 43.4 and 44.2. -/
theorem of_steps (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (h2 : N44_2Fin.Statement) : Statement := by
  intro K w U a b f hK hw hn hb hf
  have hf' : StripChart (f ∘ exchange) (onSphere U) b a := DefectA03.stripChart_exchange hf
  have hw' := filling_compl hw hn
  obtain ⟨a1, a2, -⟩ := h2 K w U a b f hK (filling_two hw) hb hf
  obtain ⟨b1, b2, -⟩ := h2 K (w.complement K) U b a (f ∘ exchange) hK (filling_two hw') hb hf'
  exact ⟨⟨a2, a1, fun z hz => between S h43 h44 hK hw hn hz⟩, ⟨b2, b1, fun z hz => between S h43 h44 hK hw' (nonneg_compl hw) hz⟩⟩

end IGBlueprint.Lib.N44_3Fin
