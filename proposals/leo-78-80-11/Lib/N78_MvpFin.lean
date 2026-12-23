import IGBlueprint.Lib.N78_MvpTie
import IGBlueprint.Lib.N78_MvpCvg
import IGBlueprint.Lib.N78_MvpSam
import IGBlueprint.Lib.N78_MvkFin
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.N78_Mae

/-!
# Node 78.1: `PathSidesStep`

The boundary line stopped at a fixed closed set: the density of its record is `flowMean` off the line (`same_mean`), which is the limit of the means of the
stage of the stopped line (`cvg_ae`); for such a limit the clauses hold for each line (`pathSides_det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N78_Kmv (stageOf_path stageOf_stop regular_of_facts stop_facts stop_reg' visit_cases')
open IGBlueprint.Lib.N78_Mva (PathSides PathSidesStep)

/-- `PathSides` depends only on the values off the set. -/
theorem pathSides_congr {q : ℝ} {T : Set ℂ} {g g' : ℂ → ℝ} {X : Curve} (h : EqOn g g' (H \ T)) (hs : PathSides q T g' X) : PathSides q T g X := by
  have key : ∀ {φ : ℂ → ℂ} {A : ℂ → ℝ}, (∀ u ∈ H, φ u ∈ H \ T) → ∀ {x v : ℝ}, Tendsto (fun u => g' (φ u) - chi q * A u) (𝓝[H] (x : ℂ)) (𝓝 v) →
      Tendsto (fun u => g (φ u) - chi q * A u) (𝓝[H] (x : ℂ)) (𝓝 v) := fun {φ A} ho {x v} ht => ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [h (ho u hu)])
  have hin : ∀ {φ : ℂ → ℂ} {A : ℂ → ℝ}, IsChart T φ A → ∀ u ∈ H, φ u ∈ H \ T := fun {φ A} ⟨z₀, _, _, _, h3, _⟩ u hu =>
    connectedComponentIn_subset _ _ (h3 ▸ mem_image_of_mem φ hu)
  have hv : ∀ {φ : ℂ → ℂ} {A : ℂ → ℝ}, IsChart T φ A → ∀ {s t v : ℝ}, HasVal q g' φ A s t v → HasVal q g φ A s t v :=
    fun hc _ _ _ h x hx => key (hin hc) (h x hx)
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨?_, fun φ A hc s x0 t a b c d m => ?_, fun y hy => ⟨fun φ A hc s x0 t a b c d m => ?_, fun φ A hc s x0 t a b c d => ?_⟩⟩
  · intro z₀ hz φ a1 a2 a3 A a4 s t hst hφ τ hτ hτc
    have ho := hin ⟨z₀, hz, a1, a2, a3, a4⟩
    obtain ⟨b1, b2⟩ := h1 z₀ hz φ a1 a2 a3 A a4 s t hst hφ τ hτ hτc
    exact ⟨fun hm => (b1 hm).imp fun _ h x hx => key ho (h x hx), fun hm => (b2 hm).imp fun _ h x hx => key ho (h x hx)⟩
  · obtain ⟨e1, e2⟩ := h2 φ A hc s x0 t a b c d m
    exact ⟨fun p q => hv hc (e1 p q), fun p q => hv hc (e2 p q)⟩
  · obtain ⟨e1, e2⟩ := (h3 y hy).1 φ A hc s x0 t a b c d m
    exact ⟨fun p q => hv hc (e1 p q), fun p q => hv hc (e2 p q)⟩
  · obtain ⟨e1, e2⟩ := (h3 y hy).2 φ A hc s x0 t a b c d
    exact ⟨fun p q => (e1 p q).imp fun _ h => ⟨hv hc h.1, hv hc h.2⟩, fun p q => (e2 p q).imp fun _ h => ⟨hv hc h.1, hv hc h.2⟩⟩

/-- Almost every line is the path of a regular stage. -/
theorem ae_stage {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready) :
    ∀ᵐ h ∂w.field q, ∃ a : Stage, a.path = graphPath q w h ∧ Facts w a ∧ Reg w a ∧ 0 < a.life := by
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec (k := q) ⟨hq.1, hq.2.le⟩ hw
  have h4 := N40_1Fin.ae_reg hq hw
  rw [← h2] at h4
  have h5 : ∀ᵐ c ∂chordal q w, ∃ a : Stage, a.path = c ∧ Facts w a ∧ Reg w a ∧ 0 < a.life := by
    filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c a b using ⟨_, a.1, a.2, b.1, b.2⟩
  rw [← N78_Mae.graph_law hq.1 hw.1] at h5
  exact ae_of_ae_map (N47_3Fin.graph_spec hq.1 hw.1).1.aemeasurable h5

/-- **`PathSides` for a line of a stage stopped at a closed set.** -/
theorem pathSides_stop {q : ℝ} {w : Word} (hw : w.ordered) {a : Stage} (hF : Facts w a) (hR : Reg w a) (hl : 0 < a.life) {C : Set Sph} (hC : IsClosed C)
    (hc : Cvg q w (a.path.through C)) : PathSides q (a.path.through C).finiteTrace (flowMean q w (a.path.through C)) (a.path.through C) := by
  rcases visit_cases' hF hC with ⟨T, hT, -, hTC, he⟩ | ⟨-, he⟩
  · rcases (show (0 : ℝ≥0) ≤ T from bot_le).eq_or_lt with h0 | h0
    · refine N78_Mvk.path_const fun u hu => ?_
      have h1 : a.path.run 0 = pt 0 := by
        obtain ⟨κ, R, hrun⟩ := N62_8Fin.stage_clock hR hl 0
        rw [hrun 0 ⟨le_rfl, one_pos⟩, R.zero, hF.gen.1.1]
      have h2 : a.path.run 0 ∈ C := by rw [h1]; rwa [← h0, hF.gen.1.1] at hTC
      have h3 : a.path.firstTime C = 0 :=
        le_antisymm (N78_Mvk.time_le ⟨le_rfl, zero_le_one⟩ h2) (N15_3G1Cut.firstTime_mem a.path C).1
      rw [N78_Mvk.run_through _ _ hu, h3, zero_mul, h1]
      exact N78_Mse.zero_not_half
    · rw [he] at hc ⊢
      exact pathSides_det (env_of (stop_facts hF hT) (stop_reg' hF hT) hw (ENNReal.coe_pos.2 h0) (stageOf_stop hF hT) hc)
  · rw [he] at hc ⊢
    exact pathSides_det (env_of hF hR hw hl (stageOf_path (regular_of_facts hF hl) hF) hc)

/-- **`PathSidesStep`**: the values at the boundary line stopped at a fixed closed set. -/
theorem pathSidesStep : PathSidesStep := by
  intro q w hq hw C hC g R
  filter_upwards [same_mean hq hw hC R, cvg_ae hq hw hC, ae_stage hq hw] with h e c ⟨a, he, hF, hR, hl⟩
  rw [← he] at e c ⊢
  exact pathSides_congr e (pathSides_stop hw.1 hF hR hl hC c)

end IGBlueprint.Lib.N78_Mvp
