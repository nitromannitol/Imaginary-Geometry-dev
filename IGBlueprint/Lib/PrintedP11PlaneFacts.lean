import IGBlueprint.Lib.PrintedSheetsApart
import IGBlueprint.Lib.PrintedP11SingularDefs
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N29_2Assembly
import IGBlueprint.Lib.N29_12FinGrid
import IGBlueprint.Lib.N30_3FinNorm

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint Lib.N29_1

theorem sheet_line {p : Seed} {e : PlaneRay} (he : LogProps e) (hc : Continuous e.tipLog)
    (i m : ℤ) (θ : ℝ) : LineFacts (sheets p θ (e.addIndex i).sequence m) := by
  obtain ⟨hI, h1, h2, h3, h4⟩ := isLine_logLine he hc i m p θ
  have hs := logSecants_spec (f := (sheets p θ (e.addIndex i).sequence m).pos) ⟨h1, h2, h3, h4⟩
  have ha : (sheets p θ (e.addIndex i).sequence m).arg =
      logSecants univ (sheets p θ (e.addIndex i).sequence m).pos := by
    show logSecants (sheets p θ (e.addIndex i).sequence m).I _ = _
    rw [show (sheets p θ (e.addIndex i).sequence m).I = univ from hI]
    rfl
  refine ⟨hI, h1, h2, h3, h4, ?_, ?_⟩
  · rw [ha]
    exact hs.1
  · rw [ha]
    exact hs.2

theorem sheet_pos {p : Seed} {e : PlaneRay} (he : LogProps e) (i m : ℤ) (θ : ℝ) :
    (sheets p θ (e.addIndex i).sequence m).pos = deck (i + m) ∘ e.tipLog :=
  logLine_pos he.toTipProps i m ⊤ rfl p θ

theorem sequence_addIndex (e : PlaneRay) (i n : ℤ) :
    Ray.addIndex (e.addIndex i).sequence n = (e.addIndex (i + n)).sequence := by
  funext k
  show ((e.addIndex i).exitRay (exhauster ⊤ k)).addIndex n = (e.addIndex (i + n)).exitRay (exhauster ⊤ k)
  rw [← Lib.N30_3Fin.addIndex_addIndex]
  rfl

/-- Assembly, first step: from `sheets_apart` and node 29.5. -/
theorem singular_plane_facts (p : Seed) (hp : p.good) (hk : p.q < 4) : PlaneFacts p := by
  intro θ hθ Ω _ P _ h γ hg
  have hσ : 0 < p.σ := Lib.N29_12Fin.σ_pos hp hk
  have hT : 0 < p.r / p.σ := div_pos (Lib.N29_12Fin.r_pos hp) hσ
  set T : ℝ := p.r / p.σ with hTdef
  set n : ℤ := ⌊(θ 1 - θ 0) / T⌋ with hn
  have hgap : θ 1 - (θ 0 + n * T) ∈ Ioo 0 T := by
    have h1 : (n : ℝ) * T ≤ θ 1 - θ 0 := (le_div_iff₀ hT).1 (Int.floor_le _)
    have h2 : θ 1 - θ 0 < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
    have h3 := hθ n
    refine ⟨?_, by linarith⟩
    rcases h1.lt_or_eq with h4 | h4
    · linarith
    · exact absurd h4.symm h3
  have hlaw := (Lib.N24_5.planeLaw_rayLaw hp).2.1
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated :=
    Lib.N29_1.ae_entrance_fst hp (hlaw.mono fun _ h => h.1)
  set θ' : Fin 2 → ℝ := ![θ 0 + n * T, θ 1] with hθ'
  set γ' : Ω → Fin 2 → Ray := fun x => ![Ray.addIndex (γ x 0) n, γ x 1] with hγ'
  have hind := Lib.N29_2.independentOver_coordinate_map hg.2.2.2.2
    (fun i : Fin 2 => if i = 0 then fun g : Ray => Ray.addIndex g n else id)
    (fun i => by
      by_cases hi : i = 0
      · simpa [hi] using Lib.PlaneTurn.measurable_ray_addIndex n
      · simpa [hi] using measurable_id)
  have hg' : conicPair p P θ' h γ' := by
    refine ⟨hg.1, hg.2.1, hg.2.2.1, fun i => ?_, ?_⟩
    · fin_cases i
      · exact Lib.N29_2.raySample_reindex hp hσ.ne' (hg.2.2.2.1 0) hgen n
      · exact hg.2.2.2.1 1
    · have e : γ' = fun x i => (if i = 0 then fun g : Ray => Ray.addIndex g n else id) (γ x i) := by
        funext x i
        fin_cases i <;> rfl
      rw [e]
      exact hind
  have h29 := n29_5 p P θ' h γ' hp hk hg' hgap
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog := by
    filter_upwards [hlaw, ae_logProps hp hk, ae_continuous_tipLog hp hk] with e h1 h2 h3
    exact ⟨h1.1, h2, h3⟩
  filter_upwards [h29, ae_sample_shift hp hg hQ] with x h29 hx
  obtain ⟨e0, ⟨hgen0, he0, hc0⟩, i0, hi0⟩ := hx 0
  obtain ⟨e1, ⟨-, he1, hc1⟩, i1, hi1⟩ := hx 1
  have h00 : γ' x 0 = (e0.addIndex (i0 + n)).sequence := by
    show Ray.addIndex (γ x 0) n = _
    rw [hi0, sequence_addIndex]
  have h11 : γ' x 1 = (e1.addIndex i1).sequence := hi1
  have line0 : ∀ m, LineFacts (sheets p (θ' 0) (γ' x 0) m) := fun m => by
    rw [h00]
    exact sheet_line he0 hc0 _ _ _
  have line1 : ∀ m, LineFacts (sheets p (θ' 1) (γ' x 1) m) := fun m => by
    rw [h11]
    exact sheet_line he1 hc1 _ _ _
  have harc : ∀ s u : ℝ, s < u →
      ¬ (sheets p (θ' 0) (γ' x 0) 0).pos '' Icc s u ⊆ range (sheets p (θ' 0) (γ' x 0) 1).pos := by
    intro s u hsu
    have hf := line0 1
    set f := (sheets p (θ' 0) (γ' x 0) 1).pos with hfdef
    have hf1 : f = deck (i0 + n + 1) ∘ e0.tipLog := by
      rw [hfdef, h00]
      exact sheet_pos he0 _ _ _
    have h0f : (sheets p (θ' 0) (γ' x 0) 0).pos = deck (-1) ∘ f := by
      rw [hf1, h00, sheet_pos he0]
      funext t
      simp only [Function.comp_apply, deck]
      push_cast
      ring
    rw [h0f]
    refine no_runAlong_deck hgen0 ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩ (fun t => ?_)
      (by norm_num) hsu
    show Complex.exp (f t) = e0.η t
    rw [hf1, Function.comp_apply, exp_deck]
    exact exp_tipLog (he0.tip t) (he0.ne t)
  intro m
  have key := sheets_apart p hp hk θ' (γ' x) hgap line0 line1 h29 harc (m - n)
  have ha : sheets p (θ' 0) (γ' x 0) (m - n) = sheets p (θ 0) (γ x 0) m := by
    have hpos : (sheets p (θ' 0) (γ' x 0) (m - n)).pos = (sheets p (θ 0) (γ x 0) m).pos := by
      rw [h00, hi0, sheet_pos he0, sheet_pos he0, show i0 + n + (m - n) = i0 + m by ring]
    have hoff : (sheets p (θ' 0) (γ' x 0) (m - n)).offset = (sheets p (θ 0) (γ x 0) m).offset := by
      show -(θ 0 + n * T) * p.σ - ((m - n : ℤ) : ℝ) * p.r = -(θ 0) * p.σ - (m : ℝ) * p.r
      rw [hTdef]
      push_cast
      field_simp
      ring
    have hI : (sheets p (θ' 0) (γ' x 0) (m - n)).I = (sheets p (θ 0) (γ x 0) m).I := by
      rw [(line0 (m - n)).1, hi0]
      exact ((sheet_line he0 hc0 i0 m (θ 0)).1).symm
    have harg : (sheets p (θ' 0) (γ' x 0) (m - n)).arg = (sheets p (θ 0) (γ x 0) m).arg := by
      show logSecants (sheets p (θ' 0) (γ' x 0) (m - n)).I (sheets p (θ' 0) (γ' x 0) (m - n)).pos =
        logSecants (sheets p (θ 0) (γ x 0) m).I (sheets p (θ 0) (γ x 0) m).pos
      rw [hI, hpos]
    cases hA : sheets p (θ' 0) (γ' x 0) (m - n)
    cases hB : sheets p (θ 0) (γ x 0) m
    simp only [hA, hB] at hpos hoff hI harg
    subst hpos hoff hI harg
    rfl
  rw [ha] at key
  exact key

end IGBlueprint.PrintedIV
