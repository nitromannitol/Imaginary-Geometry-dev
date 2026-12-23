import IGBlueprint.Lib.N42_4FinGtp
import IGBlueprint.Lib.N40_1FinSnoc

/-!
# Node 42.4: programs of constant times in a gap and at the wall of the chord

`cst`: a program of constant times whose cuts are available at the wall of the chord, with the angles lowered by `π`, has available
cuts in the field of the gap, and the same tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (ae_path inv_all prob_law ftime atStage_succ)
open IGBlueprint.Lib.N40_1Fin (Al al_append al_iff tip cs step_cut valid_const)

variable {K k : ℝ} {u : BoundaryPlan}

/-- The run of the lowered plan, with the strands. -/
theorem ae_rbs {b b' : Steps} (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u)
    (h0 : ∀ g, Rb k (Outward.atStage k b u g 0) (Outward.atStage k b' (lower u) (shift g (π * chi k)) 0)) :
    ∀ᵐ g ∂b.law, ∀ n, (∀ m < n, Goes k u (Outward.atStage k b u g m)) →
      Rb k (Outward.atStage k b u g n) (Outward.atStage k b' (lower u) (shift g (π * chi k)) n) ∧
        ∀ i, u[(Outward.atStage k b u g n).index]? = some i → (Outward.atStage k b u g n).state.runs k i.θ →
          (Outward.atStage k b' (lower u) (shift g (π * chi k)) n).state.strand k (i.θ - π) =
            (Outward.atStage k b u g n).state.strand k i.θ := by
  have := prob_law hk hb
  have h1 : ∀ᵐ g ∂b.law, ∀ n, Low k u (Outward.atStage k b u g n) := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
    exact ae_low hk ha h
  filter_upwards [h1, ae_path hk hb hu ha, ae_rb hk hb hu ha h0] with g a1 a2 a3 n hn
  have h2 := a3 n hn
  refine ⟨h2, fun i hi hr => ?_⟩
  exact (h2.strand hr.1 i.θ).trans ((a1 n).eq hi hr (h2.tie _) (a2.2 n i hi hr))

theorem al_live {v : List Switch} : ∀ {c : SwitchState}, c.done = false → Al k c v → (c.run k v).done = false := by
  induction v with
  | nil => exact fun h _ => h
  | cons i v ih =>
    intro c _ h
    rw [N40_1Fin.run_cons, step_cut h.1]
    exact ih (c := N40_1Fin.cut c k i) rfl h.2

/-- The lowered angles. -/
def lo (m : List (ℝ × ℝ≥0)) : List (ℝ × ℝ≥0) := m.map fun i => (i.1 - π, i.2)

theorem lower_plan (m : List (ℝ × ℝ≥0)) : lower (plan (cs m)) = plan (cs (lo m)) := by
  unfold lower plan cs lo
  simp only [List.map_map]
  rfl

/-- **Constant times in a gap and at the wall.** -/
theorem cst (hK : 4 < K) (m : List (ℝ × ℝ≥0)) (hne : m ≠ []) (hm : ∀ i ∈ m, i.1 ∈ strictAngles) :
    ∀ᵐ g ∂(gapHeights (dual K)).law,
      Al (dual K) (SwitchState.start (dual K) ((criticalPair K).outerSteps K) 0 (shift g (π * chi (dual K)))) (cs (lo m)) →
        Al (dual K) (SwitchState.start (dual K) (gapHeights (dual K)) 0 g) (cs m) ∧
        tip ((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) (cs m)) =
          tip ((SwitchState.start (dual K) ((criticalPair K).outerSteps K) 0 (shift g (π * chi (dual K)))).run (dual K) (cs (lo m))) := by
  have hk := N42_3Fin.hK_dual hK
  have hpl : ∀ i ∈ cs m, OwnTest.valid i.2 ∧ i.1 ∈ strictAngles := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact ⟨valid_const _, hm x hx⟩
  have hv : (plan (cs m)).valid := (low_strict (fun h => hne (List.map_eq_nil_iff.1 h)) hpl).1
  have hp : (gapHeights (dual K)).permits (dual K) (plan (cs m)) := gap_permits hk (by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (hpl j hj).2)
  filter_upwards [ae_rbs hk (N40_4Fin.heights_valid _) hv hp fun g => gap_zero hK g] with g hg hA
  set c := SwitchState.start (dual K) (gapHeights (dual K)) 0 g with hc
  set c' := SwitchState.start (dual K) ((criticalPair K).outerSteps K) 0 (shift g (π * chi (dual K))) with hc'
  rw [lower_plan] at hg
  have hl : (cs (lo m)).length = (cs m).length := by simp [cs, lo]
  have key : ∀ n ≤ (cs m).length, Al (dual K) c ((cs m).take n) ∧
      Rb (dual K) (Outward.atStage (dual K) (gapHeights (dual K)) (plan (cs m)) g n)
        (Outward.atStage (dual K) ((criticalPair K).outerSteps K) (plan (cs (lo m))) (shift g (π * chi (dual K))) n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨trivial, (hg 0 fun m hm => absurd hm (Nat.not_lt_zero _)).1⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hd := al_live (c := c) rfl h1
      obtain ⟨a1, a2, a3, a4⟩ := sw_run (cs m) g n (by omega) hd
      obtain ⟨-, h3⟩ := hg n a4
      -- the state at the wall
      have hsp : ∀ (L : List Switch) (j : ℕ) (hj : j < L.length), L.take (j + 1) = L.take j ++ [L[j]] := fun L j hj =>
        (List.take_concat_get' L j hj).symm
      have hA1 : Al (dual K) c' ((cs (lo m)).take (n + 1)) := by
        rw [← List.take_append_drop (n + 1) (cs (lo m))] at hA; exact (al_append.1 hA).1
      rw [hsp _ n (by omega)] at hA1
      obtain ⟨hA2, hA3, -⟩ := al_append.1 hA1
      have hd' := al_live (c := c') rfl hA2
      obtain ⟨b1, -, -, -⟩ := sw_run (cs (lo m)) (shift g (π * chi (dual K))) n (by omega) hd'
      have e1 : (cs m)[n] = (m[n]'(by simpa [cs] using hn) |>.1, fun _ _ => ((m[n]'(by simpa [cs] using hn)).2 : ℝ≥0∞)) := by
        simp [cs]
      have e2 : (cs (lo m))[n]'(by omega) = ((m[n]'(by simpa [cs] using hn)).1 - π, fun _ _ => ((m[n]'(by simpa [cs] using hn)).2 : ℝ≥0∞)) := by
        simp [cs, lo]
      set i := m[n]'(by simpa [cs] using hn) with hi
      rw [e2] at hA3
      change (c'.run (dual K) ((cs (lo m)).take n)).available (dual K) _ at hA3
      rw [← b1] at hA3
      have hr := (h2.runs i.1).1 hA3.1
      have hidx : (plan (cs m))[(Outward.atStage (dual K) (gapHeights (dual K)) (plan (cs m)) g n).index]? =
          some (tn (i.1, fun _ _ => (i.2 : ℝ≥0∞))) := by
        rw [a3]; unfold plan
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), e1]; rfl
      have h4 := h3 _ hidx hr
      have hav : (c.run (dual K) ((cs m).take n)).available (dual K) (cs m)[n] := by
        rw [e1, ← a1]
        obtain ⟨-, c2, c3, c4⟩ := hA3
        change (Outward.atStage (dual K) ((criticalPair K).outerSteps K) (plan (cs (lo m))) (shift g (π * chi (dual K))) n).state.strand
          (dual K) (i.1 - π) = _ at h4
        rw [h4] at c3 c4
        exact ⟨hr, c2, c3, c4⟩
      have h5 : Al (dual K) c ((cs m).take (n + 1)) := by
        rw [hsp _ n (by omega)]
        exact al_append.2 ⟨h1, hav, trivial⟩
      refine ⟨h5, (hg (n + 1) ?_).1⟩
      exact (sw_run (cs m) g (n + 1) hn (al_live (c := c) rfl h5)).2.2.2
  obtain ⟨h1, h2⟩ := key _ le_rfl
  rw [List.take_length] at h1
  refine ⟨h1, ?_⟩
  have a1 := (sw_run (cs m) g _ le_rfl (by rw [List.take_length]; exact al_live (c := c) rfl h1)).1
  have a2 := (sw_run (k := dual K) (b := (criticalPair K).outerSteps K) (cs (lo m)) (shift g (π * chi (dual K))) _ le_rfl
    (by rw [List.take_length]; exact al_live (c := c') rfl hA)).1
  rw [List.take_length] at a1 a2
  rw [hl] at a2
  have h3 := h2.ch
  rw [a1, a2] at h3
  exact congrFun h3.symm (pt 0)

end IGBlueprint.Lib.N42_4Fin
