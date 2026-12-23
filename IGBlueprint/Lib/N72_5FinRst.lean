import IGBlueprint.Lib.N72_5FinLow
import IGBlueprint.Lib.N47_4FinVEnd

/-!
# Node 72.5, one program and its restart

`restart_ae`: a program whose last turn is held for ever almost surely has the curve of its first part, followed by the curve of the last turn started
anew at the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq)
open IGBlueprint.Lib.N47_2Fin (tipSteps tipSteps_valid runOf inv_run inv_live inv_transfer inv_path inv_mo side_valid tip_permits atStage_append fit_mono)

variable {k θ : ℝ} {s₀ : Side} {b : Steps} {u v : BoundaryPlan}

/-- The first state of the restart is the state at the tip. -/
theorem jn_zero (hk : flowing k) {C : Outward} (hS : St k b (u ++ [foreverTurn θ s₀]) C) (hd : C.state.done = false) (hi : C.index = u.length) :
    Jn k θ s₀ (u ++ [foreverTurn θ s₀]) [foreverTurn θ s₀] C C (runOf k [foreverTurn θ s₀] C 0) := by
  obtain ⟨hf, -⟩ := hS.live hd
  have h1 : St k (C.stepMean k) [foreverTurn θ s₀] (runOf k [foreverTurn θ s₀] C 0) := st_initial hk (tipSteps_valid _ _)
  have hy : Lv k θ s₀ [foreverTurn θ s₀] (runOf k [foreverTurn θ s₀] C 0) := lv_of_st h1 rfl rfl
  obtain ⟨hg, -⟩ := h1.live rfl
  have h0 : (runOf k [foreverTurn θ s₀] C 0).state.chart = id := translate_zero
  refine ⟨lv_of_st hS hd (by rw [hi]; simp), hy, (hg.geo.up.mono_right sdiff_subset).closure_of_continuousOn hg.geo.cont, hg.geo.start, hg.geo.sub, ?_, ?_, ?_, ?_⟩
  · rw [h0]; rfl
  · exact (pullAdd_zero _).symm
  · show Aeq ((turnW k C.state.w (θ - C.state.last)).heights k) ((turnW k ((tipSteps k C.state.w C.state.last).word k 0 0) (θ - 0)).heights k)
    rw [sub_zero]; exact (rw_aeq hk.1 _ _ _).symm
  · have h2 : (Curve.const (realPt 0)).trace ⊆ closure half := hg.geo.sub
    have h3 : (runOf k [foreverTurn θ s₀] C 0).state.past.map C.state.chart = Curve.const C.state.past.finish := by
      show (Curve.const (realPt 0)).map C.state.chart = _
      rw [← hf.geo.tip]
      unfold Curve.map Curve.const
      refine N5_2.ofFun_congr fun t ht => ?_
      exact congrArg C.state.chart (N5_2Fin.run_const (F := fun _ => realPt 0) (fun _ => rfl) t ht)
    rw [h3, N8_4Fin.join_const]

/-- Along the run from the tip the strands are the strands of the words read again. -/
theorem low_run {P : Measure HField} [IsProbabilityMeasure P] {c : HField → Outward} {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C]
    {d : HField → C} {Φ : C → Skel} {γ : WordLog → C} (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (m : ℕ) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → Low k v (runOf k v (c ω) m) := by
  have hE := inv_live h
  have h1 := null_low (u := v) hk.1 (inv_mo hk hv h hG m)
  refine inv_transfer (G := fun b' => b'.permits k v) (q := fun b' g => Low k v (Outward.atStage k b' v g m)) hk.1 h hG (fun b' hb' hp => ?_) ?_
  · have := prob_law hk hb'
    obtain ⟨C', m1, m2, d', Φ', γ', h'⟩ := inv_all hk hb' hv hp m
    exact ae_low hk hp h'
  · obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ Low k v (runOf k v (c ω) m)) := by
      have := (ae_restrict_iff'₀ hE).1 hte.mem_iff
      exact this
    refine (hE.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
    by_cases e : (c ω).state.done = false
    · exact ⟨fun e2 _ => (e1 e).1 (e2.resolve_left fun e3 => e3 e), fun e2 => Or.inr ((e1 e).2 (e2 e))⟩
    · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩

/-- **One program and its restart at the tip.** -/
theorem restart_ae (hk : flowing k) (hb : b.valid) (hu : u.valid) (hv : (u ++ [foreverTurn θ s₀]).valid)
    (ha : b.permits k (u ++ [foreverTurn θ s₀])) : ∀ᵐ h ∂b.law, let C := Outward.result k b u h
      C.state.done = false → (Outward.result k b (u ++ [foreverTurn θ s₀]) h).state.past =
        C.state.past.join ((Outward.result k (C.stepMean k) [foreverTurn θ s₀] C.state.h).state.past.map C.state.chart) := by
  have := prob_law hk hb
  set i := foreverTurn θ s₀ with hi
  have hau : b.permits k u := fun j hj => ha j (List.mem_append_left _ hj)
  have hvi : BoundaryPlan.valid [i] := ⟨by simp, fun j hj => hv.2.1 j (List.mem_append_right _ hj), fun j hj j' hj' =>
    hv.2.2 j (List.mem_append_right _ hj) j' (List.mem_append_right _ hj')⟩
  obtain ⟨T, m1, m2, e, Φ, γ, h0⟩ := inv_all hk hb hu hau (bound b u)
  have hI := h0.congr ((ae_path hk hb hu hau).mono fun h e => (result_eq hk hu.2.2 e).symm)
  have hSt : ∀ᵐ h ∂b.law, ∃ n₀, Outward.atStage k b (u ++ [i]) h n₀ = Outward.result k b u h := Eventually.of_forall fun h => N47_2Fin.result_append h
  have hG : ∀ᵐ h ∂b.law, (Outward.result k b u h).state.done = false → ((Outward.result k b u h).stepMean k).permits k [i] := by
    filter_upwards [ae_path hk hb hv ha, hSt] with h a1 ⟨n₀, a2⟩ hd j hj
    have h1 := a1.st n₀
    rw [a2] at h1
    exact tip_permits hk.1 (h1.live hd).1 ha j (List.mem_append_right _ hj)
  have hX : ∀ᵐ h ∂b.law, ∀ n, Low k (u ++ [i]) (Outward.atStage k b (u ++ [i]) h n) := ae_all_iff.2 fun n => by
    obtain ⟨T', m1', m2', e', Φ', γ', h'⟩ := inv_all hk hb hv ha n
    exact ae_low hk ha h'
  filter_upwards [ae_path hk hb hv ha, ae_path hk hb hu hau, hSt, hX, inv_path hk hvi hI hG, ae_all_iff.2 fun m => low_run hk hvi hI hG m] with
    h a1 a1' ⟨n₀, a2⟩ a3 a4 a5
  intro C hd
  have a4 := a4 hd
  have hCe : C.ended u := by
    show (Outward.result k b u h).ended u
    rw [result_eq hk hu.2.2 a1']; exact ended_bound hk hu.2.2 a1'
  have hidx : C.index = u.length := by
    refine le_antisymm (N47_4Fin.index_le _) (hCe.resolve_left fun h => ?_)
    rw [hd] at h; exact Bool.false_ne_true h
  have hCS : St k b (u ++ [i]) C := by have := a1.st n₀; rwa [a2] at this
  obtain ⟨hf, -⟩ := hCS.live hd
  set M := bound b (u ++ [i])
  have hM : (Outward.atStage k b (u ++ [i]) h (n₀ + M)).ended (u ++ [i]) := by
    rw [atStage_ended (Nat.le_add_left M n₀) (ended_bound hk hv.2.2 a1)]; exact ended_bound hk hv.2.2 a1
  obtain ⟨p, q, h1, h2, h3⟩ := same_end (C := C) (b := b) (b' := C.stepMean k) (u' := [i]) (X := fun n => Outward.atStage k b (u ++ [i]) h (n₀ + n))
    (Y := fun n => runOf k [i] C n) hk.1 hf.geo.cont hf.geo.tip.symm (fun n => atStage_succ _) (fun n => atStage_succ _)
    (fun n => a1.st _) (fun n => a4.st n) (fun n => a1.launch _) (fun n => a4.launch n)
    (fun m n hJ r1 r2 => strands_eq hk.1 (i := i) (j := i) rfl (a3 _) (a5 n hd) hJ.lx.tu hJ.ly.tu r1 r2 (a1.launch _) (a4.launch n) hJ.fl hJ.wd)
    hM M 0 0 (by
      have := jn_zero hk hCS hd hidx
      simp only [add_zero]; rw [a2]; exact this) (by omega)
  have e1 : ∀ {b' : Steps} {v' : BoundaryPlan} {g : HField} {p : ℕ}, (Outward.atStage k b' v' g p).state.done = true →
      Outward.result k b' v' g = Outward.atStage k b' v' g p := fun {b' v' g p} hp =>
    (atStage_ended (Nat.sInf_le (Or.inl hp)) (Nat.sInf_mem (s := {n | (Outward.atStage k b' v' g n).ended v'}) ⟨p, Or.inl hp⟩)).symm
  rw [e1 h1, e1 h2]
  exact h3

end IGBlueprint.Lib.N72_5Fin
