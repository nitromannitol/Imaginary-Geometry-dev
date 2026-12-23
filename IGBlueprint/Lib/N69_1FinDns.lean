import IGBlueprint.Lib.N69_1FinDic
import IGBlueprint.Lib.N69_1FinSam
import IGBlueprint.Lib.N42_3Fin
import IGBlueprint.Lib.N42_4FinTps

/-!
# Node 69.1: the programs in a gap exhaust the chord

`dense_ae`: node 42.3 for the dictionary `dicG` and the first angle `3`. **`gapStep : GapStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf)
open IGBlueprint.Lib.N47_4Fin (dic nm angs PL prg prg_letters s0 list_ds last_run step_long step_stuck)
open IGBlueprint.Lib.N40_1Fin (Al ds run_snoc run_append run_cons run_done al_append al_single)
open IGBlueprint.Lib.N42_3Fin (hK_dual chord)

variable {K k : ℝ} {b : Steps} {D : HitBook} {F : SphereMap} {G : HField}

/-- Cut a program at the first letter whose test does not fire inside. -/
theorem reduce_prog {c₀ : SwitchState} {E : ChordDictionary} {z : Sph} (v : List (angs × ℕ)) : ∀ (l : List (angs × ℕ)) (ψ : angs), Al k c₀ (ds E l) →
    c₀.interior k (ds E l ++ (ds E v ++ [IGBlueprint.hold ψ])) → z ∈ (c₀.run k (ds E l ++ (ds E v ++ [IGBlueprint.hold ψ]))).past.trace →
      ∃ (l' : List (angs × ℕ)) (ψ' : angs), Al k c₀ (ds E l') ∧ z ∈ (c₀.run k (ds E l' ++ [IGBlueprint.hold ψ'])).past.trace ∧
        ((l' = l ++ v ∧ ψ' = ψ) ∨ ∃ i r, l ++ v = l' ++ i :: r ∧ ψ' = i.1) := by
  induction v with
  | nil => exact fun l ψ ha _ hz => ⟨l, ψ, ha, hz, Or.inl ⟨(List.append_nil l).symm, rfl⟩⟩
  | cons i v ih =>
    intro l ψ ha hi hz
    have e : ds E l ++ (ds E (i :: v) ++ [IGBlueprint.hold ψ]) = ds E l ++ ((i.1 : ℝ), E i.1 i.2) :: (ds E v ++ [IGBlueprint.hold ψ]) := rfl
    rw [e] at hi hz
    have e' : ds E (l ++ [i]) = ds E l ++ [((i.1 : ℝ), E i.1 i.2)] := by unfold ds; rw [List.map_append]; rfl
    set c := c₀.run k (ds E l) with hc
    have hcut : (c.step k ((i.1 : ℝ), E i.1 i.2)).done = true → z ∈ (c.step k ((i.1 : ℝ), E i.1 i.2)).past.trace := fun hd => by
      rw [run_append, run_cons, run_done _ hd] at hz; exact hz
    by_cases hr : c.runs k (i.1 : ℝ)
    · by_cases hl : (c.strand k i.1).life ≤ E i.1 i.2 c.record (c.strand k i.1)
      · obtain ⟨h1, h2⟩ := step_long (i := ((i.1 : ℝ), E i.1 i.2)) hr hl
        refine ⟨l, i.1, ha, ?_, Or.inr ⟨i, v, rfl, rfl⟩⟩
        rw [run_snoc]
        have := hcut h2
        rwa [h1] at this
      · have hav : c.available k ((i.1 : ℝ), E i.1 i.2) := hi (ds E l) _ _ rfl (by simp) hr (not_le.1 hl)
        obtain ⟨l', ψ', a1, a2, a3⟩ := ih (l ++ [i]) ψ (by rw [e', al_append, al_single]; exact ⟨ha, hav⟩) (by rw [e', List.append_assoc]; exact hi)
          (by rw [e', List.append_assoc]; exact hz)
        rw [List.append_assoc] at a3
        exact ⟨l', ψ', a1, a2, a3⟩
    · obtain ⟨h1, h2⟩ := step_stuck (i := ((i.1 : ℝ), E i.1 i.2)) hr
      refine ⟨l, i.1, ha, ?_, Or.inr ⟨i, v, rfl, rfl⟩⟩
      rw [run_snoc, (step_stuck (i := IGBlueprint.hold i.1) hr).2]
      have := hcut h1
      rwa [h2] at this

theorem angs_countable : angs.Countable := by
  have h : angs ⊆ (fun θ => θ - π) '' rationalAngles := fun x hx => ⟨x + π, hx, by show x + π - π = x; ring⟩
  exact (N42_4Fin.countable_rational.image _).mono h

theorem prg_pool (l : List (angs × ℕ)) (ψ : angs) : prg l ψ ∈ Pool := by
  refine ⟨⟨by rw [prg_letters]; simp, fun x hx => ?_⟩, rfl⟩
  rw [prg_letters] at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact a.1.2
  · rw [List.mem_singleton.1 hx]; exact ψ.2

theorem three_mem : (3 : ℝ) ∈ rationalAngles := (N42_4Fin.offers_three (fun _ _ _ _ => none)).1

/-- The programs of the dictionary with first angle `3` are fresh. -/
theorem prg_fresh {l : List (angs × ℕ)} {ψ : angs} (hl : ∀ i ∈ l, i.2 ∈ ins D F) (h : (l = [] ∧ (ψ : ℝ) = 3 - π) ∨ ∃ i r, l = i :: r ∧ (i.1 : ℝ) = 3 - π) :
    prg l ψ ∈ Fresh D F := by
  have hp := prg_pool l ψ
  rcases h with ⟨rfl, h⟩ | ⟨i, r, rfl, h⟩
  · refine ⟨⟨hp.1, hp.2, fun i l h1 => absurd h1 (by simp [prg])⟩, Or.inl ?_⟩
    show (⟨[], some ((ψ : ℝ) + π)⟩ : HitProgram) = ⟨[], some 3⟩
    rw [h, sub_add_cancel]
  · have h1 := hl i List.mem_cons_self
    have h2 : (prg (i :: r) ψ).tests = ((3 : ℝ), nm i.2) :: (r.map fun i => ((i.1 : ℝ) + π, nm i.2)) := by
      show ((i.1 : ℝ) + π, nm i.2) :: _ = _
      rw [h, sub_add_cancel]
    refine ⟨⟨hp.1, hp.2, fun j l h3 h4 => ?_⟩, Or.inr ⟨nm i.2, _, h2, fun x hx => (h1 hx).1⟩⟩
    rw [h2] at h3
    obtain ⟨rfl, -⟩ := List.cons.inj h3
    exact (h1 h4).2 rfl

/-- The path contains all its stages. -/
theorem sg_way (hK : 4 < K) (hF : Chart F) {q : HitProgram} {h : HField} (hP : Prg K (planOf q D F) (centeredOut (dual K) h)) (m : ℕ) :
    (sg K (planOf q D F) (centeredOut (dual K) h) m).state.past.trace ⊆ (wayG D K F q h).trace := by
  obtain ⟨N, h1, h2, -⟩ := run_at hK hF hP
  unfold wayG
  rw [h1]
  rcases le_total m N with h3 | h3
  · exact sg_mono hK hP h3
  · rw [show sg K (planOf q D F) (centeredOut (dual K) h) m = sg K (planOf q D F) (centeredOut (dual K) h) N from atStage_ended h3 h2]

theorem ae_wall (hK : 4 < K) (hF : ContinuousOn F half) : ∀ᵐ G ∂(wallB K).law, ∀ (l : List (angs × ℕ)) (ψ : angs),
    Path (dual K) (wallB K) (PL l ψ D F []) G := by
  have : Countable angs := angs_countable.to_subtype
  refine ae_all_iff.2 fun l => ae_all_iff.2 fun ψ => ?_
  have hp := prg_pool l ψ
  show ∀ᵐ G ∂_, Path _ _ (N47_3Fin.after (planOf (prg l ψ) D F) []) G
  rw [after_nil]
  exact ae_path (hK_dual hK) N42_3Fin.outer_valid (pool_valid hF hp) (two_permits hK (wallB_two hK) (plan_abs hp))

/-- **The fresh programs exhaust the chord.** -/
theorem dense_ae (hK : narrow K) (hF : Chart F) : ∀ᵐ h ∂(criticalPair K).field K,
    (chordG K h).trace ⊆ closure (⋃ q ∈ Fresh D F, (wayG D K F q h).trace) := by
  have hK4 : 4 < K := hK.1
  have hF' : ContinuousOn F half := hF.cont.mono subset_closure
  have e : angs = N42_4Fin.lowA := by
    ext x
    constructor
    · intro h; exact ⟨x + π, h, by show x + π - π = x; ring⟩
    · rintro ⟨θ, h, rfl⟩; show θ - π + π ∈ rationalAngles; rwa [sub_add_cancel]
  have h3 : (3 : ℝ) - π ∈ angs := by show (3 : ℝ) - π + π ∈ rationalAngles; rw [sub_add_cancel]; exact three_mem
  have hr : (((criticalPair K).outerSteps K).word (dual K) 0 (3 - π)).ready := by
    rw [N42_4Fin.outer_word hK4]
    exact N5_2.ready_of_legal (N40_4Fin.gap_legal (hK_dual hK4) three_mem.1)
  have key := (N42_3Fin.n42_3 K (criticalPair K) angs (3 - π) (dicG D F) hK4 (N42_4Fin.crit_legal hK4) angs_countable (e ▸ N42_4Fin.lowA_sub)
    (e ▸ N42_4Fin.lowA_dense) h3 hr (dicG_valid hF') ((ae_wall (D := D) hK4 hF').mono fun G h => dicG_dense hF h)).1
  filter_upwards [ae_out (K := K) key, ae_out (ae_prg (D := D) hK4 hF'), chord_same hK] with h a1 a2 ⟨b1, _, _⟩
  have a3 : ordinaryRanges (s0 (dual K) (wallB K) (centeredOut (dual K) h)) (dual K) (fixedStart (dicG D F) angs (3 - π)) =
    (chord K (criticalPair K) (centeredOut (dual K) h)).trace := a1.1
  rw [b1, ← a3]
  refine closure_mono ?_
  rintro z ⟨_, ⟨⟨u, hu, θ, hθ, rfl⟩, t, v, hf⟩, hi, hz⟩
  obtain ⟨l₀, rfl⟩ := list_ds hu
  obtain ⟨l', ψ', c1, c2, c3⟩ := reduce_prog l₀ [] ⟨θ, hθ⟩ trivial hi hz
  rw [List.nil_append] at c3
  rw [ds_enl] at c1 c2
  obtain ⟨m, hm⟩ := last_run (ψ := ψ') c1
  rw [hm] at c2
  have hfr : prg (enl D F l') ψ' ∈ Fresh D F := by
    refine prg_fresh (fun i hi => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      rw [en_range]; exact ⟨_, rfl⟩
    · have hfirst : ∀ i r, l₀ = i :: r → (i.1 : ℝ) = 3 - π := fun i r h1 => by
        rw [h1] at hf; exact congrArg Prod.fst (List.cons.inj hf).1
      rcases l' with _ | ⟨i, r⟩
      · left
        refine ⟨rfl, ?_⟩
        rcases c3 with ⟨h1, h2⟩ | ⟨i, r, h1, h2⟩
        · rw [← h1] at hf
          rw [h2]; exact congrArg Prod.fst (List.cons.inj hf).1
        · rw [h2]; exact hfirst i r h1
      · right
        refine ⟨_, _, rfl, ?_⟩
        rcases c3 with ⟨h1, -⟩ | ⟨j, r', h1, -⟩
        · exact hfirst i r h1.symm
        · exact hfirst i _ h1
  refine mem_iUnion₂.2 ⟨_, hfr, sg_way hK4 hF (a2 _ (prg_pool _ _)) m ?_⟩
  have c4 := c2
  rw [sg_wall hK4] at c4
  have e2 : PL (enl D F l') ψ' D F [] = planOf (prg (enl D F l') ψ') D F := after_nil _
  rwa [e2] at c4

/-- **`GapStep`.** -/
theorem gapStep : GapStep := by
  intro h42 D K F _ hK hF
  have hK4 : 4 < K := hK.1
  filter_upwards [ae_out (ae_prg (D := D) hK4 (hF.cont.mono subset_closure)), chord_ae (D := D) h42 hK hF, dense_ae (D := D) hK hF] with h a1 a2 a3
  exact ⟨fun q hq => (prg_facts hK4 hF hq (a1 q hq)).1, fun q hq => (prg_facts hK4 hF hq (a1 q hq)).2.1,
    fun q hq => (prg_facts hK4 hF hq (a1 q hq)).2.2.1, fun q hq => (prg_facts hK4 hF hq (a1 q hq)).2.2.2.1, a2.2, a2.1,
    fun q hq θ i l ht hd => same_prg hK4 hF hq a1 ht hd, a3⟩

end IGBlueprint.Lib.N69_1Fin
