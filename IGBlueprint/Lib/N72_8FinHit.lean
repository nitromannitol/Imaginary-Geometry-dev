import IGBlueprint.Lib.N72_8FinHitGo
import IGBlueprint.Lib.N72_8FinHitLaw
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N42_1FinWorks
import IGBlueprint.Lib.N72_6FinWlk

/-!
# Node 72.8: `HitStep`

`hitStep`: almost surely a walk with any plan, continued to `∞` with the angle of its last turn, has the description `Hit` at all real points after the first turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_6Fin (stg)

variable {k θ : ℝ} {C : Set Sample} {b : Steps} {u v : BoundaryPlan} {ω : HField} {A : Curve} {n : ℕ} {c : ℝ}

/-- Earlier stages end at earlier times. -/
theorem Wk.down (W : Wk k C b u ω A) (n : ℕ) : ∀ c, At k b u ω A n c → ∀ m ≤ n, ∃ T ∈ Icc 0 c, At k b u ω A m T := by
  induction n with
  | zero => intro c hc m hm; obtain rfl := Nat.le_zero.1 hm; exact ⟨c, ⟨hc.mem.1, le_rfl⟩, hc⟩
  | succ n ih =>
    intro c hc m hm
    rcases hm.eq_or_lt with rfl | hm
    · exact ⟨c, ⟨hc.mem.1, le_rfl⟩, hc⟩
    have hm' := Nat.lt_succ_iff.1 hm
    by_cases hd : (stg k b u ω n).ended u
    · exact ih c ⟨hc.mem, by rw [← next_ended hd]; exact hc.eq⟩ m hm'
    obtain ⟨-, i, -, hi⟩ := exists_turn hd
    obtain ⟨T, hT, hAt⟩ : ∃ T ∈ Icc 0 c, At k b u ω A n T := by
      by_cases hr : (stg k b u ω n).state.runs k i.θ
      · obtain ⟨T, hT, hAt, -⟩ := W.flow_step hd hi hr hc
        exact ⟨T, hT, hAt⟩
      · rcases W.line_step hd hi hr hc with ⟨-, hAt⟩ | ⟨T, hT, hAt, -⟩
        · exact ⟨c, ⟨hc.mem.1, le_rfl⟩, hAt⟩
        · exact ⟨T, ⟨hT.1, hT.2.le⟩, hAt⟩
    obtain ⟨T₁, h1, h2⟩ := ih T hAt m hm'
    exact ⟨T₁, ⟨h1.1, h1.2.trans hT.2⟩, h2⟩

/-- **The first turns of a longer plan end at a stage**, at which they are ended for the first time. -/
theorem first_stage (hne : {m | (Outward.atStage k b u ω m).ended u}.Nonempty) : ∃ n₀, stg k b (u ++ v) ω n₀ = Outward.result k b u ω ∧
    (stg k b (u ++ v) ω n₀).ended u ∧ ∀ m < n₀, ¬ (stg k b (u ++ v) ω m).ended u := by
  have h1 : ∀ m ≤ Outward.count k b u ω, Outward.atStage k b (u ++ v) ω m = Outward.atStage k b u ω m := fun m hm =>
    N47_2Fin.atStage_append ω m fun j hj => Nat.notMem_of_lt_sInf (hj.trans_le hm)
  refine ⟨Outward.count k b u ω, h1 _ le_rfl, ?_, fun m hm => ?_⟩
  · rw [show stg k b (u ++ v) ω (Outward.count k b u ω) = _ from h1 _ le_rfl]; exact Nat.sInf_mem hne
  · rw [show stg k b (u ++ v) ω m = _ from h1 m hm.le]; exact Nat.notMem_of_lt_sInf hm

/-- The first turns of a plan which ends are ended. -/
theorem first_nonempty {N : ℕ} (h : (stg k b (u ++ v) ω N).ended (u ++ v)) : {m | (Outward.atStage k b u ω m).ended u}.Nonempty := by
  by_contra hc
  have h3 : ∀ m, ¬ (Outward.atStage k b u ω m).ended u := fun m hm => hc ⟨m, hm⟩
  have h4 := N47_2Fin.atStage_append (v := v) ω N fun m _ => h3 m
  rw [show stg k b (u ++ v) ω N = _ from h4] at h
  exact h3 N (h.imp id fun h => (by simp : u.length ≤ (u ++ v).length).trans h)

/-- **One good walk** has the description at its real points. -/
theorem good_hit {C₀ : Set Sample} (hS : FlowFor k C₀) (hC : C ⊆ C₀) (hk : flowing k) (hbv : b.valid)
    (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (hu : BoundaryPlan.valid (u ++ [foreverTurn θ .left]))
    (P : Path k b (u ++ [foreverTurn θ .left]) ω)
    (hT : ∀ n i, (u ++ [foreverTurn θ .left])[(Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).index]? = some i →
      (Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).state.runs k i.θ →
      Tested k C ((Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).state.turn k i.θ) ((Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).state.strand k i.θ)
        (shift (Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).state.h (i.θ * chi k)) ∧
      StopOK k C i (Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).log ((Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).state.turn k i.θ)
        ((Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).state.strand k i.θ) (shift (Outward.atStage k b (u ++ [foreverTurn θ .left]) ω n).state.h (i.θ * chi k)))
    (hn : n < u.length) (hθ : ∀ i ∈ u.drop n, i.θ = θ) :
    ∃ (A : Curve) (T c : ℝ), T ∈ Icc (0 : ℝ) 1 ∧ c ∈ Icc 0 T ∧ (Outward.result k b u ω).state.past = A.part 0 T ∧
      (Outward.result k b (u.take n) ω).state.past = A.part 0 c ∧ A.Simple ∧ A.start = pt 0 ∧ A.finish = pole ∧ A.trace ⊆ closure half ∧
      ∀ o ∈ Ioo c 1, ∀ (σ : Side) (y : ℝ), A.run o = realPt y → 0 < σ.sign * y → Hit C k θ b (shift ω (θ * chi k)) A σ o y := by
  set u' := u ++ [foreverTurn θ .left] with hu'
  have hend := ended_bound hk hu.2.2 P
  set N := bound b u'
  have hcomp : u'.complete := ⟨foreverTurn θ .left, by rw [hu', List.getLast?_append]; rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hdone : (stg k b u' ω N).state.done = true := hend.elim id (complete_done hcomp N)
  set A := (stg k b u' ω N).state.past with hA
  have ht : Tame A := (P.st N).tame
  have hfin : A.finish = pole := (P.st N).dead hdone
  have hsim : A.Simple := ht.simple ⟨_, N15_8Fin.start_mem A, _, N15_8Fin.finish_mem A, fun e => by
    rw [ht.start, hfin] at e
    exact OnePoint.coe_ne_infty _ e⟩
  have W : Wk k C b u' ω A := ⟨hk, hbv, hb, P, fun n i h1 h2 => (hT n i h1 h2).1, fun n i h1 h2 => (hT n i h1 h2).2, hsim, hfin⟩
  have hN : At k b u' ω A N 1 := ⟨⟨zero_le_one, le_rfl⟩, (N1_1.part_zero_one A).symm⟩
  have hlate : ∀ m, N ≤ m → At k b u' ω A m 1 := fun m hm => ⟨hN.mem, by rw [← hN.eq]; exact congrArg (fun a : Outward => a.state.past) (atStage_ended hm hend)⟩
  have hall : ∀ m, ∃ T, At k b u' ω A m T := fun m => by
    obtain ⟨T, -, h1⟩ := W.down (max m N) 1 (hlate _ (le_max_right _ _)) m (le_max_left _ _)
    exact ⟨T, h1⟩
  -- the ends of the turns
  obtain ⟨n₁, a1, a2, -⟩ := first_stage (k := k) (b := b) (u := u) (v := [foreverTurn θ .left]) (first_nonempty hend)
  have hsplit : u' = u.take n ++ (u.drop n ++ [foreverTurn θ .left]) := by rw [← List.append_assoc, List.take_append_drop]
  obtain ⟨n₀, b1, b2, b3⟩ := first_stage (k := k) (b := b) (ω := ω) (u := u.take n) (v := u.drop n ++ [foreverTurn θ .left])
    (first_nonempty (N := N) (by rw [← hsplit]; exact hend))
  rw [← hsplit] at b1 b2 b3
  have h01 : n₀ ≤ n₁ := by
    by_contra hc
    refine b3 n₁ (not_le.1 hc) (a2.imp id fun h => ?_)
    rw [List.length_take]; exact (min_le_right _ _).trans h
  obtain ⟨T, hTA⟩ := hall n₁
  obtain ⟨c, hc, hcA⟩ := W.down n₁ T hTA n₀ h01
  refine ⟨A, T, c, hTA.mem, hc, by rw [← hTA.eq, ← a1], by rw [← hcA.eq, b1], hsim, ht.start, hfin, ht.sub, ?_⟩
  refine W.hit_all hcA (fun m i hm hd hi => ?_) hS hC (max n₀ N) (le_max_left _ _) 1 (hlate _ (le_max_right _ _))
  have hidx : n ≤ (stg k b u' ω m).index := by
    rcases b2 with h | h
    · exact absurd (by rw [show stg k b u' ω m = stg k b u' ω n₀ from atStage_ended hm (Or.inl h)]; exact Or.inl h) hd
    · rw [List.length_take, min_eq_left hn.le] at h
      exact h.trans (N72_6Fin.index_mono hm)
  have h1 : i ∈ u.drop n ++ [foreverTurn θ .left] := by
    refine List.mem_of_getElem? (i := (stg k b u' ω m).index - n) ?_
    have h2 : u'.drop n = u.drop n ++ [foreverTurn θ .left] := List.drop_append_of_le_length hn.le
    rw [← h2, List.getElem?_drop, Nat.add_sub_cancel' hidx]; exact hi
  rcases List.mem_append.1 h1 with h2 | h2
  · exact hθ i h2
  · rw [List.mem_singleton.1 h2]; rfl

/-- **`HitStep`.** -/
theorem hitStep : HitStep := by
  intro K hK C hC b u hb hu ha
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨C₀, hC₀, hS⟩ := N59_1Fin.flowStep hk
  have hC' : Carrier (dual K) (C ∩ C₀) := ⟨hC.1.inter hC₀.1, fun p hp => hC.2.1 p hp.1, fun w hw => (hC.2.2 w hw).and (hC₀.2.2 w hw)⟩
  -- the data without the changes of weight zero
  have hv : ∀ y ∉ b.changes, (clean b).value y = b.value y := fun y hy => clean_value hb hy
  have hbc := clean_valid hb
  have hlaw : (clean b).law = b.law := N47_2Fin.law_congr hbc hb b.changes.finite_toSet hv
  -- the plan with one more turn
  set l := u.getLast hu.1 with hl
  have hlu : l ∈ u := List.getLast_mem hu.1
  set u' := u ++ [foreverTurn l.θ .left] with hu'
  have hmem : ∀ i ∈ u', i ∈ u ∨ i = foreverTurn l.θ .left := fun i hi => (List.mem_append.1 hi).imp id List.mem_singleton.1
  have hθ' : ∀ i ∈ u', ∃ j ∈ u, i.θ = j.θ := fun i hi => (hmem i hi).elim (fun h => ⟨i, h, rfl⟩) fun h => ⟨l, hlu, by rw [h]; rfl⟩
  have huv : u'.valid := ⟨by simp [hu'], fun i hi => (hmem i hi).elim (hu.2.1 i) fun h => h ▸ N47_2Fin.forever_valid _ _, fun i hi j hj => by
    obtain ⟨i', hi', e⟩ := hθ' i hi
    obtain ⟨j', hj', e'⟩ := hθ' j hj
    rw [e, e']; exact hu.2.2 i' hi' j' hj'⟩
  have hac : (clean b).permits (dual K) u' := by
    refine permits_agree hbc (S := b.changes) hv fun i hi => ?_
    obtain ⟨j, hj, e⟩ := hθ' i hi
    rw [e]; exact ha j hj
  have h1 := ae_path hk hbc huv hac
  have h2 := ae_stop hk hC' hbc huv hac
  rw [hlaw] at h1 h2
  filter_upwards [h1, h2] with ω P hT n hn θ hθ
  have e : l.θ = θ := hθ l (by
    rw [hl, ← List.getLast_drop (l := u) (i := n) (by simpa using hn)]
    exact List.getLast_mem _)
  subst e
  obtain ⟨A, T, c, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := good_hit hS inter_subset_right hk hbc (fun y c h hy => clean_jump hb hy h) huv P hT hn hθ
  rw [result_agree hb hbc hv] at a3 a4
  exact ⟨A, T, c, a1, a2, a3, a4, a5, a6, a7, a8, fun o ho σ y hy hσ => hit_mono inter_subset_left (a9 o ho σ y hy hσ)⟩

end IGBlueprint.Lib.N72_8Fin
