import IGBlueprint.Lib.N72_6FinWlkRid
import IGBlueprint.Lib.N72_6FinWlkCov
import IGBlueprint.Lib.N62_8FinSt

/-!
# Node 72.6: `WalkStep`

`walkStep`: one walk of a free field with boundary data is almost surely good: it is simple if it moves, and off countably many times its last part has the flow line heights
of its angle on both sides, for the normalised secants and without extra turns, and the field has one value at each contact outside the line pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Banked)
open IGBlueprint.Lib.N72_5Fin (SecantLift)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {C S₀ : Set Sample} {E : Set (Word × (Stage × HField))} {n : ℕ}

theorem index_mono {m n : ℕ} (hmn : m ≤ n) : (stg k b u h m).index ≤ (stg k b u h n).index := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n]; exact ih.trans N47_3Fin.index_step.1

/-- **The first turns end at a stage of the program.** -/
theorem first_end (hk : flowing k) (hu : u.valid) (P : Path k b u h) : ∃ n₀, stg k b u h n₀ = Outward.result k b (u.take n) h ∧
    (stg k b u h n₀).ended (u.take n) := by
  obtain ⟨n₀, h1⟩ := N47_2Fin.result_append (k := k) (b := b) (u := u.take n) (v := u.drop n) h
  rw [List.take_append_drop] at h1
  refine ⟨n₀, h1, ?_⟩
  have h2 : {m | (Outward.atStage k b (u.take n) h m).ended (u.take n)}.Nonempty := by
    by_contra hc
    have h3 : ∀ m, ¬ (Outward.atStage k b (u.take n) h m).ended (u.take n) := fun m hm => hc ⟨m, hm⟩
    have h4 := N47_2Fin.atStage_append (v := u.drop n) h (bound b u) fun m _ => h3 m
    rw [List.take_append_drop] at h4
    have h5 := ended_bound hk hu.2.2 P
    rw [h4] at h5
    exact h3 _ (h5.imp id fun h => (by rw [List.length_take]; exact min_le_right _ _ : (u.take n).length ≤ u.length).trans h)
  rw [show stg k b u h n₀ = _ from h1]
  exact Nat.sInf_mem h2

/-- **A good program is a good walk.** -/
theorem good_of (hu : u.valid) (P : Prg k b u h C S₀ E) : h ∈ goodWalk k b u := by
  have hres := result_eq P.hk hu.2.2 P.path
  set N := bound b u with hN
  set R := (Outward.result k b u h).state.past with hRd
  have hRN : (stg k b u h N).state.past = R := by rw [hRd, hres]
  have hT := (P.path.st N).tame
  change Tame (stg k b u h N).state.past at hT
  rw [hRN] at hT
  refine ⟨fun ⟨t, ht, hne⟩ => hT.simple ⟨_, ⟨t, ht, rfl⟩, _, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hne⟩, ?_⟩
  intro n hn θ hθ c hc hcC hR β hβ
  change R.Simple at hR
  change SecantLift R β at hβ
  obtain ⟨n₀, h1, h2⟩ := first_end (n := n) P.hk hu P.path
  have hc0 : (stg k b u h n₀).state.past = R.part 0 c := by rw [h1]; exact hcC.symm
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  suffices key : ∀ m T T', 0 ≤ T → T < T' → T' ≤ 1 → ¬ (stg k b u h m).ended u → (stg k b u h m).state.past = R.part 0 T →
      (stg k b u h (m + 1)).state.past = R.part 0 T' → ∃ E : Set ℝ, E.Countable ∧ ∀ v ∈ Ioo T T', v ∉ E → c < v →
        (R.run v ∈ half → Banked k h ⟨Ioo 0 1, crv R, β, -θ * chi k⟩ v) ∧
        (R.run v ∈ range realPt → v ∉ interior {o | R.run o ∈ range realPt} → ∀ Ξ A r σ κ, N66_1Fin.Disc (crv R) v Ξ A r σ κ →
          ∃ v, ∃ r' ∈ Ioc 0 r, boundaryValue (coordField (hCap r') Ξ A (chi k) h) (Ioo (-r') r') v) by
    obtain ⟨E', e1, e2⟩ := cover P hR key N 1 ⟨zero_le_one, le_rfl⟩ (by rw [hRN, N1_1.part_zero_one])
    exact ⟨E', e1, fun v hv hvE => e2 v ⟨hc.1.trans_lt hv.1, hv.2⟩ hvE hv.1⟩
  intro m T T' t0 tt t1 hd hm hm'
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨t0, tt.le.trans t1⟩
  have hTI' : T' ∈ Icc (0 : ℝ) 1 := ⟨t0.trans tt.le, t1⟩
  rcases le_or_gt T' c with h3 | h3
  · exact ⟨∅, countable_empty, fun t ht _ hct => absurd (ht.2.trans_le h3) hct.asymm⟩
  -- the stage is later than the first turns
  have hmn : n₀ ≤ m := by
    by_contra hlt
    obtain ⟨T₂, h4, h5⟩ := down P hR n₀ c hc hc0 (m + 1) (not_le.1 hlt)
    have h6 := at_unique hR hTI' ⟨h4.1, h4.2.trans hc.2⟩ (hm'.symm.trans h5)
    rw [h6] at h3; exact absurd h4.2 (not_le.2 h3)
  have hidx : n ≤ (stg k b u h m).index := by
    rcases h2 with h2 | h2
    · exfalso
      have h4 : (stg k b u h n₀).ended u := Or.inl h2
      exact hd (by rw [show stg k b u h m = stg k b u h n₀ from atStage_ended hmn h4]; exact h4)
    · rw [List.length_take, min_eq_left hn.le] at h2
      exact h2.trans (index_mono hmn)
  obtain ⟨hdone, i, -, hi⟩ := exists_turn hd
  have hiθ : i.θ = θ := hθ i (by
    refine List.mem_of_getElem? (i := (stg k b u h m).index - n) ?_
    rw [List.getElem?_drop, Nat.add_sub_cancel' hidx]; exact hi)
  by_cases hr : (stg k b u h m).state.runs k i.θ
  · rcases leg_of P.hk P.path (P.sam m) P.good P.test hR hd hi hr hTI'.1 hTI'.2 hm' with h4 | ⟨T₁, h4, h5, f, ϑ, X, w, r₁, ζ, L⟩
    · exact absurd (at_unique hR hTI hTI' (hm.symm.trans h4)) tt.ne
    obtain rfl := at_unique hR hTI ⟨h4.1, h4.2.le.trans t1⟩ (hm.symm.trans h5)
    obtain ⟨E₁, a1, a2⟩ := L.value hR
    refine ⟨E₁, a1, fun t ht hn _ => ⟨fun hH => ?_, fun _ _ => a2 t ht hn⟩⟩
    rw [← hiθ]
    exact L.bank hR hT.start (by rw [← hm]; exact ((P.path.st m).live hdone).1.geo.fin) hβ ht hH
  · rcases line_of P.hk P.path hR hd hi hr hTI'.1 hTI'.2 hm' with h4 | ⟨T₁, h4, h5, L⟩
    · exact absurd (at_unique hR hTI hTI' (hm.symm.trans h4)) tt.ne
    obtain rfl := at_unique hR hTI ⟨h4.1, h4.2.le.trans t1⟩ (hm.symm.trans h5)
    refine ⟨∅, countable_empty, fun t ht _ _ => ⟨fun hH => ?_, fun _ hn => ?_⟩⟩
    · obtain ⟨y, hy⟩ := L t ht
      rw [← hy] at hH; exact absurd hH (N7_3Fin.realPt_not_half y)
    · exact absurd (mem_interior_iff_mem_nhds.2 (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) L)) hn

/-- **`WalkStep`.** -/
theorem walkStep : WalkStep := by
  intro K hK b u hb hu ha
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨S₀, hS₀, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E₁, hE₁, hf₁, hT⟩ := N59_1Fin.exists_tested hk hS₀
  obtain ⟨E₂, hE₂, hf₂, hG⟩ := N62_8Fin.stageStepD hk S₀ hS₀
  filter_upwards [ae_path hk hb hu ha, N59_1Fin.ae_launchE hk hb hu ha (hE₁.inter hE₂) fun w hw => (hf₁ w hw).and (hf₂ w hw)] with h h1 h2
  exact good_of hu ⟨hk, h1, h2, fun p hp => (hG p hp.2).toStageGoodC.toStageGood, fun p hp => hT p.1 p.2.1 p.2.2 hp.1⟩

end IGBlueprint.Lib.N72_6Fin
