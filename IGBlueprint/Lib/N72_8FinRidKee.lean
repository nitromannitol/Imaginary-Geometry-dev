import IGBlueprint.Lib.N72_8FinRidRes
import IGBlueprint.Lib.N47_2FinPieTip

/-!
# Node 72.8, `RideStep`: from a stop to the next stage with a length

`Run`: what is known of a walk and its program. `Keep`: the state after a stop over the half-plane: its chart, its field and the weights at its root are those of the rest of
the strand. `keep_stop`: the stop; `keep_step`: a stage without length keeps this; `keep_next`: **the next stage with a length begins in such a state.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid later)
open IGBlueprint.Lib.N72_6Fin (stg at_unique)

variable {k θ : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {C : Set Sample} {R : Curve} {n n₀ N m : ℕ} {T T' : ℝ} {i : BoundaryTurn}

/-- **What is known of the walk `R`** of the plan `u`, whose turns have the angle `θ` from the stage `n₀` on. -/
structure Run (k : ℝ) (C : Set Sample) (b : Steps) (u : BoundaryPlan) (h : HField) (R : Curve) (n₀ N : ℕ) (θ : ℝ) : Prop where
  hk : flowing k
  rig : Rigid k C
  path : Path k b u h
  sam : ∀ n, RodeAt k C u (stg k b u h n)
  simple : R.Simple
  late : ∀ m, N ≤ m → (stg k b u h m).state.past = R.part 0 1
  ang : ∀ m i, n₀ ≤ m → ¬ (stg k b u h m).ended u → u[(stg k b u h m).index]? = some i → i.θ = θ

/-- A flow stage without length does not change the past. -/
theorem past_zero (P : Path k b u h) (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some i) (hr : (stg k b u h n).state.runs k i.θ)
    (h0 : ftime (stg k b u h n) k i = 0) : (stg k b u h (n + 1)).state.past = (stg k b u h n).state.past := by
  have hg := ((P.st n).live hr.1).1.geo
  have hreg := (P.launch n i hi hr).ok.reg
  rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n, step_flow hd hi hr, flow_fin (by rw [h0]; exact ENNReal.zero_lt_top), h0]
  change (stg k b u h n).state.past.join ((((stg k b u h n).state.strand k i.θ).segment 0).map (stg k b u h n).state.chart) = _
  rw [StrongMarkov.segment_zero hreg.gen]
  change (stg k b u h n).state.past.join ((Curve.const (pt 0)).map (stg k b u h n).state.chart) = _
  rw [N72_6Fin.const_map, show (stg k b u h n).state.chart (pt 0) = (stg k b u h n).state.past.finish from hg.tip, N72_6Fin.join_const]

theorem next_ended (hd : (stg k b u h n).ended u) : stg k b u h (n + 1) = stg k b u h n := by
  rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n, step_ended hd]

namespace Run

variable (W : Run k C b u h R n₀ N θ)
include W

/-- The stage before. -/
theorem back (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : (stg k b u h (n + 1)).state.past = R.part 0 T') :
    (stg k b u h n).state.past = R.part 0 T' ∨ ∃ T ∈ Ico 0 T', (stg k b u h n).state.past = R.part 0 T := by
  by_cases hd : (stg k b u h n).ended u
  · left; rw [← next_ended hd]; exact hT
  obtain ⟨-, i, -, hi⟩ := exists_turn hd
  by_cases hr : (stg k b u h n).state.runs k i.θ
  · rcases (bot_le : (0 : ℝ≥0∞) ≤ ftime (stg k b u h n) k i).eq_or_lt with e | e
    · left; rw [← past_zero W.path hd hi hr e.symm]; exact hT
    · obtain ⟨T, h2, h3, -⟩ := stage_go W.hk W.path W.simple hd hi hr h0 h1 hT e
      exact Or.inr ⟨T, h2, h3⟩
  · exact (N72_6Fin.line_of W.hk W.path W.simple hd hi hr h0 h1 hT).imp id fun ⟨T, h2, h3, _⟩ => ⟨T, h2, h3⟩

theorem down : ∀ n, ∀ c ∈ Icc (0 : ℝ) 1, (stg k b u h n).state.past = R.part 0 c → ∀ m ≤ n, ∃ T ∈ Icc 0 c, (stg k b u h m).state.past = R.part 0 T := by
  intro n
  induction n with
  | zero => intro c hc h1 m hm; obtain rfl := Nat.le_zero.1 hm; exact ⟨c, ⟨hc.1, le_rfl⟩, h1⟩
  | succ n ih =>
    intro c hc h1 m hm
    rcases hm.eq_or_lt with rfl | hm
    · exact ⟨c, ⟨hc.1, le_rfl⟩, h1⟩
    have hm' := Nat.lt_succ_iff.1 hm
    rcases W.back hc.1 hc.2 h1 with h2 | ⟨T, hT, h2⟩
    · exact ih c hc h2 m hm'
    · obtain ⟨T₁, h3, h4⟩ := ih T ⟨hT.1, hT.2.le.trans hc.2⟩ h2 m hm'
      exact ⟨T₁, ⟨h3.1, h3.2.trans hT.2.le⟩, h4⟩

/-- Each stage ends at a time of the walk. -/
theorem all (m : ℕ) : ∃ T ∈ Icc (0 : ℝ) 1, (stg k b u h m).state.past = R.part 0 T :=
  W.down (max m N) 1 ⟨zero_le_one, le_rfl⟩ (W.late _ (le_max_right _ _)) m (le_max_left _ _)

end Run

/-- **The state after a stop**: the chart `F`, the weights of the word `w` at the root, and the field `g`. -/
structure Keep (k θ : ℝ) (F : SphereMap) (w : Word) (g : HField) (c : Outward) : Prop where
  done : c.state.done = false
  last : c.state.last = θ
  chart : EqOn c.state.chart F (closure half)
  root : openingWord c.state.w = openingWord w
  ready : c.state.w.ready
  fld : shift c.state.h (θ * chi k) = g

theorem Keep.turn {F : SphereMap} {w : Word} {g : HField} {c : Outward} (K : Keep k θ F w g c) : c.state.turn k θ = turnW k c.state.w 0 := by
  rw [turn_eq, K.last, sub_self]

theorem Keep.runs {F : SphereMap} {w : Word} {g : HField} {c : Outward} (K : Keep k θ F w g c) : c.state.runs k θ :=
  ⟨K.done, by rw [K.turn]; exact ready_turn K.ready⟩

/-- **The state after a stop over the half-plane.** -/
theorem keep_stop (P : Path k b u h) (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some i) (hr : (stg k b u h n).state.runs k i.θ)
    {s₀ : ℝ≥0} (hs : ftime (stg k b u h n) k i = s₀) (h0 : 0 < s₀) (hH : ((stg k b u h n).state.strand k i.θ).η s₀ ∈ H) :
    Keep k i.θ ((stg k b u h n).state.chart ∘ ((stg k b u h n).state.strand k i.θ).zipChart s₀)
      (((stg k b u h n).state.strand k i.θ).reword ((stg k b u h n).state.turn k i.θ) s₀)
      (((stg k b u h n).state.strand k i.θ).active k (shift (stg k b u h n).state.h (i.θ * chi k)) s₀) (stg k b u h (n + 1)) := by
  have hreg := (P.launch n i hi hr).ok.reg
  change Reg ((stg k b u h n).state.turn k i.θ) ((stg k b u h n).state.strand k i.θ) at hreg
  have hl : (s₀ : ℝ≥0∞) ≤ ((stg k b u h n).state.strand k i.θ).life := hs ▸ min_le_right _ _
  rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n, step_flow hd hi hr, flow_fin (by rw [hs]; exact ENNReal.coe_lt_top), hs, ENNReal.toNNReal_coe]
  exact ⟨rfl, rfl, fun _ _ => rfl, rfl, N47_2Fin.Pie.ready_of_tip hreg hr.2.1 h0 hl hH, (active_shift hreg hl _ _).symm⟩

/-- **A stage without length keeps the state.** -/
theorem keep_step (P : Path k b u h) {F : SphereMap} {w : Word} {g : HField} (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some i)
    (K : Keep k i.θ F w g (stg k b u h n)) (h0 : ftime (stg k b u h n) k i = 0) : Keep k i.θ F w g (stg k b u h (n + 1)) := by
  have hr := K.runs
  have hs := (P.launch n i hi hr).ok
  change StrandOK k ((stg k b u h n).state.turn k i.θ) ((stg k b u h n).state.strand k i.θ) at hs
  have ht := K.turn
  rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n, step_flow hd hi hr, flow_fin (by rw [h0]; exact ENNReal.zero_lt_top), h0]
  have e : ((stg k b u h n).state.strand k i.θ).reword ((stg k b u h n).state.turn k i.θ) 0 = turnW k (stg k b u h n).state.w 0 := by
    rw [reword_zero hs.reg hs.pos, ht]
  refine ⟨rfl, rfl, fun z hz => ?_, ?_, ?_, ?_⟩
  · show (stg k b u h n).state.chart (((stg k b u h n).state.strand k i.θ).zipChart 0 z) = F z
    rw [zipChart_zero hs.reg hz]; exact K.chart hz
  · show openingWord (((stg k b u h n).state.strand k i.θ).reword _ 0) = _
    rw [e, opening_turn]; exact K.root
  · show (((stg k b u h n).state.strand k i.θ).reword _ 0).ready
    rw [e]; exact ready_turn K.ready
  · show shift (((stg k b u h n).state.strand k i.θ).active k _ 0) _ = g
    rw [active_zero hs.reg]; exact K.fld

/-- **The next stage with a length** begins in the state after the stop, at the same time of the walk. -/
theorem Run.keep_next (W : Run k C b u h R n₀ N θ) {F : SphereMap} {w : Word} {g : HField} (hm : n₀ ≤ m) (K : Keep k θ F w g (stg k b u h m))
    (hT : T ∈ Icc (0 : ℝ) 1) (h1 : T < 1) (hp : (stg k b u h m).state.past = R.part 0 T) :
    ∃ m' i, n₀ ≤ m' ∧ Keep k θ F w g (stg k b u h m') ∧ (stg k b u h m').state.past = R.part 0 T ∧ ¬ (stg k b u h m').ended u ∧
      u[(stg k b u h m').index]? = some i ∧ i.θ = θ ∧ 0 < ftime (stg k b u h m') k i := by
  by_contra hno
  have key : ∀ j, Keep k θ F w g (stg k b u h (m + j)) ∧ (stg k b u h (m + j)).state.past = R.part 0 T := fun j => by
    induction j with
    | zero => exact ⟨K, hp⟩
    | succ j ih =>
      obtain ⟨K', hp'⟩ := ih
      show Keep k θ F w g (stg k b u h (m + j + 1)) ∧ (stg k b u h (m + j + 1)).state.past = R.part 0 T
      by_cases hd : (stg k b u h (m + j)).ended u
      · rw [next_ended hd]; exact ⟨K', hp'⟩
      obtain ⟨-, i, -, hi⟩ := exists_turn hd
      have hm' : n₀ ≤ m + j := hm.trans (Nat.le_add_right _ _)
      obtain rfl := W.ang _ i hm' hd hi
      have h0 : ftime (stg k b u h (m + j)) k i = 0 := by
        by_contra h0
        exact hno ⟨m + j, i, hm', K', hp', hd, hi, rfl, pos_iff_ne_zero.2 h0⟩
      exact ⟨keep_step W.path hd hi K' h0, (past_zero W.path hd hi K'.runs h0).trans hp'⟩
  have h2 := (key N).2
  rw [W.late _ (Nat.le_add_left _ _)] at h2
  exact h1.ne (at_unique W.simple hT ⟨zero_le_one, le_rfl⟩ h2.symm)

end IGBlueprint.Lib.N72_8Fin.Rid
