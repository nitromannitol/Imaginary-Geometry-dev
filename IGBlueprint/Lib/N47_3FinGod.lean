import IGBlueprint.Lib.N47_3FinSta
import IGBlueprint.Lib.N47_3FinRda

/-!
# Node 47.3, `ContStep`: one letter of a good path

`Good`: what is known, almost surely, about the path of a plan at the tip of a slit. `Good.letter`: a letter of this path is a piece of the path on which
the letter is held for ever. `last_leg`: the last letter which moved the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

local notation "𝕀" => unitInterval

/-- A good path of the plan `V` at the tip of a slit. -/
structure Good (k : ℝ) (C : Set Sample) (b b' : Steps) (V : BoundaryPlan) (r : ℝ) (c : Outward) (ω : HField) (z : ℕ → ℂ) (N : ℕ) (aim : ℕ → Set Sph) :
    Prop where
  prg : Prg k C b r (after V c.log) c ω
  held : ∀ j i, V[j]? = some i → Prg k C b r (after (hat V j i) c.log) c ω ∧ Rides k b' (hat V j i) (hold i) r c z ω
  tip : c.state.past.finish ∈ half
  ended : (runOf k (after V c.log) c N).ended (after V c.log)
  move : (runOf k (after V c.log) c N).state.past.Nontrivial
  aimed : Aimed k r (after V c.log) c aim

theorem after_hat (V : BoundaryPlan) (l : WordLog) (j : ℕ) (i : BoundaryTurn) : after (hat V j i) l = hat (after V l) j (shiftT l i) := by
  unfold after hat
  rw [List.map_append, List.map_take]
  rfl

variable {k : ℝ} {C : Set Sample} {b b' : Steps} {r : ℝ} {V : BoundaryPlan} {c : Outward} {ω : HField} {j n N : ℕ} {z : ℕ → ℂ} {i : BoundaryTurn}
  {τ τ' : ℝ} {aim : ℕ → Set Sph}

/-- The path of a plan. -/
abbrev hpth (k r : ℝ) (V : BoundaryPlan) (c : Outward) (N : ℕ) : Curve := way k r (after V c.log) c N

/-- The first stage of a letter. -/
abbrev fsg (k : ℝ) (V : BoundaryPlan) (c : Outward) (j : ℕ) : ℕ := stg k (after V c.log) c j

/-- **One letter, held for ever.** -/
structure Letter (k : ℝ) (C : Set Sample) (b b' : Steps) (V : BoundaryPlan) (r : ℝ) (c : Outward) (ω : HField) (z : ℕ → ℂ) (N : ℕ)
    (j : ℕ) (i : BoundaryTurn) (τ τ' : ℝ) (M : ℕ) (σ υ : ℝ) : Prop where
  run : Run k C b r (after (hat V j i) c.log) c ω M j (shiftT c.log (hold i))
  time : Time k r (after (hat V j i) c.log) c M (fsg k V c j) σ
  lt : fsg k V c j < M
  same : runOf k (after (hat V j i) c.log) c (fsg k V c j) = runOf k (after V c.log) c (fsg k V c j)
  idx : (runOf k (after (hat V j i) c.log) c (fsg k V c j)).index = j
  live : (runOf k (after (hat V j i) c.log) c (fsg k V c j)).state.done = false
  pr : Pr (hpth k r V c N) (hpth k r (hat V j i) c M) τ σ
  pr' : Pr (hpth k r V c N) (hpth k r (hat V j i) c M) τ' υ
  slt : σ < υ
  track : TrackOn C k i.θ b (shift ω (i.θ * chi k)) r (stem r c) (hpth k r (hat V j i) c M) σ
  ride : ∀ t ∈ Ioo σ 1, (hpth k r (hat V j i) c M).run t ∈ half →
    ∃ j', ∃ τ ∈ Lv k i.θ b' (z j') ω, Germ (fun x => value ((hpth k r (hat V j i) c M).run x)) (Xr k i.θ b' (z j') ω) t τ

theorem Good.letter (G : Good k C b b' V r c ω z N aim) (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes)
    (hj : V[j]? = some i) (h0 : Time k r (after V c.log) c N (fsg k V c j) τ) (h1 : Time k r (after V c.log) c N (fsg k V c (j + 1)) τ') (hlt : τ < τ') :
    ∃ M σ υ, Letter k C b b' V r c ω z N j i τ τ' M σ υ := by
  obtain ⟨hP, hR⟩ := G.held j i hj
  have hj' : (after V c.log)[j]? = some (shiftT c.log i) := by rw [after_get, hj]; rfl
  have hjl : j < (after V c.log).length := (List.getElem?_eq_some_iff.1 hj').1
  have he := after_hat V c.log j i
  have hP' : Prg k C b r (hat (after V c.log) j (shiftT c.log i)) c ω := he ▸ hP
  obtain ⟨M, H⟩ := hP'.hat_run hjl.le
  have hs := G.prg.way_simple (r := r) G.move
  obtain ⟨h2, h3, σ, υ, h4, h5, h6⟩ := G.prg.hatted H hs hj' G.ended h0 h1 hlt
  obtain ⟨n, e1, e2, e3, e4⟩ := hat_state hj' G.ended h2
  have e5 := e3 _ le_rfl e2
  obtain ⟨e6, e7⟩ := e4 _ le_rfl e2
  have hlt' : fsg k V c j < M := by
    refine lt_of_le_of_ne h3 fun e => ?_
    have := H.done
    rw [← e, e5, e7] at this; exact Bool.noConfusion this
  have hσ : σ < υ := h5.lt hs h6 hlt
  have hidx : (runOf k (hat (after V c.log) j (shiftT c.log i)) c (fsg k V c j)).index = j := by rw [e5]; exact e6
  have hσ1 : σ < 1 := hσ.trans_le h6.mem'.2
  have hT := H.track hbv hb G.tip hidx h4 h3 hσ1
  rw [← he] at H h4 h5 h6 e5 hidx hT
  refine ⟨M, σ, υ, H, h4, hlt', e5, hidx, by rw [e5]; exact e7, h5, h6, hσ, hT, fun t ht hh => ?_⟩
  exact H.rides (V := hat V j i) (i₀ := hold i) (hat_at (by rw [← after_length (l := c.log)]; exact hjl.le)) hR hidx h4 h3 ht hh

/-- **The last letter which moved the path.** -/
theorem last_leg {v : BoundaryPlan} {P : Curve} {T : ℕ → ℝ} (h : Prg k C b r v c ω) (hs : (way k r v c N).Simple) (hN : (runOf k v c N).ended v)
    (hL : Legs P T aim v.length) (hT : ∀ j ≤ v.length, Time k r v c N (stg k v c j) (T j)) (hj : j ≤ v.length) (h0 : 0 < T j)
    (hd : (runOf k v c (stg k v c j)).state.done = false) (hi : cha k v c (stg k v c j) (pt 0) ∈ half) :
    ∃ j₀ < j, ∃ i₀, v[j₀]? = some i₀ ∧ T j₀ < T j ∧ T (j₀ + 1) = T j ∧ ∀ (σ : Side) (α : ℝ),
      (turnW k (runOf k v c (stg k v c j)).state.w (α - (runOf k v c (stg k v c j)).state.last)).cum σ 0 = σ.sign * ((α - i₀.θ) * chi k / lam k) := by
  obtain ⟨m, hm, i₀, s, h1, h2, h3, h4, h5, h6⟩ := h.tip_word hs _ (stg_le hN hj) hd hi _ (hT j hj) h0
  set j₀ := (runOf k v c m).index with hj₀
  have h7 : j₀ < j := (stg_lt hm).1
  have h8 : m < stg k v c (j₀ + 1) := by
    by_contra hc
    rcases stg_spec hN (show j₀ + 1 ≤ v.length by omega) with h9 | h9
    · have := h9.trans (index_mono (not_lt.1 hc)); omega
    · have := done_mono (not_lt.1 hc) h9; rw [h2] at this; exact Bool.noConfusion this
  refine ⟨j₀, h7, i₀, h1, lt_of_le_of_lt ((hT j₀ (by omega)).le h hs h3 (Nat.sInf_le (Or.inl le_rfl))) h4, le_antisymm (hL.mono h7) ?_, h6⟩
  exact h5.le h hs (hT (j₀ + 1) (by omega)) h8

end IGBlueprint.Lib.N47_3Fin
