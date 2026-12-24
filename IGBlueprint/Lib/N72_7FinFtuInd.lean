import IGBlueprint.Lib.N72_7FinFtuStp
import IGBlueprint.Lib.N42_1FinInit
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N33_1FinBd

/-!
# Node 72.7, `TurnStep`: the induction over the stages

`sim_all`: for each `n` there is a plan `v` with the angles of `u`, and measurable readings, such that almost surely the two programs are linked at the stage `n`,
if the old one is still safe there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k θ m : ℝ} {s : Side} {b b' : Steps} {u v : BoundaryPlan} {U V V' : BoundaryPlan} {h g : HField} {n : ℕ}

/-! ### Plans -/

theorem up_get {j : ℕ} {i : BoundaryTurn} (hj : (up v θ s)[j]? = some i) : v[j]? = some i ∨ (j = v.length ∧ i = foreverTurn θ s) := by
  unfold up at hj
  rcases lt_or_ge j v.length with h | h
  · rw [List.getElem?_append_left h] at hj; exact Or.inl hj
  · rw [List.getElem?_append_right h] at hj
    have h1 : j - v.length < 1 := by
      by_contra hn
      rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega)] at hj; exact absurd hj (by simp)
    have h2 : j - v.length = 0 := by omega
    rw [h2] at hj
    exact Or.inr ⟨by omega, (Option.some_injective _ hj).symm⟩

theorem up_last : (up v θ s)[v.length]? = some (foreverTurn θ s) := by unfold up; simp

theorem Cv.pair (hc : Cv u v) {j : ℕ} {i i' : BoundaryTurn} (h : (up u θ s)[j]? = some i) (h' : (up v θ s)[j]? = some i') : i'.θ = i.θ ∧ i'.atTie = i.atTie := by
  rcases up_get h with h1 | ⟨h1, rfl⟩ <;> rcases up_get h' with h2 | ⟨h2, rfl⟩
  · exact hc.ang j i i' h1 h2
  · have := (List.getElem?_eq_some_iff.1 h1).1; rw [← hc.len] at this; omega
  · have := (List.getElem?_eq_some_iff.1 h2).1; rw [hc.len] at this; omega
  · exact ⟨rfl, rfl⟩

theorem Cv.up_len (hc : Cv u v) : (up v θ s).length = (up u θ s).length := by unfold up; simp [hc.len]

theorem Cv.mem (hc : Cv u v) {i' : BoundaryTurn} (h : i' ∈ up v θ s) : ∃ i ∈ up u θ s, i'.θ = i.θ := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  have h1 : j < (up u θ s).length := hc.up_len (θ := θ) (s := s) ▸ (List.getElem?_eq_some_iff.1 hj).1
  exact ⟨_, List.getElem_mem h1, (hc.pair (List.getElem?_eq_getElem h1) hj).1⟩

theorem Cv.valid (hc : Cv u v) (hU : (up u θ s).valid) : (up v θ s).valid := by
  refine ⟨by simp [up], fun i hi => ?_, fun i hi j hj => ?_⟩
  · rcases List.mem_append.1 hi with h | h
    · exact hc.val i h
    · rw [List.mem_singleton.1 h]; exact hU.2.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
  · obtain ⟨i₀, h1, h2⟩ := hc.mem hi
    obtain ⟨j₀, h3, h4⟩ := hc.mem hj
    rw [h2, h4]; exact hU.2.2 _ h1 _ h3

theorem Cv.permits (hc : Cv u v) (ha : b.permits k (up u θ s)) (hθ : ∀ i ∈ u, i.θ < θ + π) (hp : ∀ φ < θ + π, Per k φ b → Per k φ b') :
    b'.permits k (up v θ s) := by
  intro i hi
  obtain ⟨i₀, h1, h2⟩ := hc.mem hi
  rw [h2]
  refine hp _ ?_ (ha i₀ h1)
  rcases List.mem_append.1 h1 with h | h
  · exact hθ _ h
  · rw [List.mem_singleton.1 h]; show θ < θ + π; linarith [Real.pi_pos]

/-! ### Stages -/

theorem flow_log (c : Outward) (i : BoundaryTurn) : (c.flow k i).log.length = c.log.length + 1 := by
  unfold Outward.flow Outward.push; simp
theorem walk_log (c : Outward) (i : BoundaryTurn) : (c.goAlong k i).log.length = c.log.length + 1 := by
  unfold Outward.goAlong Outward.push; simp

theorem log_len (n : ℕ) : (Outward.atStage k b U h n).log.length ≤ n ∧ (¬ (Outward.atStage k b U h n).ended U → (Outward.atStage k b U h n).log.length = n) := by
  induction n with
  | zero => exact ⟨le_rfl, fun _ => rfl⟩
  | succ n ih =>
    rw [atStage_succ]
    by_cases he : (Outward.atStage k b U h n).ended U
    · rw [step_ended he]; exact ⟨ih.1.trans (Nat.le_succ n), fun h => absurd he h⟩
    · obtain ⟨-, i, -, hi⟩ := exists_turn he
      have h1 : ((Outward.atStage k b U h n).step k U).log.length = n + 1 := by
        by_cases hr : (Outward.atStage k b U h n).state.runs k i.θ
        · rw [step_flow he hi hr, flow_log, ih.2 he]
        · rw [step_walk he hi hr, walk_log, ih.2 he]
      exact ⟨h1.le, fun _ => h1⟩

/-- Tests at the stage `n` do not change the first `n` stages. -/
theorem stage_congr (hl : V'.length = V.length) (hV : ∀ (j : ℕ) (i i' : BoundaryTurn), V[j]? = some i → V'[j]? = some i' → i'.θ = i.θ ∧ i'.atTie = i.atTie ∧
    ∀ r : WordLog, r.length ≠ n → i'.test r = i.test r ∧ i'.walk r = i.walk r) :
    ∀ m ≤ n, Outward.atStage k b V' h m = Outward.atStage k b V h m := by
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro hm
    rw [atStage_succ, atStage_succ, ih (Nat.le_of_succ_le hm)]
    have h0 := (log_len (k := k) (b := b) (U := V) (h := h) m).1
    set c := Outward.atStage k b V h m
    have hee : c.ended V' ↔ c.ended V := by unfold Outward.ended; rw [hl]
    by_cases he : c.ended V
    · rw [step_ended he, step_ended (hee.2 he)]
    · have he' := fun h => he (hee.1 h)
      obtain ⟨-, i, -, hi⟩ := exists_turn he
      obtain ⟨-, i', -, hi'⟩ := exists_turn he'
      obtain ⟨h1, h2, h3⟩ := hV _ i i' hi hi'
      obtain ⟨h4, h5⟩ := h3 c.log (by omega)
      by_cases hr : c.state.runs k i.θ
      · rw [step_flow he hi hr, step_flow he' hi' (h1 ▸ hr)]
        unfold Outward.flow Outward.push; simp only [h1, h4]
      · rw [step_walk he hi hr, step_walk he' hi' (h1 ▸ hr)]
        unfold Outward.goAlong Outward.push; simp only [h1, h2, h5]

theorem not_ended (hs : Safe m (Outward.atStage k b (up u θ s) h n)) : ¬ (Outward.atStage k b (up u θ s) h n).ended (up u θ s) := by
  rintro (h1 | h1)
  · rw [hs.1] at h1; exact Bool.false_ne_true h1
  · have h2 := complete_done (u := up u θ s) ⟨foreverTurn θ s, by simp [up], fun _ _ => rfl, fun _ _ => rfl⟩ n h1
    rw [hs.1] at h2; exact Bool.false_ne_true h2

theorem safe_prev (hk : flowing k) (hU : ∀ i ∈ U, ∀ j ∈ U, |i.θ - j.θ| ≤ π) (hp : Path k b U h) (hs : Safe m (Outward.atStage k b U h (n + 1))) :
    Safe m (Outward.atStage k b U h n) := by
  have hS := hp.st n
  have hg := hp.launch n
  rw [atStage_succ] at hs
  set c := Outward.atStage k b U h n
  by_cases he : c.ended U
  · rwa [step_ended he] at hs
  · obtain ⟨hd, i, hiU, hi⟩ := exists_turn he
    obtain ⟨hfit, -⟩ := hS.live hd
    refine ⟨hd, fun y hy hm => hs.2 y hy ?_⟩
    by_cases hr : c.state.runs k i.θ
    · rw [step_flow he hi hr] at hs ⊢
      have hfin : ftime c k i < ⊤ := by
        rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with h | h
        · exact h
        · have h2 := hs.1; rw [flow_top h] at h2; exact absurd h2 (by simp)
      rw [flow_fin hfin]
      show _ ∈ (c.state.past.join (((c.state.strand k i.θ).segment (ftime c k i).toNNReal).map c.state.chart)).trace
      rw [(flow_fit hk hU hfit hiU (hg i hi hr).ok (by rw [ENNReal.coe_toNNReal hfin.ne]; exact min_le_right _ _)).2]
      exact Or.inl hm
    · rw [step_walk he hi hr] at hs ⊢
      have hfin : wtime c k i < ⊤ := by
        rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with h | h
        · exact h
        · have h2 := hs.1; rw [walk_top h] at h2; exact absurd h2 (by simp)
      have hcum := wside_dead (turnW_ordered (k := k) hfit.ord (i.θ - c.state.last)) fun h => hr ⟨hd, h⟩
      rw [walk_fin hfin]
      show _ ∈ (c.state.past.join ((linePiece 0 (wend c k i)).map c.state.chart)).trace
      rw [(walk_fit hk hU hfit hiU hcum wend_nonneg fun x hx hx' => wend_free hx hx').2]
      exact Or.inl hm

/-! ### The induction -/

/-- What is known at the stage `n`. -/
structure Kn (k θ m : ℝ) (s : Side) (b b' : Steps) (u : BoundaryPlan) (n : ℕ) (v : BoundaryPlan) (L : WordLog → WordLog) (p : WordLog → ℝ × ℝ)
    (W : WordLog → Word × ℝ) : Prop where
  cv : Cv u v
  mL : Measurable L
  mp : Measurable p
  mW : Measurable W
  sim : ∀ᵐ h ∂b.law, Safe m (Outward.atStage k b (up u θ s) h n) →
    Sim k θ m L p W (Outward.atStage k b (up u θ s) h n) (Outward.atStage k b' (up v θ s) (targetField k m h) n)
  idx : ∀ᵐ h ∂b.law, ∀ j ≤ n, Safe m (Outward.atStage k b (up u θ s) h j) →
    (Outward.atStage k b' (up v θ s) (targetField k m h) j).state.done = false ∧
      (Outward.atStage k b' (up v θ s) (targetField k m h) j).index = (Outward.atStage k b (up u θ s) h j).index

theorem sim_all (h2 : StrandStep) (h3 : TestStep) (h4 : ReadStep) (h5 : FlowStep) (h6 : WalkStep) (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (hm : 0 < m)
    (hF : Far k θ m b) (hlaw : b.law.map (targetField k m) = b'.law) (hU : (up u θ s).valid) (ha : b.permits k (up u θ s)) (hθ : ∀ i ∈ u, i.θ < θ + π)
    (hp : ∀ φ < θ + π, Per k φ b → Per k φ b')
    (h0 : ∀ (h : HField) (U V : BoundaryPlan), Lnk k θ m (Outward.atStage k b U h 0).state (Outward.atStage k b' V (targetField k m h) 0).state m 1) (n : ℕ) :
    ∃ v L p W, Kn k θ m s b b' u n v L p W := by
  induction n with
  | zero =>
    refine ⟨u, fun _ => [], fun _ => (m, 1), fun _ => (b.word k 0 0, 0), ⟨rfl, fun j i i' e e' => ?_, fun i hi => hU.2.1 i (List.mem_append_left _ hi)⟩,
      measurable_const, measurable_const, measurable_const, ae_of_all _ fun h _ => ⟨h0 h _ _, rfl, rfl, rfl⟩, ae_of_all _ fun h j hj _ => ?_⟩
    · rw [e] at e'; obtain rfl := Option.some_injective _ e'; exact ⟨rfl, rfl⟩
    · obtain rfl : j = 0 := Nat.le_zero.1 hj
      exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨v, L, p, W, K⟩ := ih
    obtain ⟨F, hFm, hFl⟩ := h5 k hk
    obtain ⟨R, hRm, hRl⟩ := h4 k hk
    have hlen := K.cv.len
    -- the new tests
    have key : ∀ j : Fin u.length, ∃ τ : WordLog → Stage → ℝ≥0∞, Measurable (Function.uncurry τ) ∧
        (∀ r a b (t : ℝ≥0), Stage.readAt a t = b.readAt t → (τ r a ≤ (t : ℝ≥0∞) ↔ τ r b ≤ (t : ℝ≥0∞))) ∧
        ∀ (r : WordLog) (a a' : Stage) (v' : Word) (T T' : ℝ≥0), 0 < (p (L r)).1 → 0 < (p (L r)).2 →
          StrandOK k (turnW k (W (L r)).1 ((u[j]).θ - (W (L r)).2)) a → StrandOK k v' a' → (T : ℝ≥0∞) ≤ a.life → (T' : ℝ≥0∞) ≤ a'.life →
          ((T' : ℝ≥0∞) = a'.life ↔ (T : ℝ≥0∞) = a.life) → Mat (p (L r)).1 (p (L r)).2 a a' T T' → (τ r a' ≤ (T' : ℝ≥0∞) ↔ (u[j]).test (L r) a ≤ (T : ℝ≥0∞)) :=
      fun j => h3 k u[j] hk (hU.2.1 _ (List.mem_append_left _ (List.getElem_mem _))) L (fun r => p (L r)) _ K.mL (K.mp.comp K.mL)
        (meas_tr K.mW k K.mL measurable_const)
    choose τ t1 t2 t3 using key
    let ω : Fin u.length → WordLog → Side → ℝ≥0∞ := fun j r e => cv (p (L r)).1 (p (L r)).2 e ((u[j]).walk (L r) e)
    have hω : ∀ j, Measurable (Function.uncurry (ω j)) := fun j => by
      have e1 : Measurable fun x : WordLog × Side => L x.1 := K.mL.comp measurable_fst
      have e2 := K.mp.comp e1
      exact meas_cv (measurable_fst.comp e2) (measurable_snd.comp e2) measurable_snd
        ((hU.2.1 _ (List.mem_append_left _ (List.getElem_mem j.2))).2.1.comp (e1.prodMk measurable_snd))
    let v' : BoundaryPlan := List.ofFn fun j : Fin u.length => nt n (τ j) (ω j) (v[j]'(j.2.trans_eq hlen.symm))
    have hv' : ∀ (j : ℕ) (i' : BoundaryTurn), v'[j]? = some i' → ∃ hj : j < u.length, i' = nt n (τ ⟨j, hj⟩) (ω ⟨j, hj⟩) (v[j]'(hj.trans_eq hlen.symm)) := fun j i' e => by
      rw [List.getElem?_ofFn] at e
      split_ifs at e with hj
      exact ⟨hj, (Option.some_injective _ e).symm⟩
    have hc' : Cv u v' := by
      refine ⟨by simp [v'], fun j i i' e e' => ?_, fun i hi => ?_⟩
      · obtain ⟨hj, rfl⟩ := hv' j i' e'
        exact K.cv.ang j i (v[j]'(hj.trans_eq hlen.symm)) e (List.getElem?_eq_getElem (hj.trans_eq hlen.symm))
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi
        obtain ⟨hj', rfl⟩ := hv' j i hj
        exact valid_nt (K.cv.val _ (List.getElem_mem _)) (t1 _) (t2 _) (hω _)
    have hsame : ∀ g : HField, ∀ j ≤ n, Outward.atStage k b' (up v' θ s) g j = Outward.atStage k b' (up v θ s) g j := fun g => by
      refine stage_congr (by rw [hc'.up_len, K.cv.up_len]) fun j i i' e e' => ?_
      rcases up_get e' with e1 | ⟨e1, rfl⟩
      · obtain ⟨hj, rfl⟩ := hv' j i' e1
        rcases up_get e with e2 | ⟨e2, -⟩
        · rw [List.getElem?_eq_getElem (hj.trans_eq hlen.symm)] at e2
          obtain rfl := Option.some_injective _ e2
          exact ⟨rfl, rfl, fun r hr => ⟨funext fun a => ite_eq_right hr, funext fun a => ite_eq_right hr⟩⟩
        · omega
      · rw [e1, hc'.len, ← hlen, up_last] at e
        obtain rfl := Option.some_injective _ e
        exact ⟨rfl, rfl, fun r _ => ⟨rfl, rfl⟩⟩
    have hV := hc'.valid hU
    have hper := hc'.permits ha hθ hp
    have hmt : Measurable (targetField k m) := N33_1FinBd.measurable_targetField hm.ne'
    have a3 : ∀ᵐ h ∂b.law, Path k b' (up v' θ s) (targetField k m h) := ae_of_ae_map hmt.aemeasurable (by rw [hlaw]; exact ae_path hk hb' hV hper)
    have hsim : ∀ᵐ h ∂b.law, Safe m (Outward.atStage k b (up u θ s) h n) →
        Sim k θ m L p W (Outward.atStage k b (up u θ s) h n) (Outward.atStage k b' (up v' θ s) (targetField k m h) n) :=
      K.sim.mono fun h e => by rw [hsame _ n le_rfl]; exact e
    have a5 := h2 k θ m s b b' u v' hk hb hb' hm hF hlaw hU ha hV hper hc' n L p W K.mL K.mp K.mW hsim
    have main : ∀ᵐ h ∂b.law, Safe m (Outward.atStage k b (up u θ s) h (n + 1)) →
        Sim k θ m (nL k R L p W n) (nP F p n) (nW k W n) (Outward.atStage k b (up u θ s) h (n + 1)) (Outward.atStage k b' (up v' θ s) (targetField k m h) (n + 1)) := by
      filter_upwards [ae_path hk hb hU ha, a3, hsim, a5] with h e1 e2 e3 e4 hs
      have hs0 := safe_prev hk hU.2.2 e1 hs
      have hS := e3 hs0
      have hne := not_ended hs0
      have hne' : ¬ (Outward.atStage k b' (up v' θ s) (targetField k m h) n).ended (up v' θ s) := by
        rintro (e | e)
        · rw [hS.lnk.live'] at e; exact Bool.false_ne_true e
        · rw [hS.idx, hc'.up_len] at e; exact hne (Or.inr e)
      obtain ⟨-, i, hiU, hi⟩ := exists_turn hne
      obtain ⟨-, i', -, hi'⟩ := exists_turn hne'
      have hi'' := hi'
      rw [hS.idx] at hi''
      obtain ⟨c1, c2⟩ := hc'.pair hi hi''
      have l1 := (log_len (k := k) (b := b) (U := up u θ s) (h := h) n).2 hne
      have l2 := (log_len (k := k) (b := b') (U := up v' θ s) (h := targetField k m h) n).2 hne'
      rw [atStage_succ] at hs ⊢
      rw [atStage_succ]
      have hst := hS.lnk
      have hlog := hS.log
      have hwd := hS.wrd
      refine step_sim hk hm hU.2.2 h6 hFl hRl (e1.st n) (e2.st n) (e1.launch n) (e2.launch n) hS l1 l2 hne hne' hi hi' c1 c2 ?_ ?_
        (fun hr => (e4 hs0 i hi hr).1) hs0 hs
      · intro a a' w S S' f1 f2 f3 f4 f5 f6
        rcases up_get hi with g1 | ⟨g1, rfl⟩ <;> rcases up_get hi'' with g2 | ⟨g2, rfl⟩
        · obtain ⟨hj, rfl⟩ := hv' _ i' g2
          rw [List.getElem?_eq_getElem hj] at g1
          obtain rfl := Option.some_injective _ g1
          have g3 := t3 ⟨_, hj⟩ (Outward.atStage k b' (up v' θ s) (targetField k m h) n).log a a' w S S'
          rw [hlog, hwd] at g3
          show (if _ then _ else _) ≤ _ ↔ _
          rw [ite_eq_left l2]
          exact g3 hst.pe hst.pk f1 f2 f3 f4 f5 f6
        · have := (List.getElem?_eq_some_iff.1 g1).1; rw [hc'.len] at g2; omega
        · have := (List.getElem?_eq_some_iff.1 g2).1; rw [hc'.len] at this; omega
        · exact ⟨fun e => absurd e (not_le.2 ENNReal.coe_lt_top), fun e => absurd e (not_le.2 ENNReal.coe_lt_top)⟩
      · intro e
        rcases up_get hi with g1 | ⟨g1, rfl⟩ <;> rcases up_get hi'' with g2 | ⟨g2, rfl⟩
        · obtain ⟨hj, rfl⟩ := hv' _ i' g2
          rw [List.getElem?_eq_getElem hj] at g1
          obtain rfl := Option.some_injective _ g1
          show (if _ then cv _ _ e _ else _) = _
          rw [ite_eq_left l2, hlog]
          rfl
        · have := (List.getElem?_eq_some_iff.1 g1).1; rw [hc'.len] at g2; omega
        · have := (List.getElem?_eq_some_iff.1 g2).1; rw [hc'.len] at this; omega
        · exact (ite_eq_left (Or.inl rfl)).symm
    refine ⟨v', _, _, _, hc', meas_nL k hRm K.mL K.mp K.mW n, meas_nP hFm K.mp n, meas_nW k K.mW n, main, ?_⟩
    filter_upwards [main, K.idx] with h e1 e2 j hj hs
    rcases Nat.le_succ_iff.1 hj with h7 | rfl
    · rw [hsame _ j h7]; exact e2 j h7 hs
    · exact ⟨(e1 hs).lnk.live', (e1 hs).idx⟩

end IGBlueprint.Lib.N72_7Fin.Fot.Tu
