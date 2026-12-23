import IGBlueprint.Lib.N72_8FinBktStr

/-!
# Node 72.8, `BackTurn`: the two programs stage by stage

`Kn`, `sim_two`: as `N72_7Fin.Fot.Tu.sim_all`, but the angle `φ` of the link (the reading beyond the target is `k - 4` for `φ`) is not the last angle `θ` of the program.
The induction is the one of `N72_7FinFtuInd`; the strands are matched by `fl_any`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Bkt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu
open IGBlueprint.Lib.N72_7Fin.Fot (up cu)

variable {k φ θ m : ℝ} {s : Side} {b b' : Steps} {u v : BoundaryPlan}

/-! ### The induction -/

/-- What is known at the stage `n`. -/
structure Kn (k φ θ m : ℝ) (s : Side) (b b' : Steps) (u : BoundaryPlan) (n : ℕ) (v : BoundaryPlan) (L : WordLog → WordLog) (p : WordLog → ℝ × ℝ)
    (W : WordLog → Word × ℝ) : Prop where
  cv : Cv u v
  mL : Measurable L
  mp : Measurable p
  mW : Measurable W
  sim : ∀ᵐ h ∂b.law, Safe m (Outward.atStage k b (up u θ s) h n) →
    Sim k φ m L p W (Outward.atStage k b (up u θ s) h n) (Outward.atStage k b' (up v θ s) (targetField k m h) n)
  idx : ∀ᵐ h ∂b.law, ∀ j ≤ n, Safe m (Outward.atStage k b (up u θ s) h j) →
    (Outward.atStage k b' (up v θ s) (targetField k m h) j).state.done = false ∧
      (Outward.atStage k b' (up v θ s) (targetField k m h) j).index = (Outward.atStage k b (up u θ s) h j).index

theorem sim_two (h3 : TestStep) (h4 : ReadStep) (h5 : FlowStep) (h6 : WalkStep) (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (hm : 0 < m)
    (hlaw : b.law.map (targetField k m) = b'.law) (hU : (up u θ s).valid) (ha : b.permits k (up u θ s)) (hθ : ∀ i ∈ u, i.θ < θ + π)
    (hp : ∀ ψ < θ + π, Per k ψ b → Per k ψ b')
    (h0 : ∀ (h : HField) (U V : BoundaryPlan), Lnk k φ m (Outward.atStage k b U h 0).state (Outward.atStage k b' V (targetField k m h) 0).state m 1) (n : ℕ) :
    ∃ v L p W, Kn k φ θ m s b b' u n v L p W := by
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
        Sim k φ m L p W (Outward.atStage k b (up u θ s) h n) (Outward.atStage k b' (up v' θ s) (targetField k m h) n) :=
      K.sim.mono fun h e => by rw [hsame _ n le_rfl]; exact e
    have a5 := fl_any hk hb hb' hm hlaw hU ha hV hper K.mp hsim
    have main : ∀ᵐ h ∂b.law, Safe m (Outward.atStage k b (up u θ s) h (n + 1)) →
        Sim k φ m (nL k R L p W n) (nP F p n) (nW k W n) (Outward.atStage k b (up u θ s) h (n + 1)) (Outward.atStage k b' (up v' θ s) (targetField k m h) (n + 1)) := by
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
        (fun hr => cmp_any hk hS.lnk (e4 hs0 i hi hr)) hs0 hs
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

end IGBlueprint.Lib.N72_8Fin.Bkt
