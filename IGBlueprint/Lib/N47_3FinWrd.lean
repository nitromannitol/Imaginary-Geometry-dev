import IGBlueprint.Lib.N47_3FinTrn
import IGBlueprint.Lib.N47_3FinAcs
import IGBlueprint.Lib.N77_3FinFirstCut

/-!
# Node 47.3, `ContStep`: the word at an interior tip

`Prg.tip_word`: at an interior tip the weights at the origin only depend on the angle of the last letter which moved the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)

local notation "𝕀" => unitInterval

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {m n N : ℕ} {i : BoundaryTurn}
  {q : Curve} {f : ℂ → ℂ} {θ : ℂ → ℝ} {τ τ' : ℝ}

theorem turn_cum (k : ℝ) (w : Word) (δ : ℝ) (σ : Side) : (turnW k w δ).cum σ 0 = σ.sign * (δ * chi k / lam k) + w.cum σ 0 := by
  have key : ∀ (l : Marks) (e : ℝ), (∑ j : Fin ((0, e) :: l).length, if |(((0, e) :: l).get j).1| ≤ 0 then (((0, e) :: l).get j).2 else 0) =
      e + ∑ j : Fin l.length, if |(l.get j).1| ≤ 0 then (l.get j).2 else 0 := fun l e => by
    refine (Fin.sum_univ_succ (n := l.length) _).trans ?_
    simp
  cases σ
  · refine (key w.left _).trans ?_
    show _ = -1 * _ + _
    rw [neg_one_mul]; rfl
  · refine (key w.right _).trans ?_
    show _ = 1 * _ + _
    rw [one_mul]; rfl

/-- The word at an interior tip of a strand. -/
theorem reword_tip {w : Word} {a : Stage} (h : Reg w a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hH : a.η t ∈ H) (σ : Side) :
    (a.reword w t).cum σ 0 = 0 := by
  obtain ⟨b, hb, -, hbη, -, -, hbr⟩ := h.exists_fine ht0 ht
  rw [← hbη t le_rfl] at hH
  rw [← hbr]
  exact N77_3Fin.Sup.tip_cum hb hH σ

/-- **The word at an interior tip.** -/
theorem Prg.tip_word (h : Prg k C b r v c ω) (hs : (way k r v c N).Simple) : ∀ n ≤ N, (runOf k v c n).state.done = false →
    cha k v c n (pt 0) ∈ half → ∀ τ, Time k r v c N n τ → 0 < τ → ∃ m < n, ∃ (i₀ : BoundaryTurn) (s : ℝ), v[(runOf k v c m).index]? = some i₀ ∧
      (runOf k v c m).state.done = false ∧ Time k r v c N m s ∧ s < τ ∧ Time k r v c N (m + 1) τ ∧
      ∀ (σ : Side) (α : ℝ), (turnW k (runOf k v c n).state.w (α - (runOf k v c n).state.last)).cum σ 0 = σ.sign * ((α - i₀.θ) * chi k / lam k) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ τ hτ h0
    exact absurd (hτ.first h hs) h0.ne'
  | succ n ih =>
    intro hnN hd hi τ hτ h0
    have hnN' := Nat.le_of_succ_le hnN
    -- a stage which moves nothing
    have still : ∀ p, (runOf k v c n).state.done = false → (runOf k v c (n + 1)).state.past.finish = (runOf k v c n).state.past.finish →
        cha k v c n (pt 0) = p → p ∈ half →
        ∃ m < n + 1, ∃ (i₀ : BoundaryTurn) (s : ℝ), v[(runOf k v c m).index]? = some i₀ ∧
          (runOf k v c m).state.done = false ∧ Time k r v c N m s ∧ s < τ ∧ Time k r v c N (m + 1) τ ∧
          ∀ (σ : Side) (α : ℝ), (turnW k (runOf k v c n).state.w (α - (runOf k v c n).state.last)).cum σ 0 = σ.sign * ((α - i₀.θ) * chi k / lam k) := by
      intro p hdn hp hp1 hp2
      obtain ⟨σ, hσ⟩ := h.exists_time (r := r) hnN'
      have e : σ = τ := hs hσ.mem hτ.mem (by rw [hσ.run h, hτ.run h, hp])
      subst e
      obtain ⟨m, hm, i₀, s, h1⟩ := ih hnN' hdn (hp1 ▸ hp2) _ hσ h0
      exact ⟨m, hm.trans (Nat.lt_succ_self n), i₀, s, h1⟩
    by_cases he : (runOf k v c n).ended v
    · have e : runOf k v c (n + 1) = runOf k v c n := by rw [Run.succ_eq, step_ended he]
      rw [e] at hd ⊢
      have hc : cha k v c (n + 1) = cha k v c n := by show c.state.chart ∘ _ = _; rw [e]
      exact still _ hd (by rw [e]) (by rw [← hc]) hi
    obtain ⟨hdn, j, hj, hidx⟩ := exists_turn he
    obtain ⟨q, f, θ, ha⟩ := h.exists_at hdn
    have hfit := ((h.st n).live hdn).1
    have hfit' := ((h.st (n + 1)).live hd).1
    have tip : ∀ p, (runOf k v c (n + 1)).state.chart (pt 0) = (runOf k v c n).state.chart p →
        cha k v c n p ∈ half ∧ (p = pt 0 → (runOf k v c (n + 1)).state.past.finish = (runOf k v c n).state.past.finish) := fun p hp => by
      refine ⟨?_, fun e => ?_⟩
      · have := hi
        unfold cha at this ⊢
        rwa [Function.comp_apply, hp] at this
      · rw [← hfit'.geo.tip, hp, e, hfit.geo.tip]
    set x := runOf k v c n with hx
    by_cases hr : x.state.runs k j.θ
    · have hok := (h.launch n j hidx hr).ok
      have hs' : runOf k v c (n + 1) = x.flow k j := by rw [Run.succ_eq, ← hx, step_flow he hidx hr]
      rcases lt_or_eq_of_le (le_top : ftime x k j ≤ ⊤) with ht | ht
      swap
      · rw [hs', flow_top ht] at hd; exact Bool.noConfusion hd
      have ht' : ((ftime x k j).toNNReal : ℝ≥0∞) ≤ (x.state.strand k j.θ).life := by
        rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
      set s := (ftime x k j).toNNReal with hsd
      set X := x.state.strand k j.θ with hXd
      have hch : (runOf k v c (n + 1)).state.chart = x.state.chart ∘ X.zipChart s := by rw [hs', flow_fin ht]
      have hw : (runOf k v c (n + 1)).state.w = X.reword (x.state.turn k j.θ) s := by rw [hs', flow_fin ht]
      have hl : (runOf k v c (n + 1)).state.last = j.θ := by rw [hs', flow_fin ht]
      by_cases hs0 : s = 0
      · -- nothing has moved
        have hz : X.zipChart s (pt 0) = pt 0 := by rw [hs0]; exact zipChart_zero hok.reg (N6_4Fin.realPt_mem 0)
        obtain ⟨h1, h2⟩ := tip (pt 0) (by rw [hch, Function.comp_apply, hz])
        obtain ⟨m, hm, i₀, s', h3, h4, h5, h6, h7, h8⟩ := still _ hdn (h2 rfl) rfl h1
        refine ⟨m, hm, i₀, s', h3, h4, h5, h6, h7, fun σ α => ?_⟩
        have h9 := h8 σ α
        rw [turn_cum] at h9 ⊢
        rw [hw, hl, hs0, reword_zero hok.reg hok.pos, turn_eq, turn_cum, ← h9]
        ring
      · have hs0' : 0 < s := pos_iff_ne_zero.2 hs0
        have hg := hok.reg.geo hs0' ht'
        have htip : X.zipChart s (pt 0) = pt (X.η s) := by rw [hg.tip, N40_1Fin.seg_finish hok.reg]
        obtain ⟨h1, -⟩ := tip (pt (X.η s)) (by rw [hch, Function.comp_apply, htip])
        -- the tip of the strand
        have hne : X.η s ≠ 0 := fun e => hs0 (hok.reg.inj ht' (by simp) (e.trans hok.reg.gen.1.1.symm))
        have hH : X.η s ∈ H := by
          rcases (N62_8Fin.reg_im hok.reg ht').lt_or_eq with h2 | h2
          · exact h2
          · exfalso
            have h3 := N59_1Fin.real_of h2.symm
            have h4 : (X.η s).re ≠ 0 := fun e => hne (by rw [h3, e, Complex.ofReal_zero])
            obtain ⟨e, he⟩ := N19_2.exists_side h4
            have h5 := ha.fit.exp_strand h.hk.1 hj hok ht' he h3
            rw [h3] at h1
            exact N47_2Fin.Pie.real_off ha.fit.geo he h5 h1
        obtain ⟨σ, hσ⟩ := h.exists_time (r := r) hnN'
        refine ⟨n, Nat.lt_succ_self n, j, σ, hidx, hdn, hσ, ?_, hτ, fun e α => ?_⟩
        · refine lt_of_le_of_ne (hσ.le h hs hτ (Nat.le_succ n)) fun e => ?_
          have h2 := hσ.run h
          rw [e, hτ.run h, ← hfit'.geo.tip, hch, Function.comp_apply, htip] at h2
          have h3 : cha k v c n (pt (X.η s)) ∈ q.trace := by
            rw [ha.trace]
            exact Or.inr ⟨_, N7_3Fin.finish_mem _, (N47_2Fin.Pie.tr_inj r h2).symm⟩
          have h4 := N47_2Fin.seen_tip ha.fit.geo (Or.inl ⟨_, hH, rfl⟩) h3
          exact hne (OnePoint.coe_injective h4)
        · rw [hw, hl, turn_cum, reword_tip hok.reg hs0' ht' hH, add_zero]
    · exfalso
      have hn : ¬ (x.state.turn k j.θ).ready := fun h => hr ⟨hdn, h⟩
      have hcum := wside_dead (turnW_ordered hfit.ord _) hn
      have hs' : runOf k v c (n + 1) = x.goAlong k j := by rw [Run.succ_eq, ← hx, step_walk he hidx hr]
      rcases lt_or_eq_of_le (le_top : wtime x k j ≤ ⊤) with ht | ht
      swap
      · rw [hs', walk_top ht] at hd; exact Bool.noConfusion hd
      have htip : translate (wend x k j : ℂ) (pt 0) = realPt (wend x k j) := by
        show pt (0 + _) = _; rw [zero_add]; rfl
      have hch : (runOf k v c (n + 1)).state.chart = x.state.chart ∘ translate (wend x k j : ℂ) := by rw [hs', walk_fin ht]
      obtain ⟨h1, -⟩ := tip (realPt (wend x k j)) (by rw [hch, Function.comp_apply, htip])
      by_cases hw0 : wend x k j = 0
      · rw [hw0] at h1
        exact hn (ready_of c h.hk ha.fit (ha.fit.geo.tip ▸ h1) hj)
      · have hw : wend x k j ∈ (wside x k j).ray := lt_of_le_of_ne wend_nonneg fun h =>
          hw0 ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _))
        exact N47_2Fin.Pie.real_off ha.fit.geo hw (ha.fit.exp_walk h.hk.1 hj hcum hw fun y hy hy' => wend_free hy hy') h1

end IGBlueprint.Lib.N47_3Fin
