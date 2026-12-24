import IGBlueprint.Lib.N47_3FinTrk

/-!
# Node 69.3: the runs from a root on the boundary, the side ahead

The lemmas of 47.3 on the last letter of a plan assume that the root is an interior point. The programs of a copy start at the boundary point `0`.
`Rooted c`: the past of `c` does not end at a real point other than `0`; this is enough (`free`, `flow_start`, `track`; the proofs are those of
`N47_3FinFre` and `N47_3FinTrk` with this weaker assumption).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Tip seen Cut LandsAt LineAt AccAt Near Restart Flow Along arc_open real_not_half line_not_acc record_free free_comp)

/-- The past does not end at a real point other than `0`. -/
def Rooted (c : Outward) : Prop := ∀ σ : Side, ∀ y ∈ σ.ray, c.state.past.finish ≠ realPt y

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {m n N : ℕ} {i : BoundaryTurn}
  {q : Curve} {f : ℂ → ℂ} {θ : ℂ → ℝ} {τ τ' : ℝ}

/-- **At a real tip the side ahead is free.** -/
theorem free (h : Prg k C b r v c ω) (h0 : Rooted c) : ∀ n, (runOf k v c n).state.done = false →
    ∀ q f θ, At k b r v c ω n q f θ → Ahd (cha k v c n) q.trace := by
  intro n
  induction n with
  | zero =>
    intro _ q f θ _ σ y hy he
    exfalso
    have h1 : cha k v c 0 (pt 0) = c.state.past.finish := by
      show c.state.chart (pt ((0 : ℂ) + ((0 : ℝ) : ℂ))) = _
      rw [Complex.ofReal_zero, add_zero, h.fit.geo.tip]
    rw [h1] at he
    exact h0 σ y hy he
  | succ n ih =>
    intro hd q' f' θ' ha'
    by_cases he : (runOf k v c n).ended v
    · have e : runOf k v c (n + 1) = runOf k v c n := by rw [Run.succ_eq, step_ended he]
      rw [e] at hd
      have hc : cha k v c (n + 1) = cha k v c n := by show c.state.chart ∘ _ = _; rw [e]
      rw [hc]
      exact ih hd q' f' θ' ⟨by rw [ha'.trace, e], by have := ha'.fit; rwa [e] at this, by have := ha'.view; rwa [e] at this⟩
    obtain ⟨hdn, j, hj, hidx⟩ := exists_turn he
    obtain ⟨q, f, θ, ha⟩ := h.exists_at hdn
    have hfit := ((h.st n).live hdn).1
    have hq' := ha'.trace
    have ihn := ih hdn q f θ ha
    set x := runOf k v c n with hx
    by_cases hr : x.state.runs k j.θ
    · have hok := (h.launch n j hidx hr).ok
      have hs : runOf k v c (n + 1) = x.flow k j := by rw [Run.succ_eq, ← hx, step_flow he hidx hr]
      rcases lt_or_eq_of_le (le_top : ftime x k j ≤ ⊤) with ht | ht
      swap
      · rw [hs, flow_top ht] at hd; exact Bool.noConfusion hd
      have ht' : ((ftime x k j).toNNReal : ℝ≥0∞) ≤ (x.state.strand k j.θ).life := by
        rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
      set s := (ftime x k j).toNNReal with hsd
      set X := x.state.strand k j.θ with hXd
      have hc : cha k v c (n + 1) = cha k v c n ∘ X.zipChart s := by
        show c.state.chart ∘ _ = _
        rw [hs, flow_fin ht]; rfl
      have htr : (runOf k v c (n + 1)).state.past.trace = x.state.past.trace ∪ x.state.chart '' (X.segment s).trace := by
        rw [hs, flow_fin ht]
        exact (flow_fit h.hk h.ang hfit hj hok ht').2
      have hQ := h.trace_succ ha hq' htr
      have hexp : ∀ e : Side, ∀ x ∈ e.ray, realPt x ∈ (X.segment s).trace → cha k v c n (realPt x) ∉ q.trace := fun e x hx hm => by
        obtain ⟨t, ht, h1⟩ := segment_pt hok.reg s hm
        exact ha.fit.exp_strand h.hk.1 hj hok ((ENNReal.coe_le_coe.2 ht).trans ht') hx (OnePoint.coe_injective h1).symm
      by_cases hs0 : s = 0
      · -- nothing has moved
        have hz : ∀ p ∈ closure half, cha k v c (n + 1) p = cha k v c n p := fun p hp => by
          rw [hc, hs0]; exact congrArg (cha k v c n) (zipChart_zero hok.reg hp)
        intro σ y hy hey x' hx'
        rw [show pt 0 = realPt 0 from rfl, hz _ (N6_4Fin.realPt_mem 0)] at hey
        rw [hz _ (N6_4Fin.realPt_mem x')]
        have h1 := ihn σ y hy hey x' hx'
        rw [hQ]
        rintro (h2 | ⟨p, hp, h2⟩)
        · exact h1 h2
        · obtain ⟨t, ht, rfl⟩ := segment_pt hok.reg s hp
          rw [hs0] at ht
          rw [le_antisymm ht bot_le, hok.reg.gen.1.1] at h2
          exact h1 (h2 ▸ ha.tip_mem)
      · have hs0' : 0 < s := pos_iff_ne_zero.2 hs0
        have hg := hok.reg.geo hs0' ht'
        have htip : X.zipChart s (pt 0) = pt (X.η s) := by rw [hg.tip, N40_1Fin.seg_finish hok.reg]
        rw [hc]
        have hreal : ∀ e : Side, ∀ x ∈ e.ray, X.zipChart s (pt 0) = realPt x → X.η s = (x : ℂ) := fun e x _ h1 =>
          OnePoint.coe_injective (htip.symm.trans h1)
        refine Ahd.comp ha.fit.geo hg hQ hexp (fun e x hx h1 x' hx' => record_free hok.reg hs0' ht' hx (hreal e x hx h1) x' hx') ?_
        rcases (N62_8Fin.reg_im hok.reg ht').lt_or_eq with h1 | h1
        · exact Or.inl (htip ▸ ⟨_, h1, rfl⟩)
        · have h2 := N59_1Fin.real_of h1.symm
          have h3 : (X.η s).re ≠ 0 := fun e => by
            rw [e, Complex.ofReal_zero, ← hok.reg.gen.1.1] at h2
            exact hs0 (hok.reg.inj ht' (by simp) h2)
          obtain ⟨e, he⟩ := N19_2.exists_side h3
          exact Or.inr ⟨e, _, he, by rw [htip, h2]; rfl⟩
    · have hn : ¬ (x.state.turn k j.θ).ready := fun h => hr ⟨hdn, h⟩
      have hcum := wside_dead (turnW_ordered hfit.ord _) hn
      have hs : runOf k v c (n + 1) = x.goAlong k j := by rw [Run.succ_eq, ← hx, step_walk he hidx hr]
      rcases lt_or_eq_of_le (le_top : wtime x k j ≤ ⊤) with ht | ht
      swap
      · rw [hs, walk_top ht] at hd; exact Bool.noConfusion hd
      have hc : cha k v c (n + 1) = cha k v c n ∘ translate (wend x k j : ℂ) := by
        show c.state.chart ∘ _ = _
        rw [hs, walk_fin ht]; rfl
      have htr : (runOf k v c (n + 1)).state.past.trace = x.state.past.trace ∪ x.state.chart '' (linePiece 0 (wend x k j)).trace := by
        rw [hs, walk_fin ht]
        exact (walk_fit h.hk h.ang hfit hj hcum wend_nonneg fun x hx hx' => wend_free hx hx').2
      have hQ := h.trace_succ ha hq' htr
      have hl : (linePiece 0 (wend x k j)).trace = realPt '' uIcc 0 (wend x k j) := N62_7Fin.Slit.line_trace ..
      have hexp : ∀ e : Side, ∀ x' ∈ e.ray, realPt x' ∈ (linePiece 0 (wend x k j)).trace → cha k v c n (realPt x') ∉ q.trace := fun e x' hx' hm => by
        rw [hl] at hm
        obtain ⟨z, hz, h1⟩ := hm
        obtain rfl := N7_3Fin.realPt_inj h1
        obtain ⟨h2, h3⟩ := seg_side (s := wside x k j) wend_nonneg hz
        have h4 : z ∈ (wside x k j).ray := lt_of_le_of_ne h2 fun h => ray_ne hx' ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _))
        exact ha.fit.exp_walk h.hk.1 hj hcum h4 fun y hy hy' => h3.trans (wend_free hy hy')
      by_cases hw0 : wend x k j = 0
      · have hz : cha k v c (n + 1) = cha k v c n := by
          rw [hc, hw0, N42_1Fin.translate_zero, Function.comp_id]
        rw [hz]
        intro σ y hy hey x' hx'
        have h1 := ihn σ y hy hey x' hx'
        rw [hQ, hl, hw0, uIcc_self, image_singleton]
        rintro (h2 | ⟨p, hp, h2⟩)
        · exact h1 h2
        · rw [mem_singleton_iff.1 hp] at h2
          exact h1 (h2 ▸ ha.tip_mem)
      · have hw : wend x k j ∈ (wside x k j).ray := lt_of_le_of_ne wend_nonneg fun h =>
          hw0 ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _))
        have htip : translate (wend x k j : ℂ) (pt 0) = realPt (wend x k j) := by
          show pt (0 + _) = _; rw [zero_add]; rfl
        rw [hc]
        refine Ahd.comp ha.fit.geo (geo_translate wend_nonneg) hQ hexp (fun e x₁ hx₁ h1 x' hx' hm => ?_) (Or.inr ⟨_, _, hw, htip⟩)
        have h2 : wend x k j = x₁ := N7_3Fin.realPt_inj (htip.symm.trans h1)
        rw [N59_1Fin.translate_real, hl] at hm
        obtain ⟨z, hz, h3⟩ := hm
        have h4 := N7_3Fin.realPt_inj h3
        rw [← h2] at hx₁
        obtain ⟨h5, h6⟩ := seg_side (s := e) (le_of_lt hx₁) hz
        have h7 : 0 < e.sign * x' := hx'
        rw [h4, mul_add] at h6
        linarith

/-- The start of a flow stage at a real point. -/
theorem flow_start (H : Run k C b r v c ω N m i) (h0 : Rooted c) (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m)
    (hr : (runOf k v c n).state.runs k i.θ) (ha : At k b r v c ω n q f θ) (h1 : Time k r v c N n τ) (h2 : Time k r v c N (n + 1) τ')
    {y : ℝ} (hy : (way k r v c N).run τ = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) :
    Near b k i.θ σ y (fun v => -2 < v) ∧ Restart C k b (shift ω (i.θ * chi k)) r (stem r c) (way k r v c N) σ τ y τ' := by
  obtain ⟨κ, hF, hm⟩ := H.flow_stage hd hidx hr ha h1 h2
  have hT : Tip r σ (seen (stem r c) (way k r v c N) τ) y f θ := by
    refine hF.pos.tip hy hσ (free H.prg h0 n hd q f θ ha σ (y - r) hσ ?_)
    have h3 := hF.pos.run
    rw [hy] at h3
    exact N59_1Fin.pt_sub_eq (r := r) (z := (y : ℂ)) h3 |>.trans (by rw [← Complex.ofReal_sub]; rfl)
  refine ⟨hF.pos.near H.prg.hk.1 hT ((ready_iff.1 hr.2).2 σ), ?_⟩
  exact N59_1Fin.restart_self hF.pos hF.test (N59_1Fin.inj_path H.prg.hk hF.pos hF.ok) hm hT

/-- **The path of a plan after the start of its last letter.** -/
theorem track (H : Run k C b r v c ω N m i) (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (hT : Rooted c)
    {n₀ : ℕ} {σ₀ : ℝ} (hidx : (runOf k v c n₀).index = m) (h0 : Time k r v c N n₀ σ₀) (hN : n₀ ≤ N) (hσ₀ : σ₀ < 1) :
    TrackOn C k i.θ b (shift ω (i.θ * chi k)) r (stem r c) (way k r v c N) σ₀ where
  time := ⟨h0.mem.1, hσ₀⟩
  simple := H.simple
  finish := H.finish
  sub := H.prg.way_sub N
  off _ ht := H.off ht
  root _ ht := H.root ht
  land t ht y hy σ hσ a ha hup := by
    obtain ⟨n, τ, τ', hS, htI⟩ := (H.cover hidx h0 hN ⟨ht.1.le, ht.2⟩).2 ht.1
    obtain ⟨h1, hd, h2, h3, h4⟩ := id hS
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    have hlow : τ ≤ a := by
      by_contra hc
      push Not at hc
      exact (H.prev hidx h0 hS (ha.1.trans_lt hc) (htI.1.trans ht.2)).1 (hup τ ⟨hc, htI.1⟩)
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · obtain ⟨κ, hF, -⟩ := H.flow_stage hd h2 hr hAt h3 h4
      exact flow_land hF htI ht.2 hy hσ hlow ha.2 hup
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      obtain ⟨u, hu⟩ := exists_between ha.2
      obtain ⟨y', h5, -⟩ := hL.real (u := u) ⟨hlow.trans_lt hu.1, hu.2.le.trans htI.2⟩ (hu.2.trans ht.2)
      exact absurd (hup u hu) (h5 ▸ real_not_half y')
  arr t ht y hy := by
    obtain ⟨n, τ, τ', ⟨h1, hd, h2, h3, h4⟩, htI⟩ := (H.cover hidx h0 hN ⟨ht.1.le, ht.2⟩).2 ht.1
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · obtain ⟨κ, hF, -⟩ := H.flow_stage hd h2 hr hAt h3 h4
      exact (hF.arr htI ht.2).imp id Or.inr
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      exact Or.inr (Or.inl (hL.lineAt htI ht.2 hy))
  go t ht y hy σ hσ := by
    obtain ⟨n, τ, τ', hS, htI⟩ := (H.cover hidx h0 hN ⟨ht.1.le, ht.2⟩).1
    obtain ⟨h1, hd, h2, h3, h4⟩ := id hS
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · right
      rcases htI.1.eq_or_lt with e | e
      · subst e
        have hline := (H.prev hidx h0 hS ht.1 ht.2).2 hr y hy
        obtain ⟨h5, h6⟩ := flow_start H hT hd h2 hr hAt h3 h4 hy hσ
        exact ⟨h5, τ', ⟨htI.2, h4.mem.2⟩, fun _ => h6, fun hacc => absurd hacc (line_not_acc H.simple ht.2.le hline)⟩
      · obtain ⟨κ, hF, -⟩ := H.flow_stage hd h2 hr hAt h3 h4
        exact hF.go hb hbv ⟨e, htI.2⟩ hy hσ
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      exact Or.inl (hL.go htI hy hσ)
  start y hy σ hσ := by
    obtain ⟨n, τ, τ', hS, htI⟩ := (H.cover hidx h0 hN ⟨le_rfl, hσ₀⟩).1
    obtain ⟨h1, hd, h2, h3, h4⟩ := id hS
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    have e : τ = σ₀ := le_antisymm htI.1 (h0.le H.prg H.simple h3 h1)
    subst e
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · obtain ⟨h5, h6⟩ := flow_start H hT hd h2 hr hAt h3 h4 hy hσ
      exact Or.inr ⟨h5, τ', ⟨htI.2, h4.mem.2⟩, h6⟩
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      exact Or.inl (hL.go htI hy hσ)

end IGBlueprint.Lib.N69_3Fin
