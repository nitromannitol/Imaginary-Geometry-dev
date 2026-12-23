import IGBlueprint.Lib.N65_1FinStp
import IGBlueprint.Lib.N59_1Fin

/-!
# Node 65.1, `GeoStep`: the first line of the front (`first_stage`, `wlk_ae`)

When a walk is in the open half-plane at a dense set of times before the time `β`, its first stage is a flow stage which lasts until `β`: a stage along the line
gives an interval of real points, and after a flow stage comes a stage along the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Path Geo)
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Wlk Flow At Stg ev exists_tested walk_launchE slit_good clean outward_eq self_turn)

section Stages

variable {k : ℝ} {C : Set Sample} {b : Steps} {s : Side} {r : ℝ} {c : Outward} {g ω : HField} {S A : Curve} {N n : ℕ} {T T' β : ℝ}

theorem at_unique (hA : A.Simple) (hT : T ∈ Icc (0 : ℝ) 1) (hT' : T' ∈ Icc (0 : ℝ) 1) (h : At k s r c A n T) (h' : At k s r c A n T') : T = T' := by
  have h1 : (A.part 0 T).finish = (A.part 0 T').finish := by rw [← show _ = A.part 0 T from h, ← show _ = A.part 0 T' from h']
  rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h1
  exact hA hT hT' h1

theorem at_all (h : Wlk k C b s r c g ω S A N) : ∀ j ≤ N, ∃ T ∈ Icc (0 : ℝ) 1, At k s r c A (N - j) T := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨1, ⟨zero_le_one, le_rfl⟩, h.at_end⟩
  | succ j ih =>
    intro hj
    obtain ⟨T, hT, hA⟩ := ih (by omega)
    have e : N - j = (N - (j + 1)) + 1 := by omega
    rw [e] at hA
    obtain ⟨T₀, h0, h1⟩ := h.stage (h.live _ (by omega)) hT.1 hT.2 hA
    exact ⟨T₀, ⟨h0.1, h0.2.le.trans hT.2⟩, h1.1⟩

/-- **The first stage is a flow stage** and it lasts until the time `β`. -/
theorem first_stage (h : Wlk k C b s r c g ω S A N) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ β → ∃ t ∈ Ioo x y, A.run t ∈ half) : ∃ T₁, β ≤ T₁ ∧ ∃ f θ q κ,
      q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k [ev s] c 0).state.past.trace ∧
      Flow k C b (ev s) r g S A 0 T₁ (c.state.chart ∘ (runOf k [ev s] c 0).state.chart) q (runOf k [ev s] c 0).state.w
        (runOf k [ev s] c 0).state.last f θ ((runOf k [ev s] c 0).state.strand k s.θ) κ ∧
      coordField hWin f θ (chi k) g = shift (runOf k [ev s] c 0).state.h (s.θ * chi k) := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with e | e
    · have h1 := h.at_end
      rw [e] at h1
      exact absurd (h.at_zero le_rfl zero_le_one h1) one_ne_zero
    · exact e
  have hreal : ∀ {x y : ℝ}, x < y → 0 ≤ x → x < β → (∀ t ∈ Ioo x y, t < 1 → ∃ v, A.run t = realPt v) → False := fun {x y} hxy h0 hx hr => by
    obtain ⟨t, ht, hh⟩ := hd x (min y β) h0 (lt_min hxy hx) (min_le_right _ _)
    obtain ⟨v, hv⟩ := hr t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ((ht.2.trans_le (min_le_right _ _)).trans hβ.2)
    exact N59_1Fin.real_not_half v (hv ▸ hh)
  obtain ⟨T₁, hT₁, hA₁⟩ := at_all h (N - 1) (by omega)
  rw [show N - (N - 1) = 0 + 1 by omega] at hA₁
  obtain ⟨T, hT, hA₀, hl, hS⟩ := h.stage (h.live 0 hN) hT₁.1 hT₁.2 hA₁
  obtain rfl := h.at_zero (hT.2.le.trans hT₁.2) hT.1 hA₀
  rcases hS with ⟨hr, f', θ', q', κ, -, hF, -⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
  swap
  · refine (hreal hT.2 le_rfl hβ.1 fun t ht ht1 => ?_).elim
    obtain ⟨v, hv, -⟩ := hL.real ⟨ht.1, ht.2.le⟩ ht1
    exact ⟨v, hv⟩
  refine ⟨T₁, le_of_not_gt fun hlt => ?_, ?_⟩
  · have hN2 : 1 < N := by
      by_contra hc
      have e : N = 0 + 1 := by omega
      have h1 := h.at_end
      rw [e] at h1
      have h2 := at_unique h.simple hT₁ ⟨zero_le_one, le_rfl⟩ hA₁ h1
      linarith [hβ.2]
    obtain ⟨T₂, hT₂, hA₂⟩ := at_all h (N - 2) (by omega)
    rw [show N - (N - 2) = 1 + 1 by omega] at hA₂
    obtain ⟨T', hT', hA₁', -, hS⟩ := h.stage (h.live 1 hN2) hT₂.1 hT₂.2 hA₂
    obtain rfl := at_unique h.simple ⟨hT'.1, hT'.2.le.trans hT₂.2⟩ hT₁ hA₁' hA₁
    rcases hS with ⟨hr', -⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
    · exact h.next_line hl hr hr'
    · refine hreal hT'.2 hT'.1 hlt fun t ht ht1 => ?_
      obtain ⟨v, hv, -⟩ := hL.real ⟨ht.1, ht.2.le⟩ ht1
      exact ⟨v, hv⟩
  · obtain ⟨f, θ, q, hq, hpos, hfld⟩ := h.pos hl hA₀
    exact ⟨f, θ, q, κ, hq, ⟨h.hk, hpos, hF.ok, by rw [hfld]; exact h.test 0 hl hr, hF.clk, h.simple⟩, hfld⟩

end Stages

/-- **The front of a candidate is a walk after its stem.** -/
theorem wlk_ae {K : ℝ} (hK : 4 < K) {C : Set Sample} (hC : Carrier (dual K) C) {w : Word} (hw : w.branching K) {c : Candidate} (hc : c.valid K w) (s : Side) :
    ∀ᵐ g ∂w.field K, c.available K w g → ∃ N, Wlk (dual K) C (clean (w.outerSteps K)) s (N47_2Fin.Pie.root c) (c.slit K w g)
      (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) (centeredOut (dual K) g) (c.stem K w g) (c.front K w g s) N := by
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  filter_upwards [walk_launchE hK hw hc s hE hf, slit_good hK hw hc, N47_2Fin.slit_ae hK hw hc (N47_2Fin.slit_state hK hw hc),
    N47_2Fin.slit_ae hK hw hc (N47_2Fin.slit_path hK hw hc s)] with g h1 h2 h3 h4 ha
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h3 ha
  have hP : Path (dual K) ((c.slit K w g).stepMean (dual K)) [ev s] (c.slit K w g).state.h := h4 hl
  obtain ⟨hSt, hview⟩ := h2
  have hfit : N42_1Fin.Fit (dual K) (N59_1Fin.own K w c) [ev s] (c.slit K w g).state.chart (c.slit K w g).state.past (c.slit K w g).state.w
      (c.slit K w g).state.last := N47_2Fin.fit_mono (hSt.live hl).1 fun i hi => by
    rw [List.mem_singleton.1 hi]; exact List.mem_append_right _ (N47_2Fin.side_mem s)
  set a := c.slit K w g with ha'
  set r := N47_2Fin.Pie.root c with hr
  set N := Outward.count (dual K) (a.stepMean (dual K)) [ev s] a.state.h with hN
  have hwalk : c.walks K w g s = (runOf (dual K) [ev s] a N).state.past := rfl
  have hlive : ∀ n < N, (runOf (dual K) [ev s] a n).state.done = false := fun n hn => by
    have h5 : ¬ (runOf (dual K) [ev s] a n).ended [ev s] := Nat.notMem_of_lt_sInf hn
    by_contra h6
    exact h5 (Or.inl (by simpa using h6))
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  change (runOf (dual K) [ev s] a N).state.past.finish = _ at a2
  change (runOf (dual K) [ev s] a N).state.past.trace ⊆ _ at a3
  change (runOf (dual K) [ev s] a N).state.past.Simple at a4
  have hcont : ContinuousOn (translate (r : ℂ) ∘ a.state.chart) (closure half) := (N5_2.continuous_translate _).comp_continuousOn hfit.geo.cont
  have hinj : InjOn (translate (r : ℂ) ∘ a.state.chart) (runOf (dual K) [ev s] a N).state.past.trace :=
    (N5_2L.translate_injective _).comp_injOn (hfit.geo.inj_seen.mono (Geo.seen_of a3 fun σ x hx hm =>
      (N47_3Fin.run_offV hk (self_turn (ev s)) hfit hP N).1 x (N7_2Fin.ray_ne hx) hm))
  have hfront : c.front K w g s = (runOf (dual K) [ev s] a N).state.past.map (translate (r : ℂ) ∘ a.state.chart) := by
    show (c.walks K w g s).map (c.outward ∘ a.state.chart) = _
    rw [outward_eq hc.1 hc.2.1, hwalk]
  exact ⟨N,
    { hk := hk
      fit := hfit
      path := hP
      view := hview
      test := fun n hn hr => hT _ _ _ (h1 ha n (ev s) (Wlk.step n hn).2 hr)
      shft := rfl
      stem := by
        show a.state.past.map c.outward = _
        rw [outward_eq hc.1 hc.2.1]
      simple := by rw [hfront]; exact N61_4Fin.map_simple a3 hcont hinj a4
      finish := by
        rw [hfront, (N7_3Fin.map_facts a3 hcont).2.1, a2]
        show translate (r : ℂ) (a.state.chart pole) = pole
        rw [hfit.geo.inf]; rfl
      last := hfront.symm
      live := hlive }⟩

end IGBlueprint.Lib.N65_1Fin
