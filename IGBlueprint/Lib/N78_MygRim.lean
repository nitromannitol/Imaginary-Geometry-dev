import IGBlueprint.Lib.N78_MueCut
import IGBlueprint.Lib.N78_MubCel

/-!
# Node 78.1, `BankStep` and `EdgeStep`: a record near a point of an edge

`free`: near a point off all lifts of both paths there is no point of a lift. `Rim`: a record of which one region contains a half ball at a point of an edge.
`rim_arc`, `rim_lim`: the chart runs along the edge there, and its inverse is continuous up to the edge. `inner_lim`: the limit of the mean in the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Myg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec chart_pt)
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb exists_pt closure_pt)
open IGBlueprint.Lib.N79_1Rul (chart_cont chart_inj chart_image chart_strip wall_cont)
open IGBlueprint.Lib.N78_Mua (real_mem boundary_cases)

variable {p : PairParameters} {I : AnnularCut} {X : DirectedPair} {A B : Curve} {second : Bool} {D : Chamber} {v : Word} {c : ℝ} {τ : ℂ → ℝ}

theorem deck_sub (n : ℤ) (w z : ℂ) : dist (deck n w) (deck n z) = dist w z := by simp only [deck, dist_add_right]

theorem deck_re (n : ℤ) (w : ℂ) : (deck n w).re = w.re := by simp [deck]

theorem deck_im (n : ℤ) (w : ℂ) : (deck n w).im = w.im + fullTurn * n := by simp [deck]

theorem deck_undo (n : ℤ) (w : ℂ) : deck n (deck (-n) w) = w := by simp only [deck]; push_cast; ring

/-- Off one path. -/
theorem free_one {e M Y : ℝ} (P : Arm A e M Y) {w₀ : ℂ} (h : ∀ n : ℤ, pt (deck n w₀) ∉ A.trace) : ∀ᶠ w in 𝓝 w₀, ∀ n : ℤ, pt (deck n w) ∉ A.trace := by
  have hc : IsClosed A.trace := N9_8.isClosed_trace A
  have hcv : ContinuousOn value A.trace := fun x hx => by
    obtain ⟨z, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
    exact (N74_1Full.continuousAt_value' z).continuousWithinAt
  obtain ⟨C, hC⟩ := (hc.isCompact.image_of_continuousOn hcv).isBounded.exists_norm_le
  have hb : ∀ z : ℂ, pt z ∈ A.trace → |z.im| ≤ C := fun z hz => (Complex.abs_im_le_norm z).trans (hC z ⟨_, hz, rfl⟩)
  have h0 : 0 < fullTurn := N78_Mhd.turn_pos
  obtain ⟨m, hm⟩ := exists_nat_gt ((C + |w₀.im| + 1) / fullTurn)
  rw [div_lt_iff₀ h0] at hm
  have h1 : ∀ᶠ w in 𝓝 w₀, ∀ n ∈ (Finset.Icc (-(m : ℤ)) m), pt (deck n w) ∉ A.trace := by
    refine (Finset.eventually_all _).2 fun n _ => ?_
    have hd : Continuous fun w : ℂ => pt (deck n w) := OnePoint.continuous_coe.comp (by unfold deck; fun_prop)
    exact hd.continuousAt.eventually (hc.isOpen_compl.mem_nhds (h n))
  filter_upwards [h1, ball_mem_nhds w₀ one_pos] with w h2 h3 n h4
  refine h2 n ?_ h4
  have h5 := hb _ h4
  rw [deck_im] at h5
  have h6 : |w.im - w₀.im| < 1 := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt (by rwa [mem_ball, dist_eq_norm] at h3)
  obtain ⟨a1, a2⟩ := abs_le.1 h5
  obtain ⟨a3, a4⟩ := abs_lt.1 h6
  obtain ⟨a5, a6⟩ := abs_le.1 (le_refl |w₀.im|)
  have h7 : (n : ℝ) < m := by nlinarith
  have h8 : -(m : ℝ) < n := by nlinarith
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast h8.le, by exact_mod_cast h7.le⟩

/-- **Near a point off all lifts of both paths** there is no point of a lift. -/
theorem free (hI : I.marked) (o : I.ordered X) {w₀ : ℂ} (h : Away X w₀) : ∃ ε > 0, ∀ w ∈ ball w₀ ε, Away X w := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((free_one R.one (h false)).and (free_one R.two (h true)))
  exact ⟨ε, hε, fun w hw i => by cases i; exacts [(h1 w hw).1, (h1 w hw).2]⟩

/-- Off all lifts, in the strip, is in the room. -/
theorem room_of (hI : I.marked) (o : I.ordered X) {w : ℂ} (hw : w ∈ I.openStrip) (h : Away X w) : w ∈ room I X := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  have key : ∀ {C : Curve} {e Y : ℝ}, Arm C e I.modulus Y → (∀ j : ℤ, pt (deck j w) ∉ C.trace) → ∀ n : ℤ, w ∉ range (deck n ∘ N79_1Cross.ext C) := by
    rintro C e Y P hC n ⟨t, ht⟩
    have e1 : deck (-n) w = N79_1Cross.ext C t := by rw [← ht]; simp only [Function.comp, deck]; push_cast; ring
    have h1 := deck_re (-n) w
    rcases P.range_iff.1 ⟨t, e1.symm⟩ with h2 | h2 | h2
    · rw [h1] at h2; exact absurd h2.1 (not_le.2 hw.1)
    · exact hC _ h2
    · rw [h1] at h2; exact absurd h2.1 (not_le.2 hw.2)
  exact R.mem_room.2 ⟨hw, key R.one (h false), key R.two (h true)⟩

/-- A record whose region contains, `k` turns higher, the half ball at a point `w₀` of the edge `re = s`. -/
structure Rim (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (v : Word) (c : ℝ) (τ : ℂ → ℝ) (s : ℝ) (w₀ : ℂ) (ε : ℝ)
    (k : ℤ) : Prop where
  rd : N78_Mhd.Reads p I A second D v c τ
  side : s = 0 ∨ s = I.modulus
  re : w₀.re = s
  pos : 0 < ε
  wide : ε ≤ I.modulus
  sub : ∀ w ∈ ball w₀ ε ∩ I.openStrip, pt (deck k w) ∈ D.U

variable {s ε : ℝ} {w₀ w₁ : ℂ} {k : ℤ}

theorem side_out (h : s = 0 ∨ s = I.modulus) (hw : w₁.re = s) : w₁ ∉ I.openStrip := fun h1 => by
  rcases h with rfl | rfl
  · exact h1.1.ne' hw
  · exact h1.2.ne hw

theorem side_closure' (hm : 0 < I.modulus) (h : s = 0 ∨ s = I.modulus) (hw : w₁.re = s) : (𝓝[I.openStrip] w₁).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have e : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
  show w₁.re ∈ Icc 0 I.modulus
  rw [hw]; rcases h with rfl | rfl
  · exact ⟨le_rfl, hm.le⟩
  · exact ⟨hm.le, le_rfl⟩

namespace Rim
variable (R : Rim p I A second D v c τ s w₀ ε k)
include R

theorem width : 0 < I.modulus := R.pos.trans_le R.wide

theorem mem_cl (h1 : w₁ ∈ ball w₀ ε) (h2 : w₁.re = s) : pt (deck k w₁) ∈ closure D.U := by
  have h3 := side_closure' R.width R.side h2
  have hd : Continuous fun w : ℂ => pt (deck k w) := OnePoint.continuous_coe.comp (by unfold deck; fun_prop)
  refine mem_closure_of_tendsto (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[I.openStrip] w₁) _) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h1)] with w h4 h5 using R.sub w ⟨h5, h4⟩

theorem not_mem (h2 : w₁.re = s) : pt (deck k w₁) ∉ D.U := fun h => by
  have := R.rd.strip h
  exact side_out R.side ((deck_re k w₁).trans h2) this

/-- The point of the edge is an end of the chart or it is read at a real point. -/
theorem cases (h1 : w₁ ∈ ball w₀ ε) (h2 : w₁.re = s) :
    pt (deck k w₁) = D.enter ∨ pt (deck k w₁) = D.leave ∨ ∃ ξ : ℝ, ξ ≠ 0 ∧ D.chart (realPt ξ) = pt (deck k w₁) := by
  rcases boundary_cases R.rd.marked (R.mem_cl h1 h2) (R.not_mem h2) with h | h | ⟨ξ, h3, h4⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨ξ, h3, h4.symm⟩)]

/-- **The wall runs along the edge near a point of it.** -/
theorem arc (h1 : w₁ ∈ ball w₀ ε) {ξ : ℝ} (e : D.chart (realPt ξ) = pt (deck k w₁)) : ∀ᶠ t in 𝓝 ξ, ∃ z : ℂ, D.chart (realPt t) = pt z ∧ z.re = s := by
  have hM := R.rd.marked
  have hd : dist (deck k w₁) (deck k w₀) < ε := by rw [deck_sub]; exact h1
  have h2 : ∀ᶠ t in 𝓝 ξ, D.chart (realPt t) ∈ pt '' ball (deck k w₀) ε :=
    (wall_cont hM).continuousAt.eventually_mem (by rw [e]; exact (pt_emb.isOpenMap _ isOpen_ball).mem_nhds ⟨_, hd, rfl⟩)
  filter_upwards [h2] with t ht
  obtain ⟨z, hz, e1⟩ := ht
  refine ⟨z, e1.symm, ?_⟩
  by_contra hne
  have h3 : pt z ∈ closure D.U := by rw [e1]; exact chart_image hM ⟨_, real_mem t, rfl⟩
  have h4 : z ∈ closure I.openStrip := closure_pt.1 (closure_mono R.rd.sub h3)
  have h5 : z.re ∈ Icc 0 I.modulus := by
    have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo R.width.ne] at h4
    exact h4
  have h6 : |z.re - s| < ε := by
    rw [← R.re, ← deck_re k w₀, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt (by rwa [mem_ball, dist_eq_norm] at hz)
  have h7 : z ∈ I.openStrip := by
    obtain ⟨a, b⟩ := abs_lt.1 h6
    have := R.wide
    rcases R.side with h | h
    · rw [h] at hne h6 a b
      exact ⟨lt_of_le_of_ne h5.1 (Ne.symm hne), by linarith⟩
    · rw [h] at hne h6 a b
      exact ⟨by linarith, lt_of_le_of_ne h5.2 hne⟩
  have h8 := R.sub (deck (-k) z) ⟨by rw [mem_ball, ← deck_sub k, deck_undo]; exact hz, by
    show (deck (-k) z).re ∈ Ioo 0 I.modulus; rw [deck_re]; exact h7⟩
  rw [deck_undo, e1] at h8
  obtain ⟨q, ⟨u, hu, rfl⟩, e2⟩ := (chart_strip hM).1.1.1.2.2.1.surjOn h8
  have e3 := chart_inj hM (subset_closure ⟨u, hu, rfl⟩) (real_mem t) e2
  have e4 : u = (t : ℂ) := pt_emb.injective e3
  have h9 : 0 < u.im := hu
  rw [e4] at h9; simp at h9

/-- **The inverse chart is continuous up to the edge.** -/
theorem lim (h1 : w₁ ∈ ball w₀ ε) (h2 : w₁.re = s) {ξ : ℝ} (e : D.chart (realPt ξ) = pt (deck k w₁)) :
    Tendsto (fun w => inv D.chart (deck k w)) (𝓝[I.openStrip] w₁) (𝓝[H] (ξ : ℂ)) := by
  have hM := R.rd.marked
  have hC := R.rd.chart
  have hc : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
    rw [← N79_1RulWtr.chart_onto hM]
    exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (chart_cont hM) (chart_inj hM)
  have back : ∀ q ∈ closure half, InverseOn D.chart (closure half) (D.chart q) = q := fun q hq => by
    have h := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ D.chart y = D.chart q) ⟨q, hq, rfl⟩
    exact chart_inj hM h.1 hq h.2
  have hd : Continuous fun w : ℂ => pt (deck k w) := OnePoint.continuous_coe.comp (by unfold deck; fun_prop)
  have hin : ∀ᶠ w in 𝓝[I.openStrip] w₁, pt (deck k w) ∈ D.U := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h1)] with w h4 h5 using R.sub w ⟨h5, h4⟩
  have t1 : Tendsto (fun w => pt (deck k w)) (𝓝[I.openStrip] w₁) (𝓝[closure D.U] (pt (deck k w₁))) :=
    tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hin.mono fun w hw => subset_closure hw⟩
  have t2 := (hc _ (R.mem_cl h1 h2)).tendsto.comp t1
  rw [← e, back _ (real_mem ξ)] at t2
  refine tendsto_nhdsWithin_iff.2 ⟨pt_emb.tendsto_nhds_iff.2 (t2.congr' ?_), ?_⟩
  · filter_upwards [hin] with w hw
    obtain ⟨h3, h4⟩ := inv_spec hC (show deck k w ∈ pt ⁻¹' D.U from hw)
    have h5 := (chart_pt hC h3).2
    rw [h4] at h5
    show InverseOn D.chart (closure half) (pt (deck k w)) = pt (inv D.chart (deck k w))
    rw [← h5, back _ (subset_closure ⟨_, h3, rfl⟩)]
  · filter_upwards [hin] with w hw using (inv_spec hC (show deck k w ∈ pt ⁻¹' D.U from hw)).1

/-- All points of the edge near `w₀` except finitely many are read at real points off a finite set. -/
theorem most (F : Finset ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, ∃ ξ : ℝ, ξ ≠ 0 ∧ ξ ∉ F ∧ D.chart (realPt ξ) = pt (deck k ((s : ℂ) + t * Complex.I)) := by
  let P : Set Sph := insert D.enter (insert D.leave ((fun ξ : ℝ => D.chart (realPt ξ)) '' (F : Set ℝ)))
  have hP : P.Finite := ((F.finite_toSet.image _).insert _).insert _
  let g : ℝ → Sph := fun t => pt (deck k ((s : ℂ) + t * Complex.I))
  have hg : Function.Injective g := fun a b h => by
    have := congrArg Complex.im (pt_emb.injective h)
    rw [deck_im, deck_im] at this
    simpa using this
  have hQ : (g ⁻¹' P).Finite := hP.preimage hg.injOn
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, t ∉ g ⁻¹' P := by
    have h2 := (hQ.subset (sdiff_subset (t := {w₀.im}))).isClosed.isOpen_compl.mem_nhds fun h : w₀.im ∈ _ \ _ => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t h3 h4 h5 using h3 ⟨h5, h4⟩
  have h2 : ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, (s : ℂ) + t * Complex.I ∈ ball w₀ ε := by
    have hc : Continuous fun t : ℝ => (s : ℂ) + t * Complex.I := by fun_prop
    refine nhdsWithin_le_nhds (hc.continuousAt.eventually (isOpen_ball.mem_nhds ?_))
    have : (s : ℂ) + (w₀.im : ℝ) * Complex.I = w₀ := by rw [← R.re]; exact Complex.re_add_im w₀
    show (s : ℂ) + (w₀.im : ℝ) * Complex.I ∈ ball w₀ ε
    rw [this]; exact mem_ball_self R.pos
  filter_upwards [h1, h2] with t h3 h4
  rcases R.cases h4 (by simp) with h | h | ⟨ξ, h5, h6⟩
  · exact absurd (show g t ∈ P from Or.inl h) h3
  · exact absurd (show g t ∈ P from Or.inr (Or.inl h)) h3
  · exact ⟨ξ, h5, fun h => h3 (Or.inr (Or.inr ⟨ξ, h, h6⟩)), h6⟩

end Rim

end IGBlueprint.Lib.N78_Myg
