import IGBlueprint.Lib.N59_1FinTrkSta

/-!
# Node 59.1, Step 1: the walk is a track

`Wlk.ioc`, `Wlk.ico`: the time intervals of the stages cover the walk. `Wlk.track`: the walk of a candidate is a track.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {k : ℝ} {C : Set Sample} {b : Steps} {s : Side} {r : ℝ} {c : Outward} {g ω : HField} {S A : Curve} {N n : ℕ} {T T' t : ℝ}

/-- The walk is at the end of `n` stages at the time `T`. -/
def At (k : ℝ) (s : Side) (r : ℝ) (c : Outward) (A : Curve) (n : ℕ) (T : ℝ) : Prop :=
  (runOf k [ev s] c n).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T

/-- The stage `n` is on the time interval `[T, T']`. -/
def Stg (k : ℝ) (C : Set Sample) (b : Steps) (s : Side) (r : ℝ) (c : Outward) (g : HField) (S A : Curve) (n : ℕ) (T T' : ℝ) : Prop :=
  At k s r c A n T ∧ (runOf k [ev s] c n).state.done = false ∧
  (((runOf k [ev s] c n).state.runs k s.θ ∧ ∃ f θ q κ,
      q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k [ev s] c n).state.past.trace ∧
      Flow k C b (ev s) r g S A T T' (c.state.chart ∘ (runOf k [ev s] c n).state.chart) q (runOf k [ev s] c n).state.w
        (runOf k [ev s] c n).state.last f θ ((runOf k [ev s] c n).state.strand k s.θ) κ ∧
      ((runOf k [ev s] c n).state.strand k s.θ).path.map (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) =
        A.part T T') ∨
    (¬ (runOf k [ev s] c n).state.runs k s.θ ∧ ∃ f θ q ξ,
      q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k [ev s] c n).state.past.trace ∧
      Along k b (ev s) r S A T T' (c.state.chart ∘ (runOf k [ev s] c n).state.chart) q (runOf k [ev s] c n).state.w
        (runOf k [ev s] c n).state.last f θ (wside (runOf k [ev s] c n) k (ev s)) ξ))

theorem translate_closure (r : ℝ) : MapsTo (translate (r : ℂ)) (closure half) (closure half) :=
  (N5_2L.translate_half (Complex.ofReal_im r)).closure (N5_2.continuous_translate _)

theorem Pos.off_stem {i : BoundaryTurn} {F : SphereMap} {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ}
    (h : Pos k b i r S A T F q w l f θ) {z : ℂ} (hz : pt (z - r) ∉ q.trace) : pt z ∉ S.trace :=
  fun hm => hz ((h.same z).1 (Or.inl hm))

namespace Wlk

variable (h : Wlk k C b s r c g ω S A N)
include h

/-- The stage before a time. -/
theorem stage (hd : (runOf k [ev s] c n).state.done = false) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : At k s r c A (n + 1) T') :
    ∃ T ∈ Ico 0 T', Stg k C b s r c g S A n T T' := by
  by_cases hr : (runOf k [ev s] c n).state.runs k s.θ
  · obtain ⟨T, hT0, hT1, h2⟩ := h.flow hd hr h0 h1 hT
    exact ⟨T, hT0, hT1, hd, Or.inl ⟨hr, h2⟩⟩
  · obtain ⟨T, hT0, hT1, h2⟩ := h.along hd hr h0 h1 hT
    exact ⟨T, hT0, hT1, hd, Or.inr ⟨hr, h2⟩⟩

theorem at_zero (h1 : T ≤ 1) (h0 : 0 ≤ T) (hT : At k s r c A 0 T) : T = 0 := by
  have h2 : (runOf k [ev s] c 0).state.past = Curve.const (realPt 0) := rfl
  have h3 := (N7_3Fin.map_facts (h.past_sub 0) h.geo_cont).2.2
  rw [show (runOf k [ev s] c 0).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T from hT, h2, DefectA06.trace_const,
    image_singleton] at h3
  have h4 := N15_8Fin.start_mem (A.part 0 T)
  have h5 := N15_8Fin.finish_mem (A.part 0 T)
  rw [h3, N47_3Fin.run_part_zero] at h4
  rw [h3, N47_3Fin.run_part_one] at h5
  exact h.simple ⟨h0, h1⟩ ⟨le_rfl, zero_le_one⟩ ((mem_singleton_iff.1 h5).trans (mem_singleton_iff.1 h4).symm)

/-- The stage before the start of a stage. -/
theorem prev (hn : n ≤ N) (h0 : 0 < T) (h1 : T ≤ 1) (hT : At k s r c A n T) : ∃ m, n = m + 1 ∧ ∃ T₀ ∈ Ico 0 T, Stg k C b s r c g S A m T₀ T := by
  cases n with
  | zero => exact absurd (h.at_zero h1 h0.le hT) h0.ne'
  | succ m => exact ⟨m, rfl, h.stage (h.live m hn) h0.le h1 hT⟩

/-- **The stages cover the walk.** -/
theorem ioc : ∀ n ≤ N, ∀ T', 0 ≤ T' → T' ≤ 1 → At k s r c A n T' → ∀ t ∈ Ioc 0 T', ∃ m < n, ∃ T T'', 0 ≤ T ∧ T'' ≤ 1 ∧ t ∈ Ioc T T'' ∧
    Stg k C b s r c g S A m T T'' := by
  intro n
  induction n with
  | zero => exact fun _ T' h0 h1 hT t ht => by rw [h.at_zero h1 h0 hT] at ht; exact absurd (ht.1.trans_le ht.2) (lt_irrefl _)
  | succ n ih =>
    intro hn T' h0 h1 hT t ht
    obtain ⟨T, hT0, hS⟩ := h.stage (h.live n hn) h0 h1 hT
    rcases le_or_gt t T with h2 | h2
    · obtain ⟨m, hm, h3⟩ := ih (Nat.le_of_succ_le hn) T hT0.1 (hT0.2.le.trans h1) hS.1 t ⟨ht.1, h2⟩
      exact ⟨m, hm.trans (Nat.lt_succ_self n), h3⟩
    · exact ⟨n, Nat.lt_succ_self n, T, T', hT0.1, h1, ⟨h2, ht.2⟩, hS⟩

theorem ico : ∀ n ≤ N, ∀ T', 0 ≤ T' → T' ≤ 1 → At k s r c A n T' → ∀ t ∈ Ico 0 T', ∃ m < n, ∃ T T'', 0 ≤ T ∧ T'' ≤ 1 ∧ t ∈ Ico T T'' ∧
    Stg k C b s r c g S A m T T'' := by
  intro n
  induction n with
  | zero => exact fun _ T' h0 h1 hT t ht => by rw [h.at_zero h1 h0 hT] at ht; exact absurd (ht.1.trans_lt ht.2) (lt_irrefl _)
  | succ n ih =>
    intro hn T' h0 h1 hT t ht
    obtain ⟨T, hT0, hS⟩ := h.stage (h.live n hn) h0 h1 hT
    rcases lt_or_ge t T with h2 | h2
    · obtain ⟨m, hm, h3⟩ := ih (Nat.le_of_succ_le hn) T hT0.1 (hT0.2.le.trans h1) hS.1 t ⟨ht.1, h2⟩
      exact ⟨m, hm.trans (Nat.lt_succ_self n), h3⟩
    · exact ⟨n, Nat.lt_succ_self n, T, T', hT0.1, h1, ⟨h2, ht.2⟩, hS⟩

theorem at_end : At k s r c A N 1 := by
  unfold At
  rw [h.last, N1_1.part_zero_one]

/-- Before a flow stage the walk moves along the line. -/
theorem before (hn : n ≤ N) (h0 : 0 < T) (h1 : T ≤ 1) (hT : At k s r c A n T) (hr : (runOf k [ev s] c n).state.runs k s.θ) :
    ∃ m, n = m + 1 ∧ (runOf k [ev s] c m).state.done = false ∧ ¬ (runOf k [ev s] c m).state.runs k s.θ ∧ ∃ T₀ < T, ∃ f θ q ξ,
      Along k b (ev s) r S A T₀ T (c.state.chart ∘ (runOf k [ev s] c m).state.chart) q (runOf k [ev s] c m).state.w
        (runOf k [ev s] c m).state.last f θ (wside (runOf k [ev s] c m) k (ev s)) ξ := by
  obtain ⟨m, rfl, T₀, hT₀, h2, h3, h4⟩ := h.prev hn h0 h1 hT
  rcases h4 with ⟨h4, -⟩ | ⟨h4, f, θ, q, ξ, -, h5⟩
  · exact (h.next_line h3 h4 hr).elim
  · exact ⟨m, rfl, h3, h4, T₀, hT₀.2, f, θ, q, ξ, h5⟩

/-- **The walk goes on at a real point.** -/
theorem go (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (ht : t ∈ Ioo (0 : ℝ) 1) {y : ℝ}
    (hy : A.run t = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) :
    (Near b k s.θ σ y (fun v => v ≤ -2) ∧ ∃ y' : ℝ, 0 < σ.sign * (y' - y) ∧ ∀ x : ℝ, 0 < σ.sign * (x - y) →
      0 ≤ σ.sign * (y' - x) → ∃ q ∈ Ioc t 1, A.part t q = linePiece y x) ∨
    (Near b k s.θ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc t 1,
      (LandsAt A t ∨ LineAt A r t y → Restart C k b g r S A σ t y q) ∧
      (AccAt A t → y ∉ b.changes ∧ ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x →
        Restart C k b g r S A σ u x q)) := by
  obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ico N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1.le, ht.2⟩
  rcases hS with ⟨hr, f, θ, q, κ, hq, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
  swap
  · exact Or.inl (hL.go htI hy hσ)
  right
  rcases htI.1.lt_or_eq with e | e
  · exact hF.go hb hbv ⟨e, htI.2⟩ hy hσ
  subst e
  obtain ⟨m, rfl, hd', hr', T₀, hT₀, f', θ', q', ξ, hL⟩ := h.before hn.le ht.1 ht.2.le hAt hr
  have hTI : T ∈ Ioc T₀ T := ⟨hT₀, le_rfl⟩
  have hs : wside (runOf k [ev s] c m) k (ev s) = σ := by
    obtain ⟨y', h2, h3, -⟩ := hL.real hTI ht.2
    obtain rfl := N7_3Fin.realPt_inj (h2.symm.trans hy)
    exact side_unique h3 hσ
  have hfree := h.after_line hd' hr' hd hq
  rw [hs] at hfree
  have hT := hF.pos.tip hy hσ hfree
  have hline := hL.lineAt hTI ht.2 hy
  refine ⟨hF.pos.near h.hk.1 hT ((ready_iff.1 hr.2).2 σ), T', ⟨htI.2, h1⟩, fun _ => ?_, fun hacc => ?_⟩
  · exact restart_self hF.pos hF.test (inj_path h.hk hF.pos hF.ok) hm hT
  · exact absurd hacc (line_not_acc h.simple ht.2.le hline)

/-- **The walk of a candidate is a track.** -/
theorem track (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) : Track C k s.θ b g r S A where
  simple := h.simple
  finish := h.finish
  sub := by
    rw [← h.last, (N7_3Fin.map_facts (h.past_sub N) h.geo_cont).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact translate_closure r (h.fit.geo.maps (h.past_sub N hp))
  off t ht := by
    obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ioc N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1, ht.2.le⟩
    rcases hS with ⟨hr, f, θ, q, κ, hq, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
    · rcases (hF.im_nonneg htI ht.2).eq_or_lt with e | e
      · obtain ⟨σ, x, -, y, -, h2, -, h3, h4⟩ := hF.hit_real htI ht.2 e.symm
        rw [h2]
        refine hF.pos.off_stem ?_
        rw [h3] at h4
        rw [← Complex.ofReal_sub]; exact h4
      · rw [hF.run_eq ⟨htI.1.le, htI.2⟩ ht.2]
        exact fun hm => hF.pos.slit.disj _ e (Or.inl hm)
    · obtain ⟨y, h2, -, -, h4⟩ := hL.real htI ht.2
      rw [h2]
      refine hL.pos.off_stem ?_
      rw [← Complex.ofReal_sub]; exact h4
  root t ht := by
    obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ioc N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1, ht.2.le⟩
    intro hy
    rcases hS with ⟨hr, f, θ, q, κ, hq, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
    · rcases (hF.im_nonneg htI ht.2).eq_or_lt with e | e
      · obtain ⟨σ, x, -, y, -, h2, h3, -⟩ := hF.hit_real htI ht.2 e.symm
        obtain rfl := N7_3Fin.realPt_inj (h2.symm.trans hy)
        rw [sub_self, mul_zero] at h3; exact lt_irrefl _ h3
      · exact real_not_half r (hy ▸ hF.up_half htI ht.2 e)
    · obtain ⟨y, h2, h3, -⟩ := hL.real htI ht.2
      obtain rfl := N7_3Fin.realPt_inj (h2.symm.trans hy)
      rw [sub_self, mul_zero] at h3; exact lt_irrefl _ h3
  land t ht y hy σ hσ a ha hup := by
    obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ioc N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1, ht.2.le⟩
    rcases hS with ⟨hr, f, θ, q, κ, hq, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
    · refine hF.land ?_ htI ht.2 hy hσ ha hup
      rcases h0.eq_or_lt with e | e
      · exact Or.inl e.symm
      · right
        have hT1 := htI.1.trans ht.2
        obtain ⟨m, -, -, -, T₀, hT₀, f', θ', q', ξ, hL⟩ := h.before hn.le e hT1.le hAt hr
        obtain ⟨z, hz, -⟩ := hL.real ⟨hT₀, le_rfl⟩ hT1
        exact ⟨z, hz⟩
    · exact (hL.no_land htI ht.2 ha hup).elim
  arr t ht y hy := by
    obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ioc N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1, ht.2.le⟩
    rcases hS with ⟨hr, f, θ, q, κ, hq, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
    · exact (hF.arr htI ht.2).imp id Or.inr
    · exact Or.inr (Or.inl (hL.lineAt htI ht.2 hy))
  go t ht y hy σ hσ := h.go hbv hb ht hy hσ

end Wlk

end IGBlueprint.Lib.N59_1Fin
