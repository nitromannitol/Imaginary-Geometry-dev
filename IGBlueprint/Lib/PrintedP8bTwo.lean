import IGBlueprint.Lib.PrintedP8bOff

/-!
# One direction for all crossings of two lines started away from the singularity, `α ≥ 0`

`conic_off_one_side_of_nonneg`: almost surely all crossings of the two lines have one side.

In the plane the lines from the singularity are ordered by height. Those whose height agrees with
that of a given line modulo `π χ` are not crossed by it (`wall`), so the line stays between two of
them, `π χ` apart (`band`). The lift of the first line by `m` turns lies between such a pair moved by
`m r`, where `r ≥ 2 π χ` as `α ≥ 0`. So the two bands overlap for one `m` at most.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)

/-- A path which obeys the contact rule of a multiple of `π χ` with a line stays on one closed side
of it. -/
private theorem wall {k D : ℝ} (hχ : 0 < chi k) {f b : ℝ → ℂ} (hf : ProperLine f)
    (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hc : ∀ s t, f s = b t → Con k D (ex f) (ex b) s t) (hD : ∃ n : ℤ, D = n * (π * chi k)) :
    range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f) := by
  by_cases hP : ∃ n : ℤ, D = n * period k
  · exact one_sided hf hb hloc fun s t h => (hc s t h).1 hP
  have hN : ∀ s t, f s = b t → NR k D (ex f) (ex b) s t := fun s t h => (hc s t h).2 hP
  -- no direction of switching belongs to `D`
  have hE : ∀ e : Side, ¬ Dir k D e := by
    rintro e ⟨m, h1, h2⟩
    obtain ⟨n, hn⟩ := hD
    have hπχ : 0 < π * chi k := mul_pos Real.pi_pos hχ
    have h3 : D + m * period k = ((n + 2 * m : ℤ) : ℝ) * (π * chi k) := by
      rw [hn]; unfold period; push_cast; ring
    obtain ⟨i, hi⟩ : ∃ i : ℤ, e.sign * (D + m * period k) = i * (π * chi k) := by
      cases e
      · exact ⟨-(n + 2 * m), by rw [h3]; simp [Side.sign]; try ring⟩
      · exact ⟨n + 2 * m, by rw [h3]; simp [Side.sign]; try ring⟩
    rw [hi] at h1 h2
    have h5 : (-1 : ℝ) < i := by
      have : (-1 : ℝ) * (π * chi k) < i * (π * chi k) := by linarith
      exact lt_of_mul_lt_mul_right this hπχ.le
    have h6 : (i : ℝ) < 0 := by
      have : (i : ℝ) * (π * chi k) < 0 * (π * chi k) := by linarith
      exact lt_of_mul_lt_mul_right this hπχ.le
    have h5' : (-1 : ℤ) < i := by exact_mod_cast h5
    have h6' : i < 0 := by exact_mod_cast h6
    omega
  have harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f := fun u v huv hsub => by
    obtain ⟨t, -, q, hq, h2⟩ := exists_run hf hb (z := 0) (by rw [prj_zero]; exact hloc) huv hsub
    rw [prj_zero, prj_zero] at h2
    exact h2.elim (hN q t hq).out (hN q t hq).rev
  obtain ⟨-, -, hdis, hcov, -⟩ := hf.sides
  have hfr := hf.subset_closure_sides
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_subset.1 hcon.1
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := not_subset.1 hcon.2
  have huL : b u ∉ range f := fun h => hu (hfr h).1
  have hvL : b v ∉ range f := fun h => hv (hfr h).2
  have huD : b u ∈ downSet f := SidePair.mem hf
    (show SidePair f (upSet f) (downSet f) from Or.inl ⟨rfl, rfl⟩) huL
    fun h => hu (subset_closure h)
  have hvU : b v ∈ upSet f := SidePair.mem hf
    (show SidePair f (downSet f) (upSet f) from Or.inr ⟨rfl, rfl⟩) hvL
    fun h => hv (subset_closure h)
  -- the path switches sides somewhere
  have key : ∀ (e : Side) (t : ℝ), b t ∈ range f → ¬ Switches b (sd1 f e) (sd1 f e.opp) t := by
    rintro e t ⟨s, hs⟩ hsw
    obtain ⟨F, hF⟩ := exists_flat (x := ex f) (s := s) (by rw [← prj_zero]; exact locArc_line hf 0 s)
    have h4 : F.switched e (pass (prj 0 b)) t :=
      (switched_iff hf hb hs (by rw [prj_zero]; exact hF) e).2 hsw
    rw [prj_zero] at h4
    exact hE e ((hN s t hs).dir e F hF h4)
  have huv : u ≠ v := fun h => by
    rw [h] at huD
    exact hdis.le_bot ⟨hvU, huD⟩
  rcases huv.lt_or_gt with h | h
  · obtain ⟨t, -, ht, hsw⟩ := N29_1.exists_switch hf hb harc
      (show SidePair f (downSet f) (upSet f) from Or.inr ⟨rfl, rfl⟩) h huD hvU
    exact key Side.right t ht hsw
  · obtain ⟨t, -, ht, hsw⟩ := N29_1.exists_switch hf hb harc
      (show SidePair f (upSet f) (downSet f) from Or.inl ⟨rfl, rfl⟩) h hvU huD
    exact key Side.left t ht hsw

/-- A path which is on one closed side of each of the grid lines of heights `c + k d` lies between
two consecutive ones. -/
private theorem grid_band {r d c : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ} (G : Grid r T p) (hd : 0 < d)
    (h0 : c ∈ T) (hT : ∀ k : ℤ, c + k * d ∈ T) {b : ℝ → ℂ}
    (hs : ∀ k : ℤ, range b ⊆ closure (upSet (p (c + k * d))) ∨
      range b ⊆ closure (downSet (p (c + k * d)))) :
    ∃ k : ℤ, range b ⊆ closure (upSet (p (c + k * d))) ∧
      range b ⊆ closure (downSet (p (c + k * d + d))) := by
  have hr := G.pos
  obtain ⟨M, hM⟩ := G.escape h0 (b 0)
  have hout : ∀ t ∈ T, b 0 ∈ upSet (p t) → ¬ range b ⊆ closure (downSet (p t)) := by
    intro t ht h1 h2
    obtain ⟨o1, -, hdis, -⟩ := (G.line t ht).sides
    exact (hdis.closure_right o1).le_bot ⟨h1, h2 ⟨0, rfl⟩⟩
  have hout' : ∀ t ∈ T, b 0 ∈ downSet (p t) → ¬ range b ⊆ closure (upSet (p t)) := by
    intro t ht h1 h2
    obtain ⟨-, o2, hdis, -⟩ := (G.line t ht).sides
    exact (hdis.symm.closure_right o2).le_bot ⟨h1, h2 ⟨0, rfl⟩⟩
  have hex : ∃ k : ℤ, range b ⊆ closure (upSet (p (c + k * d))) := by
    obtain ⟨k, hk⟩ := exists_int_lt (-(M : ℝ) * r / d)
    rw [lt_div_iff₀ hd] at hk
    have hm := G.mem c h0 (-M)
    have h1 : b 0 ∈ upSet (p (c + k * d)) :=
      G.up (hT k) hm (by push_cast; linarith) ((hM (-M)).1 le_rfl)
    exact ⟨k, (hs k).resolve_right (hout _ (hT k) h1)⟩
  have hbd : ∃ N : ℤ, ∀ k : ℤ, range b ⊆ closure (upSet (p (c + k * d))) → k ≤ N := by
    obtain ⟨N, hN⟩ := exists_int_gt ((M : ℝ) * r / d)
    rw [div_lt_iff₀ hd] at hN
    refine ⟨N, fun k hk => le_of_not_gt fun hlt => ?_⟩
    have h2 : (N : ℝ) * d ≤ k * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hd.le
    have h1 : b 0 ∈ downSet (p (c + k * d)) :=
      G.mono _ (G.mem c h0 M) _ (hT k) (by linarith) ((hM M).2 le_rfl)
    exact hout' _ (hT k) h1 hk
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbd hex
  refine ⟨k, hk, ?_⟩
  have e : c + k * d + d = c + ((k + 1 : ℤ) : ℝ) * d := by push_cast; ring
  rw [e]
  exact (hs (k + 1)).resolve_left fun h => by have := hmax _ h; omega

/-- The closed sides of the grid lines move with the turns. -/
private theorem turn_side {r : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ} (G : Grid r T p) {t : ℝ} (ht : t ∈ T)
    (m : ℤ) {b : ℝ → ℂ} :
    (range b ⊆ closure (upSet (p t)) → range (deck m ∘ b) ⊆ closure (upSet (p (t + m * r)))) ∧
    (range b ⊆ closure (downSet (p t)) →
      range (deck m ∘ b) ⊆ closure (downSet (p (t + m * r)))) := by
  have htr : ∀ z, (deck m z ∈ upSet (p (t + m * r)) ↔ z ∈ upSet (p t)) ∧
      (deck m z ∈ downSet (p (t + m * r)) ↔ z ∈ downSet (p t)) := fun z => by
    have h1 := N29_1.sides_translate (G.line t ht) (G.line _ (G.mem t ht m))
      (w := ((2 * π * m : ℝ) : ℂ) * Complex.I) (by
        rw [← range_comp]
        exact congrArg range (funext fun s => by rw [G.shift t ht, deck_eq]; rfl)) z
    rw [deck_eq]
    exact h1
  have hdc : Continuous (deck m) := by
    have : deck m = fun z => z + ((2 * π * m : ℝ) : ℂ) * Complex.I := funext fun z => deck_eq m z
    rw [this]; exact continuous_id.add continuous_const
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rintro _ ⟨s, rfl⟩
  · show deck m (b s) ∈ _
    exact map_mem_closure hdc (h ⟨s, rfl⟩) fun z hz => (htr z).1.2 hz
  · show deck m (b s) ∈ _
    exact map_mem_closure hdc (h ⟨s, rfl⟩) fun z hz => (htr z).2.2 hz

/-- Two paths on the two closed sides of one grid line do not cross. -/
private theorem sep {r : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ} (G : Grid r T p) {x : ℝ} (hx : x ∈ T)
    {b c : ℝ → ℂ} (hb : Continuous b) (hc : Continuous c) {s t : ℝ} (hst : b s = c t)
    (h : range b ⊆ closure (downSet (p x)) ∧ range c ⊆ closure (upSet (p x)) ∨
      range b ⊆ closure (upSet (p x)) ∧ range c ⊆ closure (downSet (p x))) :
    ¬ XP (ex b) (ex c) s t := by
  have hl := G.line x hx
  obtain ⟨o1, o2, hdis, hcov, -⟩ := hl.sides
  have hmem : b s ∈ closure (upSet (p x)) ∧ b s ∈ closure (downSet (p x)) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hst ▸ h2 ⟨t, rfl⟩, h1 ⟨s, rfl⟩⟩
    · exact ⟨h1 ⟨s, rfl⟩, hst ▸ h2 ⟨t, rfl⟩⟩
  have hon : b s ∈ range (p x) := by
    by_contra hn
    have h1 : b s ∈ upSet (p x) ∪ downSet (p x) := hcov ▸ hn
    rcases h1 with h1 | h1
    · exact (hdis.closure_right o1).le_bot ⟨h1, hmem.2⟩
    · exact (hdis.symm.closure_right o2).le_bot ⟨h1, hmem.1⟩
  obtain ⟨q, hq⟩ := hon
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_cross_sep hl hb hc hq (hq.trans hst)
      (show SidePair (p x) (upSet (p x)) (downSet (p x)) from Or.inl ⟨rfl, rfl⟩) h1 h2
  · exact no_cross_sep hl hb hc hq (hq.trans hst)
      (show SidePair (p x) (downSet (p x)) (upSet (p x)) from Or.inr ⟨rfl, rfl⟩) h1 h2

/-- Two paths in bands of width `d` which cross: the bands overlap. -/
private theorem near_bands {r d x y : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ} (G : Grid r T p)
    (hx : x ∈ T) (hx' : x + d ∈ T) (hy : y ∈ T) (hy' : y + d ∈ T) {b c : ℝ → ℂ}
    (hb : Continuous b) (hc : Continuous c) (b1 : range b ⊆ closure (upSet (p x)))
    (b2 : range b ⊆ closure (downSet (p (x + d)))) (c1 : range c ⊆ closure (upSet (p y)))
    (c2 : range c ⊆ closure (downSet (p (y + d)))) {m : ℤ} {s t : ℝ} (hst : deck m (b s) = c t)
    (hxp : XP (ex b) (ex c) s t) : |x + m * r - y| < d := by
  have e : ex (deck m ∘ b) = ex b := funext fun _ => N29_1.exp_deck _ _
  have hdc : Continuous (deck m ∘ b) := by
    have : deck m = fun z => z + ((2 * π * m : ℝ) : ℂ) * Complex.I := funext fun z => deck_eq m z
    rw [this]; exact hb.add continuous_const
  rw [← e] at hxp
  have e1 : x + d + m * r = x + m * r + d := by ring
  have m1 : x + m * r ∈ T := G.mem x hx m
  have m2 : x + m * r + d ∈ T := e1 ▸ G.mem _ hx' m
  have b1' := (turn_side G hx m).1 b1
  have b2' := (turn_side G hx' m).2 b2
  rw [e1] at b2'
  by_contra hcon
  rcases le_abs'.1 (not_lt.1 hcon) with h | h
  · -- the first path is below
    have hle : x + m * r + d ≤ y := by linarith
    refine sep G hy hdc hc hst (Or.inl ⟨b2'.trans (closure_mono ?_), c1⟩) hxp
    exact G.mono _ m2 _ hy hle
  · have hle : y + d ≤ x + m * r := by linarith
    refine sep G hy' hdc hc hst (Or.inr ⟨b1'.trans (closure_mono ?_), c2⟩) hxp
    exact G.up hy' m1 hle

end IGBlueprint.Lib.N29_12Fin

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (upSet downSet)

/-- **Clause (i) for `α ≥ 0`: all crossings of the two lines have one side.** -/
theorem conic_off_one_side_of_nonneg (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (_h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (_hne : Complex.exp u ≠ Complex.exp u') (ha : 0 ≤ p.A) :
    ∀ᵐ h ∂b.law,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      ∃ e : Side, ∀ s t e', F.passage.crossesAt G.passage s t e' → e' = e := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have h29 : IGBlueprint.Lib.N29_11Fin.Frozen29_2 := IGBlueprint.Lib.N29_2Closed.n29_2_of @h27 h28
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  obtain ⟨Φ, hΦ⟩ := IGBlueprint.Lib.N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hS using fun α => exists_smp hp hk hΦ α
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  set φ₁ : ℝ := v / (sd p.q).σ with hφ₁
  set φ₂ : ℝ := v' / (sd p.q).σ with hφ₂
  set w₁ : ℂ := Complex.exp u with hw₁
  set w₂ : ℂ := Complex.exp u' with hw₂
  have hχ : 0 < chi p.q := chi_pos' hf
  set d : ℝ := π * chi p.q with hd
  have hd0 : 0 < d := mul_pos Real.pi_pos hχ
  have hr : 0 < p.r := r_pos hp
  -- the width of two bands is at most the height of one turn
  have h2d : 2 * d ≤ p.r := by
    have e : p.r = fullTurn * (p.A + p.σ) := by
      unfold Seed.A
      have : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
      field_simp
      ring
    have e2 : 2 * d = fullTurn * p.σ := by rw [hd]; unfold fullTurn Seed.σ; ring
    have : (0 : ℝ) ≤ fullTurn := by unfold fullTurn; positivity
    rw [e, e2]
    nlinarith
  -- the heights
  set T : Set ℝ := {t | ∃ n i : ℤ, t = v + i * p.r + n * d ∨ t = v' + i * p.r + n * d} with hTdef
  have hTc : T.Countable := by
    have h1 : (range fun x : ℤ × ℤ => v + x.2 * p.r + x.1 * d).Countable := countable_range _
    have h2 : (range fun x : ℤ × ℤ => v' + x.2 * p.r + x.1 * d).Countable := countable_range _
    refine (h1.union h2).mono ?_
    rintro t ⟨n, i, rfl | rfl⟩
    · exact Or.inl ⟨(n, i), rfl⟩
    · exact Or.inr ⟨(n, i), rfl⟩
  have hTr : ∀ t ∈ T, ∀ n : ℤ, t + n * p.r ∈ T := by
    rintro _ ⟨m, i, rfl | rfl⟩ n
    · exact ⟨m, i + n, Or.inl (by push_cast; ring)⟩
    · exact ⟨m, i + n, Or.inr (by push_cast; ring)⟩
  have hrule : ∀ (φ : ℝ) (w : ℂ), ∀ᵐ H ∂plaw p, ∀ t ∈ T, ∀ j : ℤ,
      Rule hf hG F (φ + j * p.r / p.σ) w S H (ang p t) (idx p t) := fun φ w =>
    (ae_ball_iff hTc).2 fun t _ => ae_all_iff.2 fun j => ae_rule h273 h27 h28 hp hf hG hF hΦ hS _ w _ _
  have hQ : ∀ᵐ H ∂plaw p, Grid p.r T (pl p S H) ∧
      (∀ t ∈ T, ∀ j : ℤ, Rule hf hG F (φ₁ + j * p.r / p.σ) w₁ S H (ang p t) (idx p t)) ∧
      (∀ t ∈ T, ∀ j : ℤ, Rule hf hG F (φ₂ + j * p.r / p.σ) w₂ S H (ang p t) (idx p t)) := by
    filter_upwards [ae_grid h29 hp hk hΦ hS hTc hTr, hrule φ₁ w₁, hrule φ₂ w₂] with H a1 a2 a3
    exact ⟨a1, a2, a3⟩
  filter_upwards [conic_off_dir b p u u' v v' hp hk hb hu hu', (part_one h273 h27 h28 hp hk hb v hu).2,
    (part_one h273 h27 h28 hp hk hb v' hu').2, ae_gh h273 h27 h28 hp hf hb hG hF φ₁ w₁,
    ae_gh h273 h27 h28 hp hf hb hG hF φ₂ w₂, ae_carry_fld hp hb hQ]
    with h key c1 c2 g1 g2 hn
  intro A B
  -- two crossings have the same number of turns
  have main : ∀ s t e s' t' e', A.passage.crossesAt B.passage s t e →
      A.passage.crossesAt B.passage s' t' e' → ∀ m m' : ℤ, deck m (A.u s) = B.u t →
      deck m' (A.u s') = B.u t' → m = m' := by
    intro s t e s' t' e' hc hc' m m' hm hm'
    have pos1 : ∀ {s t : ℝ} {e : Side}, A.passage.crossesAt B.passage s t e → 0 < s ∧ 0 < t := by
      intro s t e hq
      obtain ⟨⟨⟨d₁, hd₁, hI₁, -⟩, ⟨d₂, hd₂, hI₂, -⟩, -⟩, -⟩ := hq
      have a1 := mem_Ioi.1 (hI₁ (show s - d₁ / 2 ∈ Icc (s - d₁) (s + d₁) from
        ⟨by linarith, by linarith⟩))
      have a2 := mem_Ioi.1 (hI₂ (show t - d₂ / 2 ∈ Icc (t - d₂) (t + d₂) from
        ⟨by linarith, by linarith⟩))
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hs0, ht0⟩ := pos1 hc
    obtain ⟨hs0', ht0'⟩ := pos1 hc'
    set X := max s s' + 1 with hX
    set Y := max t t' + 1 with hY
    have hsX : s < X := (le_max_left _ _).trans_lt (lt_add_one _)
    have hsX' : s' < X := (le_max_right _ _).trans_lt (lt_add_one _)
    have htY : t < Y := (le_max_left _ _).trans_lt (lt_add_one _)
    have htY' : t' < Y := (le_max_right _ _).trans_lt (lt_add_one _)
    have hX0 : 0 < X := hs0.trans hsX
    have hY0 : 0 < Y := ht0.trans htY
    have r1 := reg_of_cont (show φ₁ * (sd p.q).σ = v from div_mul_cancel₀ v hσ) g1 c1.1
    have r2 := reg_of_cont (show φ₂ * (sd p.q).σ = v' from div_mul_cancel₀ v' hσ) g2 c2.1
    have hUA : range A.pos ⊆ points b.U := c1.1.1.2.2.1.trans sdiff_subset
    have hUB : range B.pos ⊆ points b.U := c2.1.1.2.2.1.trans sdiff_subset
    have hpA : Continuous A.pos := Complex.continuous_exp.comp r1.cont
    have hpB : Continuous B.pos := Complex.continuous_exp.comp r2.cont
    have hpconn : IsPathConnected (points b.U) :=
      (b.U.isOpen.isConnected_iff_isPathConnected).1 hb.2.1
    obtain ⟨ζ, hζ⟩ := hpconn.joinedIn (A.pos 0) (hUA ⟨0, rfl⟩) (B.pos 0) (hUB ⟨0, rfl⟩)
    set K : Set ℂ := A.pos '' Icc 0 X ∪ range ζ ∪ B.pos '' Icc 0 Y with hK
    have hKcpt : IsCompact K :=
      ((isCompact_Icc.image hpA).union (isCompact_range ζ.continuous)).union
        (isCompact_Icc.image hpB)
    have hKc : IsConnected K := by
      refine ⟨⟨A.pos 0, Or.inl (Or.inl ⟨0, ⟨le_rfl, hX0.le⟩, rfl⟩)⟩, ?_⟩
      refine IsPreconnected.union (B.pos 0) (Or.inr ⟨1, ζ.target⟩) ⟨0, ⟨le_rfl, hY0.le⟩, rfl⟩ ?_
        ((isPreconnected_Icc).image _ hpB.continuousOn)
      exact IsPreconnected.union (A.pos 0) ⟨0, ⟨le_rfl, hX0.le⟩, rfl⟩ ⟨0, ζ.source⟩
        ((isPreconnected_Icc).image _ hpA.continuousOn) (isPreconnected_range ζ.continuous)
    have hKU : K ⊆ points b.U := by
      refine union_subset (union_subset ?_ ?_) ?_
      · exact (image_subset_range _ _).trans hUA
      · rintro _ ⟨q, rfl⟩; exact hζ q
      · exact (image_subset_range _ _).trans hUB
    obtain ⟨c, h1, -, h3⟩ := window_of b.U.isOpen hKcpt hKc hKU
    obtain ⟨H, ⟨hGr, rA, rB⟩, hfc⟩ := hn c ⟨_, h1 hKc.nonempty.some_mem⟩ h3
    have hNU : cw c ≤ b.U := subset_closure.trans h3.2
    obtain ⟨j₁, hj₁⟩ := Fl.plane hX0 hNU hfc r1.fl
      fun q hq => h1 (Or.inl (Or.inl ⟨q, hq, rfl⟩))
    obtain ⟨j₂, hj₂⟩ := Fl.plane hY0 hNU hfc r2.fl fun q hq => h1 (Or.inr ⟨q, hq, rfl⟩)
    set b₁ : ℝ → ℂ := fun x => A.u (IGBlueprint.Lib.N29_12Fin.stretch X x) with hb₁
    set b₂ : ℝ → ℂ := fun x => B.u (IGBlueprint.Lib.N29_12Fin.stretch Y x) with hb₂
    have hb₁c : Continuous b₁ := r1.cont.comp (stretch_cont X)
    have hb₂c : Continuous b₂ := r2.cont.comp (stretch_cont Y)
    -- each of the two lines lies in a band of width `d`
    have inBand : ∀ (c₀ φ : ℝ) (w : ℂ) (j : ℤ) (y : ℝ → ℂ), Continuous y →
        (∀ x, Fl hf hG F (φ + j * p.r / p.σ) w p H y x) →
        (∀ t ∈ T, ∀ j : ℤ, Rule hf hG F (φ + j * p.r / p.σ) w S H (ang p t) (idx p t)) →
        c₀ = φ * p.σ + j * p.r → (∀ k : ℤ, c₀ + k * d ∈ T) →
        ∃ k : ℤ, range y ⊆ closure (upSet (pl p S H (c₀ + k * d))) ∧
          range y ⊆ closure (downSet (pl p S H (c₀ + k * d + d))) := by
      intro c₀ φ w j y hy hfl hR hc₀ hmem
      have h0 : c₀ ∈ T := by simpa using hmem 0
      refine grid_band hGr hd0 h0 hmem fun k => ?_
      refine wall (k := p.q) (D := k * d) hχ (hGr.line _ (hmem k)) hy
        (fun t => (hfl t).locArc) (fun s x hsx => ?_) ⟨k, rfl⟩
      have h1 := hR _ (hmem k) j y x (hfl x) s hsx
      have hσp := (σ_pos hp hk).ne'
      have e : ang p (c₀ + k * d) * p.σ + idx p (c₀ + k * d) * p.r -
          (φ + j * p.r / p.σ) * p.σ = k * d := by
        rw [ang_idx hp hk, hc₀]; field_simp; ring
      rwa [e] at h1
    have hmem1 : ∀ k : ℤ, (φ₁ * p.σ + j₁ * p.r) + k * d ∈ T := fun k => by
      refine ⟨k, j₁, Or.inl ?_⟩
      have : φ₁ * p.σ = v := div_mul_cancel₀ v hσ
      rw [this]
    have hmem2 : ∀ k : ℤ, (φ₂ * p.σ + j₂ * p.r) + k * d ∈ T := fun k => by
      refine ⟨k, j₂, Or.inr ?_⟩
      have : φ₂ * p.σ = v' := div_mul_cancel₀ v' hσ
      rw [this]
    obtain ⟨k₁, u1, d1⟩ := inBand _ φ₁ w₁ j₁ b₁ hb₁c hj₁ rA rfl hmem1
    obtain ⟨k₂, u2, d2⟩ := inBand _ φ₂ w₂ j₂ b₂ hb₂c hj₂ rB rfl hmem2
    set x₁ := φ₁ * p.σ + j₁ * p.r + k₁ * d with hx₁
    set x₂ := φ₂ * p.σ + j₂ * p.r + k₂ * d with hx₂
    have next : ∀ {c₀ : ℝ} (k : ℤ), (∀ k : ℤ, c₀ + k * d ∈ T) → c₀ + k * d + d ∈ T := by
      intro c₀ k hmem
      have e : c₀ + k * d + d = c₀ + ((k + 1 : ℤ) : ℝ) * d := by push_cast; ring
      rw [e]; exact hmem _
    -- a crossing forces the bands to overlap
    have near : ∀ (s t : ℝ) (e : Side) (m : ℤ), A.passage.crossesAt B.passage s t e →
        s < X → t < Y → deck m (A.u s) = B.u t → |x₁ + m * p.r - x₂| < d := by
      intro s t e m hq hsX htY hm
      obtain ⟨hs0, ht0⟩ := pos1 hq
      obtain ⟨xs, hxs⟩ := exists_stretch hX0 (t := s) ⟨hs0, hsX⟩
      obtain ⟨xt, hxt⟩ := exists_stretch hY0 (t := t) ⟨ht0, htY⟩
      have g1 := germ_stretch hX0 A.u xs
      have g2 := germ_stretch hY0 B.u xt
      rw [hxs] at g1
      rw [hxt] at g2
      have hxp : XP (ex b₁) (ex b₂) xs xt :=
        XP.germ (Germ.symm g1) (Germ.symm g2) (XP.of_cross (a := A.passage) (b := B.passage)
          (q := (s, t)) ⟨e, hq⟩)
      refine near_bands hGr (hmem1 k₁) (next k₁ hmem1) (hmem2 k₂) (next k₂ hmem2)
        hb₁c hb₂c u1 d1 u2 d2 (s := xs) (t := xt) ?_ hxp
      show deck m (A.u (IGBlueprint.Lib.N29_12Fin.stretch X xs)) =
        B.u (IGBlueprint.Lib.N29_12Fin.stretch Y xt)
      rw [hxs, hxt]
      exact hm
    have n1 := abs_lt.1 (near s t e m hc hsX htY hm)
    have n2 := abs_lt.1 (near s' t' e' m' hc' hsX' htY' hm')
    have h4 : ((m : ℝ) - m') * p.r < 1 * p.r := by nlinarith [n1.2, n2.1]
    have h5 : (-1 : ℝ) * p.r < ((m : ℝ) - m') * p.r := by nlinarith [n1.1, n2.2]
    have h6 : (m : ℝ) - m' < 1 := lt_of_mul_lt_mul_right h4 hr.le
    have h7 : (-1 : ℝ) < (m : ℝ) - m' := lt_of_mul_lt_mul_right h5 hr.le
    have h8 : m - m' < 1 := by exact_mod_cast h6
    have h9 : -1 < m - m' := by exact_mod_cast h7
    omega
  have turns : ∀ s t e, A.passage.crossesAt B.passage s t e → ∃ m : ℤ, deck m (A.u s) = B.u t := by
    intro s t e hc
    have he : Complex.exp (A.u s) = Complex.exp (B.u t) := hc.1.2.2
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 he.symm
    refine ⟨j, ?_⟩
    rw [hj]
    unfold deck fullTurn
    push_cast
    ring
  by_cases hex : ∃ s t e, A.passage.crossesAt B.passage s t e
  · obtain ⟨s, t, e, h2⟩ := hex
    refine ⟨e, fun s' t' e' h2' => ?_⟩
    obtain ⟨m, hm⟩ := turns s t e h2
    obtain ⟨m', hm'⟩ := turns s' t' e' h2'
    have hmm := main s t e s' t' e' h2 h2' m m' hm hm'
    subst hmm
    exact (key m s' t' e' hm' h2').unique (key m s t e hm h2)
  · exact ⟨Side.left, fun s t e' h2 => absurd ⟨s, t, e', h2⟩ hex⟩

end IGBlueprint.PrintedIV
