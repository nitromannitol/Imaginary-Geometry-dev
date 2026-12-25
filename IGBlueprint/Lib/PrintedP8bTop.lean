import IGBlueprint.Lib.PrintedP8bStay

/-!
# A path does not come back across a line after a contact (log plane)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedIV.Top

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {A B R ρ b : ℝ → ℂ}

/-- The translate by `n` turns. -/
def tr (n : ℤ) (f : ℝ → ℂ) : ℝ → ℂ := fun t => deck n (f t)

theorem tr_zero (f : ℝ → ℂ) : tr 0 f = f := by
  funext t; simp [tr, deck]

theorem tr_tr (m n : ℤ) (f : ℝ → ℂ) : tr m (tr n f) = tr (n + m) f := by
  funext t; simp only [tr, deck]; push_cast; ring

theorem tr_line (hA : ProperLine A) (n : ℤ) : ProperLine (tr n A) := by
  have e : tr n A = fun t => A t + ((2 * π * n : ℝ) : ℂ) * Complex.I := funext fun t => deck_eq n _
  have hre : Complex.re ∘ tr n A = Complex.re ∘ A := by funext t; rw [e]; simp
  refine ⟨?_, ?_, by rw [hre]; exact hA.lo, by rw [hre]; exact hA.hi⟩
  · rw [e]; exact hA.cont.add continuous_const
  · rw [e]; exact fun x y h => hA.inj (add_right_cancel h)

theorem tr_sides (hA : ProperLine A) (m n : ℤ) (q : ℂ) :
    (deck n q ∈ upSet (tr (m + n) A) ↔ q ∈ upSet (tr m A)) ∧
      (deck n q ∈ downSet (tr (m + n) A) ↔ q ∈ downSet (tr m A)) := by
  rw [deck_eq]
  refine sides_translate (tr_line hA m) (tr_line hA (m + n))
    (w := ((2 * π * n : ℝ) : ℂ) * Complex.I) ?_ q
  rw [← range_comp]
  refine congrArg range (funext fun t => ?_)
  show deck (m + n) (A t) = deck m (A t) + ((2 * π * n : ℝ) : ℂ) * Complex.I
  unfold deck fullTurn; push_cast; ring

/-- A line disjoint from its translates lies below the next one. -/
theorem tr_above (hA : ProperLine A) (hd : ∀ n : ℤ, n ≠ 0 → Disjoint (range A) (range (tr n A))) :
    range (tr 1 A) ⊆ upSet A := by
  obtain ⟨hU, hD, hdis, hcov, -, -, ⟨Y, hY⟩, ⟨Y', hY'⟩⟩ := hA.sides
  have hsub : range (tr 1 A) ⊆ upSet A ∪ downSet A := by
    rw [hcov]; exact (hd 1 one_ne_zero).symm.subset_compl_right
  refine ((isPreconnected_range (tr_line hA 1).cont).subset_or_subset hU hD hdis
    hsub).resolve_right fun h => ?_
  have h1 : downSet (tr 1 A) ⊆ downSet A :=
    down_sub_of_down (tr_line hA 1) hA (h.trans subset_closure)
  have h2 : ∀ q ∈ downSet A, deck 1 q ∈ downSet A := fun q hq => by
    refine h1 ?_
    have := (tr_sides hA 0 1 q).2.2 (by rwa [tr_zero])
    simpa using this
  have h3 : ∀ n : ℕ, deck n ((Y' : ℂ) * Complex.I) ∈ downSet A := by
    intro n
    induction n with
    | zero => simpa [deck] using hY' Y' le_rfl
    | succ n ih =>
      have e : deck ((n + 1 : ℕ) : ℤ) ((Y' : ℂ) * Complex.I) =
          deck 1 (deck (n : ℤ) ((Y' : ℂ) * Complex.I)) := by
        unfold deck; push_cast; ring
      rw [e]; exact h2 _ ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((Y - Y') / (2 * π))
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  have e : deck (n : ℤ) ((Y' : ℂ) * Complex.I) = ((Y' + 2 * π * n : ℝ) : ℂ) * Complex.I := by
    rw [deck_eq]; push_cast; ring
  have h4 := h3 n
  rw [e] at h4
  exact Set.disjoint_left.1 hdis (hY _ (by linarith)) h4

/-- If `B` is above `A`, then `A` is below `B`. -/
theorem below (hA : ProperLine A) (hB : ProperLine B) (h : range B ⊆ upSet A) :
    range A ⊆ downSet B := by
  obtain ⟨-, -, -, hcov, -⟩ := hA.sides
  obtain ⟨-, -, -, hcov', -⟩ := hB.sides
  have h1 := down_sub_of_up hA hB (h.trans subset_closure)
  intro z hz
  have h2 : z ∉ range B := fun h3 => by
    have := h h3; exact (hcov ▸ Or.inl this : z ∈ (range A)ᶜ) hz
  have h3 : z ∈ upSet B ∪ downSet B := by rw [hcov']; exact h2
  refine h3.resolve_left fun h4 => ?_
  obtain ⟨hU, -, hdis, -⟩ := hB.sides
  exact Set.disjoint_left.1 (hdis.closure_right hU) h4
    (closure_mono h1 (hA.subset_closure_sides hz).2)

/-- If `B` is below `A`, then `A` is above `B`. -/
theorem above (hA : ProperLine A) (hB : ProperLine B) (h : range B ⊆ downSet A) :
    range A ⊆ upSet B := by
  obtain ⟨-, -, -, hcov, -⟩ := hA.sides
  obtain ⟨-, hD, hdis, hcov', -⟩ := hB.sides
  have h1 := up_sub hB hA (down_sub_of_down hB hA (h.trans subset_closure))
  intro z hz
  have h2 : z ∉ range B := fun h3 => by
    have := h h3; exact (hcov ▸ Or.inr this : z ∈ (range A)ᶜ) hz
  have h3 : z ∈ upSet B ∪ downSet B := by rw [hcov']; exact h2
  refine h3.resolve_right fun h4 => ?_
  exact Set.disjoint_left.1 (hdis.symm.closure_right hD) h4
    (closure_mono h1 (hA.subset_closure_sides hz).1)

section Order

variable (hA : ProperLine A) (hd : ∀ n : ℤ, n ≠ 0 → Disjoint (range A) (range (tr n A)))
include hA hd

theorem succ_above (m : ℤ) : range (tr (m + 1) A) ⊆ upSet (tr m A) := by
  rintro _ ⟨t, rfl⟩
  have h := (tr_sides hA 0 m (tr 1 A t)).1.2 (by rw [tr_zero]; exact tr_above hA hd ⟨t, rfl⟩)
  have e : deck m (tr 1 A t) = tr (m + 1) A t := by
    unfold tr deck; push_cast; ring
  rwa [e, zero_add] at h

theorem down_mono : Monotone fun m : ℤ => downSet (tr m A) :=
  monotone_int_of_le_succ fun m =>
    down_sub_of_up (tr_line hA m) (tr_line hA (m + 1))
      ((succ_above hA hd m).trans subset_closure)

theorem up_anti {m n : ℤ} (h : m ≤ n) : upSet (tr n A) ⊆ upSet (tr m A) :=
  up_sub (tr_line hA m) (tr_line hA n) (down_mono hA hd h)

/-- A line disjoint from all translates lies between two consecutive ones. -/
theorem between (hR : ProperLine R) (hdR : ∀ n : ℤ, Disjoint (range R) (range (tr n A))) :
    ∃ c : ℤ, range R ⊆ upSet (tr c A) ∧ range R ⊆ downSet (tr (c + 1) A) := by
  have G : Grid 1 (range ((↑) : ℤ → ℝ)) (fun t => tr ⌊t⌋ A) := by
    refine ⟨one_pos, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; simp only [Int.floor_intCast]; exact tr_line hA n
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
      simp only [Int.floor_intCast]
      exact down_mono hA hd (by exact_mod_cast h)
    · rintro _ ⟨m, rfl⟩ n
      exact ⟨m + n, by push_cast; ring⟩
    · rintro _ ⟨m, rfl⟩ n s
      have e : (m : ℝ) + n * 1 = ((m + n : ℤ) : ℝ) := by push_cast; ring
      simp only [e, Int.floor_intCast]
      unfold tr deck; push_cast; ring
  obtain ⟨M, hM⟩ := G.escape (t := 0) ⟨0, by simp⟩ (R 0)
  have e : ∀ n : ℤ, ⌊(0 : ℝ) + n * 1⌋ = n := fun n => by simp
  simp only [e] at hM
  have hbdd : ∀ n, R 0 ∈ upSet (tr n A) → n ≤ M := fun n hn => by
    by_contra h
    obtain ⟨-, -, hdis, -⟩ := (tr_line hA n).sides
    exact Set.disjoint_left.1 hdis hn ((hM n).2 (by omega))
  obtain ⟨c, hc, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => R 0 ∈ upSet (tr n A))
    ⟨M, hbdd⟩ ⟨-M, (hM (-M)).1 le_rfl⟩
  have hside : ∀ n, range R ⊆ upSet (tr n A) ∨ range R ⊆ downSet (tr n A) := fun n => by
    obtain ⟨hU, hD, hdis, hcov, -⟩ := (tr_line hA n).sides
    exact (isPreconnected_range hR.cont).subset_or_subset hU hD hdis
      (by rw [hcov]; exact (hdR n).subset_compl_right)
  refine ⟨c, (hside c).resolve_right fun h => ?_, (hside (c + 1)).resolve_left fun h => ?_⟩
  · obtain ⟨-, -, hdis, -⟩ := (tr_line hA c).sides
    exact Set.disjoint_left.1 hdis hc (h ⟨0, rfl⟩)
  · have := hmax _ (h ⟨0, rfl⟩)
    omega

end Order

/-- The path cannot leave the region between `A` and a line `ρ` which it may not switch. -/
theorem sink (e : Side) (hA : ProperLine A) (hρ : ProperLine ρ) (hb : Continuous b)
    (h2 : range A ⊆ sd1 ρ e.opp)
    (h3 : ∀ n : ℤ, n ≠ 0 → range (tr n A) ⊆ sd1 A e.opp ∨ range (tr n A) ⊆ sd1 ρ e)
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range A)
    (harcρ : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range ρ)
    (hcr : ∀ u, b u ∈ range A → ¬ Switches b (sd1 A e) (sd1 A e.opp) u)
    (hcrρ : ∀ u, b u ∈ range ρ → ¬ Switches b (sd1 ρ e.opp) (sd1 ρ e) u)
    {t : ℝ} (ht : b t ∈ range A) (hon : ∀ᶠ u in 𝓝 t, b u ∈ closure (sd1 A e))
    {t' : ℝ} (htt : t < t') (n : ℤ) (h' : b t' ∈ range (tr n A)) :
    ¬ Switches b (sd1 (tr n A) e.opp) (sd1 (tr n A) e) t' := by
  have hopp : e.opp.opp = e := by cases e <;> rfl
  obtain ⟨hS, hS', hdis, hcov⟩ := (pair_sd A e).props hA
  obtain ⟨-, hT', hdisρ, hcovρ⟩ := (pair_sd ρ e).props hρ
  have hcl : range A ⊆ closure (sd1 A e) := by
    intro z hz
    cases e
    exacts [(hA.subset_closure_sides hz).1, (hA.subset_closure_sides hz).2]
  have hout : ∀ z ∈ closure (sd1 A e), z ∉ sd1 A e.opp := fun z hz =>
    Set.disjoint_left.1 (hdis.closure_left hS') hz
  have key1 : ∀ u, t < u → b u ∈ closure (sd1 A e) := by
    intro u htu
    by_contra h
    have hu : b u ∈ sd1 A e.opp := by
      have h4 : b u ∈ sd1 A e ∪ sd1 A e.opp := by rw [hcov]; exact fun h4 => h (hcl h4)
      exact h4.resolve_left fun h5 => h (subset_closure h5)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hon
    have hnear : ∀ y ∈ Icc (t - ε / 2) t, b y ∈ closure (sd1 A e) := fun y hy =>
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    by_cases hex : ∃ y ∈ Icc (t - ε / 2) t, b y ∈ sd1 A e
    · obtain ⟨y, hy, hyS⟩ := hex
      obtain ⟨t0, -, h0, hsw⟩ := exists_switch hA hb harc (pair_sd A e)
        (lt_of_le_of_lt hy.2 htu) hyS hu
      exact hcr t0 h0 hsw
    · refine harc (t - ε / 2) t (by linarith) ?_
      rintro _ ⟨y, hy, rfl⟩
      by_contra h6
      have h7 : b y ∈ sd1 A e ∪ sd1 A e.opp := by rw [hcov]; exact h6
      exact hex ⟨y, hy, h7.resolve_right (hout _ (hnear y hy))⟩
  have houtρ : ∀ z ∈ closure (sd1 ρ e.opp), z ∉ sd1 ρ e := by
    obtain ⟨hP, hQ, hd', -⟩ := (pair_sd ρ e).props hρ
    exact fun z hz h => Set.disjoint_left.1 (hd'.symm.closure_left hP) hz h
  have key2 : ∀ u, t < u → b u ∈ closure (sd1 ρ e.opp) := by
    intro u htu
    by_contra h
    have hu : b u ∈ sd1 ρ e := by
      have h4 : b u ∈ sd1 ρ e ∪ sd1 ρ e.opp := by
        rw [hcovρ]
        intro h4
        refine h ?_
        obtain h5 := hρ.subset_closure_sides h4
        cases e
        exacts [h5.2, h5.1]
      exact h4.resolve_right fun h5 => h (subset_closure h5)
    have P := pair_sd ρ e.opp
    rw [hopp] at P
    obtain ⟨t0, -, h0, hsw⟩ := exists_switch hρ hb harcρ P htu (h2 ht) hu
    exact hcrρ t0 h0 hsw
  intro hsw
  rcases eq_or_ne n 0 with rfl | hn
  · rw [tr_zero] at hsw
    have hev : ∀ᶠ u in 𝓝[<] t', t < u :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htt)
    obtain ⟨u, hu, htu⟩ := (hsw.1.and_eventually hev).exists
    exact hout _ (key1 u htu) hu
  · rcases h3 n hn with h | h
    · exact hout _ (key1 t' htt) (h h')
    · exact houtρ _ (key2 t' htt) (h h')

/-- **The topological step.** `A` and `R` are two lines whose translates never meet them, `A`
may be switched by the path only from side `e.opp` to side `e`, and `R` only the other way. A path
which stays on side `e` of `A` around a meeting does not switch any translate of `A` afterwards. -/
theorem stays (e : Side) (hA : ProperLine A) (hR : ProperLine R) (hb : Continuous b)
    (hAA : ∀ n : ℤ, n ≠ 0 → Disjoint (range A) (range (tr n A)))
    (hAR : ∀ n : ℤ, Disjoint (range R) (range (tr n A)))
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range A)
    (harcR : ∀ (j : ℤ) (u v), u < v → ¬ b '' Icc u v ⊆ range (tr j R))
    (hcr : ∀ u, b u ∈ range A → ¬ Switches b (sd1 A e) (sd1 A e.opp) u)
    (hcrR : ∀ (j : ℤ) (u), b u ∈ range (tr j R) →
      ¬ Switches b (sd1 (tr j R) e.opp) (sd1 (tr j R) e) u)
    {t : ℝ} (ht : b t ∈ range A) (hon : ∀ᶠ u in 𝓝 t, b u ∈ closure (sd1 A e))
    {t' : ℝ} (htt : t < t') (n : ℤ) (h' : b t' ∈ range (tr n A)) :
    ¬ Switches b (sd1 (tr n A) e.opp) (sd1 (tr n A) e) t' := by
  obtain ⟨c, hc1, hc2⟩ := between hA hAA hR hAR
  have move : ∀ j : ℤ, range (tr j R) ⊆ upSet (tr (c + j) A) ∧
      range (tr j R) ⊆ downSet (tr (c + 1 + j) A) := fun j => by
    constructor
    · rintro _ ⟨s, rfl⟩
      exact (tr_sides hA c j _).1.2 (hc1 ⟨s, rfl⟩)
    · rintro _ ⟨s, rfl⟩
      exact (tr_sides hA (c + 1) j _).2.2 (hc2 ⟨s, rfl⟩)
  cases e
  · have m := move (-c)
    have e1 : c + -c = 0 := by ring
    have e2 : c + 1 + -c = 1 := by ring
    rw [e1, e2, tr_zero] at m
    refine sink .left hA (tr_line hR (-c)) hb (below hA (tr_line hR _) m.1) (fun k hk => ?_)
      harc (harcR _) hcr (hcrR _) ht hon htt n h'
    rcases lt_or_gt_of_ne hk with h | h
    · left
      have h4 := below (tr_line hA k) (tr_line hA (k + 1)) (succ_above hA hAA k)
      have h5 := down_mono hA hAA (show k + 1 ≤ 0 by omega)
      simp only [tr_zero] at h5
      exact h4.trans h5
    · right
      exact above (tr_line hA k) (tr_line hR _)
        (m.2.trans (down_mono hA hAA (show (1 : ℤ) ≤ k by omega)))
  · have m := move (-c - 1)
    have e1 : c + (-c - 1) = -1 := by ring
    have e2 : c + 1 + (-c - 1) = 0 := by ring
    rw [e1, e2, tr_zero] at m
    refine sink .right hA (tr_line hR (-c - 1)) hb (above hA (tr_line hR _) m.2) (fun k hk => ?_)
      harc (harcR _) hcr (hcrR _) ht hon htt n h'
    rcases lt_or_gt_of_ne hk with h | h
    · right
      exact below (tr_line hA k) (tr_line hR _)
        (m.1.trans (up_anti hA hAA (show k ≤ -1 by omega)))
    · left
      have h4 := succ_above hA hAA (k - 1)
      have h5 := up_anti hA hAA (show (0 : ℤ) ≤ k - 1 by omega)
      rw [sub_add_cancel] at h4
      rw [tr_zero] at h5
      exact h4.trans h5

end IGBlueprint.PrintedIV.Top
