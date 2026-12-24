import IGBlueprint.Lib.N80_5FinAppCor
import IGBlueprint.Lib.N80_5FinMnlRep

/-! # Node 80.5: `LevelApproach` for the right lift of the ray

`LevelApproach` is false as it stands, because the lift of the ray is free (`levelApproach_reads` in
`N80_5FinAppLft`). `LevelApproachT` is the same text under the repaired premises `UnderExitT` of
`N80_5FinMnlRep` (the ray is on the right lift). It follows (`levelApproach`) from two pieces:
`LevelClockT`, which speaks only of the times of the level cuts, and `LiftReadT`, which says that the ray
on the right lift is known, up to a level, from the level cut. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinApp

open IGBlueprint IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinMnl
open IGBlueprint.Lib.N20_0 (planeCont planeContinuous measurable_planeContinuous planeContinuous_cont)

/-- The ray (with its lift) up to the time of a level cut is known from the cut. -/
def LiftRead (p : PairParameters) {M : OuterObservation} (s : ℕ → ℝ) (P : Measure (markedHistory M))
    (a : markedHistory M → PlaneRay) : Prop :=
  ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    ∀ i, ∃ ρ : AnnularCut → PlaneRay, Measurable ρ ∧
      ∀ᵐ x ∂P, (a x).absolute (K i x).time = ρ (K i x)

/-- The times of the level cuts. The time of a level of larger modulus is known from a cut of smaller
modulus; the times fall as the modulus grows, tend to `-∞`, lie after the first listed time for moduli
below that of the first listed cut, and leave no gap from that time backwards. -/
def Clock (p : PairParameters) {M : OuterObservation} (s : ℕ → ℝ) (P : Measure (markedHistory M)) :
    Prop :=
  ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    (∀ i j : LevelIndex s, i.1.2 ≤ j.1.2 → ∃ t : AnnularCut → ℝ, Measurable t ∧
      ∀ᵐ x ∂P, (K j x).time = t (K i x)) ∧
    ∀ᵐ x ∂P, (∀ i j : LevelIndex s, i.1.2 ≤ j.1.2 → (K j x).time ≤ (K i x).time) ∧
      (∀ i : LevelIndex s, (i.1.2 : ℝ) < s 0 → (x.1 0).time < (K i x).time) ∧
      (∀ t : ℝ, ∃ i, (K i x).time ≤ t) ∧
      ∀ t u : ℝ, t ≤ (x.1 0).time → t < u → ∃ i, t < (K i x).time ∧ (K i x).time < u

/-- The conclusion of `LevelApproach`. -/
def Approach (p : PairParameters) {M : OuterObservation} (s : ℕ → ℝ) (P : Measure (markedHistory M))
    (a : markedHistory M → PlaneRay) (H : markedHistory M → Fld (win (pt ⁻¹' M.region)))
    (τ : PlaneRay → ℝ) : Prop :=
  ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    ∃ idx : ℕ → markedHistory M → LevelIndex s,
      (∀ n i (E : Set (ExitPair (win (pt ⁻¹' M.region)))),
        MeasurableSet[readSigma (stopLaw P a H) (stopRead τ)] E →
        Known P (MeasurableSpace.comap (K i) inferInstance) {x | (a x, H x) ∈ E ∧ idx n x = i}) ∧
      ∀ᵐ x ∂P, (∀ n, (idx 0 x).1.2 ≤ (idx n x).1.2) ∧
        (∀ n, τ (a x) ≤ (K (idx n x) x).time) ∧
        Tendsto (fun n => (K (idx n x) x).time) atTop (𝓝 (τ (a x)))

/-- `Approach` has the words of `LevelApproach`. -/
theorem levelApproach_iff (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) :
    LevelApproach p T ↔ UnderExit p T fun _ s P _ a _ H τ => Approach p s P a H τ := Iff.rfl

/-- The levels of the grid number `n`. -/
def grid (δ : ℚ) (n m : ℕ) : ℚ := δ / 2 ^ n * (m + 1)

theorem grid_pos {δ : ℚ} (hδ : 0 < δ) (n m : ℕ) : 0 < grid δ n m := by unfold grid; positivity

theorem grid_mono {δ : ℚ} (hδ : 0 < δ) (n : ℕ) {m k : ℕ} (h : m ≤ k) : grid δ n m ≤ grid δ n k := by
  have h1 : (m : ℚ) ≤ k := by exact_mod_cast h
  unfold grid
  gcongr

theorem grid_inj {δ : ℚ} (hδ : 0 < δ) (n : ℕ) {m k : ℕ} (h : grid δ n m = grid δ n k) : m = k := by
  have h1 : δ / 2 ^ n ≠ 0 := by positivity
  have h2 := mul_left_cancel₀ h1 h
  have h3 : (m : ℚ) = k := by linarith
  exact_mod_cast h3

theorem grid_succ (δ : ℚ) (n m : ℕ) : grid δ n (m + 1) = grid δ n m + δ / 2 ^ n := by
  unfold grid; push_cast; ring

theorem grid_refine (δ : ℚ) (n m : ℕ) : grid δ 0 m = grid δ n (2 ^ n * (m + 1) - 1) := by
  have h : 1 ≤ 2 ^ n * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold grid
  rw [Nat.cast_sub h]
  push_cast
  field_simp
  ring

/-- **The approach on one fibre.** -/
theorem approach_fibre (p : PairParameters) {M : OuterObservation} {s : ℕ → ℝ}
    {P : Measure (markedHistory M)} (hs0 : 0 < s 0) (hsT : Tendsto s atTop atTop)
    {V : Window} {a : markedHistory M → PlaneRay} (hV : (0 : ℂ) ∈ points V) (ha : AEMeasurable a P)
    (hax : ∀ᵐ x ∂P, RayAt V (x.1 0).time ((x.1 0).geometricRay) (a x))
    {H : markedHistory M → Fld (win (pt ⁻¹' M.region))} (hH : Measurable H) {τ : PlaneRay → ℝ}
    (hτ : exitStop V (P.map (fun x => (a x, H x))) τ) (hclk : Clock p s P)
    (hread : LiftRead p s P a) : Approach p s P a H τ := by
  intro K hK
  obtain ⟨hnest, hclock⟩ := hclk K hK
  have hpair : AEMeasurable (fun x => (a x, H x)) P := ha.prodMk hH.aemeasurable
  have hacont : ∀ᵐ x ∂P, a x ∈ planeCont := hax.mono fun x h =>
    rayAt_cont (p.seed 0) h
  -- the stop comes before the first listed time
  have hτle : ∀ᵐ x ∂P, τ (a x) ≤ (x.1 0).time := by
    have h1 : ∀ᵐ x ∂P, τ (a x) ≤ (a x).exitTime V := ae_of_ae_map hpair hτ.2
    filter_upwards [h1, hax] with x h2 h3
    obtain ⟨u, hu, hout⟩ := h3.2.2.2
    refine h2.trans (le_trans ?_ hu)
    by_contra h4
    have h5 := (not_le.1 h4).le
    refine h4 (N22_1Fin.exitTime_le hV h3.2.1.1.1 ?_)
    rw [h3.2.2.1 u h5]; exact hout
  -- the stop reads the stopped ray
  have hfst : (P.map (fun x => (a x, H x))).map Prod.fst = P.map a := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]; rfl
  have hstop : ∀ t, ∃ B : Set PlaneRay, MeasurableSet B ∧
      ∀ᵐ x ∂P, τ (a x) ≤ t ↔ (a x).absolute t ∈ B := by
    intro t
    obtain ⟨A, hA, h1⟩ := hτ.1.2 t
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
    rw [hfst] at h1
    exact ⟨B, hB, ae_of_ae_map ha h1⟩
  -- the ray up to a level, from the cut
  have hray : ∀ i, ∃ r : markedHistory M → PlaneRay,
      Measurable[MeasurableSpace.comap (K i) inferInstance] r ∧ (∀ x, r x ∈ planeCont) ∧
      ∀ᵐ x ∂P, (a x).absolute (K i x).time = r x := by
    intro i
    obtain ⟨ρ, hρ, h1⟩ := hread K hK i
    refine ⟨fun x => planeContinuous (ρ (K i x)),
      (measurable_planeContinuous.comp hρ).comp (comap_measurable _), fun x => planeContinuous_cont _, ?_⟩
    filter_upwards [h1, hacont] with x h2 h3
    have h4 : (a x).absolute (K i x).time ∈ planeCont :=
      ⟨⟨h3.1.1.comp (continuous_const.min continuous_id),
        h3.1.2.comp (continuous_const.min continuous_id)⟩,
        h3.2.comp (continuous_const.min continuous_id)⟩
    rw [h2] at h4 ⊢
    exact (if_pos h4).symm
  have htime : ∀ i, Measurable[MeasurableSpace.comap (K i) inferInstance] fun x => (K i x).time := by
    intro i
    have h1 : Measurable fun J : AnnularCut => J.time :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable _)
    exact h1.comp (comap_measurable _)
  -- the grid
  obtain ⟨δ, hδ0, hδ1⟩ := exists_rat_btwn hs0
  have hδ : 0 < δ := by exact_mod_cast hδ0
  have hk : ∀ q : ℚ, ∃ k, (q : ℝ) < s k := fun q => (hsT.eventually_gt_atTop _).exists
  choose k hk using hk
  let κ : ℕ → ℕ → LevelIndex s := fun n m =>
    ⟨(k (grid δ n m), grid δ n m), by exact_mod_cast grid_pos hδ n m, hk _⟩
  have hκ2 : ∀ n m, (κ n m).1.2 = grid δ n m := fun _ _ => rfl
  have hκinj : ∀ n m j, κ n m = κ n j → m = j := fun n m j h =>
    grid_inj hδ n (by rw [← hκ2 n m, ← hκ2 n j, h])
  let Good : ℕ → markedHistory M → ℕ → Prop := fun n x m => (K (κ n (m + 1)) x).time ≤ τ (a x)
  let N : ℕ → markedHistory M → ℕ := fun n x => if h : ∃ m, Good n x m then Nat.find h else 0
  have hN : ∀ᵐ x ∂P, ∀ n, τ (a x) < (K (κ n (N n x)) x).time ∧
      (K (κ n (N n x + 1)) x).time ≤ τ (a x) ∧
      ∀ m, τ (a x) < (K (κ n m) x).time → m ≤ N n x := by
    filter_upwards [hclock, hτle] with x hx hle n
    obtain ⟨hanti, hfirst, hlow, -⟩ := hx
    have hex : ∃ m, Good n x m := by
      obtain ⟨i, hi⟩ := hlow (τ (a x))
      obtain ⟨m, hm⟩ := exists_nat_gt (i.1.2 / (δ / 2 ^ n))
      refine ⟨m, (hanti i (κ n (m + 1)) ?_).trans hi⟩
      have h1 : (0 : ℚ) < δ / 2 ^ n := by positivity
      rw [div_lt_iff₀ h1] at hm
      rw [hκ2]; unfold grid; push_cast
      nlinarith
    have e : N n x = Nat.find hex := dif_pos hex
    have h2 : (K (κ n (N n x + 1)) x).time ≤ τ (a x) := by rw [e]; exact Nat.find_spec hex
    refine ⟨?_, h2, fun m hm => ?_⟩
    · rcases Nat.eq_zero_or_pos (N n x) with h | h
      · rw [h]
        refine hle.trans_lt (hfirst _ ?_)
        rw [hκ2]
        have h3 : grid δ n 0 ≤ δ := by
          unfold grid
          rw [Nat.cast_zero, zero_add, mul_one]
          exact div_le_self hδ.le (one_le_pow₀ (by norm_num))
        exact lt_of_le_of_lt (by exact_mod_cast h3) hδ1
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have h3 : ¬ Good n x j := Nat.find_min hex (by rw [← e, hj]; exact Nat.lt_succ_self j)
        rw [hj]; exact not_le.1 h3
    · by_contra h3
      have h4 : N n x + 1 ≤ m := not_le.1 h3
      exact absurd hm (not_lt.2 ((hanti (κ n (N n x + 1)) (κ n m)
        (by rw [hκ2, hκ2]; exact grid_mono hδ n h4)).trans h2))
  refine ⟨fun n x => κ n (N n x), fun n i E hE => ?_, ?_⟩
  · -- the choice and the reading are known from the level
    have hEk : Known (stopLaw P a H) (observed (stopRead τ)) E := readSigma_known hE
    obtain ⟨A, hA, h1⟩ := hEk
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
    have h1' : ∀ᵐ x ∂P, (a x, H x) ∈ E ↔ (τ (a x), (a x).absolute (τ (a x))) ∈ C :=
      ae_of_ae_map hpair h1
    by_cases hi : ∃ m, i = κ n m
    · obtain ⟨m, rfl⟩ := hi
      obtain ⟨r, hr, hrc, hra⟩ := hray (κ n m)
      have h2 := stop_event (P := P) hstop (htime (κ n m)) hr hrc hra hC
      obtain ⟨t, ht, h3⟩ := hnest (κ n m) (κ n (m + 1))
        (by rw [hκ2, hκ2]; exact grid_mono hδ n (Nat.le_succ m))
      have hS : Measurable[MeasurableSpace.comap (K (κ n m)) inferInstance]
          fun x => t (K (κ n m) x) := ht.comp (comap_measurable _)
      have h4 := stop_lt_of_le (P := P) hstop (htime (κ n m)) hr hrc hra hS (by
        filter_upwards [h3, hclock] with x h5 h6
        rw [← h5]
        exact h6.1 _ _ (by rw [hκ2, hκ2]; exact grid_mono hδ n (Nat.le_succ m)))
      refine kn_congr (h2.inter h4.compl) ?_
      filter_upwards [h1', hN, h3, hclock] with x h5 h6 h7 h8
      show ((a x, H x) ∈ E ∧ κ n (N n x) = κ n m) ↔
        ((τ (a x), (a x).absolute (τ (a x))) ∈ C ∧ τ (a x) < (K (κ n m) x).time) ∧
          ¬ τ (a x) < t (K (κ n m) x)
      rw [h5, ← h7, and_assoc]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h9
        rw [← hκinj n _ _ h9]
        exact ⟨(h6 n).1, not_lt.2 (h6 n).2.1⟩
      · rintro ⟨h9, h10⟩
        have h11 := (h6 n).2.2 m h9
        rcases h11.lt_or_eq with h12 | h12
        · refine absurd ((h6 n).1.trans_le (h8.1 (κ n (m + 1)) (κ n (N n x)) ?_)) h10
          rw [hκ2, hκ2]; exact grid_mono hδ n h12
        · rw [h12]
    · refine kn_congr (@MeasurableSet.empty _ (kn _ P)) (ae_of_all _ fun x => ?_)
      exact ⟨fun h => (hi ⟨_, h.2.symm⟩).elim, fun h => h.elim⟩
  · filter_upwards [hN, hclock, hτle] with x hx hcl hle
    refine ⟨fun n => ?_, fun n => (hx n).1.le, ?_⟩
    · rw [hκ2, hκ2, grid_refine δ n]
      refine grid_mono hδ n ((hx n).2.2 _ ?_)
      have e : κ n (2 ^ n * (N 0 x + 1) - 1) = κ 0 (N 0 x) := by
        have h1 := grid_refine δ n (N 0 x)
        refine Subtype.ext (Prod.ext ?_ h1.symm)
        show k _ = k _
        rw [h1]
      rw [e]; exact (hx 0).1
    · refine tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun n => hu.trans (hx n).1,
        fun u hu => ?_⟩
      obtain ⟨i, hi1, hi2⟩ := hcl.2.2.2 _ u hle hu
      obtain ⟨j, hj1, hj2⟩ := hcl.2.2.2 _ _ hle hi1
      have hij : i.1.2 < j.1.2 := by
        by_contra h
        exact absurd hj2 (not_lt.2 (hcl.1 j i (not_lt.1 h)))
      have h1 : Tendsto (fun n : ℕ => (δ : ℝ) / 2 ^ n) atTop (𝓝 0) := by
        have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (δ : ℝ)
        rw [mul_zero] at h2
        refine h2.congr fun n => ?_
        rw [one_div, inv_pow, div_eq_mul_inv]
      have h3 : (0 : ℝ) < (j.1.2 : ℝ) - i.1.2 := sub_pos.2 (by exact_mod_cast hij)
      filter_upwards [h1.eventually (gt_mem_nhds h3)] with n hn
      have hn' : δ / 2 ^ n < j.1.2 - i.1.2 := by exact_mod_cast hn
      have h4 : j.1.2 < grid δ n (N n x + 1) := by
        by_contra h
        exact absurd hj1 (not_lt.2 ((hcl.1 (κ n (N n x + 1)) j (not_lt.1 h)).trans (hx n).2.1))
      rw [grid_succ] at h4
      exact (hcl.1 i (κ n (N n x)) (by rw [hκ2]; linarith)).trans_lt hi2

/-- `LevelApproach`, repaired: the same conclusion under the premises `UnderExitT`. -/
def LevelApproachT (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitT p T fun _ s P _ a _ H τ => Approach p s P a H τ

/-- PIECE `LevelClockT`: the times of the level cuts. -/
def LevelClockT (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitT p T fun _ s P _ _ _ _ _ => Clock p s P

/-- PIECE `LiftReadT`: the ray on the right lift is known, up to a level, from the level cut. -/
def LiftReadT (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitT p T fun _ s P _ a _ _ _ => LiftRead p s P a

theorem level_pos {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {μ : ℕ → Measure AnnularCut}
    (h : selectedTransitions p M s μ) : 0 < s 0 := by
  have := (h.2.2.1 0).1
  obtain ⟨I, hI⟩ := (h.2.2.1 0).2.exists
  have h1 := hI.1.2.2.2.1
  rw [hI.2.2.2.1] at h1; exact h1

/-- **`LevelApproach`, repaired, from its two pieces.** -/
theorem levelApproach (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hC : LevelClockT p T) (hL : LiftReadT p T) : LevelApproachT p T := by
  intro M hMg hMm s μ hsel R hR ζ hζ L hLk hRL hfib hT
  filter_upwards [hC M hMg hMm s μ hsel R hR ζ hζ L hLk hRL hfib hT,
    hL M hMg hMm s μ hsel R hR ζ hζ L hLk hRL hfib hT] with c h1 h2
  intro hdisk V a hV ha hax hlift m H hmd hH hgff hres τ hτ
  exact approach_fibre p (level_pos hsel) hsel.2.1 hV.1 ha hax hH hτ
    (h1 hdisk V a hV ha hax hlift m H hmd hH hgff hres τ hτ)
    (h2 hdisk V a hV ha hax hlift m H hmd hH hgff hres τ hτ)

end IGBlueprint.Lib.N80_5FinApp
