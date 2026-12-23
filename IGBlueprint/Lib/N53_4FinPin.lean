import IGBlueprint.Lib.N53_2FinRaw
import IGBlueprint.Lib.N53_2FinAcc

/-!
# Node 53.4: a later pinch is touched by the past from one side only

`Lns A P T`: a closed past `T` between the two walls `A` and `P`, which contains a wall from some time on. `Lns.one_side`: a common point `z` of the walls
which is not in `T` is not in a higher and in a lower translate of `T` at once. (Contacts of two ordered lines have the same order on both.)
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (Below deck_zero_comp deck_add mem_range_of_notMem)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N53_2Fin (deck_inj deck_zero' deck_neg' below_shift mid contact_t Ex side_loc)

/-- The past between the two walls. -/
structure Lns (A P : ℝ → ℂ) (T : Set ℂ) : Prop where
  hA : ProperLine A
  hP : ProperLine P
  AP : Below A P
  PB : Below P (deck 1 ∘ A)
  closed : IsClosed T
  down : ∀ z ∈ T, z ∉ downSet A
  up : ∀ z ∈ T, z ∉ upSet P
  tailA : ∀ u u', u ≤ u' → A u ∈ T → A u' ∈ T
  tailP : ∀ u u', u ≤ u' → P u ∈ T → P u' ∈ T

namespace Lns

variable {A P : ℝ → ℂ} {T : Set ℂ} (R : Lns A P T)
include R

theorem AA {m n : ℤ} (hmn : m ≤ n) : Below (deck m ∘ A) (deck n ∘ A) := N29_5Fin.below_deck R.hA (R.AP.trans R.PB) hmn
theorem lA (n : ℤ) : ProperLine (deck n ∘ A) := properLine_deck R.hA n
theorem lP (n : ℤ) : ProperLine (deck n ∘ P) := properLine_deck R.hP n
theorem sAP (n : ℤ) : Below (deck n ∘ A) (deck n ∘ P) := below_shift R.hA R.hP R.AP n
theorem sPA (n : ℤ) : Below (deck n ∘ P) (deck (n + 1) ∘ A) := by
  have := below_shift R.hP (R.lA 1) R.PB n
  rwa [show deck n ∘ deck 1 ∘ A = deck (n + 1) ∘ A from funext fun t => deck_add _ _ _] at this
theorem PP {m n : ℤ} (hmn : m < n) : Below (deck m ∘ P) (deck n ∘ P) := (R.sPA m).trans ((R.AA (by omega)).trans (R.sAP n))

/-- The points below `z` on the lower wall. -/
theorem down_chain {z : ℂ} {m : ℕ} (hz : z ∈ range A) (hz' : z ∈ range P) (hm : deck (-((m : ℤ) + 1)) z ∈ T) :
    (∀ j : ℕ, j ≤ m + 1 → ∃ u, A u = deck (-j) z) ∧ ∀ j : ℕ, j ≤ m → ∃ t, P t = deck (-j) z := by
  have e : ∀ (k : ℤ) (f : ℝ → ℂ) (u : ℝ), deck k (f u) = z → f u = deck (-k) z := fun k f u h => deck_inj k (by rw [h, deck_neg'])
  have h1 : z ∈ range (deck ((m : ℤ) + 1) ∘ A) := by
    obtain ⟨t, rfl⟩ := hz'
    have h2 : Below P (deck ((m : ℤ) + 1) ∘ A) := R.PB.trans (R.AA (by omega))
    have h3 : deck (-((m : ℤ) + 1)) (P t) ∈ range A := by
      refine mem_range_of_notMem R.hA (fun h => ?_) (R.down _ hm)
      have h4 := (N29_5Fin.side_deck R.hA 0 ((m : ℤ) + 1) (deck (-((m : ℤ) + 1)) (P t))).1
      rw [zero_add, deck_zero_comp, deck_neg'] at h4
      exact h2.down R.hP t |> fun _ => (h2.up (R.lA _) |> fun _ => absurd (h2.2 (h4.2 h)) (N29_5Fin.range_notMem_sides R.hP t).1)
    obtain ⟨u, hu⟩ := h3
    exact ⟨u, by show deck _ (A u) = _; rw [hu, deck_neg']⟩
  have h0 : z ∈ range (deck 0 ∘ A) := by rwa [deck_zero_comp]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨u, hu⟩ := mid (R.lA 0) (R.lA j) (R.lA _) (R.AA (by omega)) (R.AA (by omega)) h0 h1
    exact ⟨u, e j A u hu⟩
  · obtain ⟨u, hu⟩ := mid (R.lA 0) (R.lP j) (R.lA _) ((R.AA (by omega)).trans (R.sAP j)) ((R.sPA j).trans (R.AA (by omega))) h0 h1
    exact ⟨u, e j P u hu⟩

/-- The points above `z` on the upper wall. -/
theorem up_chain {z : ℂ} {m : ℕ} (hz : z ∈ range A) (hz' : z ∈ range P) (hm : deck ((m : ℤ) + 1) z ∈ T) :
    (∀ j : ℕ, j ≤ m + 1 → ∃ u, P u = deck j z) ∧ ∀ j : ℕ, j ≤ m → ∃ t, A t = deck j z := by
  have e : ∀ (k : ℤ) (f : ℝ → ℂ) (u : ℝ), deck (-k) (f u) = z → f u = deck k z := fun k f u h =>
    deck_inj (-k) (by rw [h, deck_add, neg_add_cancel, deck_zero'])
  have h1 : z ∈ range (deck (-((m : ℤ) + 1)) ∘ P) := by
    obtain ⟨t, rfl⟩ := hz
    have h2 : Below (deck (-((m : ℤ) + 1)) ∘ P) A := by
      have := (R.sPA (-((m : ℤ) + 1))).trans (R.AA (show -((m : ℤ) + 1) + 1 ≤ 0 by omega)); rwa [deck_zero_comp] at this
    have h3 : deck ((m : ℤ) + 1) (A t) ∈ range P := by
      refine mem_range_of_notMem R.hP (R.up _ hm) fun h => ?_
      have h4 := (N29_5Fin.side_deck R.hP (-((m : ℤ) + 1)) ((m : ℤ) + 1) (A t)).2
      rw [neg_add_cancel, deck_zero_comp] at h4
      exact absurd (h2.1 (h4.1 h)) (N29_5Fin.range_notMem_sides R.hA t).2
    obtain ⟨u, hu⟩ := h3
    exact ⟨u, by show deck _ (P u) = _; rw [hu, deck_add, neg_add_cancel, deck_zero']⟩
  have h0 : z ∈ range (deck 0 ∘ P) := by rwa [deck_zero_comp]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨t, ht⟩ := hz'; exact ⟨t, by rw [ht]; simp [deck]⟩
    rcases hj.eq_or_lt with rfl | hj'
    · obtain ⟨u, hu⟩ := h1; exact ⟨u, e _ P u (by push_cast; exact hu)⟩
    · obtain ⟨u, hu⟩ := mid (R.lP _) (R.lP (-j)) (R.lP 0) (R.PP (by omega)) (R.PP (by omega)) h1 h0
      exact ⟨u, e j P u hu⟩
  · obtain ⟨u, hu⟩ := mid (R.lP _) (R.lA (-j)) (R.lP 0) ((R.sPA _).trans (R.AA (by omega))) ((R.AA (by omega)).trans (R.sAP 0)) h1 h0
    exact ⟨u, e j A u hu⟩

/-- Near a point only finitely many translates are met. -/
theorem far (z₀ : ℂ) : ∃ N : ℕ, ∀ᶠ z in 𝓝 z₀, ∀ n : ℤ, (N : ℤ) < |n| → deck n z ∉ T := by
  obtain ⟨Y₁, h1⟩ := R.hP.exists_im_bound (z₀.re - 1) (z₀.re + 1)
  obtain ⟨Y₂, h2⟩ := R.hA.exists_im_bound (z₀.re - 1) (z₀.re + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (|Y₁| + |Y₂| + |z₀.im| + 1)
  refine ⟨N, ?_⟩
  filter_upwards [ball_mem_nhds z₀ one_pos] with z hz n hn hT
  have hz' : ‖z - z₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
  have hre : |z.re - z₀.re| < 1 := by have := Complex.abs_re_le_norm (z - z₀); rw [Complex.sub_re] at this; linarith
  have him : |z.im - z₀.im| < 1 := by have := Complex.abs_im_le_norm (z - z₀); rw [Complex.sub_im] at this; linarith
  rw [abs_lt] at hre him
  have hdr : (deck n z).re = z.re := by simp [deck]
  have hdi : (deck n z).im = z.im + fullTurn * n := by simp [deck]
  have hf : (1 : ℝ) ≤ fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
  have hN' : (N : ℝ) < |(n : ℝ)| := by exact_mod_cast hn
  have a1 := neg_abs_le z₀.im; have a2 := le_abs_self z₀.im; have a3 := le_abs_self Y₁; have a4 := le_abs_self Y₂
  have a5 := abs_nonneg Y₁; have a6 := abs_nonneg Y₂; have a7 := abs_nonneg z₀.im
  rcases le_total 0 n with h0 | h0
  · have h0' : (0 : ℝ) ≤ n := by exact_mod_cast h0
    rw [abs_of_nonneg h0'] at hN'
    refine R.up _ hT (R.hP.mem_upSet_of_ray fun t ht => ?_)
    rintro ⟨s, hs⟩
    have h3 : (P s).re = z.re := by rw [hs]; simp [hdr]
    have h4 : (P s).im = z.im + fullTurn * n + t := by rw [hs]; simp [hdi]
    have h5 := h1 s ⟨by rw [h3]; linarith, by rw [h3]; linarith⟩
    rw [h4] at h5
    nlinarith [le_abs_self (z.im + fullTurn * n + t)]
  · have h0' : (n : ℝ) ≤ 0 := by exact_mod_cast h0
    rw [abs_of_nonpos h0'] at hN'
    refine R.down _ hT (R.hA.mem_downSet_of_ray fun t ht => ?_)
    rintro ⟨s, hs⟩
    have h3 : (A s).re = z.re := by rw [hs]; simp [hdr]
    have h4 : (A s).im = z.im + fullTurn * n - t := by rw [hs]; simp [hdi]
    have h5 := h2 s ⟨by rw [h3]; linarith, by rw [h3]; linarith⟩
    rw [h4] at h5
    nlinarith [neg_abs_le (z.im + fullTurn * n - t)]

theorem loc (S : Set ℤ) {z₀ : ℂ} (h0 : ∀ n ∈ S, deck n z₀ ∉ T) : ∀ᶠ z in 𝓝 z₀, ∀ n ∈ S, deck n z ∉ T := by
  obtain ⟨N, h1⟩ := R.far z₀
  have h2 : ∀ᶠ z in 𝓝 z₀, ∀ n ∈ Icc (-(N : ℤ)) N, n ∈ S → deck n z ∉ T := by
    refine (Filter.eventually_all_finite (Set.finite_Icc _ _)).2 fun n _ => ?_
    by_cases hn : n ∈ S
    · have hc : Continuous (deck n) := by unfold deck; fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (R.closed.isOpen_compl.mem_nhds (h0 n hn))] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hn
  filter_upwards [h1, h2] with z h3 h4 n hn
  by_cases h5 : (N : ℤ) < |n|
  · exact h3 n h5
  · exact h4 n (by rw [mem_Icc, ← abs_le]; exact not_lt.1 h5) hn

theorem closed_Ex : IsClosed (Ex T) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [R.loc univ fun n _ hn => hz ⟨n, hn⟩] with w hw
  rintro ⟨n, hn⟩; exact hw n (mem_univ _) hn

/-- **The past is on one side.** -/
theorem one_side {z : ℂ} (hz : z ∈ range A) (hz' : z ∈ range P) (h0 : z ∉ T) : (∀ n : ℤ, n ≤ 0 → deck n z ∉ T) ∨ ∀ n : ℤ, 0 ≤ n → deck n z ∉ T := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨n₁, h1, h1'⟩, n₂, h2, h2'⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n₁ = -((m : ℤ) + 1) := by
    have : n₁ ≠ 0 := by rintro rfl; rw [deck_zero'] at h1'; exact h0 h1'
    exact ⟨(-n₁ - 1).toNat, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m : ℕ, n₂ = (m : ℤ) + 1 := by
    have : n₂ ≠ 0 := by rintro rfl; rw [deck_zero'] at h2'; exact h0 h2'
    exact ⟨(n₂ - 1).toNat, by omega⟩
  obtain ⟨d1, d2⟩ := R.down_chain hz hz' h1'
  obtain ⟨u1, u2⟩ := R.up_chain hz hz' h2'
  have ha : ∀ j : ℤ, ∃ u, -(m' : ℤ) ≤ j → j ≤ m + 1 → A u = deck (-j) z := fun j => by
    by_cases h : -(m' : ℤ) ≤ j ∧ j ≤ m + 1
    · rcases le_total 0 j with h3 | h3
      · obtain ⟨u, hu⟩ := d1 j.toNat (by omega)
        exact ⟨u, fun _ _ => by rw [hu, Int.toNat_of_nonneg h3]⟩
      · obtain ⟨u, hu⟩ := u2 (-j).toNat (by omega)
        exact ⟨u, fun _ _ => by rw [hu, Int.toNat_of_nonneg (by omega)]⟩
    · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  have hp : ∀ j : ℤ, ∃ u, -(m' : ℤ) - 1 ≤ j → j ≤ m → P u = deck (-j) z := fun j => by
    by_cases h : -(m' : ℤ) - 1 ≤ j ∧ j ≤ m
    · rcases le_total 0 j with h3 | h3
      · obtain ⟨u, hu⟩ := d2 j.toNat (by omega)
        exact ⟨u, fun _ _ => by rw [hu, Int.toNat_of_nonneg h3]⟩
      · obtain ⟨u, hu⟩ := u1 (-j).toNat (by omega)
        exact ⟨u, fun _ _ => by rw [hu, Int.toNat_of_nonneg (by omega)]⟩
    · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose a ha using ha
  choose q hq using hp
  have s1 : ∀ j : ℤ, -(m' : ℤ) ≤ j → j + 1 ≤ m → (a j < a (j + 1) ↔ q j < q (j + 1)) := fun j h3 h4 =>
    contact_t R.hA R.hP R.AP ((ha j h3 (by omega)).trans (hq j (by omega) (by omega)).symm)
      ((ha (j + 1) (by omega) (by omega)).trans (hq (j + 1) (by omega) h4).symm)
  have s2 : ∀ j : ℤ, -(m' : ℤ) - 1 ≤ j → j + 1 ≤ m → (q j < q (j + 1) ↔ a (j + 1) < a (j + 1 + 1)) := fun j h3 h4 => by
    refine contact_t R.hP (R.lA 1) R.PB ?_ ?_
    · show _ = deck 1 (A _); rw [hq j h3 (by omega), ha (j + 1) (by omega) (by omega), deck_add]; congr 1; ring
    · show _ = deck 1 (A _); rw [hq (j + 1) (by omega) h4, ha (j + 1 + 1) (by omega) (by omega), deck_add]; congr 1; ring
  have s3 : ∀ j : ℤ, -(m' : ℤ) ≤ j → j + 1 ≤ m → (a j < a (j + 1) ↔ a (j + 1) < a (j + 1 + 1)) := fun j h3 h4 =>
    (s1 j h3 h4).trans (s2 j (by omega) h4)
  have up : ∀ j : ℕ, (j : ℤ) ≤ m → (a 0 < a 1 ↔ a j < a (j + 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih => intro h3; push_cast at h3 ⊢; exact (ih (by omega)).trans (s3 j (by omega) h3)
  have dn : ∀ j : ℕ, (j : ℤ) ≤ m' → (a 0 < a 1 ↔ a (-j) < a (-j + 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro h3; push_cast at h3 ⊢
      have := s3 (-(j + 1)) (by omega) (by omega)
      rw [show -((j : ℤ) + 1) + 1 = -j by ring] at this ⊢
      exact (ih (by omega)).trans this.symm
  have key : a 0 < a 1 := by
    by_contra hn
    have h3 : ∀ j : ℕ, (j : ℤ) ≤ m + 1 → a j ≤ a 0 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro h3; push_cast at h3 ⊢
        exact (not_lt.1 fun h => hn ((up j (by omega)).2 h)).trans (ih (by omega))
    have h4 := h3 (m + 1) (by push_cast; omega)
    push_cast at h4
    refine h0 ?_
    have h5 := R.tailA _ _ h4 (by rw [ha (m + 1) (by omega) (by omega)]; exact h1')
    rwa [ha 0 (by omega) (by omega), neg_zero, deck_zero'] at h5
  have key' : q (-(m' : ℤ) - 1) < q (-m') := by
    have := (s2 (-(m' : ℤ) - 1) (by omega) (by omega)).2 (by rw [show -(m' : ℤ) - 1 + 1 = -m' by ring]; exact (dn m' le_rfl).1 key)
    rwa [show -(m' : ℤ) - 1 + 1 = -m' by ring] at this
  have h6 : ∀ j : ℕ, (j : ℤ) ≤ m' → q (-(m' : ℤ)) ≤ q (-(m' : ℤ) + j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro h3; push_cast at h3 ⊢
      refine (ih (by omega)).trans ?_
      rw [← add_assoc]
      refine ((s1 (-(m' : ℤ) + j) (by omega) (by omega)).1 ?_).le
      have h7 := (dn (m' - j) (by omega)).1 key
      rwa [Nat.cast_sub (by omega), show -((m' : ℤ) - j) = -(m' : ℤ) + j by ring] at h7
  have h8 := h6 m' le_rfl
  rw [neg_add_cancel] at h8
  refine h0 ?_
  have h5 := R.tailP _ _ (key'.le.trans h8) (by rw [hq _ le_rfl (by omega), show -(-(m' : ℤ) - 1) = m' + 1 by ring]; exact h2')
  rwa [hq 0 (by omega) (by omega), neg_zero, deck_zero'] at h5

/-- **A later pinch is seen through a connected set off the past.** -/
theorem pinch {z : ℂ} (hz : z ∈ range A) (hz' : z ∈ range P) (h0 : z ∉ T) {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    ∃ W ⊆ N, IsPreconnected W ∧ W ⊆ (Ex T)ᶜ ∧ ∀ᶠ x in 𝓝 z, x ∈ upSet A ∩ downSet P → x ∈ W := by
  rcases R.one_side hz hz' h0 with h | h
  · obtain ⟨t, rfl⟩ := hz
    obtain ⟨o1, o2, o3, o4, o5, o6, -, ⟨Y, hY⟩, o7⟩ := R.hA.sides'
    obtain ⟨W, h1, h2, h3⟩ := side_loc R.hA o1 o2 o3 o4 o5 ⟨_, hY Y le_rfl⟩ (o7 ⟨t, rfl⟩).1
      (mem_nhdsWithin_of_mem_nhds (inter_mem hN (R.loc {n | n ≤ 0} h)))
    refine ⟨W, fun x hx => (h2 hx).1.1, h3, fun x hx => ?_, ?_⟩
    · rintro ⟨n, hn⟩
      rcases le_or_gt n 0 with h4 | h4
      · exact (h2 hx).1.2 n h4 hn
      · have h5 : Below (deck (-n) ∘ P) A := by
          have := (R.sPA (-n)).trans (R.AA (show -n + 1 ≤ 0 by omega)); rwa [deck_zero_comp] at this
        have h6 := (N29_5Fin.side_deck R.hP (-n) n x).1
        rw [neg_add_cancel, deck_zero_comp] at h6
        exact R.up _ hn (h6.2 (h5.2 (h2 hx).2))
    · filter_upwards [mem_nhdsWithin_iff_eventually.1 h1] with x hx hx'
      exact hx hx'.1
  · obtain ⟨t, rfl⟩ := hz'
    obtain ⟨o1, o2, o3, o4, o5, o6, ⟨Y, hY⟩, -, o7⟩ := R.hP.sides'
    obtain ⟨W, h1, h2, h3⟩ := side_loc R.hP o2 o1 o3.symm (by rw [union_comm]; exact o4) o6 ⟨_, hY Y le_rfl⟩ (o7 ⟨t, rfl⟩).2
      (mem_nhdsWithin_of_mem_nhds (inter_mem hN (R.loc {n | 0 ≤ n} h)))
    refine ⟨W, fun x hx => (h2 hx).1.1, h3, fun x hx => ?_, ?_⟩
    · rintro ⟨n, hn⟩
      rcases le_or_gt 0 n with h4 | h4
      · exact (h2 hx).1.2 n h4 hn
      · have h6 := (N29_5Fin.side_deck R.hA 1 n x).2
        have h5 : Below (deck (1 + n) ∘ A) A := by have := R.AA (show 1 + n ≤ 0 by omega); rwa [deck_zero_comp] at this
        exact R.down _ hn (h5.1 (h6.2 (R.PB.1 (h2 hx).2)))
    · filter_upwards [mem_nhdsWithin_iff_eventually.1 h1] with x hx hx'
      exact hx hx'.2

end Lns

end IGBlueprint.Lib.N53_4Fin
