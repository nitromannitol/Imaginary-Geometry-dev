import IGBlueprint.Lib.N54_2FinOne
import IGBlueprint.Lib.N54_2FinCnt
import IGBlueprint.Lib.N56_6FinDefs
import IGBlueprint.Lib.N56_6FinLoc

/-!
# Node 56.6: the levels in the plane (`PlaneStep`)

`Bv e n`: the points where the lifted line meets its translate by `n` turns; these are the points with at least `n + 1` visits (`bv_iff`). Their
dimension is 52.1 (`bv_dim`), for `n = 0` it is the dimension of the trace. The dimensions decrease strictly, so an exact level has the dimension
of its closed level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N54_2Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N38_6Fin (VisP le_visits_plane)

/-- The points on the line and on its translate by `n` turns. -/
def Bv (e : PlaneRay) (n : ℕ) : Set ℂ := {z | ∃ s t, e.tipLog s = deck (n : ℤ) (e.tipLog t) ∧ e.η s = z}

theorem bv_zero (e : PlaneRay) : Bv e 0 = range e.η := by
  ext z
  constructor
  · rintro ⟨s, _, _, h⟩; exact ⟨s, h⟩
  · rintro ⟨s, h⟩; exact ⟨s, s, by simp [deck], h⟩

theorem bv_iff {e : PlaneRay} (hn : Nice e) (hf : Fine e) (hb : Below e.tipLog (deck 1 ∘ e.tipLog)) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ e.path.visits (pt z) ↔ z ∈ Bv e n := by
  have hbel : ∀ m : ℕ, Below e.tipLog (deck (m : ℤ) ∘ e.tipLog) := fun m => by
    have := below_deck hf.line hb (show (0 : ℤ) ≤ m by omega); rwa [deck_zero_fun] at this
  rw [le_visits_plane hf.gen hn.top hz (n + 1)]
  constructor
  · rintro ⟨t, htm, ht⟩
    rcases n with _ | m
    · rw [bv_zero]; exact ⟨_, ht 0⟩
    have h2 : ∀ i, ∃ k : ℤ, e.tipLog (t i) = deck k (e.tipLog (t 0)) := fun i =>
      exp_eq_deck (by rw [hf.exp, hf.exp, ht, ht])
    choose k hk using h2
    have hinj : Function.Injective k := fun i i' h3 => htm.injective (hf.line.inj (by rw [hk i, hk i', h3]))
    obtain ⟨i, i', h4⟩ := far_apart k hinj
    have h5 : e.tipLog (t i) = deck (k i - k i') (e.tipLog (t i')) := by
      rw [hk i, hk i', deck_two]; congr 1; ring
    obtain ⟨u, hu⟩ := middle_real hf.line (N29_2.properLine_deck hf.line ((m + 1 : ℕ) : ℤ)) (N29_2.properLine_deck hf.line (k i - k i'))
      (hbel (m + 1)) (below_deck hf.line hb (by push_cast; omega)) h5
    exact ⟨t i, u, hu.symm, ht i⟩
  · rintro ⟨s, t, hst, rfl⟩
    have h1 : ∀ i : Fin (n + 1), ∃ u, deck (i.val : ℤ) (e.tipLog u) = e.tipLog s := fun i =>
      middle_real hf.line (N29_2.properLine_deck hf.line _) (N29_2.properLine_deck hf.line n) (hbel i.val)
        (below_deck hf.line hb (show (i.val : ℤ) ≤ n by omega)) hst
    choose u hu using h1
    refine sort_times (P := fun x => e.η x = e.η s) u (fun i i' h2 => ?_) fun i => ?_
    · by_contra h3
      refine deck_ne (m := (i.val : ℤ)) (n := (i'.val : ℤ)) (fun h4 => h3 (Fin.ext (by exact_mod_cast h4))) (e.tipLog (u i)) ?_
      rw [hu i, h2, hu i']
    · have h2 := congrArg Complex.exp (hu i)
      rwa [N29_5Fin.exp_deck, hf.exp, hf.exp] at h2

/-- **The dimension of the closed levels** from the second on. -/
theorem bv_dim {p : Seed} (hp : p.good) (hk : p.q < 4) : ∀ᵐ e ∂p.rayLaw, ∀ n : ℕ, 1 ≤ n → n * p.r < 2 * lp p.q → (Bv e n).Nonempty →
    dimH (Bv e n) = ENNReal.ofReal (contactDimension p.q (n * p.r)) := by
  have hr := r_pos hp
  obtain ⟨Φ, S, F⟩ := exists_frame hp hk
  have hg := frame_pair hp F 0 0
  obtain ⟨e, j, T⟩ := N29_8Fin.exists_smp hp hk hg
  refine ray_of_ae std_plaw T 0 ?_
  filter_upwards [N52_1Fin.n52_1 p (plaw p) ![0, 0] id (fun h => ![S 0 h, S 0 h]) hp hk hg, T.nice, T.seq] with x b1 b5 b6 n hn hlt hne
  have b7 : Fine (e x 0) := (b5 0).2
  have s0 : S 0 x = ((e x 0).addIndex (j x 0)).sequence := b6 0
  have hmr : 0 < (n : ℝ) * p.r := mul_pos (by exact_mod_cast hn) hr
  have h1 := (b1 0 n (by
    show (0 : ℝ) * p.σ + ((0 : ℤ) : ℝ) * p.r < 0 * p.σ + ((n : ℤ) : ℝ) * p.r
    push_cast; linarith)).2.2.2
  have hD : (sheets p 0 (S 0 x) 0).offset - (sheets p 0 (S 0 x) n).offset = n * p.r := by
    show (-0 * p.σ - ((0 : ℤ) : ℝ) * p.r) - (-0 * p.σ - ((n : ℤ) : ℝ) * p.r) = _
    push_cast; ring
  have q : ∀ i : ℤ, (sheets p 0 (S 0 x) i).pos = deck (j x 0 + i) ∘ (e x 0).tipLog := fun i => by
    rw [s0]; exact logLine_pos (b5 0).2.log.toTipProps (j x 0) i ⊤ rfl p 0
  have h2 : ((sheets p 0 (S 0 x) 0).pos '' univ ∩ (sheets p 0 (S 0 x) n).pos '' univ).Nonempty →
      dimH (Complex.exp '' ((sheets p 0 (S 0 x) 0).pos '' univ ∩ (sheets p 0 (S 0 x) n).pos '' univ)) = ENNReal.ofReal (contactDimension p.q (n * p.r)) := by
    have h3 := h1 (by
      show (sheets p 0 (S 0 x) 0).offset - (sheets p 0 (S 0 x) n).offset < 2 * lp p.q
      rw [hD]; exact hlt) univ univ isOpen_univ isOpen_univ
    change _ → dimH _ = ENNReal.ofReal (contactDimension p.q ((sheets p 0 (S 0 x) 0).offset - (sheets p 0 (S 0 x) n).offset)) at h3
    rw [hD] at h3; exact h3
  have h4 : Complex.exp '' ((sheets p 0 (S 0 x) 0).pos '' univ ∩ (sheets p 0 (S 0 x) n).pos '' univ) = Bv (e x 0) n := by
    rw [q, q, image_univ, image_univ]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨s, rfl⟩, t, ht⟩, rfl⟩
      refine ⟨s, t, deck_inj (i := j x 0) ?_, ?_⟩
      · simp only [Function.comp_apply, add_zero] at ht; rw [← ht, deck_two, add_comm]
      · rw [Function.comp_apply, N29_5Fin.exp_deck, b7.exp]
    · rintro ⟨s, t, hst, rfl⟩
      refine ⟨deck (j x 0) ((e x 0).tipLog s), ⟨⟨s, by rw [add_zero]; rfl⟩, t, ?_⟩, by rw [N29_5Fin.exp_deck, b7.exp]⟩
      rw [hst, Function.comp_apply, deck_two, add_comm]
  rw [← h4]
  refine h2 ?_
  rw [← h4] at hne; exact hne.of_image

/-- The dimensions decrease. -/
theorem contact_lt {k : ℝ} (hk : flowing k) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : contactDimension k y < contactDimension k x := by
  have hl := lam_pos hk
  obtain ⟨h1, h2⟩ := hk
  have h3 : 0 ≤ x / lam k := div_nonneg hx hl.le
  have h4 : x / lam k < y / lam k := div_lt_div_of_pos_right hxy hl
  unfold contactDimension
  simp only
  have h5 : (x / lam k + k / 2) * (x / lam k + 4 - k / 2) < (y / lam k + k / 2) * (y / lam k + 4 - k / 2) :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have := div_lt_div_of_pos_right h5 (show 0 < 2 * k by linarith)
  linarith

theorem contact_zero {k : ℝ} (hk : flowing k) : contactDimension k 0 = 1 + k / 8 := by
  have := hk.1.ne'
  unfold contactDimension; simp only [zero_div]; field_simp; ring

/-- Removing a set of smaller dimension. -/
theorem dim_diff {A B : Set ℂ} (h : dimH B < dimH A) : (A \ B).Nonempty ∧ dimH (A \ B) = dimH A := by
  have h1 : dimH A ≤ max (dimH (A \ B)) (dimH B) := by
    rw [← dimH_union]; exact dimH_mono fun x hx => by by_cases hB : x ∈ B; exacts [Or.inr hB, Or.inl ⟨hx, hB⟩]
  have h2 : dimH A ≤ dimH (A \ B) := (le_max_iff.1 h1).resolve_right (not_le.2 h)
  refine ⟨nonempty_iff_ne_empty.2 fun he => ?_, le_antisymm (dimH_mono sdiff_subset) h2⟩
  rw [he, dimH_empty] at h2
  exact absurd h (not_lt.2 (h2.trans zero_le))

/-- **`PlaneStep` holds.** -/
theorem planeStep : PlaneStep := by
  intro hT k ρ μ hk hρ
  obtain ⟨p, hp, hq, -, hr, hlaw⟩ := seed_law hk ρ μ hρ
  have hq4 : p.q < 4 := by rw [hq]; exact hk.2
  have hr0 : 0 < p.r := r_pos hp
  rw [← hlaw, ← hr, ← hq]
  have hkq : flowing p.q := by rw [hq]; exact hk
  have hM : ∀ n : ℕ, n < sourceMax p.q p.r ↔ (n : ℝ) * p.r < 2 * lp p.q := fun n => by unfold sourceMax; rw [Nat.lt_ceil, lt_div_iff₀ hr0]
  have hlp : 0 < 2 * lp p.q := by
    rw [N54_1Fin.half_lam hkq]; exact mul_pos (by linarith [hkq.1]) (lam_pos hkq)
  have hfold : ∀ᵐ e ∂p.rayLaw, ∀ n : ℕ, n < sourceMax p.q p.r → Folds e n := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : n < sourceMax p.q p.r
    · rcases n with _ | m
      · exact ae_of_all _ fun e _ => ⟨0, 0, by simp [deck]⟩
      · have h1 := (hM (m + 1)).1 hn
        have h2 : p.r < 2 * lp p.q := lt_of_le_of_lt (by push_cast; nlinarith [(m.cast_nonneg : (0:ℝ) ≤ m)]) h1
        filter_upwards [folds_all hp hq4 (first_step hp hq4 h2) (zero_one_step hp hq4) (over_step hp hq4) (under_step hp hq4) m (by push_cast at h1; exact h1)] with e he _
        exact_mod_cast he
    · exact ae_of_all _ fun e h => absurd h hn
  filter_upwards [hfold, height_step hp hq4, order_step hp hq4, bv_dim hp hq4, hT p hp hq4, N28_4Fin.ae_dimH_range hp hq4] with e h1 h2 ⟨hn, hf, hb⟩ h3 h4 h5
  have hM1 : 0 < sourceMax p.q p.r := (hM 0).2 (by simpa using hlp)
  have hne : ∀ n : ℕ, n < sourceMax p.q p.r → (Bv e n).Nonempty := fun n hn => by
    obtain ⟨s, t, h⟩ := h1 n hn; exact ⟨_, s, t, h, rfl⟩
  have hdim : ∀ n : ℕ, n < sourceMax p.q p.r → dimH (Bv e n) = ENNReal.ofReal (contactDimension p.q (n * p.r)) := fun n hn => by
    rcases n with _ | m
    · rw [bv_zero, Nat.cast_zero, zero_mul, contact_zero hkq]; exact le_antisymm h5 h4
    · exact h3 (m + 1) (by omega) ((hM _).1 hn) (hne _ hn)
  have hemp : ∀ n : ℕ, sourceMax p.q p.r ≤ n → Bv e n = ∅ := fun n hn => eq_empty_iff_forall_notMem.2 fun z ⟨s, t, h, _⟩ => by
    have h6 := h2 n (by exact_mod_cast hM1.trans_le hn) ⟨s, t, h⟩
    exact absurd ((hM n).2 (by exact_mod_cast h6)) (not_lt.2 hn)
  constructor
  · have h6 := count_step e hn hf hb (sourceMax p.q p.r - 1) (fun n hF => ?_) (h1 _ (by omega))
    · rwa [Nat.sub_add_cancel hM1] at h6
    · by_contra hcon
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
      obtain ⟨s, t, h⟩ := hF
      exact (eq_empty_iff_forall_notMem.1 (hemp i (by omega))) _ ⟨s, t, h, rfl⟩
  · intro j hj1 hjM
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have he : e.path.exactLevel ({0}ᶜ) (i + 1) = Bv e i \ Bv e (i + 1) := by
      ext z
      have hz0 : ∀ n, z ∈ Bv e n → z ≠ 0 := fun n ⟨s, _, _, h⟩ => h ▸ hf.ne s
      constructor
      · rintro ⟨hz, hv⟩
        have hz : z ≠ 0 := hz
        refine ⟨(bv_iff hn hf hb hz i).1 hv.ge, fun h => ?_⟩
        have h7 := (bv_iff hn hf hb hz (i + 1)).2 h
        rw [hv] at h7
        have : i + 1 + 1 ≤ i + 1 := by exact_mod_cast h7
        omega
      · rintro ⟨hz, hv⟩
        have hz' := hz0 _ hz
        refine ⟨hz', le_antisymm ?_ ((bv_iff hn hf hb hz' i).2 hz)⟩
        by_contra h
        refine hv ((bv_iff hn hf hb hz' (i + 1)).1 ?_)
        exact_mod_cast Order.add_one_le_of_lt (not_le.1 h)
    have hiM : i < sourceMax p.q p.r := by omega
    have hpos : 0 < contactDimension p.q (i * p.r) := by
      have h6 := (hM i).1 hiM
      have h7 := contact_lt hkq (by positivity) h6
      have h8 : contactDimension p.q (2 * lp p.q) = 0 := by
        rw [N54_1Fin.half_lam hkq]
        have h8 := (lam_pos hkq).ne'
        have h9 := hkq.1.ne'
        unfold contactDimension; simp only [mul_div_cancel_right₀ _ h8]
        field_simp; ring
      rwa [h8] at h7
    have hlt : dimH (Bv e (i + 1)) < dimH (Bv e i) := by
      rw [hdim i hiM]
      by_cases h6 : i + 1 < sourceMax p.q p.r
      · rw [hdim _ h6, ENNReal.ofReal_lt_ofReal_iff hpos]
        exact contact_lt hkq (by positivity) (by push_cast; nlinarith)
      · rw [hemp _ (not_lt.1 h6), dimH_empty]; exact ENNReal.ofReal_pos.2 hpos
    have h6 := dim_diff hlt
    show (e.path.exactLevel ({0}ᶜ) (i + 1)).Nonempty ∧ dimH (e.path.exactLevel ({0}ᶜ) (i + 1)) = _
    rw [he]
    refine ⟨h6.1, h6.2.trans ?_⟩
    rw [hdim i hiM]; congr 2; push_cast; ring

end IGBlueprint.Lib.N56_6Fin
