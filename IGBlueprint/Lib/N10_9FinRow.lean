import IGBlueprint.Lib.N10_9FinRun

/-!
# Node 10.9: the row of shields

`shield_row`: patterns of the shield of one run that are rare under each chart with a flat wall at separated sites are rare at
all sites of a row, uniformly in the middle path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- Two types of failure at the sites of one finite set. -/
theorem fin_union {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (S : Finset ι)
    {U V : ι → Ω → Prop} (hU : ∀ T ⊆ S, μ {ω | ∀ i ∈ T, U i ω} ≤ ENNReal.ofReal ((θ ^ 2) ^ T.card))
    (hV : ∀ T ⊆ S, μ {ω | ∀ i ∈ T, V i ω} ≤ ENNReal.ofReal ((θ ^ 2) ^ T.card)) :
    μ {ω | ∀ i ∈ S, U i ω ∨ V i ω} ≤ ENNReal.ofReal ((2 * θ) ^ S.card) := by
  have key : ∀ {W : ι → Ω → Prop}, (∀ T ⊆ S, μ {ω | ∀ i ∈ T, W i ω} ≤ ENNReal.ofReal ((θ ^ 2) ^ T.card)) →
      Sp μ (θ ^ 2) (fun (i : {i // i ∈ S}) ω => W i ω) := fun {W} hW T => by
    have h2 := hW (T.map (Function.Embedding.subtype _)) fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi; exact j.2
    rw [Finset.card_map] at h2
    refine (measure_mono fun ω hω i hi => ?_).trans h2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact hω j hj
  have h3 := (key hU).union h0 h1 (key hV) Finset.univ
  rw [Finset.card_univ, Fintype.card_coe] at h3
  refine (measure_mono ?_).trans h3
  exact fun ω hω i _ => hω i i.2

theorem sign_sq (e : End) (x : ℝ) : e.sign * (e.sign * x) = x := by cases e <;> simp [End.sign]

theorem abs_lb (b : Bool) (e : End) (x y : ℝ) : |lb b (e.sign * x) - lb b (e.sign * y)| = |x - y| := by
  cases b <;> cases e <;> simp only [lb, End.sign] <;> norm_num
  · rw [← abs_neg]; congr 1; ring
  · rw [← abs_neg]; congr 1; ring

variable {k : ℝ} {s : Side} {u : Wall} {e : End}

/-- Returns of the sample. -/
theorem ret_refl (hk : ordinary k) (s : Side) (u : Wall) (e : End) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) : ∃ G : ℝ, 0 < G ∧
    (e.displacement u ≠ 0 → ∀ (b : Bool) {x y : ℝ}, Pos ε x y → ∀ {Φ : SphereMap}, Zp Φ → ∀ {β g : ℝ}, 0 ≤ β → β + G ≤ g →
      ∀ (T : Finset ℕ) {h : ℕ → ℝ}, (∀ i ∈ T, HasCut Φ β (h i)) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → g + 1 / 2 < |h i - h j|) →
      refl' k s u e b x y {c | ∀ i ∈ T, Occ (Φ ∘ c.rep) (Rt (h i) g)} ≤ ENNReal.ofReal (θ ^ T.card)) := by
  by_cases hz : e.displacement u = 0
  · exact ⟨1, one_pos, fun h => absurd hz h⟩
  have h1 : -2 < -2 + |e.displacement u| := by linarith [abs_pos.2 hz]
  have h2 := N9_3Fin.avoid_low hk
  choose G hG H using fun b : Bool => ret_sites hk (sel_low (σ := sd b s) h1 h2) (sel_low (σ := sd b s) h2 h1) ε hθ
  refine ⟨max (G false) (G true), lt_max_of_lt_left (hG _), fun _ b {x y} hxy {Φ} hΦ {β g} hβ hg T {h} hc hs => ?_⟩
  refine H b hxy hΦ hβ (le_trans ?_ hg) T hc hs
  cases b
  · linarith [le_max_left (G false) (G true)]
  · linarith [le_max_right (G false) (G true)]

/-- **The row of shields.** -/
theorem shield_row (hk : ordinary k) (hu : u.valid) (s : Side) (e : End) : ∃ ε : ℝ, 0 < ε ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∀ {Mc : ℕ}, 0 < Mc → ∃ θ₁ : ℝ, 0 < θ₁ ∧ θ₁ ≤ 1 ∧ ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ {W W' : ℝ}, 0 ≤ W → 0 ≤ W' →
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ M, Middle M → ∀ {O : ℕ → Set Tr}, (∀ j, IsOpen (O j)) →
    (∀ j : ℕ, ∀ x ∈ O j, x.1 ∈ e.near (D + j * L - W) ∧ x.2.1 ∈ e.near (D + j * L - W) ∧ x.2.2 ∈ e.near (D + j * L - W)) →
    (e.displacement u ≠ 0 → ∀ (b : Bool) (Φ : SphereMap) (x y : ℝ), Pos ε x y → ∀ d : ℝ,
      Ban Φ (sd b s) (cb b M).trace (eB b e) d → ∀ T : Finset ℕ,
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Mc * L ≤ |(i : ℝ) * L - j * L|) → (∀ j ∈ T, d + W' ≤ D + j * L) →
      refl' k s u e b x y {w | ∀ j ∈ T, Occ (Φ ∘ w.rep) (Op b (O j))} ≤ ENNReal.ofReal (θ₁ ^ T.card)) →
    (e.displacement u = 0 → ∀ (j : ℕ) (d : ℝ) (S' : Curve), halfChord S' → S'.Simple →
      S'.trace ∩ e.near d = closure s.physicalRay ∩ e.near d → d + W' ≤ D + j * L → ¬ Occ S'.rep (O j)) →
    Sp (⟨k, s, u, M⟩ : SideRun).law θ (fun j h => Occ (shield ((⟨k, s, u, M⟩ : SideRun).all h)).rep (O j)) := by
  obtain ⟨m, C, c, ε, hC, hc, hε, H⟩ := run_le hk hu s e
  refine ⟨ε, hε, fun {θ} hθ hθ1 {Mc} hMc => ?_⟩
  set η := θ ^ Mc with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ hθ.le hθ1
  set q := η / (4 * m + 4) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).2 (hη1.trans (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  set θ₂ := q ^ 2 / 2 with hθ₂
  have h20 : 0 < θ₂ := by positivity
  have h21 : θ₂ ≤ 1 := by have := pow_le_one₀ (n := 2) hq0.le hq1; rw [hθ₂]; linarith
  obtain ⟨G, hG, HR⟩ := ret_refl hk s u e ε (θ := θ₂ ^ 2) (by positivity)
  have t1 : Tendsto (fun x : ℝ => Real.exp (-c * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have t2 : Tendsto (fun x : ℝ => C * Real.exp (-c * x)) atTop (𝓝 0) := by simpa using t1.const_mul C
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (t1.eventually_le_const (show (0 : ℝ) < η ^ 2 by positivity))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (t2.eventually_le_const (show (0 : ℝ) < η / 2 by positivity))
  refine ⟨θ₂ ^ 2, by positivity, pow_le_one₀ h20.le h21, max L₀ (G + 1), by positivity, fun L hL {W W'} hW hW' => ?_⟩
  have hLG : G + 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  set V := W + W' + 2 * G + 1 with hV
  have hV0 : 0 < V := by positivity
  refine ⟨V + max X₀ 1, by positivity, fun D hD M hM {O} hO hOn hch h0 => ?_⟩
  have hDX : X₀ ≤ D - V := by linarith [le_max_left X₀ 1]
  have hD1 : 1 ≤ D - V := by linarith [le_max_right X₀ 1]
  set r : SideRun := ⟨k, s, u, M⟩ with hr
  have hpr : IsProbabilityMeasure r.law := N7_1F.isProb_word k _
  refine sp_classes hθ.le hθ1 hMc (fun j => ⟨j % Mc, Nat.mod_lt _ hMc⟩) fun t S hS => ?_
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Mc * L ≤ |(i : ℝ) * L - j * L| := fun i hi j hj hij => by
    have h1 : i % Mc = j % Mc := congrArg Fin.val ((hS i hi).trans (hS j hj).symm)
    have h2 : (Mc : ℤ) ∣ (i : ℤ) - j := Nat.modEq_iff_dvd.1 h1.symm
    have h3 : (Mc : ℤ) ≤ |(i : ℤ) - j| := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hij))) ((dvd_abs _ _).2 h2)
    have h4 : (Mc : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast h3
    rw [← sub_mul, abs_mul, abs_of_pos hL0]
    exact mul_le_mul_of_nonneg_right h4 hL0.le
  set N := S.card with hN
  have hN1 : 1 ≤ N := Finset.card_pos.2 hne
  set n₀ := N / 2 with hn₀
  set S₁ := S.filter (fun j => n₀ ≤ j) with hS₁
  have hS1S : S₁ ⊆ S := Finset.filter_subset _ _
  have hcard : N ≤ 2 * S₁.card := by
    have h1 : S.card ≤ S₁.card + (Finset.range n₀).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun j => n₀ ≤ j)]
      refine Nat.add_le_add_left (Finset.card_le_card fun j hj => ?_) _
      exact Finset.mem_range.2 (not_le.1 (Finset.mem_filter.1 hj).2)
    rw [Finset.card_range] at h1
    omega
  set d := D + n₀ * L - V with hd
  have hdp : 0 < d := by have : 0 ≤ (n₀ : ℝ) * L := by positivity
                         linarith
  have hdj : ∀ j ∈ S₁, d + V ≤ D + j * L := fun j hj => by
    have h1 : (n₀ : ℝ) ≤ j := by exact_mod_cast (Finset.mem_filter.1 hj).2
    have := mul_le_mul_of_nonneg_right h1 hL0.le
    linarith
  have hsub : {h | ∀ j ∈ S, Occ (shield (r.all h)).rep (O j)} ⊆ {h | ∀ j ∈ S₁, Occ (shield (r.all h)).rep (O j)} :=
    fun h hh j hj => hh j (hS1S hj)
  have hS1ne : S₁.Nonempty := Finset.card_pos.1 (by omega)
  have key := H M hM d hdp S₁ hO (ℓ := fun j => e.sign * (D + j * L - W - G)) hG.le
    (fun j hj => by rw [sign_sq]; linarith [hdj j hj])
    (fun j _ x hx => by rw [sign_sq, sub_add_cancel]; exact hOn j x hx) (θ := ENNReal.ofReal ((2 * θ₂) ^ S₁.card))
    (fun hz b Φ x y hxy hB => ?_) (fun hz S' a1 a2 a3 a4 => ?_)
  · refine (measure_mono hsub).trans (key.trans ?_)
    -- the numbers
    have b1 : (2 * θ₂) ^ S₁.card ≤ η ^ N / (4 * m + 4) := by
      rw [show 2 * θ₂ = q ^ 2 by rw [hθ₂]; ring, ← pow_mul]
      refine (pow_le_pow_of_le_one hq0.le hq1 hcard).trans ?_
      rw [hq, div_pow]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega)
    have b2 : C * Real.exp (-c * d) ≤ η ^ N / 2 := by
      have e1 : C * Real.exp (-c * d) = C * Real.exp (-c * (D - V)) * Real.exp (-c * L) ^ n₀ := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; rw [hd]; ring
      rw [e1]
      have b3 : Real.exp (-c * L) ^ n₀ ≤ η ^ (N - 1) := by
        refine (pow_le_pow_left₀ (Real.exp_pos _).le (hL₀ L ((le_max_left _ _).trans hL)) n₀).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hη0.le hη1 (by omega)
      calc _ ≤ η / 2 * η ^ (N - 1) := mul_le_mul (hX₀ _ hDX) b3 (by positivity) (by positivity)
        _ = η ^ N / 2 := by rw [show N = (N - 1) + 1 by omega, pow_succ]; simp; ring
    have b4 : (2 : ℝ≥0∞) * m * ENNReal.ofReal ((2 * θ₂) ^ S₁.card) ≤ ENNReal.ofReal (η ^ N / 2) := by
      rw [show (2 : ℝ≥0∞) * m = ENNReal.ofReal (2 * m) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left b1 (by positivity)).trans ?_)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ η ^ N := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    refine (add_le_add (ENNReal.ofReal_le_ofReal b2) b4).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · -- the chord
    have hd2 : ∀ j ∈ S₁, d / 2 + W' ≤ D + j * L := fun j hj => by linarith [hdj j hj]
    have hlev : ∀ j, (eB b e).sign * lb b (e.sign * (D + (j : ℕ) * L - W - G)) = D + j * L - W - G := fun j => by
      rw [show lb b _ = if b then -(e.sign * (D + j * L - W - G)) else e.sign * (D + j * L - W - G) from rfl,
        eB_sign, sign_sq]
    have h9 := fin_union (μ := refl' k s u e b x y) (U := fun j w => Occ (Φ ∘ w.rep) (Op b (O j)))
      (V := fun j w => Occ (Φ ∘ w.rep) (Rt (lb b (e.sign * (D + j * L - W - G))) G)) h20.le h21 S₁
      (fun T hT => hch hz b Φ x y hxy _ hB T (fun i hi j hj => hsep i (hS1S (hT hi)) j (hS1S (hT hj)))
        fun j hj => hd2 j (hT hj))
      (fun T hT => HR hz b hxy hB.zp le_rfl (zero_add G).le T (fun j hj => hB.cut (cb_middle b hM) (by
          rw [hlev]; linarith [hdj j (hT hj)])) fun i hi j hj hij => by
        rw [abs_lb, show D + (i : ℝ) * L - W - G - (D + j * L - W - G) = i * L - j * L by ring]
        have h1 := hsep i (hS1S (hT hi)) j (hS1S (hT hj)) hij
        have h2 : L ≤ Mc * L := le_mul_of_one_le_left hL0.le (by exact_mod_cast hMc)
        linarith)
    refine (measure_mono ?_).trans h9
    exact fun w hw j hj => occ_union.1 (hw j hj)
  · obtain ⟨j, hj⟩ := hS1ne
    exact h0 hz j d S' a1 a2 a3 (by linarith [hdj j hj]) (a4 j hj)

end IGBlueprint.Lib.N10_9Fin
