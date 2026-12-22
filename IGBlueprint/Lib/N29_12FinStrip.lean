import IGBlueprint.Lib.N29_12FinSep

/-!
# Node 29.12: the strip between two barriers

`Grid r T p`: proper lines `p t`, for the heights `t ∈ T`, ordered by height, with
`p (t + n r) = p t + 2 π i n`. A path `b` which obeys the contact rule `Con` of height `v` against
all lines stays between two adjacent barriers `p (v + n P)`, `P = period k` (`strip`). Hence it
crosses the projection of one line at most `⌈P / r⌉` times (`strip_count`), and its translate by
`2 π i j` with `P ≤ |j| r` not at all (`strip_self`). A line does not cross its translates
(`grid_self`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair LocallyOneSided Switches)

variable {f b : ℝ → ℂ} {k r v D : ℝ}

/-- The contact rule for the difference of heights `D`. -/
def Con (k D : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop :=
  ((∃ n : ℤ, D = n * period k) → CR x y s t) ∧ ((¬ ∃ n : ℤ, D = n * period k) → NR k D x y s t)

/-- One line is crossed at most once if the directions are fixed. -/
theorem one_cross (hf : ProperLine f) (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hR : ∀ s t, f s = b t → NR k D (ex f) (ex b) s t) :
    {q : ℝ × ℝ | f q.1 = b q.2 ∧ XP (ex f) (ex b) q.1 q.2}.Subsingleton := by
  simp only [← prj_zero] at hloc hR ⊢
  have key : ∀ s t, f s = b t → XP (prj 0 f) (prj 0 b) s t →
      ∃ e, Dir k D e ∧ Switches b (sd1 f e) (sd1 f e.opp) t := by
    rintro s t h0 ⟨-, e, F, hF, hs⟩
    exact ⟨e, (hR s t h0).dir e F hF hs, (switched_iff hf hb h0 hF e).1 hs⟩
  have harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f := fun u v huv h => by
    obtain ⟨t, -, s, hs, h1⟩ := exists_run hf hb hloc huv h
    exact h1.elim (hR s t hs).out (hR s t hs).rev
  rintro ⟨s, t⟩ ⟨h1, h⟩ ⟨s', t'⟩ ⟨h1', h'⟩
  obtain ⟨e, h2, h3⟩ := key s t h1 h
  obtain ⟨e', h2', h3'⟩ := key s' t' h1' h'
  obtain rfl := h2.unique h2'
  have hsub := N29_1.switches_subsingleton hf hb harc (pair_sd f e) (fun r hr hsw => by
    obtain ⟨u, hu⟩ := hr
    obtain ⟨F, hF⟩ := exists_flat (x := prj 0 f) (s := u) (locArc_line hf 0 u)
    have h4 : F.switched e.opp (pass (prj 0 b)) r := by
      refine (switched_iff hf hb hu hF e.opp).2 ?_
      have : e.opp.opp = e := by cases e <;> rfl
      rw [this]; exact hsw
    have h5 := ((hR u r hu).dir e.opp F hF h4).unique h2
    cases e <;> exact Side.noConfusion h5)
  obtain rfl : t = t' := hsub h3 h3'
  obtain rfl : s = s' := hf.inj (h1.trans h1'.symm)
  rfl

/-- Lines ordered by height. -/
structure Grid (r : ℝ) (T : Set ℝ) (p : ℝ → ℝ → ℂ) : Prop where
  pos : 0 < r
  line : ∀ t ∈ T, ProperLine (p t)
  mono : ∀ t ∈ T, ∀ t' ∈ T, t ≤ t' → downSet (p t) ⊆ downSet (p t')
  mem : ∀ t ∈ T, ∀ n : ℤ, t + n * r ∈ T
  shift : ∀ t ∈ T, ∀ (n : ℤ) (s : ℝ), p (t + n * r) s = deck n (p t s)

variable {T : Set ℝ} {p : ℝ → ℝ → ℂ}

theorem Grid.up (G : Grid r T p) {t t' : ℝ} (ht : t ∈ T) (ht' : t' ∈ T) (h : t ≤ t') :
    upSet (p t') ⊆ upSet (p t) := up_sub (G.line t ht) (G.line t' ht') (G.mono t ht t' ht' h)

theorem deck_eq (n : ℤ) (z : ℂ) : deck n z = z + ((2 * π * n : ℝ) : ℂ) * Complex.I := by
  unfold deck fullTurn; push_cast; ring

/-- Every point is above some line and below some line of the grid. -/
theorem Grid.escape (G : Grid r T p) {t : ℝ} (ht : t ∈ T) (z : ℂ) :
    ∃ M : ℤ, ∀ n : ℤ, (n ≤ -M → z ∈ upSet (p (t + n * r))) ∧ (M ≤ n → z ∈ downSet (p (t + n * r))) := by
  obtain ⟨H, hH⟩ := (G.line t ht).exists_im_bound z.re z.re
  have hπ := Real.two_pi_pos
  obtain ⟨M, hM⟩ := exists_int_gt ((|z.im| + |H|) / (2 * π))
  rw [div_lt_iff₀ hπ] at hM
  have hre : ∀ (n : ℤ) s, (p (t + n * r) s).re = (p t s).re := fun n s => by
    rw [G.shift t ht, deck_eq]; simp
  have him : ∀ (n : ℤ) s, (p (t + n * r) s).im = (p t s).im + 2 * π * n := fun n s => by
    rw [G.shift t ht, deck_eq]; simp
  refine ⟨M, fun n => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · apply (G.line _ (G.mem t ht n)).mem_upSet_of_ray
    rintro u hu ⟨s, hs⟩
    have h1 : (p t s).re = z.re := by rw [← hre n s, hs]; simp
    have h2 := hH s (by simp [h1])
    have h3 : (p (t + n * r) s).im = z.im + u := by rw [hs]; simp
    rw [him] at h3
    have h4 : (n : ℝ) ≤ -M := by exact_mod_cast hn
    have h5 : 2 * π * n ≤ 2 * π * (-M) := mul_le_mul_of_nonneg_left h4 hπ.le
    have := lt_of_abs_lt h2
    have := neg_abs_le z.im; have := le_abs_self H
    linarith
  · apply (G.line _ (G.mem t ht n)).mem_downSet_of_ray
    rintro u hu ⟨s, hs⟩
    have h1 : (p t s).re = z.re := by rw [← hre n s, hs]; simp
    have h2 := hH s (by simp [h1])
    have h3 : (p (t + n * r) s).im = z.im - u := by rw [hs]; simp
    rw [him] at h3
    have h4 : (M : ℝ) ≤ n := by exact_mod_cast hn
    have h5 : 2 * π * M ≤ 2 * π * n := mul_le_mul_of_nonneg_left h4 hπ.le
    have := neg_lt_of_abs_lt h2
    have := le_abs_self z.im; have := le_abs_self H
    linarith

/-- **The strip.** -/
theorem strip (G : Grid r T p) (hP : 0 < period k) (hT : ∀ n : ℤ, v + n * period k ∈ T)
    (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hR : ∀ t ∈ T, ∀ s u, p t s = b u → Con k (t - v) (ex (p t)) (ex b) s u) :
    ∃ n : ℤ, range b ⊆ closure (upSet (p (v + n * period k))) ∩
      closure (downSet (p (v + (n + 1 : ℤ) * period k))) := by
  set B : ℤ → ℝ := fun n => v + n * period k with hBd
  have hBm : ∀ {m n : ℤ}, m ≤ n → B m ≤ B n := fun {m n} h => by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this hP.le
    show v + m * period k ≤ v + n * period k
    linarith
  have hside : ∀ n, range b ⊆ closure (upSet (p (B n))) ∨ range b ⊆ closure (downSet (p (B n))) :=
    fun n => one_sided (G.line _ (hT n)) hb hloc fun s u h =>
      (hR _ (hT n) s u h).1 ⟨n, by show v + n * period k - v = _; ring⟩
  have h0 : v ∈ T := by simpa using hT 0
  obtain ⟨M, hM⟩ := G.escape h0 (b 0)
  obtain ⟨N, hN⟩ := exists_int_gt ((|(M : ℝ)| * r) / period k)
  rw [div_lt_iff₀ hP] at hN
  have hM' := neg_abs_le (M : ℝ)
  have hM'' := le_abs_self (M : ℝ)
  have hr := G.pos
  have hlow : range b ⊆ closure (upSet (p (B (-N)))) := by
    refine (hside (-N)).resolve_right fun h => ?_
    obtain ⟨hU, -, hdis, -⟩ := (G.line _ (hT (-N))).sides
    refine Set.disjoint_left.1 (hdis.closure_right hU) ?_ (h ⟨0, rfl⟩)
    refine G.up (hT (-N)) (G.mem v h0 (-M)) ?_ ((hM (-M)).1 le_rfl)
    show v + ((-N : ℤ) : ℝ) * period k ≤ v + ((-M : ℤ) : ℝ) * r
    push_cast; nlinarith
  have hhigh : ∀ n, N ≤ n → ¬ range b ⊆ closure (upSet (p (B n))) := fun n hn h => by
    obtain ⟨-, hD, hdis, -⟩ := (G.line _ (hT n)).sides
    refine Set.disjoint_left.1 (hdis.symm.closure_right hD) ?_ (h ⟨0, rfl⟩)
    refine G.mono _ (G.mem v h0 M) _ (hT n) ?_ ((hM M).2 le_rfl)
    refine le_trans ?_ (hBm hn)
    show v + (M : ℝ) * r ≤ v + (N : ℝ) * period k
    nlinarith
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n => range b ⊆ closure (upSet (p (B n))))
    ⟨N, fun n hn => not_lt.1 fun h => hhigh n h.le hn⟩ ⟨-N, hlow⟩
  refine ⟨n, fun q hq => ⟨hn hq, (hside (n + 1)).resolve_left (fun h => ?_) hq⟩⟩
  have := hmax _ h
  omega

/-- The integers in an open interval. -/
theorem ncard_ints {x ℓ : ℝ} :
    {i : ℤ | x < i ∧ (i : ℝ) < x + ℓ}.encard ≤ (⌈ℓ⌉₊ : ℕ∞) := by
  have h1 : {i : ℤ | x < i ∧ (i : ℝ) < x + ℓ} ⊆ Finset.Icc (⌊x⌋ + 1) (⌊x⌋ + ⌈ℓ⌉₊) := by
    rintro i ⟨h1, h2⟩
    have h3 := Int.floor_lt.2 h1
    have h4 := Int.lt_floor_add_one x
    have h5 := Nat.le_ceil ℓ
    have h6 : (i : ℝ) < ((⌊x⌋ + 1 + ⌈ℓ⌉₊ : ℤ) : ℝ) := by push_cast; linarith
    have h7 : i < ⌊x⌋ + 1 + ⌈ℓ⌉₊ := by exact_mod_cast h6
    simp only [Finset.coe_Icc, mem_Icc]
    omega
  refine (encard_le_encard h1).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Int.card_Icc]
  exact le_of_eq (by congr 1; omega)

/-- **The count.** -/
theorem strip_count (G : Grid r T p) (hP : 0 < period k) (hT : ∀ n : ℤ, v + n * period k ∈ T)
    (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hR : ∀ t ∈ T, ∀ s u, p t s = b u → Con k (t - v) (ex (p t)) (ex b) s u) {τ : ℝ} (hτ : τ ∈ T) :
    {q : ℝ × ℝ | XP (ex (p τ)) (ex b) q.1 q.2}.encard ≤ (⌈period k / r⌉₊ : ℕ∞) := by
  obtain ⟨n, hn⟩ := strip G hP hT hb hloc hR
  have hr := G.pos
  have hex : ∀ i : ℤ, ex (p (τ + i * r)) = ex (p τ) := fun i => funext fun s => by
    show Complex.exp _ = _
    rw [G.shift τ hτ, N29_1.exp_deck]; rfl
  set x := (v + n * period k - τ) / r with hx
  set I : Set ℤ := {i | x < i ∧ (i : ℝ) < x + period k / r} with hI
  have hxr : x * r = v + n * period k - τ := div_mul_cancel₀ _ hr.ne'
  have hyr : (x + period k / r) * r = v + (n + 1 : ℤ) * period k - τ := by
    rw [add_mul, hxr, div_mul_cancel₀ _ hr.ne']; push_cast; ring
  -- each crossing belongs to a line strictly between the barriers
  have key : ∀ q : ℝ × ℝ, XP (ex (p τ)) (ex b) q.1 q.2 → ∃ i ∈ I, p (τ + i * r) q.1 = b q.2 := by
    rintro ⟨s, u⟩ h
    obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (b u) = Complex.exp (p τ s) from h.1.symm)
    have h1 : p (τ + i * r) s = b u := by
      rw [G.shift τ hτ, deck_eq, hi]; push_cast; ring
    refine ⟨i, ?_, h1⟩
    obtain ⟨-, e, F, hF, hs⟩ := h
    have hno : ¬ (range b ⊆ closure (upSet (p (τ + i * r))) ∨
        range b ⊆ closure (downSet (p (τ + i * r)))) := fun hside =>
      no_cross_of_side (z := 0) (G.line _ (G.mem τ hτ i)) hb h1 hside
        ⟨e, F, by rw [prj_zero, hex]; exact hF, by rw [prj_zero]; exact hs⟩
    constructor
    · by_contra hcon
      refine hno (Or.inl fun q hq => closure_mono (G.up (G.mem τ hτ i) (hT n) ?_) (hn hq).1)
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hr.le
      linarith
    · by_contra hcon
      refine hno (Or.inr fun q hq => closure_mono (G.mono _ (hT (n + 1)) _ (G.mem τ hτ i) ?_)
        (hn hq).2)
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hr.le
      linarith
  have hsub : {q : ℝ × ℝ | XP (ex (p τ)) (ex b) q.1 q.2} ⊆
      ⋃ i ∈ I, {q : ℝ × ℝ | p (τ + i * r) q.1 = b q.2 ∧ XP (ex (p τ)) (ex b) q.1 q.2} :=
    fun q hq => by
      obtain ⟨i, hi, h1⟩ := key q hq
      exact mem_iUnion₂.2 ⟨i, hi, h1, hq⟩
  have hone : ∀ i ∈ I,
      {q : ℝ × ℝ | p (τ + i * r) q.1 = b q.2 ∧ XP (ex (p τ)) (ex b) q.1 q.2}.Subsingleton := by
    rintro i ⟨h1, h2⟩
    have hm := G.mem τ hτ i
    rw [← hex i]
    refine one_cross (k := k) (D := τ + i * r - v) (G.line _ hm) hb hloc fun s u hsu =>
      (hR _ hm s u hsu).2 ?_
    rintro ⟨m, hmm⟩
    have h3 : (n : ℝ) * period k < m * period k := by
      have := mul_lt_mul_of_pos_right h1 hr; linarith
    have h4 : (m : ℝ) * period k < ((n + 1 : ℤ) : ℝ) * period k := by
      have := mul_lt_mul_of_pos_right h2 hr; linarith
    have h5 : n < m := by exact_mod_cast lt_of_mul_lt_mul_right h3 hP.le
    have h6 : m < n + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h4 hP.le
    omega
  -- an injection into the integers
  classical
  let g : ℝ × ℝ → ℤ := fun q => if h : XP (ex (p τ)) (ex b) q.1 q.2 then (key q h).choose else 0
  have hg : ∀ q (h : XP (ex (p τ)) (ex b) q.1 q.2), g q ∈ I ∧ p (τ + g q * r) q.1 = b q.2 :=
    fun q h => by
      have h1 : g q = (key q h).choose := dite_eq_left h
      rw [h1]; exact (key q h).choose_spec
  have hinj : InjOn g {q : ℝ × ℝ | XP (ex (p τ)) (ex b) q.1 q.2} := fun q hq q' hq' h => by
    refine hone _ (hg q hq).1 ⟨(hg q hq).2, hq⟩ ⟨?_, hq'⟩
    rw [h]; exact (hg q' hq').2
  refine (encard_le_encard_of_injOn (t := I) (fun q hq => (hg q hq).1) hinj).trans
    ncard_ints

theorem mem_line (hf : ProperLine f) {z : ℂ} (h1 : z ∈ closure (upSet f))
    (h2 : z ∈ closure (downSet f)) : z ∈ range f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  by_contra h
  have h3 : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact h
  rcases h3 with h3 | h3
  · exact Set.disjoint_left.1 (hdis.closure_right hU) h3 h2
  · exact Set.disjoint_left.1 (hdis.symm.closure_right hD) h3 h1

/-- **Translates far apart do not cross.** -/
theorem strip_self (G : Grid r T p) (hP : 0 < period k) (hT : ∀ n : ℤ, v + n * period k ∈ T)
    (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hR : ∀ t ∈ T, ∀ s u, p t s = b u → Con k (t - v) (ex (p t)) (ex b) s u) {j : ℤ}
    (hj : period k ≤ |(j : ℝ)| * r) {s u : ℝ} (hsu : b s = deck j (b u)) :
    ¬ XP (ex b) (ex b) s u := by
  obtain ⟨n, hn⟩ := strip G hP hT hb hloc hR
  set c : ℝ → ℂ := fun t => deck j (b t) with hc
  have hcc : Continuous c := by
    have : c = fun t => b t + ((2 * π * j : ℝ) : ℂ) * Complex.I := funext fun t => deck_eq j _
    rw [this]; exact hb.add continuous_const
  have hexc : ex c = ex b := funext fun t => N29_1.exp_deck j _
  have htr : ∀ t ∈ T, ∀ z, (deck j z ∈ downSet (p (t + j * r)) ↔ z ∈ downSet (p t)) ∧
      (deck j z ∈ upSet (p (t + j * r)) ↔ z ∈ upSet (p t)) := fun t ht z => by
    have h1 := N29_1.sides_translate (G.line t ht) (G.line _ (G.mem t ht j))
      (w := ((2 * π * j : ℝ) : ℂ) * Complex.I) (by
        rw [← range_comp]
        exact congrArg range (funext fun s => by rw [G.shift t ht, deck_eq]; rfl)) z
    rw [deck_eq]
    exact ⟨h1.2, h1.1⟩
  have hdc : Continuous (deck j) := by
    have : deck j = fun z => z + ((2 * π * j : ℝ) : ℂ) * Complex.I := funext fun z => deck_eq j z
    rw [this]; exact continuous_id.add continuous_const
  have h0 := hT n
  have h1 := hT (n + 1)
  have e1 : v + ((n + 1 : ℤ) : ℝ) * period k = v + n * period k + period k := by push_cast; ring
  rcases le_or_gt 0 j with hj0 | hj0
  · have hj1 : |(j : ℝ)| = j := abs_of_nonneg (by exact_mod_cast hj0)
    rw [hj1] at hj
    have hcS : range c ⊆ closure (upSet (p (v + ((n + 1 : ℤ) : ℝ) * period k))) := by
      rintro _ ⟨t, rfl⟩
      refine closure_mono (G.up h1 (G.mem _ h0 j) (by linarith))
        (map_mem_closure (f := deck j) hdc (hn ⟨t, rfl⟩).1 fun z hz => ((htr _ h0 z).2).2 hz)
    intro hx
    obtain ⟨L, hL⟩ : ∃ q, p (v + ((n + 1 : ℤ) : ℝ) * period k) q = b s := by
      have hD : b s ∈ closure (downSet (p (v + ((n + 1 : ℤ) : ℝ) * period k))) := (hn ⟨s, rfl⟩).2
      have hU : b s ∈ closure (upSet (p (v + ((n + 1 : ℤ) : ℝ) * period k))) := by
        rw [hsu]; exact hcS ⟨u, rfl⟩
      exact mem_line (G.line _ h1) hU hD
    refine no_cross_sep (G.line _ h1) hb hcc hL (hL.trans hsu) (Or.inl ⟨rfl, rfl⟩)
      (fun q hq => (hn hq).2) hcS ?_
    rw [hexc]; exact hx
  · have hj1 : |(j : ℝ)| = -j := abs_of_neg (by exact_mod_cast hj0)
    rw [hj1] at hj
    have hcS : range c ⊆ closure (downSet (p (v + (n : ℝ) * period k))) := by
      rintro _ ⟨t, rfl⟩
      refine closure_mono (G.mono _ (G.mem _ h1 j) _ h0 (by linarith))
        (map_mem_closure (f := deck j) hdc (hn ⟨t, rfl⟩).2 fun z hz => ((htr _ h1 z).1).2 hz)
    intro hx
    obtain ⟨L, hL⟩ : ∃ q, p (v + (n : ℝ) * period k) q = b s := by
      have hU : b s ∈ closure (upSet (p (v + (n : ℝ) * period k))) := (hn ⟨s, rfl⟩).1
      have hD : b s ∈ closure (downSet (p (v + (n : ℝ) * period k))) := by
        rw [hsu]; exact hcS ⟨u, rfl⟩
      exact mem_line (G.line _ h0) hU hD
    refine no_cross_sep (G.line _ h0) hb hcc hL (hL.trans hsu) (Or.inr ⟨rfl, rfl⟩)
      (fun q hq => (hn hq).1) hcS ?_
    rw [hexc]; exact hx

/-- **A line of the grid does not cross its projection.** -/
theorem grid_self (G : Grid r T p) {τ : ℝ} (hτ : τ ∈ T) (s u : ℝ) :
    ¬ XP (ex (p τ)) (ex (p τ)) s u := by
  rintro ⟨h0, h⟩
  obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (p τ u) = Complex.exp (p τ s) from h0.symm)
  have h1 : p (τ + i * r) s = p τ u := by
    rw [G.shift τ hτ, deck_eq, hi]; push_cast; ring
  have hm := G.mem τ hτ i
  have hex : ex (p (τ + i * r)) = ex (p τ) := funext fun s => by
    show Complex.exp _ = _
    rw [G.shift τ hτ, N29_1.exp_deck]; rfl
  obtain ⟨e, F, hF, hs⟩ := h
  refine no_cross_of_side (z := 0) (G.line _ hm) (G.line τ hτ).cont h1 ?_
    ⟨e, F, by rw [prj_zero, hex]; exact hF, by rw [prj_zero]; exact hs⟩
  have h2 := (G.line τ hτ).subset_closure_sides
  rcases le_total (τ + i * r) τ with h3 | h3
  · exact Or.inl fun q hq => closure_mono (G.up hm hτ h3) (h2 hq).1
  · exact Or.inr fun q hq => closure_mono (G.mono _ hτ _ hm h3) (h2 hq).2

end IGBlueprint.Lib.N29_12Fin
