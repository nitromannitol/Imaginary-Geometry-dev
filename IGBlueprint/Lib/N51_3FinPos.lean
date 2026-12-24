import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Order.ExtendFrom
import IGBlueprint.Lib.N51_3FinNea

/-!
# Node 51.3: the clock of the tour

`pos T w A` is a number in `[0, 1]`: the sum over the branches `k` of `w k` times the part of the branch `k` which is not after `A`. It is
strictly increasing in the order of the tour (`pos_lt`), its values at a dense set of points of the branches are dense in `[0, 1]`
(`pos_dense`), and points with close values are close in space (`pos_near`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

namespace Twig

variable {ι : Type*} (T : Twig ι)

/-- The part of the branch `k` which is not after `A`. -/
def lev (k : ι) (A : ι × ℝ) : ℝ := sSup {r | r ∈ Icc (0:ℝ) 1 ∧ ¬ T.lt A (k, r * T.L k)}

theorem lev_bdd (k : ι) (A : ι × ℝ) : BddAbove {r | r ∈ Icc (0:ℝ) 1 ∧ ¬ T.lt A (k, r * T.L k)} := ⟨1, fun _ h => h.1.2⟩

theorem not_lt_zero {A : ι × ℝ} (hA : 0 ≤ A.2) (k : ι) : ¬ T.lt A (k, 0) := by
  rintro (h | h)
  · linarith [h.2]
  · linarith [h.2.1, T.pos A.1 k]

theorem lev_zero_mem {A : ι × ℝ} (hA : A ∈ T.Pt) (k : ι) : (0:ℝ) ∈ {r | r ∈ Icc (0:ℝ) 1 ∧ ¬ T.lt A (k, r * T.L k)} :=
  ⟨⟨le_rfl, zero_le_one⟩, by rw [zero_mul]; exact T.not_lt_zero hA.1 k⟩

theorem lev_mem {A : ι × ℝ} (hA : A ∈ T.Pt) (k : ι) : T.lev k A ∈ Icc (0:ℝ) 1 :=
  ⟨le_csSup (T.lev_bdd k A) (T.lev_zero_mem hA k), csSup_le ⟨_, T.lev_zero_mem hA k⟩ fun _ h => h.1.2⟩

theorem not_lt_trans {A B C : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) (h1 : ¬ T.lt B A) (h2 : ¬ T.lt C B) : ¬ T.lt C A := by
  intro h
  rcases T.lt_total hA hB with h3 | h3 | h3
  · exact h2 (T.lt_trans h h3)
  · obtain ⟨i, a⟩ := A; obtain ⟨j, b⟩ := B; obtain ⟨k, c⟩ := C
    obtain ⟨e, h3⟩ := h3
    simp only at e h3
    subst e
    exact h2 ((T.lt_congr' h3).1 h)
  · exact h1 h3

theorem lev_mono {A B : ι × ℝ} (hA : A ∈ T.Pt) (_hB : B ∈ T.Pt) (h : ¬ T.lt B A) (k : ι) : T.lev k A ≤ T.lev k B := by
  refine csSup_le_csSup (T.lev_bdd k B) ⟨_, T.lev_zero_mem hA k⟩ fun r hr => ⟨hr.1, ?_⟩
  have hr' : (k, r * T.L k) ∈ T.Pt := ⟨mul_nonneg hr.1.1 (T.Lpos k).le, mul_le_of_le_one_left (T.Lpos k).le hr.1.2⟩
  exact T.not_lt_trans hr' hA hr.2 h

theorem scale_mem {k : ι} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : (k, r * T.L k) ∈ T.Pt :=
  ⟨mul_nonneg hr.1 (T.Lpos k).le, mul_le_of_le_one_left (T.Lpos k).le hr.2⟩

theorem lev_le {A : ι × ℝ} (hA : A ∈ T.Pt) {k : ι} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (h : ¬ T.lt (k, r * T.L k) A) : T.lev k A ≤ r := by
  refine csSup_le ⟨_, T.lev_zero_mem hA k⟩ fun s hs => ?_
  by_contra! h1
  have h2 : T.lt (k, r * T.L k) (k, s * T.L k) := (T.lt_same (T.scale_mem hr).2).2 (mul_lt_mul_of_pos_right h1 (T.Lpos k))
  exact T.not_lt_trans (T.scale_mem hs.1) hA hs.2 h h2

theorem le_lev {A : ι × ℝ} {k : ι} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (h : ¬ T.lt A (k, r * T.L k)) : r ≤ T.lev k A :=
  le_csSup (T.lev_bdd k A) ⟨hr, h⟩

/-- The weights of the branches. -/
structure Weight (w : ι → ℝ) : Prop where
  pos : ∀ k, 0 < w k
  sum : HasSum w 1

variable (w : ι → ℝ)

/-- **The clock of the tour.** -/
def pos' (A : ι × ℝ) : ℝ := ∑' k, w k * T.lev k A

variable {T} {w}

theorem Weight.summable (hw : Weight w) {A : ι × ℝ} (hA : A ∈ T.Pt) : Summable fun k => w k * T.lev k A :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (hw.pos k).le (T.lev_mem hA k).1)
    (fun k => mul_le_of_le_one_right (hw.pos k).le (T.lev_mem hA k).2) hw.sum.summable

theorem Weight.mem (hw : Weight w) {A : ι × ℝ} (hA : A ∈ T.Pt) : T.pos' w A ∈ Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg fun k => mul_nonneg (hw.pos k).le (T.lev_mem hA k).1, by
    rw [← hw.sum.tsum_eq]
    exact (hw.summable hA).tsum_le_tsum (fun k => mul_le_of_le_one_right (hw.pos k).le (T.lev_mem hA k).2) hw.sum.summable⟩

theorem Weight.mono (hw : Weight w) {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) (h : ¬ T.lt B A) : T.pos' w A ≤ T.pos' w B :=
  (hw.summable hA).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (T.lev_mono hA hB h k) (hw.pos k).le) (hw.summable hB)

/-- A piece of a branch between two points. -/
theorem Weight.gap (hw : Weight w) {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) (h : ¬ T.lt B A) {k : ι} {r r' : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ r') (h2 : r' ≤ T.L k) (hr : ¬ T.lt (k, r) A) (hr' : ¬ T.lt B (k, r')) : w k * ((r' - r) / T.L k) ≤ T.pos' w B - T.pos' w A := by
  have hL := T.Lpos k
  have e : ∀ x : ℝ, x / T.L k * T.L k = x := fun x => div_mul_cancel₀ x hL.ne'
  have m1 : r / T.L k ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h0 hL.le, (div_le_one hL).2 (h1.trans h2)⟩
  have m2 : r' / T.L k ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (h0.trans h1) hL.le, (div_le_one hL).2 h2⟩
  have g1 := T.lev_le hA m1 (by rw [e]; exact hr)
  have g2 := T.le_lev (A := B) m2 (by rw [e]; exact hr')
  have hs := (hw.summable hB).sub (hw.summable hA)
  unfold pos'
  rw [← (hw.summable hB).tsum_sub (hw.summable hA)]
  refine le_trans ?_ (hs.le_tsum k fun j _ => ?_)
  · rw [← mul_sub, sub_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw.pos k).le
  · rw [← mul_sub]
    exact mul_nonneg (hw.pos j).le (sub_nonneg.2 (T.lev_mono hA hB h j))

/-- Between two points there is a piece of a branch. -/
theorem piece {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) (h : T.lt A B) :
    ∃ r, 0 ≤ r ∧ r < B.2 ∧ ¬ T.lt (B.1, r) A := by
  obtain ⟨i, a⟩ := A; obtain ⟨j, b⟩ := B
  simp only
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · simp only at h1 h2
    have ha : a ≤ T.κ i j := by rcases h1 with h | h <;> linarith
    refine ⟨a, hA.1, h2, ?_⟩
    rw [T.lt_congr' ha]; exact T.lt_irrefl _
  · simp only at h1 h2 h3
    refine ⟨(T.κ i j + b) / 2, by linarith [T.pos i j, hB.1], by linarith, T.not_lt_of_fst h3 h1 (by linarith)⟩

/-- **The clock is strictly increasing.** -/
theorem Weight.lt (hw : Weight w) {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) (h : T.lt A B) : T.pos' w A < T.pos' w B := by
  obtain ⟨r, h0, h1, h2⟩ := piece hA hB h
  have h3 := hw.gap hA hB (fun h' => T.lt_asymm h h') h0 h1.le hB.2 h2 (T.lt_irrefl _)
  have h4 : 0 < w B.1 * ((B.2 - r) / T.L B.1) := mul_pos (hw.pos _) (div_pos (sub_pos.2 h1) (T.Lpos _))
  linarith

theorem Weight.not_lt (hw : Weight w) {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) (h : T.pos' w A ≤ T.pos' w B) : ¬ T.lt B A :=
  fun h' => absurd (hw.lt hB hA h') (_root_.not_lt.2 h)

theorem Weight.lt_iff (hw : Weight w) {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) : T.lt A B ↔ T.pos' w A < T.pos' w B :=
  ⟨hw.lt hA hB, fun h => by by_contra h'; exact absurd (hw.mono hB hA h') (_root_.not_le.2 h)⟩

theorem Weight.eq_iff (hw : Weight w) {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) : T.Same A B ↔ T.pos' w A = T.pos' w B := by
  constructor
  · intro h
    have h1 : ¬ T.lt A B := by
      obtain ⟨i, a⟩ := A; obtain ⟨j, b⟩ := B; obtain ⟨e, h⟩ := h
      simp only at e h; subst e
      rw [T.lt_congr h]; exact T.lt_irrefl _
    have h2 : ¬ T.lt B A := by
      obtain ⟨i, a⟩ := A; obtain ⟨j, b⟩ := B; obtain ⟨e, h⟩ := h
      simp only at e h; subst e
      rw [T.lt_congr' h]; exact T.lt_irrefl _
    exact le_antisymm (hw.mono hA hB h2) (hw.mono hB hA h1)
  · intro h
    rcases T.lt_total hA hB with h1 | h1 | h1
    · exact absurd h (hw.lt hA hB h1).ne
    · exact h1
    · exact absurd h.symm (hw.lt hB hA h1).ne

/-- **Points with close clocks are close in space.** -/
theorem Weight.near (hw : Weight w) {M : Type*} [PseudoMetricSpace M] {P : ι → ℝ → M} {b : ℝ → M}
    (hF : ∀ ε : ℝ, 0 < ε → ∃ (F : Set ι) (η : ℝ), F.Finite ∧ T.Fine F P b ε η) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A ∈ T.Pt, ∀ B ∈ T.Pt, |T.pos' w A - T.pos' w B| < δ → dist (P A.1 A.2) (P B.1 B.2) ≤ ε := by
  obtain ⟨F, η, hfin, hF⟩ := hF (ε/5) (by positivity)
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ f ∈ F, δ ≤ w f * (η / T.L f) := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun f hf => hf.elim⟩
    · obtain ⟨f, hf, hm⟩ := hfin.exists_minimalFor (fun f => w f * (η / T.L f)) F hne
      refine ⟨_, mul_pos (hw.pos f) (div_pos hF.eta (T.Lpos f)), fun g hg => ?_⟩
      rcases le_total (w f * (η / T.L f)) (w g * (η / T.L g)) with h | h
      · exact h
      · exact hm hg h
  have key : ∀ A ∈ T.Pt, ∀ B ∈ T.Pt, T.pos' w A ≤ T.pos' w B → T.pos' w B - T.pos' w A < δ → dist (P A.1 A.2) (P B.1 B.2) ≤ ε := by
    intro A hA B hB h1 h2
    have h3 := hF.near hA hB (hw.not_lt hA hB h1) fun f hf r r' h0 hL hr hn hn' => by
      have h4 := hw.gap hA hB (hw.not_lt hA hB h1) h0 (by linarith [hF.eta]) hL hn hn'
      have h5 := hd f hf
      have h6 : w f * (η / T.L f) ≤ w f * ((r' - r) / T.L f) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr (T.Lpos f).le) (hw.pos f).le
      linarith
    linarith
  refine ⟨δ, hδ, fun A hA B hB h => ?_⟩
  rcases le_total (T.pos' w A) (T.pos' w B) with h1 | h1
  · exact key A hA B hB h1 (by rw [abs_sub_comm] at h; exact (le_abs_self _).trans_lt h)
  · rw [dist_comm]; exact key B hB A hA h1 ((le_abs_self _).trans_lt h)

/-! ### Dense values -/

/-- `E i` is dense in the length of each branch. -/
def Dns (T : Twig ι) (E : ι → Set ℝ) : Prop := ∀ i r r', 0 ≤ r → r < r' → r' ≤ T.L i → ∃ ℓ ∈ Ioo r r', ℓ ∈ E i

/-- The points of the branches in `E`. -/
def Evs (T : Twig ι) (E : ι → Set ℝ) : Set (ι × ℝ) := {A | A ∈ T.Pt ∧ A.2 ∈ E A.1}

/-- **The values of the clock are dense.** -/
theorem Weight.dense (hw : Weight w) {E : ι → Set ℝ} (hE : T.Dns E) : Icc (0:ℝ) 1 ⊆ closure (T.pos' w '' T.Evs E) := by
  intro c hc
  rw [Metric.mem_closure_iff]
  suffices h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∃ b ∈ T.pos' w '' T.Evs E, dist c b < ε by
    intro ε hε
    obtain ⟨b, hb, hd⟩ := h (min ε (1/4)) (lt_min hε (by norm_num)) (min_le_right _ _)
    exact ⟨b, hb, hd.trans_le (min_le_left _ _)⟩
  intro ε hε hε4
  by_contra! hno
  have hout : ∀ A ∈ T.Evs E, T.pos' w A ≤ c - ε ∨ c + ε ≤ T.pos' w A := by
    intro A hA
    have h := hno _ (mem_image_of_mem _ hA)
    rw [Real.dist_eq] at h
    rcases le_abs.1 h with h | h
    · left; linarith
    · right; linarith
  -- finitely many branches
  obtain ⟨K, hK⟩ := (summable_iff_vanishing_norm.1 hw.sum.summable) (ε/2) (by positivity)
  have hKs : ∑ k ∈ K, w k ≤ 1 := by
    rw [← hw.sum.tsum_eq]; exact hw.sum.summable.sum_le_tsum K fun k _ => (hw.pos k).le
  have hKt : 1 - ∑ k ∈ K, w k ≤ ε/2 := by
    have h1 := hw.sum.summable.sum_add_tsum_compl (s := K)
    rw [hw.sum.tsum_eq] at h1
    have h2 : ∑' k : ↑(↑K : Set ι)ᶜ, w k ≤ ε/2 := by
      refine Real.tsum_le_of_sum_le (fun k => (hw.pos k).le) fun t => ?_
      have h3 := hK (t.map (Function.Embedding.subtype _)) (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact y.2 hx')
      rw [Finset.sum_map] at h3
      exact (le_abs_self _).trans h3.le
    linarith
  -- the comparison of values from the comparison of the levels
  have cmp : ∀ (A : ι × ℝ) (g : ι → ℝ), A ∈ T.Pt → (∀ k ∈ K, T.lev k A ≤ g k) → T.pos' w A ≤ ∑ k ∈ K, w k * g k + ε/2 := by
    intro A g hA h
    have h1 := (hw.summable hA).sum_add_tsum_compl (s := K)
    have h2 : ∑' k : ↑(↑K : Set ι)ᶜ, w k * T.lev k A ≤ 1 - ∑ k ∈ K, w k := by
      have h3 := hw.sum.summable.sum_add_tsum_compl (s := K)
      rw [hw.sum.tsum_eq] at h3
      rw [← h3, add_sub_cancel_left]
      exact Summable.tsum_le_tsum (fun k => mul_le_of_le_one_right (hw.pos k).le (T.lev_mem hA k).2)
        ((hw.summable hA).subtype _) (hw.sum.summable.subtype _)
    have h4 : ∑ k ∈ K, w k * T.lev k A ≤ ∑ k ∈ K, w k * g k :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k hk) (hw.pos k).le
    unfold pos'
    linarith
  have cmp' : ∀ (A : ι × ℝ) (g : ι → ℝ), A ∈ T.Pt → (∀ k ∈ K, g k ≤ T.lev k A) → ∑ k ∈ K, w k * g k ≤ T.pos' w A := by
    intro A g hA h
    have h1 := (hw.summable hA).sum_le_tsum K fun k _ => mul_nonneg (hw.pos k).le (T.lev_mem hA k).1
    exact (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k hk) (hw.pos k).le).trans h1
  -- the thresholds
  set R : ι → Set ℝ := fun k => insert 0 {r | r ∈ Icc (0:ℝ) 1 ∧ r * T.L k ∈ E k ∧ T.pos' w (k, r * T.L k) ≤ c - ε} with hR
  set ρ : ι → ℝ := fun k => sSup (R k) with hρ
  have hRb : ∀ k, BddAbove (R k) := fun k => ⟨1, by rintro r (rfl | h); exacts [zero_le_one, h.1.2]⟩
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => le_csSup (hRb k) (mem_insert _ _)
  have hρ1 : ∀ k, ρ k ≤ 1 := fun k => csSup_le ⟨0, mem_insert _ _⟩ (by rintro r (rfl | h); exacts [zero_le_one, h.1.2])
  set η : ℝ := ε/8 with hη
  have hη0 : 0 < η := by positivity
  have evs : ∀ k r, r ∈ Icc (0:ℝ) 1 → r * T.L k ∈ E k → (k, r * T.L k) ∈ T.Evs E := fun k r h1 h2 => ⟨T.scale_mem h1, h2⟩
  -- the last early point
  have h1 : (∀ k ∈ K, ρ k ≤ η) ∨ ∃ A ∈ T.Pt, T.pos' w A ≤ c - ε ∧ ∀ k ∈ K, ρ k - η ≤ T.lev k A := by
    by_cases h : ∀ k ∈ K, ρ k ≤ η
    · exact Or.inl h
    right
    push Not at h
    have hp : ∀ k, ∃ r, η < ρ k → r ∈ Icc (0:ℝ) 1 ∧ r * T.L k ∈ E k ∧ T.pos' w (k, r * T.L k) ≤ c - ε ∧ ρ k - η < r := by
      intro k
      by_cases h2 : η < ρ k
      · obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩ (show ρ k - η < sSup (R k) by change ρ k - η < ρ k; linarith)
        rcases hr with rfl | hr
        · linarith
        · exact ⟨r, fun _ => ⟨hr.1, hr.2.1, hr.2.2, hr'⟩⟩
      · exact ⟨0, fun h3 => absurd h3 h2⟩
    choose r hr using hp
    obtain ⟨k₀, hk₀, hk₀'⟩ := h
    obtain ⟨m, hm, hmax⟩ := (K.filter fun k => η < ρ k).exists_max_image (fun k => T.pos' w (k, r k * T.L k))
      ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hk₀'⟩⟩
    have hm' := hr m (Finset.mem_filter.1 hm).2
    refine ⟨(m, r m * T.L m), T.scale_mem hm'.1, hm'.2.2.1, fun k hk => ?_⟩
    by_cases h2 : η < ρ k
    · have hk' := hr k h2
      refine hk'.2.2.2.le.trans (T.le_lev hk'.1 ?_)
      exact hw.not_lt (T.scale_mem hk'.1) (T.scale_mem hm'.1) (hmax k (Finset.mem_filter.2 ⟨hk, h2⟩))
    · linarith [(T.lev_mem (T.scale_mem (k := m) hm'.1) k).1]
  -- the first late point
  have h2 : (∀ k ∈ K, 1 - η ≤ ρ k) ∨ ∃ A ∈ T.Pt, c + ε ≤ T.pos' w A ∧ ∀ k ∈ K, T.lev k A ≤ ρ k + η := by
    by_cases h : ∀ k ∈ K, 1 - η ≤ ρ k
    · exact Or.inl h
    right
    push Not at h
    have hp : ∀ k, ∃ r, ρ k < 1 - η → r ∈ Icc (0:ℝ) 1 ∧ c + ε ≤ T.pos' w (k, r * T.L k) ∧ r ≤ ρ k + η := by
      intro k
      by_cases h2 : ρ k < 1 - η
      · have hL := T.Lpos k
        obtain ⟨ℓ, hℓ, hE'⟩ := hE k (ρ k * T.L k) ((ρ k + η) * T.L k) (mul_nonneg (hρ0 k) hL.le)
          (mul_lt_mul_of_pos_right (by linarith) hL) (mul_le_of_le_one_left hL.le (by linarith))
        have e : ℓ / T.L k * T.L k = ℓ := div_mul_cancel₀ _ hL.ne'
        have g1 : ρ k < ℓ / T.L k := (lt_div_iff₀ hL).2 hℓ.1
        have g2 : ℓ / T.L k < ρ k + η := (div_lt_iff₀ hL).2 hℓ.2
        have g3 : ℓ / T.L k ∈ Icc (0:ℝ) 1 := ⟨(hρ0 k).trans g1.le, by linarith⟩
        refine ⟨ℓ / T.L k, fun _ => ⟨g3, ?_, g2.le⟩⟩
        rcases hout _ (evs k _ g3 (by rw [e]; exact hE')) with h3 | h3
        · exact absurd (le_csSup (hRb k) (Or.inr ⟨g3, by rw [e]; exact hE', h3⟩)) (_root_.not_le.2 g1)
        · exact h3
      · exact ⟨0, fun h3 => absurd h3 h2⟩
    choose r hr using hp
    obtain ⟨k₀, hk₀, hk₀'⟩ := h
    obtain ⟨m, hm, hmin⟩ := (K.filter fun k => ρ k < 1 - η).exists_min_image (fun k => T.pos' w (k, r k * T.L k))
      ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hk₀'⟩⟩
    have hm' := hr m (Finset.mem_filter.1 hm).2
    refine ⟨(m, r m * T.L m), T.scale_mem hm'.1, hm'.2.1, fun k hk => ?_⟩
    by_cases h2 : ρ k < 1 - η
    · have hk' := hr k h2
      refine (T.lev_le (T.scale_mem hm'.1) hk'.1 ?_).trans hk'.2.2
      exact hw.not_lt (T.scale_mem hm'.1) (T.scale_mem hk'.1) (hmin k (Finset.mem_filter.2 ⟨hk, h2⟩))
    · linarith [(T.lev_mem (T.scale_mem (k := m) hm'.1) k).2]
  have hw0 : ∀ k ∈ K, 0 ≤ w k := fun k _ => (hw.pos k).le
  have hηK : ∑ k ∈ K, w k * η ≤ η := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hη0.le hKs
  have lin : ∀ g : ι → ℝ, ∑ k ∈ K, w k * (g k + η) = ∑ k ∈ K, w k * g k + ∑ k ∈ K, w k * η := fun g => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have lin' : ∀ g : ι → ℝ, ∑ k ∈ K, w k * (g k - η) = ∑ k ∈ K, w k * g k - ∑ k ∈ K, w k * η := fun g => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  -- the two bounds for the sum of the thresholds
  have b1 : ∑ k ∈ K, w k * ρ k ≤ max 0 (c - ε) + η := by
    rcases h1 with h | ⟨A, hA, hA1, hA2⟩
    · have : ∑ k ∈ K, w k * ρ k ≤ ∑ k ∈ K, w k * η := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k hk) (hw0 k hk)
      linarith [le_max_left (0:ℝ) (c - ε)]
    · have := cmp' A _ hA hA2
      rw [lin'] at this
      linarith [le_max_right (0:ℝ) (c - ε)]
  have b2 : min 1 (c + ε) - 2 * η - ε/2 ≤ ∑ k ∈ K, w k * ρ k := by
    rcases h2 with h | ⟨A, hA, hA1, hA2⟩
    · have : ∑ k ∈ K, w k * (1 - η) ≤ ∑ k ∈ K, w k * ρ k := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k hk) (hw0 k hk)
      rw [lin' fun _ => 1] at this
      simp only [mul_one] at this
      linarith [min_le_left (1:ℝ) (c + ε)]
    · have := cmp A _ hA hA2
      rw [lin] at this
      linarith [min_le_right (1:ℝ) (c + ε)]
  rcases max_cases (0:ℝ) (c - ε) with h3 | h3 <;> rcases min_cases (1:ℝ) (c + ε) with h4 | h4 <;> linarith [hc.1, hc.2]

/-! ### The continuous tour -/

/-- **The tour**: the points of the branches, read in the clock, extend to a continuous path. -/
theorem Weight.extend (hw : Weight w) {M : Type*} [MetricSpace M] [CompleteSpace M] {P : ι → ℝ → M} {b : ℝ → M}
    (hF : ∀ ε : ℝ, 0 < ε → ∃ (F : Set ι) (η : ℝ), F.Finite ∧ T.Fine F P b ε η) {E : ι → Set ℝ} (hE : T.Dns E) :
    ∃ Z : ℝ → M, ContinuousOn Z (Icc 0 1) ∧ ∀ A ∈ T.Pt, Z (T.pos' w A) = P A.1 A.2 := by
  classical
  set R : Set ℝ := T.pos' w '' T.Pt with hR
  have hd : Icc (0:ℝ) 1 ⊆ closure R := (hw.dense hE).trans (closure_mono (image_mono fun _ h => h.1))
  have hch : ∀ x, ∃ y : M, ∀ A ∈ T.Pt, T.pos' w A = x → P A.1 A.2 = y := by
    intro x
    by_cases h : ∃ A ∈ T.Pt, T.pos' w A = x
    · obtain ⟨A, hA, rfl⟩ := h
      refine ⟨P A.1 A.2, fun B hB e => ?_⟩
      refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨δ, hδ, h⟩ := hw.near hF hε
      exact h B hB A hA (by rw [e, sub_self, abs_zero]; exact hδ)
    · push Not at h
      by_cases hn : Nonempty M
      · exact ⟨hn.some, fun A hA e => absurd e (h A hA)⟩
      · by_cases hi : Nonempty ι
        · exact (hn ⟨P hi.some 0⟩).elim
        · have h1 : (0:ℝ) ∈ closure R := hd ⟨le_rfl, zero_le_one⟩
          obtain ⟨_, A, -, -⟩ := closure_nonempty_iff.1 ⟨_, h1⟩
          exact (hi ⟨A.1⟩).elim
  choose f hf using hch
  have hu : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x ∈ R, ∀ y ∈ R, |x - y| < δ → dist (f x) (f y) ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hw.near hF hε
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ h1
    rw [← hf _ A hA rfl, ← hf _ B hB rfl]
    exact h A hA B hB h1
  refine ⟨extendFrom R f, continuousOn_extendFrom hd fun x hx => ?_, fun A hA => ?_⟩
  · have hne : (𝓝[R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd hx)
    refine cauchy_map_iff_exists_tendsto.1 ?_
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hu (ε/2) (by positivity)
    refine ⟨f '' (Metric.ball x (δ/2) ∩ R), image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)))
      self_mem_nhdsWithin), ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have h1 := hy.1
    have h2 := hz.1
    rw [Metric.mem_ball, Real.dist_eq] at h1 h2
    refine (h y hy.2 z hz.2 ?_).trans_lt (by linarith)
    rw [abs_lt] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hA' : T.pos' w A ∈ R := mem_image_of_mem _ hA
    rw [hf _ A hA rfl]
    refine extendFrom_eq (subset_closure hA') (Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, h⟩ := hu (ε/2) (by positivity)
    exact ⟨δ, hδ, fun {y} hy hd => (h y hy _ hA' (by rwa [Real.dist_eq] at hd)).trans_lt (by linarith)⟩

end Twig
end IGBlueprint.Lib.N51_3Fin
