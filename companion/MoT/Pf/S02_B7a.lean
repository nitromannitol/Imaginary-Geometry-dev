import MoT.LevRegenDef

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S02_B7

/-! ## Clocks -/

section Clock

variable {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0}

lemma le_set_nonempty (h : IsClock F ℓ) (v : ℝ≥0) : {t | v ≤ ℓ t}.Nonempty :=
  (h.top.eventually_ge_atTop v).exists

lemma lt_set_nonempty (h : IsClock F ℓ) (v : ℝ≥0) : {t | v < ℓ t}.Nonempty :=
  (h.top.eventually_gt_atTop v).exists

lemma invL_le_iff (h : IsClock F ℓ) (v t : ℝ≥0) : invL ℓ v ≤ t ↔ v ≤ ℓ t := by
  constructor
  · intro ht
    have hmem : invL ℓ v ∈ {t | v ≤ ℓ t} :=
      (isClosed_le continuous_const h.cont).csInf_mem (le_set_nonempty h v) (OrderBot.bddBelow _)
    exact hmem.trans (h.mono ht)
  · intro ht
    exact csInf_le (OrderBot.bddBelow _) ht

lemma le_invR_iff (h : IsClock F ℓ) (v t : ℝ≥0) : t ≤ invR ℓ v ↔ ℓ t ≤ v := by
  constructor
  · intro ht
    have hclosed : IsClosed {t | ℓ t ≤ v} := isClosed_le h.cont continuous_const
    have hsub : Iio (invR ℓ v) ⊆ {t | ℓ t ≤ v} := fun u hu => by
      by_contra hc
      exact absurd (csInf_le (OrderBot.bddBelow {t | v < ℓ t}) (show v < ℓ u from not_le.1 hc)) (not_le.2 hu)
    rcases eq_or_ne (invR ℓ v) 0 with h0 | h0
    · have : t = 0 := le_antisymm (h0 ▸ ht) zero_le
      simp [this, h.zero]
    · have : invR ℓ v ∈ closure (Iio (invR ℓ v)) := by
        rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h0⟩]; exact self_mem_Iic
      exact (h.mono ht).trans (hclosed.closure_subset_iff.2 hsub this)
  · intro ht
    exact le_csInf (lt_set_nonempty h v) fun u hu => (h.mono.reflect_lt (ht.trans_lt hu)).le

lemma clock_invL (h : IsClock F ℓ) (v : ℝ≥0) : ℓ (invL ℓ v) = v := by
  refine le_antisymm ?_ ((invL_le_iff h v _).1 le_rfl)
  obtain ⟨t, -, ht⟩ : v ∈ ℓ '' Icc 0 (invL ℓ v) :=
    intermediate_value_Icc zero_le h.cont.continuousOn ⟨by simp [h.zero], (invL_le_iff h v _).1 le_rfl⟩
  have h1 : invL ℓ v ≤ t := (invL_le_iff h v t).2 ht.ge
  exact (h.mono h1).trans ht.le

lemma clock_invR (h : IsClock F ℓ) (v : ℝ≥0) : ℓ (invR ℓ v) = v := by
  refine le_antisymm ((le_invR_iff h v _).1 le_rfl) ?_
  obtain ⟨u, hu⟩ := lt_set_nonempty h v
  obtain ⟨t, -, ht⟩ : v ∈ ℓ '' Icc 0 u :=
    intermediate_value_Icc zero_le h.cont.continuousOn ⟨by simp [h.zero], le_of_lt hu⟩
  have h1 : t ≤ invR ℓ v := (le_invR_iff h v t).2 ht.le
  exact ht.ge.trans (h.mono h1)

lemma invL_le_invR (h : IsClock F ℓ) (v : ℝ≥0) : invL ℓ v ≤ invR ℓ v :=
  (invL_le_iff h v _).2 (clock_invR h v).ge

lemma invR_mem (h : IsClock F ℓ) (v : ℝ≥0) : invR ℓ v ∈ F := by
  refine (h.supp _).2 fun ε hε => ?_
  have h1 : ℓ (invR ℓ v - ε) ≤ v := (le_invR_iff h v _).1 tsub_le_self
  have h2 : v < ℓ (invR ℓ v + ε) :=
    not_le.1 fun hc => absurd ((le_invR_iff h v _).2 hc) (not_le.2 (lt_add_of_pos_right _ hε))
  exact h1.trans_lt h2

lemma invL_mem (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (v : ℝ≥0) : invL ℓ v ∈ F := by
  rcases eq_or_ne (invL ℓ v) 0 with hz | hz
  · rwa [hz]
  refine (h.supp _).2 fun ε hε => ?_
  have h1 : ℓ (invL ℓ v - ε) < v :=
    not_le.1 fun hc => absurd ((invL_le_iff h v _).2 hc)
      (not_le.2 (tsub_lt_self (pos_iff_ne_zero.2 hz) hε))
  have h2 : v ≤ ℓ (invL ℓ v + ε) := (invL_le_iff h v _).1 le_self_add
  exact h1.trans_le h2

/-- On a gap the clock is constant: no point of `F` in between. -/
lemma clock_gap_eq (h : IsClock F ℓ) {a b : ℝ≥0} (hg : IsGap F a b) : ℓ a = ℓ b := by
  refine le_antisymm (h.mono hg.lt.le) (not_lt.1 fun hlt => ?_)
  obtain ⟨w, h1, h2⟩ := exists_between hlt
  have hc := clock_invR h w
  refine hg.empty (invR ℓ w) ⟨?_, ?_⟩ (invR_mem h w)
  · exact h.mono.reflect_lt (hc.symm ▸ h1)
  · exact h.mono.reflect_lt (hc.symm ▸ h2)

/-- The gaps of `F` are the intervals `(T_{v-}, T_v)`. -/
lemma gap_iff (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (a b : ℝ≥0) :
    IsGap F a b ↔ ℓ b ∈ gapLabels ℓ ∧ a = invL ℓ (ℓ b) ∧ b = invR ℓ (ℓ b) := by
  constructor
  · intro hg
    have hab := clock_gap_eq h hg
    have haL : invL ℓ (ℓ b) ≤ a := (invL_le_iff h _ _).2 hab.ge
    have hbR : b ≤ invR ℓ (ℓ b) := (le_invR_iff h _ _).2 le_rfl
    have hLa : a ≤ invL ℓ (ℓ b) := by
      by_contra hc
      have hc' := not_le.1 hc
      have ha0 : 0 < a := lt_of_le_of_lt zero_le hc'
      set ε := min (a - invL ℓ (ℓ b)) (b - a) with hε
      have hε0 : 0 < ε := lt_min (tsub_pos_of_lt hc') (tsub_pos_of_lt hg.lt)
      have h1 := (h.supp a).1 hg.left ε hε0
      have h2 : ℓ (a + ε) ≤ ℓ b := by
        refine h.mono ?_
        calc a + ε ≤ a + (b - a) := by gcongr; exact min_le_right _ _
          _ = b := add_tsub_cancel_of_le hg.lt.le
      have h3 : ℓ b ≤ ℓ (a - ε) := by
        refine (invL_le_iff h _ _).1 ?_
        calc invL ℓ (ℓ b) = a - (a - invL ℓ (ℓ b)) := (tsub_tsub_cancel_of_le hc'.le).symm
          _ ≤ a - ε := tsub_le_tsub_left (min_le_left _ _) _
      exact absurd (h1.trans_le (h2.trans h3)) (lt_irrefl _)
    have hRb : invR ℓ (ℓ b) ≤ b := by
      by_contra hc
      have hc' := not_le.1 hc
      set ε := min (invR ℓ (ℓ b) - b) (b - a) with hε
      have hε0 : 0 < ε := lt_min (tsub_pos_of_lt hc') (tsub_pos_of_lt hg.lt)
      have h1 := (h.supp b).1 hg.right ε hε0
      have h2 : ℓ (b + ε) ≤ ℓ b := by
        refine (le_invR_iff h _ _).1 ?_
        calc b + ε ≤ b + (invR ℓ (ℓ b) - b) := by gcongr; exact min_le_left _ _
          _ = invR ℓ (ℓ b) := add_tsub_cancel_of_le hc'.le
      have h3 : ℓ b ≤ ℓ (b - ε) := by
        rw [← hab]
        refine h.mono ?_
        calc a = b - (b - a) := (tsub_tsub_cancel_of_le hg.lt.le).symm
          _ ≤ b - ε := tsub_le_tsub_left (min_le_right _ _) _
      exact absurd (h1.trans_le (h2.trans h3)) (lt_irrefl _)
    have ea : a = invL ℓ (ℓ b) := le_antisymm hLa haL
    have eb : b = invR ℓ (ℓ b) := le_antisymm hbR hRb
    refine ⟨?_, ea, eb⟩
    show invL ℓ (ℓ b) < invR ℓ (ℓ b)
    rw [← ea, ← eb]; exact hg.lt
  · rintro ⟨hv, ha, hb⟩
    have hlt : a < b := ha.trans_lt (lt_of_lt_of_eq hv hb.symm)
    refine ⟨hlt, ha ▸ invL_mem h h0 _, hb ▸ invR_mem h _, fun t ht htF => ?_⟩
    have key : ∀ u, a ≤ u → u ≤ b → ℓ u = ℓ b := fun u h1 h2 => by
      refine le_antisymm (h.mono h2) ?_
      have h3 : ℓ b ≤ ℓ a := (invL_le_iff h _ _).1 ha.ge
      exact h3.trans (h.mono h1)
    set ε := min (t - a) (b - t) with hε
    have hε0 : 0 < ε := lt_min (tsub_pos_of_lt ht.1) (tsub_pos_of_lt ht.2)
    have h1 := (h.supp t).1 htF ε hε0
    have h2 : a ≤ t - ε := by
      calc a = t - (t - a) := (tsub_tsub_cancel_of_le ht.1.le).symm
        _ ≤ t - ε := tsub_le_tsub_left (min_le_left _ _) _
    have h3 : t + ε ≤ b := by
      calc t + ε ≤ t + (b - t) := by gcongr; exact min_le_right _ _
        _ = b := add_tsub_cancel_of_le ht.2.le
    rw [key _ h2 (tsub_le_self.trans ht.2.le), key _ (ht.1.le.trans le_self_add) h3] at h1
    exact lt_irrefl _ h1

end Clock

/-! ## Gaps -/

section Gaps

variable {F : Set ℝ≥0}

/-- Two gaps either coincide or one ends before the other starts. -/
lemma gap_sep {a b a' b' : ℝ≥0} (h : IsGap F a b) (h' : IsGap F a' b') (hlt : a < a') : b ≤ a' :=
  not_lt.1 fun hc => h.empty a' ⟨hlt, hc⟩ h'.left

lemma gap_right_of_left {a b b' : ℝ≥0} (h : IsGap F a b) (h' : IsGap F a b') : b = b' :=
  le_antisymm (not_lt.1 fun hc => h.empty b' ⟨h'.lt, hc⟩ h'.right)
    (not_lt.1 fun hc => h'.empty b ⟨h.lt, hc⟩ h.right)

lemma gap_left_of_right {a a' b : ℝ≥0} (h : IsGap F a b) (h' : IsGap F a' b) : a = a' :=
  le_antisymm (not_lt.1 fun hc => h'.empty a ⟨hc, h.lt⟩ h.left)
    (not_lt.1 fun hc => h.empty a' ⟨hc, h'.lt⟩ h'.left)

lemma finite_long_gaps (F : Set ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) :
    {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun g => ⌊(g.2 : ℝ) / δ⌋₊) ?_ ?_
  · refine (Set.finite_Iic ⌊(t : ℝ) / δ⌋₊).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact Nat.floor_le_floor (by gcongr; exact_mod_cast hg.2.1)
  · have aux : ∀ g g' : ℝ≥0 × ℝ≥0, IsGap F g.1 g.2 → IsGap F g'.1 g'.2 → δ < (g'.2 : ℝ) - g'.1 →
        g.2 < g'.2 → ⌊(g.2 : ℝ) / δ⌋₊ < ⌊(g'.2 : ℝ) / δ⌋₊ := by
      intro g g' hg hg' hl hlt
      have h1 : g.2 ≤ g'.1 := not_lt.1 fun hc => hg'.empty g.2 ⟨hc, hlt⟩ hg.right
      have h2 : (g.2 : ℝ) / δ + 1 ≤ (g'.2 : ℝ) / δ := by
        have h1' : (g.2 : ℝ) ≤ g'.1 := by exact_mod_cast h1
        rw [div_add_one hδ.ne']
        gcongr
        linarith
      calc ⌊(g.2 : ℝ) / δ⌋₊ < ⌊(g.2 : ℝ) / δ⌋₊ + 1 := Nat.lt_succ_self _
        _ = ⌊(g.2 : ℝ) / δ + 1⌋₊ := (Nat.floor_add_one (by positivity)).symm
        _ ≤ ⌊(g'.2 : ℝ) / δ⌋₊ := Nat.floor_le_floor h2
    rintro g hg g' hg' he
    have h2 : g.2 = g'.2 := by
      rcases lt_trichotomy g.2 g'.2 with h | h | h
      · exact absurd he (aux g g' hg.1 hg'.1 hg'.2.2 h).ne
      · exact h
      · exact absurd he (aux g' g hg'.1 hg.1 hg.2.2 h).ne'
    exact Prod.ext (gap_left_of_right hg.1 (h2 ▸ hg'.1)) h2

/-- Only finitely many gaps before `M` carry an excursion of a càdlàg path larger than `δ`. -/
lemma finite_big_gaps {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E} (hx : IsCadlag x) (F : Set ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (M : ℝ≥0) :
    {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ M ∧ ∃ u ∈ Icc g.1 g.2, δ < ‖x u - x g.1‖}.Finite := by
  by_contra hinf
  set S := {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ M ∧ ∃ u ∈ Icc g.1 g.2, δ < ‖x u - x g.1‖} with hS
  have e := Set.Infinite.natEmbedding S hinf
  have hmem : ∀ n, (e n).1 ∈ S := fun n => (e n).2
  choose u hu hbig using fun n => (hmem n).2.2
  have hinj : Function.Injective fun n => (e n).1.1 := by
    intro n m hnm
    have h1 := (hmem n).1
    have h2 := (hmem m).1
    simp only at hnm
    rw [← hnm] at h2
    exact e.injective (Subtype.ext (Prod.ext hnm (gap_right_of_left h1 h2)))
  have haM : ∀ n, (e n).1.1 ∈ Icc (0 : ℝ≥0) M := fun n => ⟨zero_le, (hmem n).1.lt.le.trans (hmem n).2.1⟩
  obtain ⟨c, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq haM
  have hne : ∀ᶠ n in atTop, (e (φ n)).1.1 ≠ c := by
    have : {n | (e (φ n)).1.1 = c}.Subsingleton := fun n hn m hm =>
      hφ.injective (hinj (hn.trans hm.symm))
    rw [← Nat.cofinite_eq_atTop]
    exact this.finite.eventually_cofinite_notMem
  -- infinitely many on one side of the limit
  have hside : (∃ᶠ n in atTop, (e (φ n)).1.1 < c) ∨ ∃ᶠ n in atTop, c < (e (φ n)).1.1 := by
    refine frequently_or_distrib.1 (hne.frequently.mono fun n hn => ?_)
    exact lt_or_gt_of_ne hn
  have contra : ∀ ψ : ℕ → ℕ, Tendsto (fun n => x (u (ψ n)) - x (e (ψ n)).1.1) atTop (𝓝 0) → False := by
    intro ψ h0
    have h1 := h0.norm
    rw [norm_zero] at h1
    obtain ⟨n, hn⟩ := (h1.eventually_lt_const hδ).exists
    exact absurd (hbig (ψ n)) (not_lt.2 hn.le)
  rcases hside with h | h
  · obtain ⟨χ, hχ, hlt⟩ := extraction_of_frequently_atTop h
    set ψ := fun n => φ (χ n) with hψ
    have ha : Tendsto (fun n => (e (ψ n)).1.1) atTop (𝓝 c) := hlim.comp hχ.tendsto_atTop
    have hub : ∀ n, u (ψ n) < c := by
      intro n
      obtain ⟨m, hm⟩ := (ha.eventually_const_lt (hlt n)).exists
      have := gap_sep (hmem (ψ n)).1 (hmem (ψ m)).1 hm
      exact ((hu (ψ n)).2.trans this).trans_lt (hlt m)
    have hu' : Tendsto (fun n => u (ψ n)) atTop (𝓝 c) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds (fun n => (hu (ψ n)).1) fun n => (hub n).le
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT c
    have h1 := hl.comp (tendsto_nhdsWithin_iff.2 ⟨hu', Eventually.of_forall hub⟩)
    have h2 := hl.comp (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall hlt⟩)
    have := h1.sub h2
    rw [sub_self] at this
    exact contra ψ this
  · obtain ⟨χ, hχ, hlt⟩ := extraction_of_frequently_atTop h
    set ψ := fun n => φ (χ n) with hψ
    have ha : Tendsto (fun n => (e (ψ n)).1.1) atTop (𝓝 c) := hlim.comp hχ.tendsto_atTop
    have hb : Tendsto (fun n => (e (ψ n)).1.2) atTop (𝓝 c) := by
      refine tendsto_order.2 ⟨fun d hd => Eventually.of_forall fun n => ?_, fun d hd => ?_⟩
      · exact hd.trans ((hlt n).trans (hmem (ψ n)).1.lt)
      obtain ⟨n, hn⟩ := (ha.eventually_lt_const hd).exists
      filter_upwards [ha.eventually_lt_const (hlt n)] with m hm
      exact (gap_sep (hmem (ψ m)).1 (hmem (ψ n)).1 hm).trans_lt hn
    have hu' : Tendsto (fun n => u (ψ n)) atTop (𝓝 c) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb (fun n => (hu (ψ n)).1) fun n => (hu (ψ n)).2
    have hr : Tendsto x (𝓝[>] c) (𝓝 (x c)) := hx.isRightContinuous c
    have h1 := hr.comp (tendsto_nhdsWithin_iff.2
      ⟨hu', Eventually.of_forall fun n => (hlt n).trans_le (hu (ψ n)).1⟩)
    have h2 := hr.comp (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall hlt⟩)
    have := h1.sub h2
    rw [sub_self] at this
    exact contra ψ this

/-- The count formula at each time (pointwise; `GapClock` is the locally uniform form). -/
def PtClock (β : ℝ) (F : Set ℝ≥0) (ℓ : ℝ≥0 → ℝ≥0) : Prop :=
  ∀ t, Tendsto (fun δ : ℝ => Real.Gamma (1 - β) * δ ^ β * gapCount F δ t) (𝓝[>] 0) (𝓝 (ℓ t : ℝ))

lemma ptClock_of_gapClock {β : ℝ} {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : GapClock β F ℓ) : PtClock β F ℓ :=
  fun t => (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ t)

end Gaps

/-! ## The shift at a point of the set -/

section Shift

variable {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0}

lemma shift_gap_iff (s a b : ℝ≥0) : IsGap (shiftSet F s) a b ↔ IsGap F (s + a) (s + b) := by
  constructor
  · intro h
    refine ⟨add_lt_add_right h.lt s, h.left, h.right, fun t ht htF => ?_⟩
    have hs : s ≤ t := le_self_add.trans ht.1.le
    refine h.empty (t - s) ⟨lt_tsub_iff_left.2 ht.1, (tsub_lt_iff_left hs).2 ht.2⟩ ?_
    show s + (t - s) ∈ F
    rwa [add_tsub_cancel_of_le hs]
  · intro h
    exact ⟨lt_of_add_lt_add_left h.lt, h.left, h.right, fun t ht htF =>
      h.empty (s + t) ⟨add_lt_add_right ht.1 s, add_lt_add_right ht.2 s⟩ htF⟩

lemma gapCount_shift {s : ℝ≥0} (hs : s ∈ F) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) :
    gapCount F δ (s + t) = gapCount F δ s + gapCount (shiftSet F s) δ t := by
  set A := {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ s ∧ δ < (g.2 : ℝ) - g.1} with hA
  set B := {g : ℝ≥0 × ℝ≥0 | IsGap (shiftSet F s) g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1} with hB
  set sh : ℝ≥0 × ℝ≥0 → ℝ≥0 × ℝ≥0 := fun g => (s + g.1, s + g.2) with hsh
  have hlen : ∀ a b : ℝ≥0, ((s + b : ℝ≥0) : ℝ) - (s + a : ℝ≥0) = (b : ℝ) - a := fun a b => by
    push_cast; ring
  have hsplit : {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ s + t ∧ δ < (g.2 : ℝ) - g.1} = A ∪ sh '' B := by
    ext g
    constructor
    · rintro ⟨hg, hb, hl⟩
      by_cases hbs : g.2 ≤ s
      · exact Or.inl ⟨hg, hbs, hl⟩
      right
      have has : s ≤ g.1 := not_lt.1 fun hc => hg.empty s ⟨hc, not_le.1 hbs⟩ hs
      have e1 : s + (g.1 - s) = g.1 := add_tsub_cancel_of_le has
      have e2 : s + (g.2 - s) = g.2 := add_tsub_cancel_of_le (has.trans hg.lt.le)
      refine ⟨(g.1 - s, g.2 - s), ⟨?_, ?_, ?_⟩, Prod.ext e1 e2⟩
      · rw [shift_gap_iff, e1, e2]; exact hg
      · exact tsub_le_iff_left.2 hb
      · have := hlen (g.1 - s) (g.2 - s)
        rw [e1, e2] at this
        rwa [this] at hl
    · rintro (⟨hg, hb, hl⟩ | ⟨p, ⟨hg, hb, hl⟩, rfl⟩)
      · exact ⟨hg, hb.trans le_self_add, hl⟩
      · exact ⟨(shift_gap_iff s _ _).1 hg, add_le_add_right hb s, by rw [hsh]; simpa only [hlen] using hl⟩
  have hAf : A.Finite := finite_long_gaps F hδ s
  have hBf : B.Finite := finite_long_gaps (shiftSet F s) hδ t
  have hdisj : Disjoint A (sh '' B) := by
    rw [Set.disjoint_left]
    rintro g ⟨hg, hb, -⟩ ⟨p, ⟨hp, -, -⟩, rfl⟩
    exact absurd hb (not_le.2 (lt_of_le_of_lt le_self_add ((shift_gap_iff s _ _).1 hp).lt))
  have hinj : Function.Injective sh := fun p q h => by
    rw [hsh] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (add_left_cancel h.1) (add_left_cancel h.2)
  unfold gapCount
  rw [hsplit, Set.ncard_union_eq hdisj hAf (hBf.image sh), Set.ncard_image_of_injective _ hinj]

lemma ptClock_shift {β : ℝ} {s : ℝ≥0} (hs : s ∈ F) (h : PtClock β F ℓ) (hm : Monotone ℓ) :
    PtClock β (shiftSet F s) fun t => ℓ (s + t) - ℓ s := by
  intro t
  have h1 := (h (s + t)).sub (h s)
  have e : ((ℓ (s + t) - ℓ s : ℝ≥0) : ℝ) = (ℓ (s + t) : ℝ) - ℓ s := NNReal.coe_sub (hm le_self_add)
  rw [e]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [gapCount_shift hs hδ]
  push_cast; ring

/-- The clock after `s`, when `T_{v-} = T_v = s`. -/
lemma isClock_shift (h : IsClock F ℓ) {v s : ℝ≥0} (hR : s = invR ℓ v) :
    IsClock (shiftSet F s) (fun t => ℓ (s + t) - v) := by
  have hv : ℓ s = v := by rw [hR, clock_invR h]
  have hge : ∀ t, v ≤ ℓ (s + t) := fun t => hv ▸ h.mono le_self_add
  have hgt : ∀ t, 0 < t → v < ℓ (s + t) := fun t ht =>
    not_le.1 fun hc => absurd ((le_invR_iff h v _).2 hc) (not_le.2 (hR ▸ lt_add_of_pos_right _ ht))
  refine ⟨(h.cont.comp (continuous_const.add continuous_id)).sub continuous_const, fun a b hab =>
    tsub_le_tsub_right (h.mono (add_le_add_right hab s)) v, by simp [hv], ?_, fun t => ?_⟩
  · refine tendsto_atTop.2 fun c => ?_
    filter_upwards [h.top.eventually_ge_atTop (c + v)] with a ha
    exact le_tsub_of_add_le_right (ha.trans (h.mono le_add_self))
  · show s + t ∈ F ↔ _
    rw [h.supp]
    constructor
    · intro hF ε hε
      have h1 := hF ε hε
      have h2 : v < ℓ (s + (t + ε)) := hgt _ (lt_of_lt_of_le hε le_add_self)
      rw [tsub_lt_tsub_iff_right (hge _)]
      rcases le_total ε t with hc | hc
      · rwa [← add_tsub_assoc_of_le hc, ← add_assoc]
      · rwa [tsub_eq_zero_of_le hc, add_zero, hv]
    · intro hF ε hε
      have h1 := hF ε hε
      rw [tsub_lt_tsub_iff_right (hge _), ← add_assoc] at h1
      refine lt_of_le_of_lt (h.mono ?_) h1
      rw [tsub_le_iff_right, add_assoc]
      exact add_le_add_right le_tsub_add s

end Shift

end MoT.Pf.S02_B7
