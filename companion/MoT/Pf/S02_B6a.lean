import MoT.Pf.S02_B3bK

/-!
# 2.B6, helper a: counting gaps, clocks of a strictly increasing path, and the local time as a measurable function
of the next-point function

`Cnt δ r g` counts the gaps of length `> δ` which end before `r`, from the values `g n = next F (d n)` at a dense
sequence. For a strictly increasing right-continuous unbounded `x` with `x 0 = 0` the right inverse `invR x` is a
clock of the closed range of `x`. `Lam β D` and `Th β D` are measurable functions of `D`; on the set `Nice β` the
first is a clock of the closed range of the second.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Pf.S02_B6

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B3b
open scoped NNReal ENNReal Classical

/-- A dense sequence of times. -/
def d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

lemma dense_d : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0

lemma exists_d {a b : ℝ≥0} (h : a < b) : ∃ m, a < d m ∧ d m < b := by
  obtain ⟨_, ⟨m, rfl⟩, h1⟩ := dense_d.exists_between h
  exact ⟨m, h1⟩

/-! ## Gaps and the next-point function -/

lemma next_spec {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) (t : ℝ≥0) : next F t ∈ F ∧ t ≤ next F t := by
  have hne : (F ∩ Ici t).Nonempty := by
    obtain ⟨u, hu1, hu2⟩ := not_bddAbove_iff.1 hu t
    exact ⟨u, hu1, hu2.le⟩
  exact (hc.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)

lemma next_le {F : Set ℝ≥0} {t u : ℝ≥0} (hu : u ∈ F) (htu : t ≤ u) : next F t ≤ u :=
  csInf_le (OrderBot.bddBelow _) ⟨hu, htu⟩

lemma next_gap {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) {a b : ℝ≥0} (h : IsGap F a b) (q : ℝ≥0) :
    next F q = b ↔ a < q ∧ q ≤ b := by
  constructor
  · intro e
    have h1 := (next_spec hc hu q).2
    rw [e] at h1
    refine ⟨?_, h1⟩
    by_contra hq
    have h2 := next_le h.left (not_lt.1 hq)
    rw [e] at h2
    exact not_le.2 h.lt h2
  · rintro ⟨h1, h2⟩
    refine le_antisymm (next_le h.right h2) ?_
    have h3 := next_spec hc hu q
    by_contra h4
    exact h.empty _ ⟨h1.trans_le h3.2, not_le.1 h4⟩ h3.1

/-- The infimum of the times of the dense sequence with the same next point as `d n`. -/
def lf (g : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 := ⨅ m, if g m = g n then d m else g n

lemma lf_gap {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) {a b : ℝ≥0} (h : IsGap F a b) {n : ℕ}
    (hn : next F (d n) = b) : lf (fun m => next F (d m)) n = a := by
  unfold lf
  simp only [hn]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hcc => ?_) (le_ciInf fun m => ?_)
  · obtain ⟨m, h1, h2⟩ := exists_d (lt_min hcc h.lt)
    have h3 : next F (d m) = b := (next_gap hc hu h _).2 ⟨h1, (h2.trans_le (min_le_right _ _)).le⟩
    refine (ciInf_le (OrderBot.bddBelow _) m).trans ?_
    simp only [h3, if_true]
    exact (h2.trans_le (min_le_left _ _)).le
  · split_ifs with h1
    · exact ((next_gap hc hu h _).1 h1).1.le
    · exact h.lt.le

/-- `d n` is the first time of the sequence inside a gap of length `> δ` which ends before `r`. -/
def Sel (δ : ℝ) (r : ℝ≥0) (g : ℕ → ℝ≥0) (n : ℕ) : Prop :=
  d n < g n ∧ g n ≤ r ∧ δ < (g n : ℝ) - lf g n ∧ ∀ m < n, ¬ (g m = g n ∧ d m < g m)

def Cnt (δ : ℝ) (r : ℝ≥0) (g : ℕ → ℝ≥0) : ℝ≥0∞ := ∑' n, if Sel δ r g n then 1 else 0

lemma Cnt_encard (δ : ℝ) (r : ℝ≥0) (g : ℕ → ℝ≥0) : Cnt δ r g = ({n | Sel δ r g n}.encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {n | Sel δ r g n} (fun _ => (1 : ℝ≥0∞))]
  exact tsum_congr fun n => by simp [Cnt, indicator_apply]

lemma gap_unique_left {F : Set ℝ≥0} {a b a' b' : ℝ≥0} (h : IsGap F a b) (h' : IsGap F a' b') (haa : a < a') :
    b ≤ a' := by
  by_contra hc
  exact h.empty a' ⟨haa, not_le.1 hc⟩ h'.left

lemma gaps_finite {F : Set ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) :
    {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1}.Finite := by
  set f : ℝ≥0 × ℝ≥0 → ℕ := fun g => ⌊(g.1 : ℝ) / δ⌋₊ with hf
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (finite_Iic ⌊(t : ℝ) / δ⌋₊).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hδ.le)
    exact_mod_cast hg.1.lt.le.trans hg.2.1
  · have key : ∀ g g' : ℝ≥0 × ℝ≥0, IsGap F g.1 g.2 → IsGap F g'.1 g'.2 → δ < (g.2 : ℝ) - g.1 → g.1 < g'.1 →
        f g < f g' := by
      intro g g' h h' hl hlt
      have h1 : (g.2 : ℝ) ≤ g'.1 := by exact_mod_cast gap_unique_left h h' hlt
      have h2 : (g.1 : ℝ) / δ + 1 ≤ (g'.1 : ℝ) / δ := by
        rw [div_add_one hδ.ne']
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have h3 := Nat.floor_le_floor h2
      rw [Nat.floor_add_one (by positivity)] at h3
      exact Nat.lt_of_succ_le h3
    rintro g hg g' hg' e
    have h1 : g.1 = g'.1 := by
      rcases lt_trichotomy g.1 g'.1 with h | h | h
      · exact absurd e (key _ _ hg.1 hg'.1 hg.2.2 h).ne
      · exact h
      · exact absurd e (key _ _ hg'.1 hg.1 hg'.2.2 h).ne'
    refine Prod.ext h1 (le_antisymm ?_ ?_)
    · by_contra h2
      exact hg.1.empty g'.2 ⟨h1 ▸ hg'.1.lt, not_le.1 h2⟩ hg'.1.right
    · by_contra h2
      exact hg'.1.empty g.2 ⟨h1 ▸ hg.1.lt, not_le.1 h2⟩ hg.1.right

lemma Cnt_eq {F : Set ℝ≥0} (hc : IsClosed F) (h0 : (0 : ℝ≥0) ∈ F) (hu : ¬ BddAbove F) {δ : ℝ} (hδ : 0 < δ)
    (r : ℝ≥0) : Cnt δ r (fun n => next F (d n)) = (gapCount F δ r : ℝ≥0∞) := by
  set g : ℕ → ℝ≥0 := fun n => next F (d n) with hg
  set G : Set (ℝ≥0 × ℝ≥0) := {p | IsGap F p.1 p.2 ∧ p.2 ≤ r ∧ δ < (p.2 : ℝ) - p.1} with hG
  have hbij : BijOn (fun n => (lf g n, g n)) {n | Sel δ r g n} G := by
    refine ⟨fun n hn => ?_, fun n hn m hm e => ?_, fun p hp => ?_⟩
    · obtain ⟨h1, h2, h3, -⟩ := hn
      set a := sSup (F ∩ Iic (d n)) with ha
      have ham : a ∈ F ∩ Iic (d n) :=
        (hc.inter isClosed_Iic).csSup_mem ⟨0, h0, show (0 : ℝ≥0) ≤ d n from zero_le⟩ ⟨d n, fun x hx => hx.2⟩
      have hgap : IsGap F a (g n) := by
        refine ⟨(ham.2 : a ≤ d n).trans_lt h1, ham.1, (next_spec hc hu _).1, fun t ht htF => ?_⟩
        rcases le_or_gt t (d n) with h | h
        · exact not_le.2 ht.1 (le_csSup ⟨d n, fun x hx => hx.2⟩ ⟨htF, h⟩)
        · exact not_le.2 ht.2 (next_le htF h.le)
      have hl : lf g n = a := lf_gap hc hu hgap rfl
      refine ⟨?_, h2, h3⟩
      simp only [hl]
      exact hgap
    · have e2 : g n = g m := congrArg Prod.snd e
      rcases lt_trichotomy n m with h | h | h
      · exact absurd ⟨e2, hn.1⟩ (hm.2.2.2 n h)
      · exact h
      · exact absurd ⟨e2.symm, hm.1⟩ (hn.2.2.2 m h)
    · obtain ⟨a, b⟩ := p
      obtain ⟨hgap, hbr, hlen⟩ := hp
      have hex : ∃ n, a < d n ∧ d n < b := exists_d hgap.lt
      set n := Nat.find hex with hn
      have hsp := Nat.find_spec hex
      rw [← hn] at hsp
      have hgn : g n = b := (next_gap hc hu hgap _).2 ⟨hsp.1, hsp.2.le⟩
      have hl : lf g n = a := lf_gap hc hu hgap hgn
      refine ⟨n, ⟨hgn.symm ▸ hsp.2, hgn.le.trans hbr, by rw [hgn, hl]; exact hlen, fun m hm => ?_⟩, ?_⟩
      · rintro ⟨e, hlt⟩
        rw [hgn] at e
        exact Nat.find_min hex hm ⟨((next_gap hc hu hgap _).1 e).1, e ▸ hlt⟩
      · simp only [hl, hgn]
  have hfin : G.Finite := gaps_finite hδ r
  have henc : {n | Sel δ r g n}.encard = G.encard := by
    rw [← hbij.image_eq, hbij.injOn.encard_image]
  rw [Cnt_encard, henc, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  rfl

lemma Sel_congr {δ : ℝ} {r : ℝ≥0} {g g' : ℕ → ℝ≥0} (h : ∀ n, g n ≤ r ∨ g' n ≤ r → g n = g' n) {n : ℕ}
    (hn : Sel δ r g n) : Sel δ r g' n := by
  obtain ⟨h1, h2, h3, h4⟩ := hn
  have e : g n = g' n := h n (Or.inl h2)
  have he : ∀ m, g m = g n ↔ g' m = g' n := fun m => by
    constructor
    · intro hm
      rw [← h m (Or.inl (hm.le.trans h2)), ← e, hm]
    · intro hm
      rw [h m (Or.inr (hm.le.trans (e ▸ h2))), e, hm]
  have hl : lf g n = lf g' n := by
    unfold lf
    refine iInf_congr fun m => ?_
    by_cases hm : g m = g n
    · rw [if_pos hm, if_pos ((he m).1 hm)]
    · rw [if_neg hm, if_neg (fun h => hm ((he m).2 h)), e]
  refine ⟨e ▸ h1, e ▸ h2, by rw [← e, ← hl]; exact h3, fun m hm => ?_⟩
  rintro ⟨hm1, hm2⟩
  have hm3 := (he m).2 hm1
  exact h4 m hm ⟨hm3, h m (Or.inl (hm3.le.trans h2)) ▸ hm2⟩

lemma Cnt_congr {δ : ℝ} {r : ℝ≥0} {g g' : ℕ → ℝ≥0} (h : ∀ n, g n ≤ r ∨ g' n ≤ r → g n = g' n) :
    Cnt δ r g = Cnt δ r g' := by
  refine tsum_congr fun n => ?_
  have e : Sel δ r g n ↔ Sel δ r g' n :=
    ⟨Sel_congr h, Sel_congr fun m hm => (h m hm.symm).symm⟩
  simp only [e]

lemma measurable_lf (n : ℕ) : Measurable fun g : ℕ → ℝ≥0 => lf g n := by
  unfold lf
  exact Measurable.iInf fun m => Measurable.ite (measurableSet_eq_fun (measurable_pi_apply m) (measurable_pi_apply n))
    measurable_const (measurable_pi_apply n)

lemma measurable_Cnt (δ : ℝ) (r : ℝ≥0) : Measurable (Cnt δ r) := by
  refine Measurable.ennreal_tsum fun n => Measurable.ite ?_ measurable_const measurable_const
  have h1 : MeasurableSet {g : ℕ → ℝ≥0 | d n < g n} := measurableSet_lt measurable_const (measurable_pi_apply n)
  have h2 : MeasurableSet {g : ℕ → ℝ≥0 | g n ≤ r} := measurableSet_le (measurable_pi_apply n) measurable_const
  have h3 : MeasurableSet {g : ℕ → ℝ≥0 | δ < (g n : ℝ) - lf g n} :=
    measurableSet_lt measurable_const
      ((measurable_pi_apply n).coe_nnreal_real.sub (measurable_lf n).coe_nnreal_real)
  have h4 : MeasurableSet {g : ℕ → ℝ≥0 | ∀ m < n, ¬ (g m = g n ∧ d m < g m)} := by
    have e : {g : ℕ → ℝ≥0 | ∀ m < n, ¬ (g m = g n ∧ d m < g m)}
        = ⋂ m ∈ Iio n, ({g | g m = g n} ∩ {g | d m < g m})ᶜ := by
      ext g
      simp
    rw [e]
    exact MeasurableSet.biInter (Set.to_countable _) fun m _ =>
      ((measurableSet_eq_fun (measurable_pi_apply m) (measurable_pi_apply n)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply m))).compl
  exact h1.inter (h2.inter (h3.inter h4))

/-! ## The clock of a strictly increasing path -/

section Clock

variable {x : ℝ≥0 → ℝ≥0}

lemma exists_gt_x (hx : MoT.Pf.S02_B3b.Path x) (t : ℝ≥0) : {v | t < x v}.Nonempty :=
  (hx.unbdd.eventually_gt_atTop t).exists

lemma invR_x (hx : MoT.Pf.S02_B3b.Path x) (w : ℝ≥0) : invR x (x w) = w := by
  have e : {u | x w < x u} = Ioi w := by
    ext u
    exact hx.mono.lt_iff_lt
  unfold invR
  rw [e, csInf_Ioi]

lemma invR_mono (hx : MoT.Pf.S02_B3b.Path x) : Monotone (invR x) := fun _ t h =>
  csInf_le_csInf (OrderBot.bddBelow _) (exists_gt_x hx t) fun _ hv => lt_of_le_of_lt h hv

lemma invR_zero (hx : MoT.Pf.S02_B3b.Path x) : invR x 0 = 0 := by
  have := invR_x hx 0
  rwa [hx.zero] at this

lemma invR_continuous (hx : MoT.Pf.S02_B3b.Path x) : Continuous (invR x) := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hac, hc⟩ := exists_between ha
    obtain ⟨c', hcc, hc'⟩ := exists_between hc
    have h1 : x c < t := (hx.mono hcc).trans_le (le_of_lt_invR hc')
    filter_upwards [Ioi_mem_nhds h1] with t' ht'
    refine hac.trans_le (le_csInf (exists_gt_x hx t') fun v hv => ?_)
    by_contra h
    exact lt_irrefl _ (((hx.mono (not_le.1 h)).trans ht').trans hv)
  · obtain ⟨c, hc, hcb⟩ := exists_between hb
    have h1 : t < x c := invR_lt hx hc
    filter_upwards [Iio_mem_nhds h1] with t' ht'
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) (show c ∈ {v | t' < x v} from ht')) hcb

lemma invR_tendsto (hx : MoT.Pf.S02_B3b.Path x) : Tendsto (invR x) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun M => ⟨x M, fun t ht => le_csInf (exists_gt_x hx t) fun v hv => ?_⟩
  by_contra h
  exact lt_irrefl _ (((hx.mono (not_le.1 h)).trans_le ht).trans hv)

lemma isClock_invR (hx : MoT.Pf.S02_B3b.Path x) : IsClock (closure (range x)) (invR x) := by
  refine ⟨invR_continuous hx, invR_mono hx, invR_zero hx, invR_tendsto hx, fun t => ⟨fun ht ε hε => ?_, fun h => ?_⟩⟩
  · refine lt_of_le_of_ne (invR_mono hx (tsub_le_self.trans le_self_add)) fun e => ?_
    set a := invR x (t - ε) with ha
    have hlow : ∀ v < a, x v ≤ t - ε := fun v hv => le_of_lt_invR hv
    have hhigh : ∀ v, a < v → t + ε < x v := fun v hv => invR_lt hx (e ▸ hv)
    have htlt : t < t + ε := lt_add_of_pos_right _ hε
    have hxa : t = x a := by
      by_contra hne
      have hopen : IsOpen ({u | t - ε < u ∨ t = 0} ∩ Iio (t + ε) ∩ {x a}ᶜ) := by
        refine (IsOpen.inter ?_ isOpen_Iio).inter isOpen_compl_singleton
        by_cases h0 : t = 0
        · simp [h0]
        · simp only [h0, or_false]
          exact isOpen_Ioi
      have hmem : t ∈ {u | t - ε < u ∨ t = 0} ∩ Iio (t + ε) ∩ {x a}ᶜ := by
        refine ⟨⟨?_, htlt⟩, hne⟩
        by_cases h0 : t = 0
        · exact Or.inr h0
        · exact Or.inl (tsub_lt_self (pos_iff_ne_zero.2 h0) hε)
      obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, ⟨v, rfl⟩⟩ := mem_closure_iff.1 ht _ hopen hmem
      rcases lt_trichotomy v a with h | h | h
      · rcases h1 with h1 | h1
        · exact not_le.2 h1 (hlow v h)
        · have h4 : a = 0 := by rw [ha, h1, zero_tsub, invR_zero hx]
          exact absurd (h4 ▸ h) not_lt_zero
      · exact h3 (by rw [h]; rfl)
      · exact lt_asymm h2 (hhigh v h)
    have h1 : Tendsto x (𝓝[>] a) (𝓝 (x a)) := (hx.rc a).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have h2 : t + ε ≤ x a :=
      ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun v hv => (hhigh v hv).le)
    exact not_le.2 htlt (hxa ▸ h2)
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set η : ℝ≥0 := ⟨ε / 2, by positivity⟩ with hη
    have hη0 : 0 < η := by
      rw [← NNReal.coe_pos]
      exact half_pos hε
    obtain ⟨v, h1, h2⟩ := exists_between (h η hη0)
    have h3 : x v ≤ t + η := le_of_lt_invR h2
    have h4 : t - η < x v := invR_lt hx h1
    refine ⟨x v, mem_range_self v, ?_⟩
    have h5 : (x v : ℝ) ≤ t + ε / 2 := by
      have := NNReal.coe_le_coe.2 h3
      rwa [NNReal.coe_add] at this
    have h6 : (t : ℝ) - ε / 2 < x v := by
      have h7 : t < x v + η := lt_add_of_tsub_lt_right h4
      have := NNReal.coe_lt_coe.2 h7
      rw [NNReal.coe_add] at this
      change (t : ℝ) < x v + ε / 2 at this
      linarith
    rw [NNReal.dist_eq, abs_lt]
    constructor <;> linarith

lemma invR_invR (hx : MoT.Pf.S02_B3b.Path x) (v : ℝ≥0) : invR (invR x) v = x v := by
  have h1 : Tendsto x (𝓝[>] v) (𝓝 (x v)) := (hx.rc v).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine le_antisymm (ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun w hw => ?_)) ?_
  · refine csInf_le (OrderBot.bddBelow _) ?_
    show v < invR x (x w)
    rw [invR_x hx]
    exact hw
  · refine le_csInf ⟨x (v + 1), ?_⟩ fun t ht => le_of_lt_invR ht
    show v < invR x (x (v + 1))
    rw [invR_x hx]
    exact lt_add_of_pos_right _ one_pos

end Clock

/-! ## The local time as a function of the next-point function -/

/-- The sizes at which gaps are counted: `Γ(1-β) δ_k^β = 1/(k+1)`. -/
def dl (β : ℝ) (k : ℕ) : ℝ := (Real.Gamma (1 - β) * (k + 1)) ^ (-1 / β)

/-- The `k`-th approximation of the local time at `d m`. -/
def apx (β : ℝ) (D : ℝ≥0 → ℝ≥0) (m k : ℕ) : ℝ≥0∞ := Cnt (dl β k) (d m) (fun n => D (d n)) / (k + 1)

def lam (β : ℝ) (D : ℝ≥0 → ℝ≥0) (m : ℕ) : ℝ≥0∞ := limsup (apx β D m) atTop

/-- The local time. -/
def Lam (β : ℝ) (D : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 := (⨆ m, if d m < t then lam β D m else 0).toNNReal

/-- Its right inverse. -/
def Th (β : ℝ) (D : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : ℝ≥0 :=
  (⨅ m, if (v : ℝ≥0∞) < lam β D m then (d m : ℝ≥0∞) else ⊤).toNNReal

lemma measurable_apx (β : ℝ) (m k : ℕ) : Measurable fun D : ℝ≥0 → ℝ≥0 => apx β D m k :=
  ((measurable_Cnt _ _).comp (Measurable.of_eval fun n => measurable_pi_apply (d n))).div_const _

lemma measurable_lam (β : ℝ) (m : ℕ) : Measurable fun D : ℝ≥0 → ℝ≥0 => lam β D m :=
  Measurable.limsup fun k => measurable_apx β m k

lemma measurable_Lam (β : ℝ) (t : ℝ≥0) : Measurable fun D : ℝ≥0 → ℝ≥0 => Lam β D t := by
  refine Measurable.ennreal_toNNReal (Measurable.iSup fun m => ?_)
  by_cases h : d m < t
  · simp only [if_pos h]
    exact measurable_lam β m
  · simp only [if_neg h]
    exact measurable_const

lemma measurable_Th (β : ℝ) (v : ℝ≥0) : Measurable fun D : ℝ≥0 → ℝ≥0 => Th β D v :=
  Measurable.ennreal_toNNReal (Measurable.iInf fun m =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_lam β m)) measurable_const measurable_const)

/-- The next-point functions on which `Lam` is a clock of the closed range of `Th`. -/
structure Nice (β : ℝ) (D : ℝ≥0 → ℝ≥0) : Prop where
  lim : ∀ m, lam β D m ≠ ⊤ ∧ Tendsto (apx β D m) atTop (𝓝 (lam β D m))
  big : ∀ M : ℕ, ∃ m, (M : ℝ≥0∞) < lam β D m
  strict : ∀ p q, dd p < dd q → Th β D (dd p) < Th β D (dd q)
  unbdd : ∀ M : ℕ, ∃ p, (M : ℝ≥0) ≤ Th β D (dd p)
  zero : Th β D 0 = 0
  inv : ∀ m, lam β D m = (Lm (fun v D => Th β D v) (d m) D : ℝ≥0∞)
  range : ∀ U ∈ TopologicalSpace.countableBasis ℝ≥0,
    (0 ∈ U ∨ ∃ n, D (d n) ∈ U) ↔ ∃ p, Th β D (dd p) ∈ U

lemma measurableSet_Nice (β : ℝ) : MeasurableSet {D | Nice β D} := by
  have h1 : MeasurableSet {D : ℝ≥0 → ℝ≥0 | ∀ m, lam β D m ≠ ⊤ ∧ Tendsto (apx β D m) atTop (𝓝 (lam β D m))} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun m => MeasurableSet.inter ?_ ?_
    · exact (measurable_lam β m (measurableSet_singleton ⊤)).compl
    · exact measurableSet_tendsto_fun (fun k => measurable_apx β m k) (measurable_lam β m)
  have h2 : MeasurableSet {D : ℝ≥0 → ℝ≥0 | ∀ M : ℕ, ∃ m, (M : ℝ≥0∞) < lam β D m} := by
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun m =>
      measurableSet_lt measurable_const (measurable_lam β m)
  have h3 : MeasurableSet {D : ℝ≥0 → ℝ≥0 | ∀ p q, dd p < dd q → Th β D (dd p) < Th β D (dd q)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_Th β _) (measurable_Th β _)
  have h4 : MeasurableSet {D : ℝ≥0 → ℝ≥0 | ∀ M : ℕ, ∃ p, (M : ℝ≥0) ≤ Th β D (dd p)} := by
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun p =>
      measurableSet_le measurable_const (measurable_Th β _)
  have h5 : MeasurableSet {D : ℝ≥0 → ℝ≥0 | Th β D 0 = 0} := measurable_Th β 0 (measurableSet_singleton 0)
  have h6 : MeasurableSet {D : ℝ≥0 → ℝ≥0 | ∀ m, lam β D m = (Lm (fun v D => Th β D v) (d m) D : ℝ≥0∞)} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun m => measurableSet_eq_fun (measurable_lam β m) (Measurable.coe_nnreal_ennreal ?_)
    refine Measurable.ennreal_toNNReal (Measurable.iInf fun p => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_Th β _)) measurable_const measurable_const
  have h7 : MeasurableSet {D : ℝ≥0 → ℝ≥0 | ∀ U ∈ TopologicalSpace.countableBasis ℝ≥0,
      (0 ∈ U ∨ ∃ n, D (d n) ∈ U) ↔ ∃ p, Th β D (dd p) ∈ U} := by
    simp only [ofPred_forall]
    refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℝ≥0) fun U hU => ?_
    have hUm : MeasurableSet U := (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
    refine measurableSet_setOf.2 (Measurable.iff ?_ ?_)
    · exact Measurable.or measurable_const
        (Measurable.exists fun n => measurableSet_setOf.1 (measurable_pi_apply (d n) hUm))
    · exact Measurable.exists fun p => measurableSet_setOf.1 (measurable_Th β (dd p) hUm)
  have e : {D | Nice β D} = _ := Set.ext fun D =>
    show Nice β D ↔ D ∈ ((({D | ∀ m, lam β D m ≠ ⊤ ∧ Tendsto (apx β D m) atTop (𝓝 (lam β D m))}
      ∩ {D | ∀ M : ℕ, ∃ m, (M : ℝ≥0∞) < lam β D m})
      ∩ {D | ∀ p q, dd p < dd q → Th β D (dd p) < Th β D (dd q)})
      ∩ {D | ∀ M : ℕ, ∃ p, (M : ℝ≥0) ≤ Th β D (dd p)}) ∩ {D | Th β D 0 = 0}
      ∩ {D | ∀ m, lam β D m = (Lm (fun v D => Th β D v) (d m) D : ℝ≥0∞)}
      ∩ {D | ∀ U ∈ TopologicalSpace.countableBasis ℝ≥0, (0 ∈ U ∨ ∃ n, D (d n) ∈ U) ↔ ∃ p, Th β D (dd p) ∈ U} from
      ⟨fun h => ⟨⟨⟨⟨⟨⟨h.lim, h.big⟩, h.strict⟩, h.unbdd⟩, h.zero⟩, h.inv⟩, h.range⟩,
        fun ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, g⟩, k⟩ => ⟨a, b, c, e, f, g, k⟩⟩
  rw [e]
  exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7

lemma exists_dd {a b : ℝ≥0} (h : a < b) : ∃ p, a < dd p ∧ dd p < b := by
  have h1 : ∀ᶠ n in atTop, hh n < b - a := tendsto_hh.eventually_lt_const (tsub_pos_of_lt h)
  obtain ⟨n, hn⟩ := h1.exists
  refine ⟨(⌊a * 2 ^ n⌋₊ + 1, n), ?_, ?_⟩
  · rw [← up_eq]
    exact lt_up n a
  · rw [← up_eq]
    refine (up_le n a).trans_lt ?_
    rw [add_comm]
    exact lt_tsub_iff_right.1 hn

lemma Th_path {β : ℝ} {D : ℝ≥0 → ℝ≥0} (h : Nice β D) : MoT.Pf.S02_B3b.Path (Th β D) := by
  set S : ℝ≥0 → ℝ≥0∞ := fun v => ⨅ m, if (v : ℝ≥0∞) < lam β D m then (d m : ℝ≥0∞) else ⊤ with hS
  have hfin : ∀ v, S v ≠ ⊤ := by
    intro v
    obtain ⟨M, hM⟩ := exists_nat_ge v
    obtain ⟨m, hm⟩ := h.big M
    have h1 : (v : ℝ≥0∞) < lam β D m := lt_of_le_of_lt (by exact_mod_cast hM) hm
    refine ne_top_of_le_ne_top ENNReal.coe_ne_top (iInf_le_of_le m (le_of_eq (if_pos h1)) : S v ≤ (d m : ℝ≥0∞))
  have hSm : Monotone S := by
    intro u v huv
    refine iInf_mono fun m => ?_
    by_cases h1 : (v : ℝ≥0∞) < lam β D m
    · rw [if_pos h1, if_pos (lt_of_le_of_lt (by exact_mod_cast huv) h1)]
    · rw [if_neg h1]
      exact le_top
  have hm : Monotone (Th β D) := fun u v huv => ENNReal.toNNReal_mono (hfin v) (hSm huv)
  have hstrict : StrictMono (Th β D) := by
    intro u v huv
    obtain ⟨p, hp1, hp2⟩ := exists_dd huv
    obtain ⟨q, hq1, hq2⟩ := exists_dd hp2
    exact (hm hp1.le).trans_lt ((h.strict p q hq1).trans_le (hm hq2.le))
  refine ⟨hstrict, tendsto_atTop_atTop_of_monotone hm fun M => ?_, fun v => ?_, h.zero⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge M
    obtain ⟨p, hp⟩ := h.unbdd n
    exact ⟨dd p, hn.trans hp⟩
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact eventually_nhdsWithin_of_forall fun w hw => ha.trans_le (hm hw)
    · have h1 : S v < (b : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal (hfin v)]
        exact_mod_cast hb
      obtain ⟨m, hm1⟩ := iInf_lt_iff.1 h1
      split_ifs at hm1 with h2
      · have h3 : ∀ᶠ w : ℝ≥0 in 𝓝 v, (w : ℝ≥0∞) < lam β D m :=
          (ENNReal.continuous_coe.tendsto v).eventually_lt_const h2
        filter_upwards [nhdsWithin_le_nhds h3] with w hw
        have h4 : S w ≤ (d m : ℝ≥0∞) := iInf_le_of_le m (le_of_eq (if_pos hw))
        have h5 := ENNReal.toNNReal_mono ENNReal.coe_ne_top h4
        rw [ENNReal.toNNReal_coe] at h5
        exact lt_of_le_of_lt h5 (by exact_mod_cast hm1)
      · exact absurd hm1 not_top_lt

/-- A continuous monotone function from zero is the supremum of its values at earlier times of the sequence. -/
lemma sup_d {f : ℝ≥0 → ℝ≥0} (hf : Continuous f) (hm : Monotone f) (h0 : f 0 = 0) (t : ℝ≥0) :
    (⨆ m, if d m < t then (f (d m) : ℝ≥0∞) else 0) = f t := by
  refine le_antisymm (iSup_le fun m => ?_) (le_of_forall_lt fun c hc => ?_)
  · split_ifs with h
    · exact_mod_cast hm h.le
    · exact zero_le
  · have ht : 0 < t := by
      refine pos_iff_ne_zero.2 fun e => ?_
      rw [e, h0, ENNReal.coe_zero] at hc
      exact not_lt_zero hc
    have h1 : ∀ᶠ u in 𝓝[<] t, c < (f u : ℝ≥0∞) :=
      (((ENNReal.continuous_coe.comp hf).tendsto t).eventually_const_lt hc).filter_mono nhdsWithin_le_nhds
    obtain ⟨l, hl, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 h1
    obtain ⟨m, hm1, hm2⟩ := exists_d (show l < t from hl)
    refine lt_of_lt_of_le (h2 ⟨hm1, hm2⟩) (le_iSup_of_le m ?_)
    rw [if_pos hm2]

lemma Lam_eq {β : ℝ} {D : ℝ≥0 → ℝ≥0} (h : Nice β D) : Lam β D = invR (Th β D) := by
  have hx := Th_path h
  have hlm : ∀ m, lam β D m = (invR (Th β D) (d m) : ℝ≥0∞) := fun m => by
    rw [h.inv m, Lm_eq (T := fun v D => Th β D v) hx]
  funext t
  unfold Lam
  simp only [hlm]
  rw [sup_d (invR_continuous hx) (invR_mono hx) (invR_zero hx), ENNReal.toNNReal_coe]

lemma Nice_clock {β : ℝ} {D : ℝ≥0 → ℝ≥0} (h : Nice β D) : IsClock (closure (range (Th β D))) (Lam β D) := by
  rw [Lam_eq h]
  exact isClock_invR (Th_path h)

lemma Nice_invR {β : ℝ} {D : ℝ≥0 → ℝ≥0} (h : Nice β D) (v : ℝ≥0) : invR (Lam β D) v = Th β D v := by
  rw [Lam_eq h]
  exact invR_invR (Th_path h) v

lemma Nice_lam {β : ℝ} {D : ℝ≥0 → ℝ≥0} (h : Nice β D) (m : ℕ) : lam β D m = (Lam β D (d m) : ℝ≥0∞) := by
  have hx := Th_path h
  rw [h.inv m, Lm_eq (T := fun v D => Th β D v) hx, Lam_eq h]

lemma closure_next {F : Set ℝ≥0} (hc : IsClosed F) (h0 : (0 : ℝ≥0) ∈ F) (hu : ¬ BddAbove F) :
    closure (insert 0 (range fun n => next F (d n))) = F := by
  refine subset_antisymm (closure_minimal (insert_subset h0 ?_) hc) fun p hp => ?_
  · rintro _ ⟨n, rfl⟩
    exact (next_spec hc hu _).1
  rcases eq_zero_or_pos p with rfl | hp0
  · exact subset_closure (mem_insert _ _)
  · refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, hp0⟩
    obtain ⟨m, h1, h2⟩ := exists_d (show l < p from hl)
    have h3 := next_spec hc hu (d m)
    exact ⟨_, hlU ⟨h1.trans_le h3.2, next_le hp h2.le⟩, mem_insert_of_mem _ ⟨m, rfl⟩⟩

end MoT.Pf.S02_B6
