import MoT.Pf.S02_B7a
import MoT.Sec02Def

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S02_B7

/-! ## Marks: `CadPath`, `toD`, `gapMarkC` of `MoT.Sec02` -/

section Marks

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

lemma piece_isCadlag {x : ℝ≥0 → E} (hx : IsCadlag x) (a b : ℝ≥0) : IsCadlag (piece x a b) := by
  have hg : Continuous fun u : ℝ≥0 => a + min u (b - a) := by fun_prop
  refine ⟨fun u => ?_, fun u => ?_⟩
  · refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    by_cases h : u < b - a
    · have h1 : ContinuousWithinAt x (Ioi (a + u)) (a + min u (b - a)) := by
        rw [min_eq_left h.le]; exact hx.isRightContinuous (a + u)
      refine h1.comp (f := fun w => a + min w (b - a)) hg.continuousWithinAt fun w hw => ?_
      exact add_lt_add_right (lt_min hw h) a
    · have h1 : EqOn (fun w => x (a + min w (b - a))) (fun _ => x (a + (b - a))) (Ici u) := fun w hw => by
        simp only [min_eq_right ((not_lt.1 h).trans hw)]
      exact ((continuousWithinAt_const.congr h1 (h1 self_mem_Ici))).mono Ioi_subset_Ici_self
  · rcases le_or_gt u (b - a) with h | h
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (a + u)
      refine ⟨l - x a, Tendsto.sub (hl.comp ?_) tendsto_const_nhds⟩
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hg.tendsto u).mono_left (nhdsWithin_le_nhds (s := Iio u))
        rwa [min_eq_left h] at this
      · filter_upwards [self_mem_nhdsWithin] with w (hw : w < u)
        show a + min w (b - a) < a + u
        rw [min_eq_left (hw.le.trans h)]
        exact add_lt_add_right hw a
    · refine ⟨x (a + (b - a)) - x a, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with w (hw : b - a < w)
      simp only [piece, min_eq_right hw.le]

lemma toD_piece {x : ℝ≥0 → E} (hx : IsCadlag x) (a b : ℝ≥0) : (toD (piece x a b)).1 = piece x a b := by
  unfold toD
  split_ifs with h
  · rfl
  · exact absurd (piece_isCadlag hx a b) h

end Marks

/-! ## The dense sequence, and the path from its values on the right -/

/-- A dense sequence of times. -/
def rr : ℕ → ℝ≥0 := denseSeq ℝ≥0

lemma exists_rr {a b : ℝ≥0} (h : a < b) : ∃ n, a < rr n ∧ rr n < b := by
  obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := (denseRange_denseSeq ℝ≥0).exists_between h
  exact ⟨n, h1, h2⟩

/-- The next dyadic of order `k` after `t`. -/
def upd (k : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊t * 2 ^ k⌋₊ : ℝ≥0) + 1) / 2 ^ k

lemma lt_upd (k : ℕ) (t : ℝ≥0) : t < upd k t := by
  rw [upd, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

lemma upd_le (k : ℕ) (t : ℝ≥0) : upd k t ≤ t + (1 / 2) ^ k := by
  rw [upd, div_le_iff₀ (by positivity), add_mul, ← mul_pow]
  rw [show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_pow]
  gcongr
  exact Nat.floor_le zero_le

lemma tendsto_upd (t : ℝ≥0) : Tendsto (fun k => upd k t) atTop (𝓝[>] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => lt_upd k t⟩
  have h : Tendsto (fun k : ℕ => t + (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => (lt_upd k t).le) fun k => upd_le k t

section Code

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology E]

/-- The path read from the right: equal to `x` if `x` is càdlàg, and measurable in `(x, t)`. -/
def xt (x : ℝ≥0 → E) (t : ℝ≥0) : E := limUnder atTop fun k => x (upd k t)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
lemma xt_eq {x : ℝ≥0 → E} {t : ℝ≥0} (h : ContinuousWithinAt x (Ioi t) t) : xt x t = x t :=
  (h.tendsto.comp (tendsto_upd t)).limUnder_eq

lemma measurable_xt : Measurable fun q : (ℝ≥0 → E) × ℝ≥0 => xt q.1 q.2 := by
  refine (StronglyMeasurable.limUnder fun k => Measurable.stronglyMeasurable ?_).measurable
  have h1 : Measurable fun p : ℕ × (ℝ≥0 → E) => p.2 (((p.1 : ℝ≥0) + 1) / 2 ^ k) :=
    measurable_from_prod_countable_right fun j => measurable_pi_apply (((j : ℝ≥0) + 1) / 2 ^ k)
  have h2 : Measurable fun q : (ℝ≥0 → E) × ℝ≥0 => (⌊q.2 * 2 ^ k⌋₊, q.1) :=
    (Nat.measurable_floor.comp (measurable_snd.mul_const _)).prodMk measurable_fst
  exact h1.comp h2

/-! ## The code -/

/-- The first index of `rr` in its gap. -/
def Gnew (d : ℝ≥0 → ℝ≥0) (n : ℕ) : Prop :=
  rr n < d (rr n) ∧ ∀ m < n, ¬ (rr m < d (rr m) ∧ d (rr m) = d (rr n))

/-- The left end of the gap which contains `rr n`. -/
def gL (d : ℝ≥0 → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (⨅ m, if rr m ≤ rr n ∧ d (rr m) = d (rr n) then (rr m : ℝ≥0∞) else ⊤).toNNReal

/-- The number of gaps longer than `δ` which end before `b`. -/
def cnt (d : ℝ≥0 → ℝ≥0) (δ : ℝ) (b : ℝ≥0) : ℝ≥0∞ :=
  ∑' n, {n | Gnew d n ∧ d (rr n) ≤ b ∧ δ < (d (rr n) : ℝ) - gL d n}.indicator 1 n

/-- The clock at `b`, by the count formula. -/
def clk (β : ℝ) (d : ℝ≥0 → ℝ≥0) (b : ℝ≥0) : ℝ≥0 :=
  (liminf (fun k : ℕ => ENNReal.ofReal (Real.Gamma (1 - β) * (1 / ((k : ℝ) + 1)) ^ β) * cnt d (1 / ((k : ℝ) + 1)) b)
    atTop).toNNReal

/-- The excursion of `x` over `(a,b)`, from the values on the right. -/
def mk (x : ℝ≥0 → E) (a b : ℝ≥0) : ℝ≥0 → E := fun u => xt x (a + min u (b - a)) - xt x a

/-- The mark `(e, ζ)` of the gap which contains `rr n`. -/
def mrk (d : ℝ≥0 → ℝ≥0) (x : ℝ≥0 → E) (n : ℕ) : (ℝ≥0 → E) × ℝ≥0 :=
  (mk x (gL d n) (d (rr n)), d (rr n) - gL d n)

/-- The number of gaps with label in `I` and mark in `B`. -/
def code (β : ℝ) (I : Set ℝ≥0) (B : Set ((ℝ≥0 → E) × ℝ≥0)) (q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E)) : ℝ≥0∞ :=
  ∑' n, {n | Gnew q.1 n ∧ clk β q.1 (q.1 (rr n)) ∈ I ∧ mrk q.1 q.2 n ∈ B}.indicator 1 n

lemma measurableSet_Gnew (n : ℕ) : MeasurableSet {d : ℝ≥0 → ℝ≥0 | Gnew d n} := by
  have h : ∀ m, MeasurableSet {d : ℝ≥0 → ℝ≥0 | rr m < d (rr m)} := fun m =>
    measurableSet_lt measurable_const (measurable_pi_apply _)
  have e : {d : ℝ≥0 → ℝ≥0 | Gnew d n} = {d | rr n < d (rr n)} ∩
      ⋂ m, ⋂ _ : m < n, ({d | rr m < d (rr m)} ∩ {d | d (rr m) = d (rr n)})ᶜ := by
    ext d; simp only [Gnew, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [e]
  exact (h n).inter (.iInter fun m => .iInter fun _ =>
    ((h m).inter (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))).compl)

lemma measurable_gL (n : ℕ) : Measurable fun d : ℝ≥0 → ℝ≥0 => gL d n := by
  refine Measurable.ennreal_toNNReal (Measurable.iInf fun m => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : rr m ≤ rr n
  · simp only [h, true_and]
    exact measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  · simp only [h, false_and, setOf_false, MeasurableSet.empty]

lemma ind_swap {α ι : Type*} (P : α → ι → Prop) (a : α) (n : ι) :
    {n | P a n}.indicator (1 : ι → ℝ≥0∞) n = {a | P a n}.indicator (1 : α → ℝ≥0∞) a := by
  by_cases h : P a n
  · rw [indicator_of_mem (show n ∈ {n | P a n} from h), indicator_of_mem (show a ∈ {a | P a n} from h)]; rfl
  · rw [indicator_of_notMem (show n ∉ {n | P a n} from h), indicator_of_notMem (show a ∉ {a | P a n} from h)]

lemma measurable_cnt {α : Type*} [MeasurableSpace α] {d : α → ℝ≥0 → ℝ≥0} {b : α → ℝ≥0} (hd : Measurable d)
    (hb : Measurable b) (δ : ℝ) : Measurable fun a => cnt (d a) δ (b a) := by
  refine Measurable.ennreal_tsum fun n => ?_
  have h1 : Measurable fun a => d a (rr n) := (measurable_pi_apply _).comp hd
  have hs : MeasurableSet {a | Gnew (d a) n ∧ d a (rr n) ≤ b a ∧ δ < (d a (rr n) : ℝ) - gL (d a) n} :=
    (hd (measurableSet_Gnew n)).inter ((measurableSet_le h1 hb).inter
      (measurableSet_lt measurable_const (h1.coe_nnreal_real.sub ((measurable_gL n).comp hd).coe_nnreal_real)))
  rw [funext fun a => ind_swap (fun a n => Gnew (d a) n ∧ d a (rr n) ≤ b a ∧ δ < (d a (rr n) : ℝ) - gL (d a) n) a n]
  exact measurable_one.indicator hs

lemma measurable_clk {α : Type*} [MeasurableSpace α] {d : α → ℝ≥0 → ℝ≥0} {b : α → ℝ≥0} (hd : Measurable d)
    (hb : Measurable b) (β : ℝ) : Measurable fun a => clk β (d a) (b a) :=
  Measurable.ennreal_toNNReal (Measurable.liminf fun _ => (measurable_cnt hd hb _).const_mul _)

lemma measurable_mrk (n : ℕ) : Measurable fun q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) => mrk q.1 q.2 n := by
  have ha : Measurable fun q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) => gL q.1 n := (measurable_gL n).comp measurable_fst
  have hb : Measurable fun q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) => q.1 (rr n) := (measurable_pi_apply _).comp measurable_fst
  refine (Measurable.of_eval fun u => ?_).prodMk (hb.sub ha)
  exact (measurable_xt.comp (measurable_snd.prodMk (ha.add (measurable_const.min (hb.sub ha))))).sub
    (measurable_xt.comp (measurable_snd.prodMk ha))

lemma measurable_code (β : ℝ) {I : Set ℝ≥0} (hI : MeasurableSet I) {B : Set ((ℝ≥0 → E) × ℝ≥0)}
    (hB : MeasurableSet B) : Measurable (code β I B) := by
  refine Measurable.ennreal_tsum fun n => ?_
  have h1 : MeasurableSet {q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) | Gnew q.1 n} := measurable_fst (measurableSet_Gnew n)
  have hc : Measurable fun q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) => clk β q.1 (q.1 (rr n)) :=
    measurable_clk (d := Prod.fst) (b := fun q => q.1 (rr n)) measurable_fst
      ((measurable_pi_apply _).comp measurable_fst) β
  have h2 : MeasurableSet {q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) | clk β q.1 (q.1 (rr n)) ∈ I} := hc hI
  have h3 : MeasurableSet {q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) | mrk q.1 q.2 n ∈ B} := measurable_mrk n hB
  have hs : MeasurableSet {q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) | Gnew q.1 n ∧ clk β q.1 (q.1 (rr n)) ∈ I ∧ mrk q.1 q.2 n ∈ B} :=
    h1.inter (h2.inter h3)
  rw [funext fun q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) =>
    ind_swap (fun q n => Gnew q.1 n ∧ clk β q.1 (q.1 (rr n)) ∈ I ∧ mrk q.1 q.2 n ∈ B) q n]
  exact measurable_one.indicator hs

/-! ## The code on a regenerative set -/

lemma next_spec {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) (t : ℝ≥0) :
    next F t ∈ F ∧ t ≤ next F t := by
  have hne : (F ∩ Ici t).Nonempty := by
    obtain ⟨y, hy, hty⟩ := not_bddAbove_iff.1 hu t
    exact ⟨y, hy, hty.le⟩
  exact (hc.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)

lemma next_le {F : Set ℝ≥0} {t y : ℝ≥0} (hy : y ∈ F) (hty : t ≤ y) : next F t ≤ y :=
  csInf_le (OrderBot.bddBelow _) ⟨hy, hty⟩

/-- The gap which contains a point outside `F`. -/
lemma next_eq_of_mem_gap {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) {a b t : ℝ≥0} (hg : IsGap F a b)
    (ht : t ∈ Ioo a b) : next F t = b :=
  le_antisymm (next_le hg.right ht.2.le) <| not_lt.1 fun h =>
    hg.empty _ ⟨ht.1.trans_le (next_spec hc hu t).2, h⟩ (next_spec hc hu t).1

lemma isGap_of_Gnew {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F) {n : ℕ}
    (h : rr n < next F (rr n)) : IsGap F (gL (next F) n) (next F (rr n)) ∧
      rr n ∈ Ioo (gL (next F) n) (next F (rr n)) := by
  set r := rr n with hr
  set b := next F r with hb
  have hrF : r ∉ F := fun hrF => absurd (next_le hrF le_rfl) (not_le.2 h)
  -- the last point of `F` before `r`
  have hne : (F ∩ Iic r).Nonempty := ⟨0, h0, zero_le (a := r)⟩
  have hbdd : BddAbove (F ∩ Iic r) := ⟨r, fun y hy => hy.2⟩
  set a := sSup (F ∩ Iic r) with ha
  have haF : a ∈ F ∩ Iic r := (hc.inter isClosed_Iic).csSup_mem hne hbdd
  have har : a < r := lt_of_le_of_ne haF.2 fun e => hrF (e ▸ haF.1)
  have hgap : IsGap F a b := by
    refine ⟨har.trans h, haF.1, (next_spec hc hu r).1, fun t ht htF => ?_⟩
    rcases le_total t r with h1 | h1
    · exact absurd (le_csSup hbdd ⟨htF, h1⟩) (not_le.2 ht.1)
    · exact absurd (next_le htF h1) (not_le.2 ht.2)
  have hL : gL (next F) n = a := by
    have hlow : ∀ m, (a : ℝ≥0∞) ≤ if rr m ≤ rr n ∧ next F (rr m) = next F (rr n) then (rr m : ℝ≥0∞) else ⊤ := by
      intro m
      split_ifs with hm
      · refine ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
        have h1 : next F (rr m) ≤ a := next_le haF.1 hlt.le
        rw [hm.2] at h1
        exact absurd (h1.trans_lt hgap.lt) (lt_irrefl _)
      · exact le_top
    have hI : (⨅ m, if rr m ≤ rr n ∧ next F (rr m) = next F (rr n) then (rr m : ℝ≥0∞) else ⊤) = (a : ℝ≥0∞) := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc' => ?_) (le_iInf hlow)
      have hac : (a : ℝ≥0∞) < min c r := lt_min hc' (ENNReal.coe_lt_coe.2 har)
      obtain ⟨y, hay, hyc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hac
      obtain ⟨m, h1, h2⟩ := exists_rr (ENNReal.coe_lt_coe.1 hay)
      have hmr : rr m < r := h2.trans (ENNReal.coe_lt_coe.1 (hyc.trans_le (min_le_right _ _)))
      refine iInf_le_of_le m ?_
      rw [ite_eq_left ⟨hr ▸ hmr.le, next_eq_of_mem_gap hc hu hgap ⟨h1, hmr.trans h⟩⟩]
      exact (ENNReal.coe_lt_coe.2 h2).le.trans (hyc.le.trans (min_le_left _ _))
    rw [gL, hI, ENNReal.toNNReal_coe]
  rw [hL]
  exact ⟨hgap, har, h⟩

/-- The indices `Gnew` enumerate the gaps. -/
def gapEquiv {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F) :
    {n // Gnew (next F) n} ≃ {g : ℝ≥0 × ℝ≥0 // IsGap F g.1 g.2} :=
  Equiv.ofBijective (fun n => ⟨(gL (next F) n.1, next F (rr n.1)), (isGap_of_Gnew hc hu h0 n.2.1).1⟩) <| by
    constructor
    · rintro ⟨n, hn⟩ ⟨m, hm⟩ h
      have hb : next F (rr n) = next F (rr m) := congrArg (fun g => g.1.2) h
      rcases lt_trichotomy n m with h1 | h1 | h1
      · exact absurd ⟨hn.1, hb⟩ (hm.2 n h1)
      · exact Subtype.ext h1
      · exact absurd ⟨hm.1, hb.symm⟩ (hn.2 m h1)
    · rintro ⟨⟨a, b⟩, hg⟩
      classical
      have hex : ∃ n, rr n < next F (rr n) ∧ next F (rr n) = b := by
        obtain ⟨n, h1, h2⟩ := exists_rr hg.lt
        have h3 := next_eq_of_mem_gap hc hu hg ⟨h1, h2⟩
        exact ⟨n, h3.symm ▸ h2, h3⟩
      have hn := Nat.find_spec hex
      have hnew : Gnew (next F) (Nat.find hex) :=
        ⟨hn.1, fun m hm hc' => Nat.find_min hex hm ⟨hc'.1, hc'.2.trans hn.2⟩⟩
      refine ⟨⟨Nat.find hex, hnew⟩, Subtype.ext (Prod.ext ?_ hn.2)⟩
      have h1 := (isGap_of_Gnew hc hu h0 hn.1).1
      rw [hn.2] at h1
      exact gap_left_of_right h1 hg

/-- A sum over the indices `Gnew` of a function of the gap is a sum over the gaps. -/
lemma tsum_Gnew {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F)
    (Q : ℝ≥0 → ℝ≥0 → Prop) :
    (∑' n, {n | Gnew (next F) n ∧ Q (gL (next F) n) (next F (rr n))}.indicator (1 : ℕ → ℝ≥0∞) n) =
      ∑' g : ℝ≥0 × ℝ≥0, {g | IsGap F g.1 g.2 ∧ Q g.1 g.2}.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) g := by
  set f : ℝ≥0 × ℝ≥0 → ℝ≥0∞ := {g | Q g.1 g.2}.indicator 1 with hf
  have h1 : (∑' n, {n | Gnew (next F) n ∧ Q (gL (next F) n) (next F (rr n))}.indicator (1 : ℕ → ℝ≥0∞) n) =
      ∑' n : {n | Gnew (next F) n}, f (gL (next F) n.1, next F (rr n.1)) := by
    rw [tsum_subtype {n | Gnew (next F) n} fun n => f (gL (next F) n, next F (rr n))]
    refine tsum_congr fun n => ?_
    by_cases hn : Gnew (next F) n
    · rw [indicator_of_mem (s := {n | Gnew (next F) n}) hn]
      by_cases hq : Q (gL (next F) n) (next F (rr n))
      · rw [indicator_of_mem (by exact ⟨hn, hq⟩), hf, indicator_of_mem (by exact hq)]; rfl
      · rw [indicator_of_notMem (fun h => hq h.2), hf, indicator_of_notMem (by exact hq)]
    · rw [indicator_of_notMem (s := {n | Gnew (next F) n}) hn, indicator_of_notMem (fun h => hn h.1)]
  have h2 : (∑' g : ℝ≥0 × ℝ≥0, {g | IsGap F g.1 g.2 ∧ Q g.1 g.2}.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) g) =
      ∑' g : {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2}, f g.1 := by
    rw [tsum_subtype {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2} f]
    refine tsum_congr fun g => ?_
    by_cases hg : IsGap F g.1 g.2
    · rw [indicator_of_mem (s := {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2}) hg]
      by_cases hq : Q g.1 g.2
      · rw [indicator_of_mem (by exact ⟨hg, hq⟩), hf, indicator_of_mem (by exact hq)]
      · rw [indicator_of_notMem (fun h => hq h.2), hf, indicator_of_notMem (by exact hq)]
    · rw [indicator_of_notMem (s := {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2}) hg, indicator_of_notMem (fun h => hg h.1)]
  rw [h1, h2]
  exact (gapEquiv hc hu h0).tsum_eq fun g => f g.1

lemma cnt_next {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F) {δ : ℝ} (hδ : 0 < δ)
    (b : ℝ≥0) : cnt (next F) δ b = gapCount F δ b := by
  rw [cnt, tsum_Gnew hc hu h0 fun a b' => b' ≤ b ∧ δ < (b' : ℝ) - a, ← tsum_subtype]
  simp only [Pi.one_apply]
  rw [ENNReal.tsum_set_one, gapCount, ← (finite_long_gaps F hδ b).cast_ncard_eq]
  rfl

lemma clk_next {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F) {β : ℝ} (hβ : β < 1)
    {ℓ : ℝ≥0 → ℝ≥0} (hP : PtClock β F ℓ) (b : ℝ≥0) : clk β (next F) b = ℓ b := by
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hseq : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩
  have h := ENNReal.tendsto_ofReal ((hP b).comp hseq)
  have e : (fun k : ℕ => ENNReal.ofReal (Real.Gamma (1 - β) * (1 / ((k : ℝ) + 1)) ^ β) *
      cnt (next F) (1 / ((k : ℝ) + 1)) b) = ENNReal.ofReal ∘ ((fun δ : ℝ => Real.Gamma (1 - β) * δ ^ β *
      gapCount F δ b) ∘ fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
    funext k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [cnt_next hc hu h0 hk, Function.comp_apply, Function.comp_apply,
      ENNReal.ofReal_mul (mul_nonneg hG.le (Real.rpow_nonneg hk.le _)), ENNReal.ofReal_natCast]
  rw [clk, e]
  exact (congrArg ENNReal.toNNReal h.liminf_eq).trans (by rw [ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe])

/-- A sum over the labels of gaps is the sum over the gaps. -/
lemma markMeasure_apply_gaps {S : Type*} [MeasurableSpace S] {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ)
    (h0 : (0 : ℝ≥0) ∈ F) (m : ℝ≥0 → S) {A : Set (ℝ≥0 × S)} (hA : MeasurableSet A) :
    markMeasure (gapLabels ℓ) m A =
      ∑' g : ℝ≥0 × ℝ≥0, {g | IsGap F g.1 g.2 ∧ (ℓ g.2, m (ℓ g.2)) ∈ A}.indicator 1 g := by
  have hbij : Function.Bijective fun g : {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2} =>
      (⟨ℓ g.1.2, ((gap_iff h h0 _ _).1 g.2).1⟩ : gapLabels ℓ) := by
    constructor
    · rintro ⟨g, hg⟩ ⟨g', hg'⟩ he
      have hv : ℓ g.2 = ℓ g'.2 := congrArg Subtype.val he
      have h1 := (gap_iff h h0 _ _).1 hg
      have h2 := (gap_iff h h0 _ _).1 hg'
      exact Subtype.ext (Prod.ext (by rw [h1.2.1, h2.2.1, hv]) (by rw [h1.2.2, h2.2.2, hv]))
    · rintro ⟨v, hv⟩
      have hb : ℓ (invR ℓ v) = v := clock_invR h v
      have hg : IsGap F (invL ℓ v) (invR ℓ v) := by
        rw [gap_iff h h0, hb]; exact ⟨hv, rfl, rfl⟩
      exact ⟨⟨(invL ℓ v, invR ℓ v), hg⟩, Subtype.ext hb⟩
  rw [markMeasure, Measure.sum_apply _ hA, ← (Equiv.ofBijective _ hbij).tsum_eq,
    ← tsum_subtype {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ (ℓ g.2, m (ℓ g.2)) ∈ A}]
  rw [tsum_subtype {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ (ℓ g.2, m (ℓ g.2)) ∈ A} 1]
  have key : ∀ g : {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2},
      Measure.dirac (ℓ g.1.2, m (ℓ g.1.2)) A = {g | (ℓ g.2, m (ℓ g.2)) ∈ A}.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) g.1 := by
    intro g
    rw [Measure.dirac_apply' _ hA]
    by_cases hg : (ℓ g.1.2, m (ℓ g.1.2)) ∈ A
    · rw [indicator_of_mem hg, indicator_of_mem (by exact hg)]; rfl
    · rw [indicator_of_notMem hg, indicator_of_notMem (by exact hg)]
  refine (tsum_congr key).trans ?_
  rw [tsum_subtype {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2} ({g | (ℓ g.2, m (ℓ g.2)) ∈ A}.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞)),
    indicator_indicator]
  rfl

/-- On a good realisation the code counts the marked points of the gaps. -/
lemma code_next {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → E} {β : ℝ} (hβ : β < 1) (h : IsClock F ℓ)
    (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F) (hP : PtClock β F ℓ) (hx : IsCadlag x)
    {I : Set ℝ≥0} (hI : MeasurableSet I) {B : Set ((ℝ≥0 → E) × ℝ≥0)} (hB : MeasurableSet B) :
    code β I B (next F, x) =
      markMeasure (gapLabels ℓ) (gapMarkC ℓ x) (I ×ˢ (Prod.map Subtype.val id ⁻¹' B)) := by
  have hxt : ∀ t, xt x t = x t := fun t => xt_eq (hx.isRightContinuous t)
  have hmk : ∀ a b : ℝ≥0, mk x a b = piece x a b := fun a b => by
    funext u; simp only [mk, piece, hxt]
  rw [markMeasure_apply_gaps h h0 _ (hI.prod ((measurable_subtype_coe.prodMap measurable_id) hB))]
  have e : code β I B (next F, x) = ∑' n, {n | Gnew (next F) n ∧
      (ℓ (next F (rr n)) ∈ I ∧ (mk x (gL (next F) n) (next F (rr n)),
        next F (rr n) - gL (next F) n) ∈ B)}.indicator (1 : ℕ → ℝ≥0∞) n := by
    simp only [code, clk_next hc hu h0 hβ hP, mrk]
  rw [e, tsum_Gnew hc hu h0 fun a b => ℓ b ∈ I ∧ (mk x a b, b - a) ∈ B]
  refine tsum_congr fun g => ?_
  refine congrArg (fun s : Set (ℝ≥0 × ℝ≥0) => s.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) g)
    (Set.ext fun g => and_congr_right fun hg => ?_)
  have h1 := (gap_iff h h0 _ _).1 hg
  have e2 : gapMarkC ℓ x (ℓ g.2) = (toD (piece x g.1 g.2), g.2 - g.1) := by
    rw [gapMarkC, ← h1.2.1, ← h1.2.2]
  show _ ↔ ℓ g.2 ∈ I ∧ Prod.map Subtype.val id (gapMarkC ℓ x (ℓ g.2)) ∈ B
  rw [e2, Prod.map_apply, toD_piece hx, hmk]
  rfl

end Code

end MoT.Pf.S02_B7
