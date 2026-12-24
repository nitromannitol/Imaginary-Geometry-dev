import IGBlueprint.Lib.N21_2FinKnown
import IGBlueprint.Lib.PrintedP8aCoord
import IGBlueprint.Lib.PrintedP8aVersion
import InteractingSLE.Spec.Sec6.Prop61BMarked
import InteractingSLE.Spec.Supplement.GW4CLocTime

/-!
# One line in full and a second one stopped form a local set

`R 0` and `R 1` are two entrance local paths of one field, `Y` is the completed curve of `R 0`, and
`τ` is a time which, at each fixed `t`, is known from `Y` and the first line up to `t`. Then `R 0`
in full together with `R 1` stopped at (a version of) `τ` is local for the field, also given the
stopped segment, its duration and `Y`.

The stopping time is only almost surely a function of the observations, so it is replaced by dyadic
rules, which are exact functions of the coordinates, and the locality passes to their limit.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open LQGMetric (DistOn)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedP8a

open InteractingSLE InteractingSLE.Sec6 LocalSets

/-! ## Dyadic times and values -/

/-- The dyadic time `m / 2ⁿ`. -/
def dy (n m : ℕ) : ℝ≥0 := (m : ℝ≥0) / 2 ^ n

/-- The rational dyadic below `s` at level `k`. -/
def qd (k : ℕ) (s : ℝ≥0) : ℚ≥0 := (⌊s * 2 ^ k⌋₊ : ℚ≥0) / 2 ^ k

theorem coe_qd (k : ℕ) (s : ℝ≥0) : (qd k s : ℝ≥0) = dyad k s := by
  simp [qd, dyad]

theorem dy_succ (n m : ℕ) : dy (n + 1) (2 * m) = dy n m := by
  unfold dy
  rw [pow_succ']
  push_cast
  exact mul_div_mul_left _ _ two_ne_zero

theorem dy_mul (n k m : ℕ) (hk : k ≤ n) : dy n (m * 2 ^ (n - k)) = dy k m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← ih, ← add_assoc, ← dy_succ (k + d), pow_succ']
    congr 1
    ring

theorem exists_dy_between {a b : ℝ≥0∞} (hab : a < b) :
    ∃ n m, a ≤ (dy n m : ℝ≥0∞) ∧ (dy n m : ℝ≥0∞) < b := by
  obtain ⟨x, hax, hxb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hab
  obtain ⟨y, hxy, hyb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hxb
  have hxy' : x < y := ENNReal.coe_lt_coe.1 hxy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (tsub_pos_of_lt hxy') (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  have h1 : x ≤ dy n ⌈x * 2 ^ n⌉₊ := by
    unfold dy
    rw [le_div_iff₀ h2]
    exact Nat.le_ceil _
  have h3 : dy n ⌈x * 2 ^ n⌉₊ < y := by
    have h4 : dy n ⌈x * 2 ^ n⌉₊ < x + (1 / 2) ^ n := by
      unfold dy
      rw [div_lt_iff₀ h2, add_mul, ← mul_pow]
      norm_num
      exact Nat.ceil_lt_add_one (by positivity)
    exact h4.trans_le ((add_le_add le_rfl hn.le).trans (add_tsub_cancel_of_le hxy'.le).le)
  exact ⟨n, _, hax.le.trans (ENNReal.coe_le_coe.2 h1), (ENNReal.coe_lt_coe.2 h3).trans hyb⟩

/-- The value at `s` read from the coordinates at dyadic times below `s` only. -/
def loc (c : ℚ≥0 → ℂ) (s : ℝ≥0) : ℂ :=
  ⟨liminf (fun k => (c (qd k s)).re) atTop, liminf (fun k => (c (qd k s)).im) atTop⟩

theorem loc_congr {c c' : ℚ≥0 → ℂ} {s : ℝ≥0} (h : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → c q = c' q) :
    loc c s = loc c' s := by
  have e : ∀ k, c (qd k s) = c' (qd k s) := fun k => h _ (by rw [coe_qd]; exact dyad_le k s)
  simp only [loc, e]

theorem loc_pathCoord {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) (s : ℝ≥0) : loc (pathCoord γ) s = γ s := by
  have h : Tendsto (fun k => pathCoord γ (qd k s)) atTop (𝓝 (γ s)) := by
    have e : (fun k => pathCoord γ (qd k s)) = fun k => γ (dyad k s) := by
      funext k
      rw [pathCoord, coe_qd]
    rw [e]
    exact (hγ.tendsto s).comp (tendsto_dyad s)
  exact Complex.ext ((Complex.continuous_re.tendsto _).comp h).liminf_eq
    ((Complex.continuous_im.tendsto _).comp h).liminf_eq

theorem measurable_loc : Measurable fun p : (ℚ≥0 → ℂ) × ℝ≥0 => loc p.1 p.2 := by
  have hk : ∀ k, Measurable fun p : (ℚ≥0 → ℂ) × ℝ≥0 => p.1 (qd k p.2) := by
    intro k
    have h1 : Measurable fun p : (ℚ≥0 → ℂ) × ℕ => p.1 ((p.2 : ℚ≥0) / 2 ^ k) :=
      measurable_from_prod_countable_left fun m => measurable_pi_apply ((m : ℚ≥0) / 2 ^ k)
    exact h1.comp (measurable_fst.prodMk
      (Nat.measurable_floor.comp (measurable_snd.mul_const _)))
  have h : Measurable fun p : (ℚ≥0 → ℂ) × ℝ≥0 => ((liminf (fun k => (p.1 (qd k p.2)).re) atTop,
      liminf (fun k => (p.1 (qd k p.2)).im) atTop) : ℝ × ℝ) :=
    (Measurable.liminf fun k => Complex.measurable_re.comp (hk k)).prodMk
      (Measurable.liminf fun k => Complex.measurable_im.comp (hk k))
  exact Complex.measurableEquivRealProd.symm.measurable.comp h

/-! ## The dyadic rules -/

/-- The data at the dyadic time `dy k m` lies in the set `B k m`. -/
def Memb (B : ∀ k m, Set (Curve × (Iic (dy k m) → ℂ))) (p : Fin 2 → Hist) (c : ℚ≥0 → ℂ)
    (k m : ℕ) : Prop :=
  (coordCurve (p 0).2, fun s : Iic (dy k m) => loc c s) ∈ B k m

/-- The first dyadic time of level at most `n` at which the data lies in its set. -/
def rule (B : ∀ k m, Set (Curve × (Iic (dy k m) → ℂ))) (n : ℕ) (p : Fin 2 → Hist)
    (c : ℚ≥0 → ℂ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (_ : k ≤ n) (m : ℕ) (_ : Memb B p c k m), (dy k m : ℝ≥0∞)

variable {B : ∀ k m, Set (Curve × (Iic (dy k m) → ℂ))}

theorem rule_le {n k m : ℕ} {p : Fin 2 → Hist} {c : ℚ≥0 → ℂ} (hk : k ≤ n) (h : Memb B p c k m) :
    rule B n p c ≤ dy k m :=
  iInf_le_of_le k (iInf_le_of_le hk (iInf_le_of_le m (iInf_le _ h)))

theorem antitone_rule (p : Fin 2 → Hist) (c : ℚ≥0 → ℂ) : Antitone fun n => rule B n p c :=
  fun _ _ hab => le_iInf₂ fun _ hk => le_iInf₂ fun _ h => rule_le (hk.trans hab) h

theorem memb_congr {p : Fin 2 → Hist} {c c' : ℚ≥0 → ℂ} {k m : ℕ}
    (h : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ dy k m → c q = c' q) : Memb B p c k m ↔ Memb B p c' k m := by
  have e : (fun s : Iic (dy k m) => loc c s) = fun s : Iic (dy k m) => loc c' s :=
    funext fun s => loc_congr fun q hq => h q (hq.trans s.2)
  unfold Memb
  rw [e]

theorem rule_galmarino (n : ℕ) : IsGalmarino (rule B n) := by
  intro p c c' h
  by_cases hex : ∃ j k, k ≤ n ∧ ∃ m, Memb B p c k m ∧ dy k m = dy n j
  · set j0 := Nat.find hex with hj0
    obtain ⟨k0, hk0, m0, hm0, he0⟩ := Nat.find_spec hex
    have hgrid : ∀ k ≤ n, ∀ m, ∃ j, dy k m = dy n j := fun k hk m => ⟨_, (dy_mul n k m hk).symm⟩
    have hmono : ∀ i j, dy n i ≤ dy n j ↔ i ≤ j := fun i j => by
      unfold dy
      rw [div_le_div_iff_of_pos_right (by positivity), Nat.cast_le]
    have hS : rule B n p c = dy n j0 := by
      refine le_antisymm (he0 ▸ rule_le hk0 hm0) (le_iInf₂ fun k hk => le_iInf₂ fun m hm => ?_)
      obtain ⟨j, hj⟩ := hgrid k hk m
      rw [hj, ENNReal.coe_le_coe, hmono]
      exact Nat.find_min' hex ⟨k, hk, m, hm, hj⟩
    have hag : ∀ k m, dy k m ≤ dy n j0 → (Memb B p c k m ↔ Memb B p c' k m) := fun k m hle =>
      memb_congr fun q hq => h q (hS ▸ ENNReal.coe_le_coe.2 (hq.trans hle))
    refine le_antisymm ?_ ?_
    · rw [hS, ← he0]
      exact rule_le hk0 ((hag k0 m0 he0.le).1 hm0)
    · refine le_iInf₂ fun k hk => le_iInf₂ fun m hm => ?_
      rw [hS, ENNReal.coe_le_coe]
      by_contra hlt
      rw [not_le] at hlt
      have hm' := (hag k m hlt.le).2 hm
      obtain ⟨j, hj⟩ := hgrid k hk m
      have : j0 ≤ j := Nat.find_min' hex ⟨k, hk, m, hm', hj⟩
      exact absurd ((hmono j0 j).2 this) (not_le.2 (hj ▸ hlt))
  · have hS : rule B n p c = ⊤ := by
      simp only [rule, iInf_eq_top]
      intro k hk m hm
      exact (hex ⟨_, k, hk, m, hm, (dy_mul n k m hk).symm⟩).elim
    have e : c = c' := funext fun q => h q (hS ▸ le_top)
    rw [e]

set_option maxHeartbeats 1000000 in
theorem measurable_rule (hB : ∀ k m, MeasurableSet (B k m)) (n : ℕ) :
    Measurable fun x : (Fin 2 → Hist) × (ℚ≥0 → ℂ) => rule B n x.1 x.2 := by
  refine Measurable.iInf fun k => Measurable.iInf fun _ => Measurable.iInf fun m => ?_
  have hD : Measurable fun x : (Fin 2 → Hist) × (ℚ≥0 → ℂ) =>
      (coordCurve (x.1 0).2, fun s : Iic (dy k m) => loc x.2 s) := by
    refine (measurable_coordCurve.comp (measurable_snd.comp
      ((measurable_pi_apply 0).comp measurable_fst))).prodMk (measurable_pi_iff.2 fun s => ?_)
    exact measurable_loc.comp (measurable_snd.prodMk measurable_const)
  have e : (fun x : (Fin 2 → Hist) × (ℚ≥0 → ℂ) =>
      ⨅ _ : Memb B x.1 x.2 k m, (dy k m : ℝ≥0∞)) =
      fun x => if Memb B x.1 x.2 k m then (dy k m : ℝ≥0∞) else ⊤ := funext fun _ => iInf_eq_if _
  rw [e]
  exact Measurable.ite (hD (hB k m)) measurable_const measurable_const

/-! ## The explored sets -/

/-- The observed histories of the first line, in the order in which they are explored. -/
def prevOf (h : Hist) : Fin 2 → Hist := fun i => if i = 0 then h else (0, 0)

theorem measurable_prevOf : Measurable prevOf := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = 0
  · simp only [prevOf, hi, ite_true]; exact measurable_id
  · simp only [prevOf, hi, ite_false]; exact measurable_const

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The dyadic stopping time of level `n` of the second path. -/
def stopN (B : ∀ k m, Set (Curve × (Iic (dy k m) → ℂ))) (R : Fin 2 → Ω → ℝ≥0 → ℂ) (n : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  rule B n (prevOf (histOf (pathCoord (R 0 ω)) ⊤)) (pathCoord (R 1 ω))

/-- The stopping times of the two paths: the first is explored in full. -/
def times (T : Ω → ℝ≥0∞) : Fin 2 → Ω → ℝ≥0∞ := ![fun _ => ⊤, T]

variable {R : Fin 2 → Ω → ℝ≥0 → ℂ}

theorem measurable_times {T : Ω → ℝ≥0∞} (hT : Measurable T) (i : Fin 2) : Measurable (times T i) := by
  fin_cases i
  · exact measurable_const
  · exact hT

theorem measurable_pathCoord {i : Fin 2} (hm : ∀ i t, Measurable fun ω => R i ω t) :
    Measurable fun ω => pathCoord (R i ω) :=
  measurable_pi_iff.2 fun q => hm i q

theorem measurable_stopN (hB : ∀ k m, MeasurableSet (B k m))
    (hm : ∀ i t, Measurable fun ω => R i ω t) (n : ℕ) : Measurable (stopN B R n) := by
  have h0 : Measurable fun ω => histOf (pathCoord (R 0 ω)) ⊤ :=
    measurable_const.prodMk (by
      have e : (fun ω => stopCoord (pathCoord (R 0 ω)) ⊤) = fun ω => pathCoord (R 0 ω) :=
        funext fun ω => funext fun q => stopCoord_of_le le_top
      rw [e]; exact measurable_pathCoord hm)
  have hg : Measurable fun ω =>
      (prevOf (histOf (pathCoord (R 0 ω)) ⊤), pathCoord (R 1 ω)) :=
    (measurable_prevOf.comp h0).prodMk (measurable_pathCoord hm)
  show Measurable ((fun x : (Fin 2 → Hist) × (ℚ≥0 → ℂ) => rule B n x.1 x.2) ∘ fun ω =>
    (prevOf (histOf (pathCoord (R 0 ω)) ⊤), pathCoord (R 1 ω)))
  exact (measurable_rule hB n).comp hg

omit mΩ in
theorem explored_mono {T T' : Ω → ℝ≥0∞} {ω : Ω} (h : T ω ≤ T' ω) :
    explored R (times T) ω ⊆ explored R (times T') ω := by
  refine inter_subset_inter_left _ (iUnion_mono fun i => image_mono fun t ht => ?_)
  fin_cases i
  · exact ht
  · exact le_trans (α := ℝ≥0∞) ht h

omit mΩ in
theorem explored_compl (hcl : ∀ i ω (T : ℝ≥0∞), IsClosed (R i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T}))
    (T : Ω → ℝ≥0∞) (ω : Ω) :
    explored R (times T) ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ explored R (times T) ω) := by
  refine ⟨inter_subset_right, ?_⟩
  have e : QuantumZipper.H \ explored R (times T) ω =
      QuantumZipper.H \ ⋃ i, R i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ times T i ω} := by
    unfold explored
    rw [sdiff_inter_self_eq_sdiff]
  rw [e]
  exact (show IsOpen QuantumZipper.H from upperHalfPlaneOpens.isOpen).sdiff
    (isClosed_iUnion_of_finite fun i => hcl i ω _)

omit mΩ in
/-- A compact set which the first path and the second one up to the limit time avoid is avoided at some
finite level. -/
theorem exists_level_disjoint (hc : ∀ i ω, Continuous (R i ω))
    (hcl : ∀ i ω (T : ℝ≥0∞), IsClosed (R i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T}))
    {τs : ℕ → Ω → ℝ≥0∞} (hanti : ∀ ω, Antitone fun n => τs n ω) {ω : Ω} {K : Set ℂ}
    (hK : IsCompact K) (hKH : K ⊆ QuantumZipper.H)
    (hd : Disjoint (explored R (times fun ω => ⨅ n, τs n ω) ω) K) :
    ∃ n, Disjoint (explored R (times (τs n)) ω) K := by
  by_contra hne
  push Not at hne
  have h0 : ∀ t : ℝ≥0, R 0 ω t ∉ K := fun t ht => Set.disjoint_left.1 hd
    ⟨mem_iUnion.2 ⟨0, t, le_top (a := (t : ℝ≥0∞)), rfl⟩, hKH ht⟩ ht
  set C : ℕ → Set ℂ := fun n => R 1 ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ τs n ω} ∩ K with hC
  have hCne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨z, ⟨hz, _⟩, hzK⟩ := Set.not_disjoint_iff.1 (hne n)
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz
    fin_cases i
    · exact (h0 t hzK).elim
    · exact ⟨_, ⟨t, ht, rfl⟩, hzK⟩
  have hCcl : ∀ n, IsClosed (C n) := fun n => (hcl 1 ω _).inter hK.isClosed
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => inter_subset_inter_left _ (image_mono fun t ht =>
      le_trans (α := ℝ≥0∞) ht (hanti ω n.le_succ))) hCne
    (hK.of_isClosed_subset (hCcl 0) inter_subset_right) hCcl
  rw [mem_iInter] at hz
  have hF : IsClosed {s : ℝ≥0 | R 1 ω s = z} := isClosed_eq (hc 1 ω) continuous_const
  have hFne : {s : ℝ≥0 | R 1 ω s = z}.Nonempty := by
    obtain ⟨⟨s, -, hs⟩, -⟩ := hz 0
    exact ⟨s, hs⟩
  have hmem : R 1 ω (sInf {s : ℝ≥0 | R 1 ω s = z}) = z := hF.csInf_mem hFne (OrderBot.bddBelow _)
  have hle : ((sInf {s : ℝ≥0 | R 1 ω s = z} : ℝ≥0) : ℝ≥0∞) ≤ ⨅ n, τs n ω := by
    refine le_iInf fun n => ?_
    obtain ⟨⟨s, hs, hsz⟩, -⟩ := hz n
    exact (ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hsz)).trans hs
  have hzK : z ∈ K := (hz 0).2
  exact Set.disjoint_left.1 hd ⟨mem_iUnion.2 ⟨1, _, hle, hmem⟩, hKH hzK⟩ hzK

/-! ## The limit -/

theorem iInf_le_mono {α : Type*} [CompleteLattice α] (S : ℕ → α) {a b : ℕ} (h : b ≤ a) :
    ⨅ (k : ℕ) (_ : k ≤ a), S k ≤ ⨅ (k : ℕ) (_ : k ≤ b), S k :=
  le_iInf₂ fun k hk => iInf_le_of_le k (iInf_le (fun _ : k ≤ a => S k) (hk.trans h))

theorem inf_biInf_le {α : Type*} [CompleteLattice α] (c : α) (S : ℕ → α) (a : ℕ) :
    c ⊓ ⨅ (k : ℕ) (_ : k ≤ a), S k ≤ S a :=
  inf_le_right.trans (iInf_le_of_le a (iInf_le (fun _ : a ≤ a => S a) le_rfl))

/-- The level used at the time `1 / 3 + d`. -/
def lvl (d : ℝ≥0) : ℕ := if h : ∃ n : ℕ, 1 ≤ ((n : ℝ≥0) + 1) * d then Nat.find h else 0

theorem exists_level (d : ℝ≥0) (hd : 0 < d) : ∃ n : ℕ, 1 ≤ ((n : ℝ≥0) + 1) * d := by
  obtain ⟨n, hn⟩ := exists_nat_ge d⁻¹
  refine ⟨n, ?_⟩
  calc (1 : ℝ≥0) = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
    _ ≤ ((n : ℝ≥0) + 1) * d := mul_le_mul_of_nonneg_right (hn.trans le_self_add) bot_le

theorem lvl_antitone {d e : ℝ≥0} (hd : 0 < d) (hde : d ≤ e) : lvl e ≤ lvl d := by
  have h1 := exists_level d hd
  have h2 := exists_level e (hd.trans_le hde)
  rw [lvl, lvl, dite_eq_left h1, dite_eq_left h2]
  exact Nat.find_min' h2 ((Nat.find_spec h1).trans (mul_le_mul_of_nonneg_left hde bot_le))

theorem exists_lvl_eq {d : ℝ≥0} (hd : 0 < d) : ∃ e, d < e ∧ lvl e = lvl d := by
  have h1 := exists_level d hd
  have hl : lvl d = Nat.find h1 := dite_eq_left h1
  have key : ∃ e, d < e ∧ ∀ m < lvl d, ((m : ℝ≥0) + 1) * e < 1 := by
    rcases Nat.eq_zero_or_pos (lvl d) with h0 | h0
    · exact ⟨d + 1, lt_add_of_pos_right _ one_pos, fun m hm => by omega⟩
    have hn : ((lvl d : ℕ) : ℝ≥0) * d < 1 := by
      have h3 : lvl d - 1 < Nat.find h1 := by omega
      have h2 := not_le.1 (Nat.find_min h1 h3)
      have e1 : ((lvl d - 1 : ℕ) : ℝ≥0) + 1 = (lvl d : ℝ≥0) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel h0]
      rwa [e1] at h2
    have hnp : (0 : ℝ≥0) < lvl d := by exact_mod_cast h0
    have hdlt : d < ((lvl d : ℕ) : ℝ≥0)⁻¹ := by
      rw [← one_div, lt_div_iff₀ hnp, mul_comm]; exact hn
    obtain ⟨e, h2, h3⟩ := exists_between hdlt
    refine ⟨e, h2, fun m hm => ?_⟩
    have h4 : ((m : ℝ≥0) + 1) ≤ (lvl d : ℝ≥0) := by exact_mod_cast hm
    refine (mul_le_mul_of_nonneg_right h4 bot_le).trans_lt ?_
    have h5 := mul_lt_mul_of_pos_left h3 hnp
    rwa [mul_inv_cancel₀ hnp.ne'] at h5
  obtain ⟨e, hde, he⟩ := key
  have h2 := exists_level e (hd.trans hde)
  refine ⟨e, hde, le_antisymm (lvl_antitone hd hde.le) ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h3 : lvl e = Nat.find h2 := dite_eq_left h2
  exact absurd (Nat.find_spec h2) (not_le.2 (h3 ▸ he _ hlt))

theorem lvl_inv (n : ℕ) : lvl (((n : ℝ≥0) + 1)⁻¹) = n := by
  have hp : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  have h1 := exists_level _ (inv_pos.2 hp)
  rw [lvl, dite_eq_left h1, Nat.find_eq_iff]
  refine ⟨(mul_inv_cancel₀ hp.ne').ge, fun m hm => not_le.2 ?_⟩
  have h2 : (m : ℝ≥0) + 1 < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.succ_lt_succ hm
  have h3 := mul_lt_mul_of_pos_right h2 (inv_pos.2 hp)
  rwa [mul_inv_cancel₀ hp.ne'] at h3

theorem dyadicTime_ne_third (p : ℕ × ℕ) : LawUnique.dyadicTime p ≠ 1 / 3 := by
  intro h
  have h2 : (2 : ℝ≥0) ^ p.1 ≠ 0 := by positivity
  rw [LawUnique.dyadicTime, div_eq_div_iff h2 (by norm_num), one_mul] at h
  have h3 : p.2 * 3 = 2 ^ p.1 := by exact_mod_cast h
  have h4 : 3 ∣ 2 ^ p.1 := ⟨p.2, by omega⟩
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4
  omega

attribute [local irreducible] lvl explored in
/-- **One line in full and a second one stopped form a local set**, given dyadic rules which converge. -/
theorem local_of_rules {Ω : Type} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h₀ : Ω → DistOn upperHalfPlaneOpens}
    {R : Fin 2 → Ω → ℝ≥0 → ℂ} (hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hc : ∀ i ω, Continuous (R i ω))
    (hm : ∀ i t, Measurable fun ω => R i ω t)
    (hcl : ∀ i ω (T : ℝ≥0∞), IsClosed (R i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T}))
    {τs : ℕ → Ω → ℝ≥0∞} (hτm : ∀ n, Measurable (τs n)) (hanti : ∀ ω, Antitone fun n => τs n ω)
    (hloc : ∀ n, WholeField.IsHistoryAvoidanceLocal (stoppedHistSigma R (times (τs n)))
      (explored R (times (τs n))) h₀ P)
    (hm₀ : m₀ ≤ mΩ) (hle : ∀ n, m₀ ≤ aeSigma (stoppedHistSigma R (times (τs n))) P) :
    WholeField.IsHistoryAvoidanceLocal m₀ (explored R (times fun ω => ⨅ n, τs n ω)) h₀ P := by
  obtain ⟨T, hT⟩ : ∃ T : Ω → ℝ≥0∞, T = fun ω => ⨅ n, τs n ω := ⟨_, rfl⟩
  rw [← hT]
  have hTm : Measurable T := hT ▸ Measurable.iInf hτm
  -- the information at level `k`
  obtain ⟨S, hS⟩ : ∃ S : ℕ → MeasurableSpace Ω,
      ∀ k, S k = aeSigma (stoppedHistSigma R (times (τs k))) P := ⟨_, fun _ => rfl⟩
  obtain ⟨ℋ, hℋ⟩ : ∃ ℋ : ℝ≥0 → MeasurableSpace Ω, ℋ = fun t => if t < 1 / 3 then ⊥ else
      if t = 1 / 3 then m₀ else mΩ ⊓ ⨅ (k : ℕ) (_ : k ≤ lvl (t - 1 / 3)), S k := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0 → Ω → Set ℂ, A = fun t ω => if t < 1 / 3 then ∅ else
      if t = 1 / 3 then explored R (times T) ω
      else explored R (times (τs (lvl (t - 1 / 3)))) ω := ⟨_, rfl⟩
  have hgt : ∀ t : ℝ≥0, ¬t < 1 / 3 → t ≠ 1 / 3 → 0 < t - 1 / 3 := fun t h1 h2 =>
    tsub_pos_of_lt (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2))
  have hAlt : ∀ t ω, t < 1 / 3 → A t ω = ∅ := fun t ω h1 => by simp only [hA, ite_eq_left h1]
  have hAeq : ∀ ω, A (1 / 3) ω = explored R (times T) ω := fun ω => by
    simp only [hA, lt_irrefl, ite_false, ite_true]
  have hAgt : ∀ t ω, ¬t < 1 / 3 → t ≠ 1 / 3 → A t ω = explored R (times (τs (lvl (t - 1 / 3)))) ω :=
    fun t ω h1 h2 => by simp only [hA, ite_eq_right h1, ite_eq_right h2]
  have hTle : ∀ n ω, T ω ≤ τs n ω := fun n ω => by rw [hT]; exact iInf_le _ n
  have key : ∀ t, WholeField.IsHistoryAvoidanceLocal (ℋ t) (A t) h₀ P := by
    refine InteractingSLE.Theorem14.GW4Fix.CLoc.isHistoryAvoidanceLocal_of_dyadic hh0 (ℋ := ℋ)
      (A := A) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s t hst
      by_cases hs : s < 1 / 3
      · simp only [hℋ, ite_eq_left hs]; exact bot_le
      have ht : ¬t < 1 / 3 := fun h => hs (hst.trans_lt h)
      by_cases hs' : s = 1 / 3
      · by_cases ht' : t = 1 / 3
        · rw [hs', ht']
        simp only [hℋ, ite_eq_right hs, ite_eq_left hs', ite_eq_right ht, ite_eq_right ht']
        exact le_inf hm₀ (le_iInf₂ fun k _ => (hle k).trans (hS k).ge)
      have ht' : t ≠ 1 / 3 := fun h => hs' (le_antisymm (h ▸ hst) (not_lt.1 hs))
      simp only [hℋ, ite_eq_right hs, ite_eq_right hs', ite_eq_right ht, ite_eq_right ht']
      exact le_inf inf_le_left (inf_le_right.trans
        (iInf_le_mono S (lvl_antitone (hgt s hs hs') (tsub_le_tsub_right hst _))))
    · intro t
      simp only [hℋ]
      split_ifs
      exacts [bot_le, hm₀, inf_le_left]
    · intro t
      by_cases h1 : t < 1 / 3
      · have e : A t = fun _ => ∅ := funext fun ω => hAlt t ω h1
        rw [e]; exact @measurable_const (Set ℂ) Ω hittingSigma mΩ ∅
      by_cases h2 : t = 1 / 3
      · have e : A t = explored R (times T) := funext fun ω => h2 ▸ hAeq ω
        rw [e]; exact measurable_explored hc hm (measurable_times hTm)
      have e : A t = explored R (times (τs (lvl (t - 1 / 3)))) := funext fun ω => hAgt t ω h1 h2
      rw [e]; exact measurable_explored hc hm (measurable_times (hτm _))
    · intro t ω
      by_cases h1 : t < 1 / 3
      · rw [hAlt t ω h1, sdiff_empty]
        exact ⟨empty_subset _, upperHalfPlaneOpens.isOpen⟩
      by_cases h2 : t = 1 / 3
      · rw [h2, hAeq]; exact explored_compl hcl _ _
      rw [hAgt t ω h1 h2]; exact explored_compl hcl _ _
    · intro ω s t hst
      by_cases hs : s < 1 / 3
      · simp only [hAlt s ω hs]; exact empty_subset _
      have ht : ¬t < 1 / 3 := fun h => hs (hst.trans_lt h)
      by_cases hs' : s = 1 / 3
      · by_cases ht' : t = 1 / 3
        · simp only [hs', ht']; exact subset_rfl
        simp only [hs', hAeq, hAgt t ω ht ht']
        exact explored_mono (hTle _ ω)
      have ht' : t ≠ 1 / 3 := fun h => hs' (le_antisymm (h ▸ hst) (not_lt.1 hs))
      simp only [hAgt s ω hs hs', hAgt t ω ht ht']
      exact explored_mono
        (hanti ω (lvl_antitone (hgt s hs hs') (tsub_le_tsub_right hst _)))
    · intro t ω K hK hKH hd
      by_cases h1 : t < 1 / 3
      · obtain ⟨t', h2, h3⟩ := exists_between h1
        exact ⟨t', h2, by rw [hAlt t' ω h3]; exact empty_disjoint _⟩
      by_cases h2 : t = 1 / 3
      · rw [h2, hAeq] at hd
        rw [hT] at hd
        obtain ⟨n, hn⟩ := exists_level_disjoint hc hcl hanti hK hKH hd
        have hp : (0 : ℝ≥0) < ((n : ℝ≥0) + 1)⁻¹ := by positivity
        have h3 : (1 / 3 : ℝ≥0) < 1 / 3 + ((n : ℝ≥0) + 1)⁻¹ := lt_add_of_pos_right _ hp
        refine ⟨1 / 3 + ((n : ℝ≥0) + 1)⁻¹, h2 ▸ h3, ?_⟩
        rw [hAgt _ ω (not_lt.2 h3.le) h3.ne', add_tsub_cancel_left, lvl_inv]
        exact hn
      obtain ⟨e, he, hle'⟩ := exists_lvl_eq (hgt t h1 h2)
      have h3 : t < 1 / 3 + e := by
        have h4 := add_lt_add_left he (1 / 3 : ℝ≥0)
        rwa [tsub_add_cancel_of_le (not_lt.1 h1), add_comm e] at h4
      have h5 : (1 / 3 : ℝ≥0) < 1 / 3 + e := lt_add_of_pos_right _ ((hgt t h1 h2).trans he)
      refine ⟨1 / 3 + e, h3, ?_⟩
      rw [hAgt _ ω (not_lt.2 h5.le) h5.ne', add_tsub_cancel_left, hle', ← hAgt t ω h1 h2]
      exact hd
    · intro p
      set t := LawUnique.dyadicTime p with ht
      have hne : t ≠ 1 / 3 := dyadicTime_ne_third p
      intro U G hUH hG hd F hF
      by_cases h1 : t < 1 / 3
      · have eℋ : ℋ t = ⊥ := by simp only [hℋ, ite_eq_left h1]
        have hF' : MeasurableSet[⊥] F := by rwa [eℋ] at hF
        have e : {ω | Disjoint (A t ω) (U : Set ℂ)} ∩ F = F := by
          refine inter_eq_right.2 fun ω _ => ?_
          show Disjoint (A t ω) (U : Set ℂ)
          rw [hAlt t ω h1]; exact empty_disjoint _
        rcases MeasurableSpace.measurableSet_bot_iff.1 hF' with h0 | h0
        · refine ⟨fun _ => 0, measurable_const, ?_⟩
          rw [e, h0, indicator_empty, condExp_const hh0.measurable.comap_le]
        · refine ⟨fun _ => 1, measurable_const, ?_⟩
          rw [e, h0, indicator_univ, condExp_const hh0.measurable.comap_le]
      set N := lvl (t - 1 / 3) with hN
      have hF' : MeasurableSet[aeSigma (stoppedHistSigma R (times (τs N))) P] F := by
        have eℋ : ℋ t = mΩ ⊓ ⨅ (k : ℕ) (_ : k ≤ N), S k := by
          simp only [hℋ, ite_eq_right h1, ite_eq_right hne, hN]
        rw [eℋ] at hF
        rw [← hS]
        exact inf_biInf_le mΩ S N F hF
      obtain ⟨F', hF'm, hFF'⟩ := hF'
      obtain ⟨g, hg, hge⟩ := hloc N U G hUH hG hd F' hF'm
      refine ⟨g, hg, Filter.EventuallyEq.trans (condExp_congr_ae ?_) hge⟩
      have e : A t = explored R (times (τs N)) := funext fun ω => hAgt t ω h1 hne
      rw [e]
      refine indicator_ae_eq_of_ae_eq_set (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [hFF'.mem_iff] with ω hω
      exact and_congr_right fun _ => hω
  have h3 := key (1 / 3)
  have e1 : ℋ (1 / 3) = m₀ := by simp only [hℋ, lt_irrefl, ite_false, ite_true]
  have e2 : A (1 / 3) = explored R (times T) := funext hAeq
  rwa [e1, e2] at h3

/-! ## The stopping time of the second line -/

section Stopped

variable {h₀ : Ω → DistOn upperHalfPlaneOpens} {ζ τ : Ω → ℝ≥0∞} {η : Ω → ℝ≥0 → ℂ}
  {Y : Ω → Curve}

/-- On the good event the limit of the dyadic rules is `τ`, up to the lifetime. -/
theorem ae_min_iInf_stopN (hc : ∀ i ω, Continuous (R i ω))
    (hη : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, R 1 ω s = η ω (min (s : ℝ≥0∞) (ζ ω)).toNNReal)
    (hY : ∀ᵐ ω ∂P, Y ω = coordCurve (pathCoord (R 0 ω)))
    (hB : ∀ k m, ∀ᵐ ω ∂P, τ ω ≤ dy k m ↔ (Y ω, fun s : Iic (dy k m) => η ω s) ∈ B k m) :
    ∀ᵐ ω ∂P, min (⨅ n, stopN B R n ω) (ζ ω) = min (τ ω) (ζ ω) := by
  have hB' : ∀ᵐ ω ∂P, ∀ k m, τ ω ≤ dy k m ↔ (Y ω, fun s : Iic (dy k m) => η ω s) ∈ B k m :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun m => hB k m
  filter_upwards [hB', hη, hY] with ω hBω hηω hYω
  have hmemb : ∀ k m, (dy k m : ℝ≥0∞) ≤ ζ ω →
      (Memb B (prevOf (histOf (pathCoord (R 0 ω)) ⊤)) (pathCoord (R 1 ω)) k m ↔
        τ ω ≤ dy k m) := by
    intro k m hkm
    have e1 : (prevOf (histOf (pathCoord (R 0 ω)) ⊤) 0).2 = pathCoord (R 0 ω) :=
      funext fun q => stopCoord_of_le le_top
    have e2 : (fun s : Iic (dy k m) => loc (pathCoord (R 1 ω)) s) =
        fun s : Iic (dy k m) => η ω s := by
      funext s
      have hs : ((s : ℝ≥0) : ℝ≥0∞) ≤ ζ ω := (ENNReal.coe_le_coe.2 s.2).trans hkm
      rw [loc_pathCoord (hc 1 ω), hηω, min_eq_left hs, ENNReal.toNNReal_coe]
    unfold Memb
    rw [e1, e2, ← hYω]
    exact (hBω k m).symm
  refine le_antisymm (le_min ?_ (min_le_right _ _)) (le_min ?_ (min_le_right _ _))
  · rcases lt_or_ge (τ ω) (ζ ω) with hlt | hge
    · refine (min_le_left _ _).trans (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_)
      obtain ⟨k, m, h1, h2⟩ := exists_dy_between (lt_min hs hlt)
      have h3 := (hmemb k m (h2.le.trans (min_le_right _ _))).2 h1
      exact (iInf_le _ k).trans ((rule_le le_rfl h3).trans (h2.le.trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans hge
  · refine le_iInf fun n => le_iInf₂ fun k _ => le_iInf₂ fun m hkm => ?_
    rcases le_or_gt (dy k m : ℝ≥0∞) (ζ ω) with h | h
    · exact (min_le_left _ _).trans ((hmemb k m h).1 hkm)
    · exact (min_le_right _ _).trans h.le

/-- At each level the two explored lines form a local set. -/
theorem isLocal_stopN [IsProbabilityMeasure P]
    (hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    {x : Fin 2 → ℂ} (hc : ∀ i ω, Continuous (R i ω)) (hx : ∀ i ω, R i ω 0 = x i)
    (hm : ∀ i t, Measurable fun ω => R i ω t)
    (hdet : ∀ i (t : ℝ≥0), ∃ f : DistOn upperHalfPlaneOpens → ℂ, Measurable f ∧
      (fun ω => R i ω t) =ᵐ[P] fun ω => f (h₀ ω))
    (hent : ∀ i, IsEntranceHistoryLocal (R i) h₀ P)
    (hBm : ∀ k m, MeasurableSet (B k m)) (n : ℕ) :
    WholeField.IsHistoryAvoidanceLocal (stoppedHistSigma R (times (stopN B R n)))
      (explored R (times (stopN B R n))) h₀ P := by
  obtain ⟨S, hS⟩ : ∃ S : Fin 2 → (Fin 2 → Hist) → (ℚ≥0 → ℂ) → ℝ≥0∞,
      S = ![fun _ _ => ⊤, rule B n] := ⟨_, rfl⟩
  have S0 : S 0 = fun _ _ => ⊤ := by rw [hS]; rfl
  have S1 : S 1 = rule B n := by rw [hS]; rfl
  refine isHistoryAvoidanceLocal_explored (x := x) (S := S) hh0.measurable hc hx hm hdet hent
    ?_ ?_ ?_
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [S0]; exact measurable_const
    · rw [S1]; exact measurable_rule hBm n
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [S0]; exact fun _ _ _ _ => rfl
    · rw [S1]; exact rule_galmarino n
  · refine Fin.forall_fin_two.2 ⟨fun ω => ?_, fun ω => ?_⟩
    · rw [S0]; rfl
    have e : prevHist (fun i => pathCoord (R i ω)) (fun i => times (stopN B R n) i ω) 1 =
        prevOf (histOf (pathCoord (R 0 ω)) ⊤) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Subsingleton.elim j 0]; rfl
    rw [S1, e]
    rfl

attribute [local irreducible] rule loc coordCurve life in
/-- The stopped segment, its duration and the second curve are read from the stopped histories at
every level. -/
theorem info_le_aeSigma (hc : ∀ i ω, Continuous (R i ω))
    (hinj : ∀ᵐ ω ∂P, InjOn (R 1 ω) {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ ω})
    (hη : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, R 1 ω s = η ω (min (s : ℝ≥0∞) (ζ ω)).toNNReal)
    (hY : ∀ᵐ ω ∂P, Y ω = coordCurve (pathCoord (R 0 ω)))
    (hBm : ∀ k m, MeasurableSet (B k m))
    (hgood : ∀ᵐ ω ∂P, min (⨅ n, stopN B R n ω) (ζ ω) = min (τ ω) (ζ ω)) (n : ℕ) :
    readSigma P (fun ω => (fun s : ℝ≥0 => η ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal,
      min (τ ω) (ζ ω), Y ω)) ≤ aeSigma (stoppedHistSigma R (times (stopN B R n))) P := by
  intro F hF
  obtain ⟨-, C, hC, hFC⟩ := N21_2FinK.mem_readSigma.1 hF
  obtain ⟨M, hM⟩ : ∃ M : (Fin 2 → Hist) → ℝ≥0∞,
      M = fun h => ⨅ k, rule B (n + k) (prevOf (h 0)) (h 1).2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin 2 → Hist) → ℝ≥0∞,
      N = fun h => min (M h) (life (h 1).2 (h 1).1) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin 2 → Hist) → (ℝ≥0 → ℂ) × ℝ≥0∞ × Curve,
      Φ = fun h => (fun s : ℝ≥0 => loc (h 1).2 (min (s : ℝ≥0∞) (N h)).toNNReal, N h,
        coordCurve (h 0).2) := ⟨_, rfl⟩
  have hh1 : ∀ i : Fin 2, Measurable fun h : Fin 2 → Hist => (h i).1 := fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hh2 : ∀ i : Fin 2, Measurable fun h : Fin 2 → Hist => (h i).2 := fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have hMm : Measurable M := by
    rw [hM]
    refine Measurable.iInf fun k => ?_
    have hg : Measurable fun h : Fin 2 → Hist => (prevOf (h 0), (h 1).2) :=
      (measurable_prevOf.comp (measurable_pi_apply 0)).prodMk (hh2 1)
    have h := (measurable_rule hBm (n + k)).comp hg
    exact h
  have hNm : Measurable N := by
    rw [hN]
    have hg : Measurable fun h : Fin 2 → Hist => ((h 1).2, (h 1).1) := (hh2 1).prodMk (hh1 1)
    have h := measurable_life_uncurry.comp hg
    exact hMm.min h
  have hΦm : Measurable Φ := by
    rw [hΦ]
    have hC := measurable_coordCurve.comp (hh2 0)
    refine (measurable_pi_iff.2 fun s => ?_).prodMk (hNm.prodMk hC)
    have hg : Measurable fun h : Fin 2 → Hist => ((h 1).2, (min (s : ℝ≥0∞) (N h)).toNNReal) :=
      (hh2 1).prodMk (measurable_const.min hNm).ennreal_toNNReal
    have h := measurable_loc.comp hg
    exact h
  obtain ⟨V, hV⟩ : ∃ V : Ω → Fin 2 → Hist,
      V = fun ω i => histOf (pathCoord (R i ω)) (times (stopN B R n) i ω) := ⟨_, rfl⟩
  have hae : ∀ᵐ ω ∂P, (fun s : ℝ≥0 => η ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal,
      min (τ ω) (ζ ω), Y ω) = Φ (V ω) := by
    filter_upwards [hgood, hη, hY, hinj] with ω hgω hηω hYω hiω
    have hfrz : ∀ s : ℝ≥0, R 1 ω s = R 1 ω (min (s : ℝ≥0∞) (ζ ω)).toNNReal := by
      intro s
      have hne : min (s : ℝ≥0∞) (ζ ω) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      rw [hηω s, hηω (min (s : ℝ≥0∞) (ζ ω)).toNNReal, ENNReal.coe_toNNReal hne, min_assoc,
        min_self]
    have h00 : (V ω 0).2 = pathCoord (R 0 ω) := by
      rw [hV]; exact funext fun q => stopCoord_of_le le_top
    have h0V : V ω 0 = histOf (pathCoord (R 0 ω)) ⊤ := by rw [hV]; rfl
    have h11 : (V ω 1).1 = stopN B R n ω := by rw [hV]; rfl
    have h12 : (V ω 1).2 = stopCoord (pathCoord (R 1 ω)) (stopN B R n ω) := by rw [hV]; rfl
    have hanti : Antitone fun j => stopN B R j ω := antitone_rule _ _
    have hag : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ stopN B R n ω →
        pathCoord (R 1 ω) q = (V ω 1).2 q :=
      fun q hq => by rw [h12]; exact (stopCoord_of_le hq).symm
    have hMV : M (V ω) = ⨅ j, stopN B R j ω := by
      have e : ∀ k, rule B (n + k) (prevOf (V ω 0)) (V ω 1).2 = stopN B R (n + k) ω := by
        intro k
        rw [h0V]
        exact rule_galmarino (n + k) _ _ _ fun q hq =>
          hag q (hq.trans (hanti (Nat.le_add_right n k)))
      simp only [hM, e]
      refine le_antisymm (le_iInf fun k => ?_) (le_iInf fun k => iInf_le _ _)
      exact (iInf_le _ k).trans (hanti (Nat.le_add_left k n))
    have hlife : life (V ω 1).2 (V ω 1).1 = min (stopN B R n ω) (ζ ω) := by
      rw [h11, ← life_eq hiω hfrz (stopN B R n ω)]
      exact (life_congr hag).symm
    have hTn : ⨅ j, stopN B R j ω ≤ stopN B R n ω := iInf_le _ n
    have hNV : N (V ω) = min (τ ω) (ζ ω) := by
      simp only [hN, hMV, hlife]
      rw [← min_assoc, min_eq_left hTn, hgω]
    have hsnd : Φ (V ω) = (fun s : ℝ≥0 => loc (V ω 1).2 (min (s : ℝ≥0∞) (N (V ω))).toNNReal,
        N (V ω), coordCurve (V ω 0).2) := by rw [hΦ]
    rw [hsnd, h00, hNV]
    refine Prod.ext (funext fun s => ?_) (Prod.ext rfl hYω)
    have hune : min (s : ℝ≥0∞) (min (τ ω) (ζ ω)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have huc := ENNReal.coe_toNNReal hune
    have huζ : ((min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal : ℝ≥0∞) ≤ ζ ω :=
      huc.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have huτ : ((min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal : ℝ≥0∞) ≤ stopN B R n ω := by
      rw [huc, ← hgω]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hTn)
    show η ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal =
      loc (V ω 1).2 (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal
    rw [← loc_congr (c := pathCoord (R 1 ω)) (fun q hq =>
      hag q ((ENNReal.coe_le_coe.2 hq).trans huτ)), loc_pathCoord (hc 1 ω), hηω,
      min_eq_left huζ, ENNReal.toNNReal_coe]
  have hVm : MeasurableSet[stoppedHistSigma R (times (stopN B R n))] (V ⁻¹' (Φ ⁻¹' C)) := by
    rw [hV]; exact ⟨Φ ⁻¹' C, hΦm hC, rfl⟩
  refine ⟨_, hVm, Filter.eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [hFC, hae] with ω h1 h2
  rw [h1, h2]
  rfl

/-- **The second line in full and the first one up to a stopping time of the first given the second
form a local set**, with the stopped segment, its duration and the second curve as information. Here
`R 0` and `R 1` are exact versions of the second and the first line. -/
theorem exists_local_stopped [IsProbabilityMeasure P]
    (hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    {x : Fin 2 → ℂ} (hc : ∀ i ω, Continuous (R i ω)) (hx : ∀ i ω, R i ω 0 = x i)
    (hm : ∀ i t, Measurable fun ω => R i ω t)
    (hdet : ∀ i (t : ℝ≥0), ∃ f : DistOn upperHalfPlaneOpens → ℂ, Measurable f ∧
      (fun ω => R i ω t) =ᵐ[P] fun ω => f (h₀ ω))
    (hent : ∀ i, IsEntranceHistoryLocal (R i) h₀ P)
    (hcl : ∀ i ω (T : ℝ≥0∞), IsClosed (R i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T}))
    (hinj : ∀ᵐ ω ∂P, InjOn (R 1 ω) {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ ω})
    (hη : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, R 1 ω s = η ω (min (s : ℝ≥0∞) (ζ ω)).toNNReal)
    (hY : ∀ᵐ ω ∂P, Y ω = coordCurve (pathCoord (R 0 ω)))
    (hτ : ∀ t : ℝ≥0,
      MeasurableSet[readSigma P (fun ω => (Y ω, fun s : Iic t => η ω s))] {ω | τ ω ≤ t}) :
    ∃ T : Ω → ℝ≥0∞, Measurable T ∧ (∀ᵐ ω ∂P, min (T ω) (ζ ω) = min (τ ω) (ζ ω)) ∧
      WholeField.IsHistoryAvoidanceLocal
        (readSigma P (fun ω => (fun s : ℝ≥0 => η ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal,
          min (τ ω) (ζ ω), Y ω)))
        (explored R (times T)) h₀ P := by
  have hBex : ∀ k m, ∃ C : Set (Curve × (Iic (dy k m) → ℂ)), MeasurableSet C ∧
      ∀ᵐ ω ∂P, τ ω ≤ dy k m ↔ (Y ω, fun s : Iic (dy k m) => η ω s) ∈ C := fun k m =>
    (N21_2FinK.mem_readSigma.1 (hτ (dy k m))).2
  choose B hBm hB using hBex
  have hτm : ∀ n, Measurable (stopN B R n) := measurable_stopN hBm hm
  have hgood := ae_min_iInf_stopN hc hη hY hB
  refine ⟨fun ω => ⨅ n, stopN B R n ω, Measurable.iInf hτm, hgood, ?_⟩
  exact local_of_rules hh0 hc hm hcl hτm (fun ω => antitone_rule _ _)
    (isLocal_stopN hh0 hc hx hm hdet hent hBm) (N21_3.readSigma_le P _)
    (info_le_aeSigma hc hinj hη hY hBm hgood)

end Stopped

end IGBlueprint.Lib.PrintedP8a
