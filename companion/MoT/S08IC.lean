import MoT.S08FD
import MoT.Anc8Def

/-!
# Piece 8i1, part C: the end of the block is a Borel function of the chord

The local time is a limit of counts of gaps (`Lev.GapClock`); the count of the gaps of the zero set of a continuous function is Borel in the
function: a gap is named by the first point of a dense sequence in it (`Sel`), and its ends are first zeros (`S08F.hit`).
`endT β u a` is the inverse local time of the label `u`, `0` for a path which is not continuous.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open S08F Anc8

/-! ## First zeros -/

theorem hit_mem {f : C(ℝ≥0, ℝ)} (h : ∃ s, f s = 0) : f (hit f) = 0 :=
  (isClosed_eq f.continuous continuous_const : IsClosed {s | f s = 0}).csInf_mem h (OrderBot.bddBelow _)

theorem hit_ne {f : C(ℝ≥0, ℝ)} {s : ℝ≥0} (h : s < hit f) : f s ≠ 0 := fun e =>
  (csInf_le (OrderBot.bddBelow {s | f s = 0}) (show s ∈ {s | f s = 0} from e)).not_gt h

/-- `f` after `p` and `f` before `p`, read from `p`. -/
def fwd (f : C(ℝ≥0, ℝ)) (p : ℝ≥0) : C(ℝ≥0, ℝ) := ⟨fun s => f (p + s), f.continuous.comp (continuous_const.add continuous_id)⟩
def bwd (f : C(ℝ≥0, ℝ)) (p : ℝ≥0) : C(ℝ≥0, ℝ) := ⟨fun s => f (p - s), f.continuous.comp (continuous_const.sub continuous_id)⟩

/-- The ends of the gap which contains `p`. -/
def lE (f : C(ℝ≥0, ℝ)) (p : ℝ≥0) : ℝ≥0 := p - hit (bwd f p)
def rE (f : C(ℝ≥0, ℝ)) (p : ℝ≥0) : ℝ≥0 := p + hit (fwd f p)

theorem measurable_eval' (s : ℝ≥0) : Measurable fun f : C(ℝ≥0, ℝ) => f s := (continuous_eval_const s).measurable

theorem measurable_rE (p : ℝ≥0) : Measurable fun f => rE f p :=
  (measurable_hit.comp (ContinuousMap.measurable_iff_eval.2 fun s => measurable_eval' (p + s))).const_add p

theorem measurable_lE (p : ℝ≥0) : Measurable fun f => lE f p :=
  measurable_const.sub (measurable_hit.comp (ContinuousMap.measurable_iff_eval.2 fun s => measurable_eval' (p - s)))

theorem ends_eq {f : C(ℝ≥0, ℝ)} {a b p : ℝ≥0} (g : Lev.IsGap {t | f t = 0} a b) (hp : p ∈ Ioo a b) : lE f p = a ∧ rE f p = b := by
  have h1 : hit (bwd f p) = p - a := hit_eq (by show f (p - (p - a)) = 0; rw [tsub_tsub_cancel_of_le hp.1.le]; exact g.left) fun s hs => by
    refine g.empty (p - s) ⟨?_, tsub_le_self.trans_lt hp.2⟩
    rwa [lt_tsub_comm]
  have h2 : hit (fwd f p) = b - p := hit_eq (by show f (p + (b - p)) = 0; rw [add_tsub_cancel_of_le hp.2.le]; exact g.right) fun s hs => by
    refine g.empty (p + s) ⟨hp.1.trans_le le_self_add, ?_⟩
    rwa [add_comm, ← lt_tsub_iff_right]
  exact ⟨by rw [lE, h1, tsub_tsub_cancel_of_le hp.1.le], by rw [rE, h2, add_tsub_cancel_of_le hp.2.le]⟩

theorem gap_of_ends {f : C(ℝ≥0, ℝ)} {p : ℝ≥0} (h0 : f p ≠ 0) (hl : f (lE f p) = 0) (hr : f (rE f p) = 0) :
    Lev.IsGap {t | f t = 0} (lE f p) (rE f p) ∧ p ∈ Ioo (lE f p) (rE f p) := by
  have h1 : lE f p < p := lt_of_le_of_ne tsub_le_self fun e => h0 (e ▸ hl)
  have h2 : p < rE f p := lt_of_le_of_ne le_self_add fun e => h0 (by rw [e]; exact hr)
  refine ⟨⟨h1.trans h2, hl, hr, fun t ht h => ?_⟩, h1, h2⟩
  rcases le_total p t with hpt | hpt
  · have h3 : t - p < hit (fwd f p) := by
      have := ht.2; rw [rE, add_comm] at this
      exact (tsub_lt_iff_right hpt).2 this
    exact hit_ne h3 (by show f (p + (t - p)) = 0; rw [add_tsub_cancel_of_le hpt]; exact h)
  · have h3 : p - t < hit (bwd f p) := by
      by_contra! hle
      have : lE f p ≥ t := by
        rw [lE]; exact le_tsub_of_add_le_left ((add_le_add_left hle t).trans (tsub_add_cancel_of_le hpt).le)
      exact this.not_gt ht.1
    exact hit_ne h3 (by show f (p - (p - t)) = 0; rw [tsub_tsub_cancel_of_le hpt]; exact h)

/-! ## The count -/

abbrev pt' (k : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 k

/-- `k` is the first index in a gap which is larger than `δ` and closed by the time `t`. -/
def Sel (δ : ℝ) (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) : Set ℕ :=
  {k | (f (pt' k) ≠ 0 ∧ f (lE f (pt' k)) = 0 ∧ f (rE f (pt' k)) = 0) ∧ rE f (pt' k) ≤ t ∧ δ < (rE f (pt' k) : ℝ) - lE f (pt' k) ∧
    ∀ j < k, ¬ (lE f (pt' k) < pt' j ∧ pt' j < rE f (pt' k))}

theorem gapCount_eq (δ : ℝ) (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) : Lev.gapCount {t | f t = 0} δ t = (Sel δ t f).ncard := by
  symm
  refine Set.ncard_congr (fun k _ => (lE f (pt' k), rE f (pt' k))) (fun k hk => ?_) (fun k j hk hj e => ?_) fun g hg => ?_
  · exact ⟨(gap_of_ends hk.1.1 hk.1.2.1 hk.1.2.2).1, hk.2.1, hk.2.2.1⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    have h1 := (gap_of_ends hk.1.1 hk.1.2.1 hk.1.2.2).2
    have h2 := (gap_of_ends hj.1.1 hj.1.2.1 hj.1.2.2).2
    rcases lt_trichotomy k j with h | h | h
    · exact absurd (by rw [← e1, ← e2]; exact h1) (hj.2.2.2 k h)
    · exact h
    · exact absurd (by rw [e1, e2]; exact h2) (hk.2.2.2 j h)
  · obtain ⟨g0, g1, g2⟩ := hg
    have hex : ∃ k, pt' k ∈ Ioo g.1 g.2 := by
      obtain ⟨_, h, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 g0.lt)
      exact ⟨k, h⟩
    have hk := Nat.find_spec hex
    obtain ⟨e1, e2⟩ := ends_eq g0 hk
    refine ⟨Nat.find hex, ⟨⟨g0.empty _ hk, by rw [e1]; exact g0.left, by rw [e2]; exact g0.right⟩, by rw [e2]; exact g1, by rw [e1, e2]; exact g2,
      fun j hj h => Nat.find_min hex hj ?_⟩, Prod.ext e1 e2⟩
    rwa [e1, e2] at h

theorem measurable_ncard {X : Type*} [MeasurableSpace X] {S : X → Set ℕ} (hS : ∀ k, MeasurableSet {x | k ∈ S x}) :
    Measurable fun x => ((S x).ncard : ℝ) := by
  have e : (fun x => ((S x).ncard : ℝ)) = fun x => (∑' k : ℕ, (S x).indicator (fun _ => (1 : ℝ≥0∞)) k).toReal := by
    funext x
    rw [← tsum_subtype, ENNReal.tsum_set_one]
    by_cases h : (S x).Finite
    · rw [← h.cast_ncard_eq]; simp
    · rw [Set.Infinite.ncard h, Set.Infinite.encard_eq h]; simp
  rw [e]
  refine (Measurable.tsum fun k => ?_).ennreal_toReal
  exact Measurable.ite (hS k) measurable_const measurable_const

theorem measurable_gapCount (δ : ℝ) (t : ℝ≥0) : Measurable fun f : C(ℝ≥0, ℝ) => (Lev.gapCount {t | f t = 0} δ t : ℝ) := by
  simp only [gapCount_eq]
  refine measurable_ncard fun k => ?_
  have hz : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hl := measurable_lE (pt' k)
  have hr := measurable_rE (pt' k)
  have h1 : Measurable fun f : C(ℝ≥0, ℝ) => f (lE f (pt' k)) := measurable_at measurable_eval' hl
  have h2 : Measurable fun f : C(ℝ≥0, ℝ) => f (rE f (pt' k)) := measurable_at measurable_eval' hr
  refine ((measurable_eval' _ hz).compl.inter ((h1 hz).inter (h2 hz))).inter ((measurableSet_le hr measurable_const).inter
    ((measurableSet_lt measurable_const (hr.coe_nnreal_real.sub hl.coe_nnreal_real)).inter ?_))
  have : {f : C(ℝ≥0, ℝ) | ∀ j < k, ¬ (lE f (pt' k) < pt' j ∧ pt' j < rE f (pt' k))} =
      ⋂ j, ⋂ (_ : j < k), ({f | lE f (pt' k) < pt' j} ∩ {f | pt' j < rE f (pt' k)})ᶜ := by ext f; simp
  show MeasurableSet {f : C(ℝ≥0, ℝ) | ∀ j < k, ¬ (lE f (pt' k) < pt' j ∧ pt' j < rE f (pt' k))}
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    ((measurableSet_lt hl measurable_const).inter (measurableSet_lt measurable_const hr)).compl

/-! ## The local time and its inverse -/

/-- The clock as a limit of counts. -/
def clk (β : ℝ) (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n : ℕ => Real.Gamma (1 - β) * (1 / ((n : ℝ) + 1)) ^ β * (Lev.gapCount {t | f t = 0} (1 / ((n : ℝ) + 1)) t : ℝ)

theorem measurable_clk (β : ℝ) (t : ℝ≥0) : Measurable fun f => clk β f t :=
  (StronglyMeasurable.limUnder (l := atTop) fun n : ℕ => ((measurable_gapCount (1 / ((n : ℝ) + 1)) t).const_mul _).stronglyMeasurable).measurable

theorem clk_eq {β : ℝ} {f : C(ℝ≥0, ℝ)} {ℓ : ℝ≥0 → ℝ≥0} (h : Lev.GapClock β {t | f t = 0} ℓ) (t : ℝ≥0) : clk β f t = ℓ t := by
  refine Tendsto.limUnder_eq (((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ t)).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩))
  exact Eventually.of_forall fun n => by show (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity

/-- The inverse of the clock, read on a dense sequence. -/
def inv (β : ℝ) (u : ℝ≥0) (f : C(ℝ≥0, ℝ)) : ℝ≥0 := (⨅ k : ℕ, if (u : ℝ) < clk β f (pt' k) then ((pt' k : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal

theorem measurable_inv' (β : ℝ) (u : ℝ≥0) : Measurable (inv β u) :=
  (Measurable.iInf fun k => Measurable.ite (measurableSet_lt measurable_const (measurable_clk β _)) measurable_const measurable_const).ennreal_toNNReal

theorem inv_eq {β : ℝ} {u : ℝ≥0} {f : C(ℝ≥0, ℝ)} {ℓ : ℝ≥0 → ℝ≥0} (h : Lev.GapClock β {t | f t = 0} ℓ) (hc : Continuous ℓ)
    (ht : Tendsto ℓ atTop atTop) : inv β u f = Lev.invR ℓ u := by
  have hne : {t | u < ℓ t}.Nonempty := (ht.eventually_gt_atTop u).exists
  have e : (⨅ k : ℕ, if (u : ℝ) < clk β f (pt' k) then ((pt' k : ℝ≥0) : ℝ≥0∞) else ⊤) = (Lev.invR ℓ u : ℝ≥0) := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (le_iInf fun _ => ?_)
    · obtain ⟨t, ht1, ht2⟩ : ∃ t, u < ℓ t ∧ t < Lev.invR ℓ u + ε :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right (Lev.invR ℓ u) hε)
      have ho : IsOpen ({t | u < ℓ t} ∩ Iio (Lev.invR ℓ u + ε)) := (isOpen_lt continuous_const hc).inter isOpen_Iio
      obtain ⟨_, ⟨h1, h2⟩, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ho ⟨t, ht1, ht2⟩
      refine (iInf_le _ k).trans ?_
      rw [clk_eq h, ite_eq_left (NNReal.coe_lt_coe.2 h1)]
      exact_mod_cast (le_of_lt h2)
    · rw [clk_eq h]
      split_ifs with h1
      · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) (NNReal.coe_lt_coe.1 h1))
      · exact le_top
  rw [inv, e, ENNReal.toNNReal_coe]

/-- The end of the block has the label `u`, and it is a zero. -/
theorem invR_spec {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : Lev.IsClock F ℓ) (u : ℝ≥0) : ℓ (Lev.invR ℓ u) = u ∧ Lev.invR ℓ u ∈ F := by
  have hne : {t | u < ℓ t}.Nonempty := (h.top.eventually_gt_atTop u).exists
  have hgt : ∀ t, Lev.invR ℓ u < t → u < ℓ t := fun t ht => by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht
    exact lt_of_lt_of_le hs (h.mono hst.le)
  have hlt : ∀ t, t < Lev.invR ℓ u → ℓ t ≤ u := fun t ht => not_lt.1 fun h1 =>
    (csInf_le (OrderBot.bddBelow {t | u < ℓ t}) (show t ∈ {t | u < ℓ t} from h1)).not_gt ht
  have h1 : ℓ (Lev.invR ℓ u) ≤ u := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ Lev.invR ℓ u from bot_le) with h0 | h0
    · rw [← h0, h.zero]; exact bot_le
    · have : (𝓝[<] (Lev.invR ℓ u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
      exact le_of_tendsto (x := 𝓝[<] (Lev.invR ℓ u)) ((h.cont.tendsto _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hlt)
  have h2 : u ≤ ℓ (Lev.invR ℓ u) :=
    ge_of_tendsto (x := 𝓝[>] (Lev.invR ℓ u)) ((h.cont.tendsto _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t ht => (hgt t ht).le)
  refine ⟨le_antisymm h1 h2, (h.supp _).2 fun ε hε => ?_⟩
  exact ((h.mono tsub_le_self).trans h1).trans_lt (hgt _ (lt_add_of_pos_right _ hε))

theorem invR_pos {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : Lev.IsClock F ℓ) {u : ℝ≥0} (hu : 0 < u) : 0 < Lev.invR ℓ u := by
  refine lt_of_le_of_ne bot_le fun e => hu.ne ?_
  rw [← (invR_spec h u).1, ← e, h.zero]

/-! ## The chord -/

/-- The driver and the force points are continuous. -/
def Cts (a : Stage) : Prop := Continuous a.W ∧ ∀ s i, Continuous (a.V s i)

theorem measurable_W (t : ℝ≥0) : Measurable fun a : Stage => a.W t := by
  have h : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) := comap_measurable _
  have h1 : Measurable fun a : Drive => (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp (h1.comp (measurable_fst.comp h)))

theorem measurable_V (t : ℝ≥0) : Measurable fun a : Stage => a.V .right 0 t := by
  have h : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) := comap_measurable _
  have h1 : Measurable fun a : Drive => (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := comap_measurable _
  have h2 := measurable_fst.comp (measurable_snd.comp (h1.comp (measurable_fst.comp h)))
  exact (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp ((measurable_pi_apply Side.right).comp h2))

theorem measurableSet_cts : MeasurableSet {a : Stage | Cts a} := by
  have h : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) := comap_measurable _
  have h1 : Measurable fun a : Drive => (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := comap_measurable _
  have h2 := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (h1.comp (measurable_fst.comp h))))
  have := h2 (measurableSet_singleton true)
  convert this using 1
  ext a; simp [Cts]

/-- The gap of the chord as a continuous function. -/
def gapOf (a : Stage) : C(ℝ≥0, ℝ) := if h : Cts a then ⟨fun t => a.V .right 0 t - a.W t, (h.2 _ _).sub h.1⟩ else 0

theorem gapOf_apply {a : Stage} (h : Cts a) (t : ℝ≥0) : gapOf a t = a.V .right 0 t - a.W t := by rw [gapOf, dite_eq_left h]; rfl

theorem zeros_gapOf {a : Stage} (h : Cts a) : {t | gapOf a t = 0} = zeros a := by
  ext t; simp only [mem_ofPred_eq, gapOf_apply h, sub_eq_zero]; rfl

theorem measurable_gapOf : Measurable gapOf := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun a => gapOf a t) = fun a => if Cts a then a.V .right 0 t - a.W t else 0 := by
    funext a
    by_cases h : Cts a
    · rw [gapOf_apply h, ite_eq_left h]
    · rw [ite_eq_right h, gapOf, dite_eq_right h]; rfl
  rw [e]
  exact Measurable.ite measurableSet_cts ((measurable_V t).sub (measurable_W t)) measurable_const

/-- **The end of the block.** -/
def endT (β : ℝ) (u : ℝ≥0) (a : Stage) : ℝ≥0 := if Cts a then inv β u (gapOf a) else 0

theorem measurable_endT (β : ℝ) (u : ℝ≥0) : Measurable (endT β u) :=
  Measurable.ite measurableSet_cts ((measurable_inv' β u).comp measurable_gapOf) measurable_const

theorem endT_eq {β : ℝ} {u : ℝ≥0} {a : Stage} {ℓ : ℝ≥0 → ℝ≥0} (ha : Cts a) (h : Lev.IsClock (zeros a) ℓ) (hg : Lev.GapClock β (zeros a) ℓ) :
    endT β u a = Lev.invR ℓ u := by
  rw [endT, ite_eq_left ha]
  exact inv_eq (by rw [zeros_gapOf ha]; exact hg) h.cont h.top

end MoT.S08I
