import IGBlueprint.Lib.N76_5Steps
import IGBlueprint.Lib.N76_5SeamProb
import IGBlueprint.Lib.N76_5SeamMatch
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N76_5Totals
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_2Mark

/-! Step (7) of Lemma 76.5: the normalized cone seam, conditioned on a small bead next to the mark,
converges to the mixture of the diagonal welds. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Seam

open IGBlueprint IGBlueprint.N765

/-! ### A code of the prefix configuration -/

abbrev BeadPt := ℝ × Fld quantumStrip

def codeSet (o : Option ℚ) : Set BeadPt :=
  o.elim univ fun q => embeddingReal BeadPt ⁻¹' Iic (q:ℝ)

theorem measurableSet_codeSet (o : Option ℚ) : MeasurableSet (codeSet o) := by
  cases o with
  | none => exact MeasurableSet.univ
  | some q => exact (measurableEmbedding_embeddingReal BeadPt).measurable measurableSet_Iic

/-- The masses of the configuration on countably many sets. -/
def code (γ : ℝ) (ν : Measure BeadPt) : ℕ × Option ℚ → ℝ≥0∞ :=
  fun i => ν (piece γ i.1 ∩ codeSet i.2)

theorem measurable_code (γ : ℝ) : Measurable (code γ) :=
  measurable_pi_iff.2 fun i => Measure.measurable_coe
    ((measurableSet_piece γ i.1).inter (measurableSet_codeSet i.2))

theorem piece_mono (γ : ℝ) : Monotone (piece γ) := by
  intro m n h p hp
  have hinv : (n + 1 : ℝ≥0∞)⁻¹ ≤ (m + 1 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right h 1)
  exact ⟨hp.1, hp.2.imp (lt_of_le_of_lt hinv) (lt_of_le_of_lt hinv)⟩

theorem eq_of_code {γ : ℝ} {ν ν' : Measure BeadPt} (h : code γ ν' = code γ ν)
    (hfin : ∀ m, ν (piece γ m) ≠ ⊤) (hν : ν (⋃ m, piece γ m)ᶜ = 0)
    (hν' : ν' (⋃ m, piece γ m)ᶜ = 0) : ν' = ν := by
  set e := embeddingReal BeadPt with he
  have hem : MeasurableEmbedding e := measurableEmbedding_embeddingReal BeadPt
  have hr : ∀ m, ν'.restrict (piece γ m) = ν.restrict (piece γ m) := by
    intro m
    have h0 : ν' (piece γ m) = ν (piece γ m) := by
      have := congrFun h (m, none)
      simpa only [code, codeSet, Option.elim_none, inter_univ] using this
    haveI : IsFiniteMeasure (ν.restrict (piece γ m)) :=
      isFiniteMeasure_restrict.2 (hfin m)
    haveI : IsFiniteMeasure (ν'.restrict (piece γ m)) :=
      isFiniteMeasure_restrict.2 (h0 ▸ hfin m)
    have hmap : (ν'.restrict (piece γ m)).map e = (ν.restrict (piece γ m)).map e := by
      refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans
        Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ ?_
      · intro S hS
        obtain ⟨q, hq⟩ := mem_iUnion.1 hS
        rw [mem_singleton_iff] at hq
        subst hq
        rw [Measure.map_apply hem.measurable measurableSet_Iic,
          Measure.map_apply hem.measurable measurableSet_Iic,
          Measure.restrict_apply (hem.measurable measurableSet_Iic),
          Measure.restrict_apply (hem.measurable measurableSet_Iic), inter_comm]
        exact congrFun h (m, some q)
      · rw [Measure.map_apply hem.measurable .univ, Measure.map_apply hem.measurable .univ,
          preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ, h0]
    have := congrArg (Measure.comap e) hmap
    rwa [hem.comap_map, hem.comap_map] at this
  have key : ∀ μ : Measure BeadPt, μ (⋃ m, piece γ m)ᶜ = 0 → ∀ S, MeasurableSet S →
      μ S = ⨆ m, μ.restrict (piece γ m) S := by
    intro μ hμ S hS
    have h1 : μ S = μ (⋃ m, S ∩ piece γ m) := by
      rw [← inter_iUnion]
      exact (measure_inter_conull hμ).symm
    have hmono : Monotone fun m => S ∩ piece γ m := fun a b hab =>
      inter_subset_inter_right _ (piece_mono γ hab)
    rw [h1, hmono.measure_iUnion]
    exact iSup_congr fun m => (Measure.restrict_apply hS).symm
  ext S hS
  rw [key ν' hν' S hS, key ν hν S hS]
  exact iSup_congr fun m => by rw [hr m]

theorem lintegral_bridge (t : ℝ) (D : BeadSequence) {g : BeadPt → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂(bridgeConfiguration t D) =
      ∑' n, if (D n).1 ∈ Ioo 0 t then g ((D n).1, (D n).2.field) else 0 := by
  rw [bridgeConfiguration, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  split_ifs
  · exact lintegral_dirac' _ hg
  · exact lintegral_zero_measure _

theorem bridge_piece_ne_top (γ t : ℝ) (D : BeadSequence)
    (hL : sideMass γ D .left (Ioo 0 t) ≠ ⊤) (hR : sideMass γ D .right (Ioo 0 t) ≠ ⊤) (m : ℕ) :
    bridgeConfiguration t D (piece γ m) ≠ ⊤ := by
  set g : BeadPt → ℝ≥0∞ := fun p => (m+1) * (beadLen γ .left p.2 + beadLen γ .right p.2) with hg
  have hgm : Measurable g := (((measurable_beadLen γ .left).comp measurable_snd).add
    ((measurable_beadLen γ .right).comp measurable_snd)).const_mul _
  have hle : bridgeConfiguration t D (piece γ m) ≤ ∫⁻ p, g p ∂(bridgeConfiguration t D) := by
    rw [← lintegral_indicator_one (measurableSet_piece γ m)]
    refine lintegral_mono fun p => ?_
    refine indicator_le (fun p hp => ?_) p
    have h0 : (m + 1 : ℝ≥0∞) ≠ 0 := by simp
    have htop : (m + 1 : ℝ≥0∞) ≠ ⊤ := by simp
    have h1 : (m + 1 : ℝ≥0∞)⁻¹ ≤ beadLen γ .left p.2 + beadLen γ .right p.2 := by
      rcases hp.2 with h | h
      · exact h.le.trans le_self_add
      · exact h.le.trans le_add_self
    calc (1 : ℝ≥0∞) = ((m:ℝ≥0∞)+1) * ((m:ℝ≥0∞)+1)⁻¹ := (ENNReal.mul_inv_cancel h0 htop).symm
      _ ≤ g p := mul_le_mul_right h1 _
  refine ne_top_of_le_ne_top ?_ hle
  rw [lintegral_bridge t D hgm]
  have e : (∑' n, if (D n).1 ∈ Ioo 0 t then g ((D n).1, (D n).2.field) else 0) =
      (m+1) * (sideMass γ D .left (Ioo 0 t) + sideMass γ D .right (Ioo 0 t)) := by
    unfold sideMass
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    split_ifs
    · rfl
    · simp
  rw [e]
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hL, hR⟩)

theorem bridge_compl_piece (γ t : ℝ) (ht : t ≤ 2) (D : BeadSequence)
    (hpos : ∀ n, (D n).1 ∈ Ioo 0 t → beadLen γ .left (D n).2.field ≠ 0) :
    bridgeConfiguration t D (⋃ m, piece γ m)ᶜ = 0 := by
  have hm : MeasurableSet (⋃ m, piece γ m)ᶜ :=
    (MeasurableSet.iUnion fun m => measurableSet_piece γ m).compl
  rw [← lintegral_indicator_one hm, lintegral_bridge t D (measurable_one.indicator hm)]
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  split_ifs with h
  swap
  · rfl
  refine indicator_of_notMem (fun hc => (mem_compl_iff _ _).1 hc ?_) _
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (hpos n h)
  have hm' : (m + 1 : ℝ≥0∞)⁻¹ < beadLen γ .left (D n).2.field :=
    lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hm
  exact mem_iUnion.2 ⟨m, ⟨h.1.le, h.2.le.trans ht⟩, Or.inl hm'⟩

/-! ### Every bead has a shore of positive length -/

theorem len_ne_zero_of_clock {e : QuantumBead} {A : Curve} (h : BeadChart e A) {γ : ℝ}
    {c : ℝ → ℝ} {S : Set ℝ} (hc : StrictMonoOn c S) (hS : Ioo (0:ℝ) 1 ⊆ S) (base : ℝ≥0∞)
    (hval : ∀ y, c (e.bank .left y) = (base + e.length γ .left (upTo .left y)).toReal) :
    e.length γ .left univ ≠ 0 := by
  intro h0
  have hz : ∀ y, e.length γ .left (upTo .left y) = 0 := fun y =>
    measure_mono_null (subset_univ _) h0
  have hne : e.bank .left 0 ≠ e.bank .left 1 := by
    intro heq
    have h1 := (h.bank_le .left 1 0).1 heq.le
    exact absurd (mem_Ici.1 h1) (not_le.2 zero_lt_one)
  have := hc.injOn (hS (h.bank_mem .left 0)) (hS (h.bank_mem .left 1))
    (by rw [hval, hval, hz, hz])
  exact hne this

theorem diag_len_ne_zero {γ T ℓ : ℝ} {D : BeadSequence} {E : ℕ → QuantumBead} {A : Curve}
    (hweld : weldsWith γ ℓ D T A E)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}) {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) :
    beadLen γ .left (D n).2.field ≠ 0 := by
  obtain ⟨hbeads, hord, _, huniv, _, hcmono, _⟩ := hweld
  set P : ℕ → Prop := fun n => (D n).1 ∈ Ioo 0 T with hP
  have hch : ∀ n, P n → BeadChart (E n) A := fun n hn => beadChart (hbeads n hn).2
  have hlen : ∀ n, P n → (E n).length γ .left = (D n).2.length γ .left := by
    intro n hn
    unfold QuantumBead.length QuantumBead.shoreField
    rw [(hbeads n hn).1]
  have hbs : bridgeShore γ D E T .left = shoreSum γ E P .left := by
    unfold bridgeShore
    rw [shoreSum]
  rw [hbs] at hcmono
  have h := len_ne_zero_of_clock (hch n hn) (γ := γ) hcmono Ioo_subset_Icc_self
    (sideMass γ D .left (Ioo 0 (D n).1)) (fun y => by
      have h := shoreSum_bank γ D E P .left A 0 hch hlen hinj
        (fun a b ha hb h y z => hord.2 a b ha hb h .left y z) hn
        (fun a => ⟨fun h => ⟨⟨h.1, h.2.trans hn.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩) y
      rw [← hlen n hn] at h
      exact congrArg ENNReal.toReal h)
  rw [hlen n hn] at h
  exact h

theorem cone_len_ne_zero {γ : ℝ} {D : BeadSequence} {A : Curve} (hW : weldedSeam γ D A)
    (hgeo : ∀ n, ((D n).2).geometry A)
    (htimes : Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1) (n : ℕ) :
    beadLen γ .left (D n).2.field ≠ 0 := by
  have hch : ∀ n, BeadChart (D n).2 A := fun n => beadChart (hgeo n)
  set ν : Measure ℝ := shoreSum γ (fun n => (D n).2) (fun _ => True) .left with hν
  have hνa : alongShore γ (fun n => (D n).2) .left = ν := by
    rw [hν]
    unfold alongShore shoreSum
    congr 1
  have hc : StrictMonoOn (fun t => (ν (Icc 0 t)).toReal) (Ico 0 1) := by
    rw [← hνa]
    exact (hW.1 .left).2.1
  exact len_ne_zero_of_clock (hch n) (γ := γ) hc Ioo_subset_Ico_self
    (sideMass γ D .left (Ioo 0 (D n).1)) (fun y => by
      refine congrArg ENNReal.toReal ?_
      refine shoreSum_bank γ D (fun m => (D m).2) (fun _ => True) .left A 0
        (fun m _ => hch m) (fun m _ => rfl) htimes.1.injOn
        (fun a b _ _ h y z => hW.2.2.1.2 a b (htimes.2 a) (htimes.2 b) h .left y z)
        (i := n) trivial (fun a => ?_) y
      exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨htimes.2 a, h.2⟩⟩)

/-! ### The shore clock of a cone and the mark are measurable -/

/-- What makes the formula for the shore clock valid. -/
structure GoodBanks (γ : ℝ) (D : BeadSequence) (A : Curve) : Prop where
  weld : weldedSeam γ D A
  geo : ∀ n, ((D n).2).geometry A

theorem measurable_len (γ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (n : ℕ) :
    Measurable fun D : BeadSequence => (D n).2.length γ .left S := by
  have hf : Measurable fun D : BeadSequence => (D n).2.field := (measurable_beadPoint n).snd
  exact (Measure.measurable_coe hS).comp ((Lib.N76_1Readings.measurable_stripLengthLimit γ).comp
    (((Lib.N76_1Readings.quantumReadingsMeasurable γ).2.2.1 .left).comp hf))

theorem measurable_bank (n : ℕ) (y : ℝ) :
    Measurable fun D : BeadSequence => (D n).2.bank .left y := by
  have h1 : Measurable fun b : QuantumBead => (b.strip, b.field, b.bank) :=
    comap_measurable _
  have h2 : Measurable fun D : BeadSequence => (D n).2.bank :=
    (h1.comp (measurable_pi_apply n).snd).snd.snd
  exact (measurable_pi_apply y).comp ((measurable_pi_apply Side.left).comp h2)

/-- The mass of the bank points at most `t` of one bead, written with countably many points. -/
def lenBelow (γ t : ℝ) (n : ℕ) (D : BeadSequence) : ℝ≥0∞ :=
  if ∃ q : ℚ, t < (D n).2.bank .left q then
    ⨅ q : ℚ, (if t < (D n).2.bank .left q then (D n).2.length γ .left (Ioi (q:ℝ)) else ⊤)
  else (D n).2.length γ .left univ

theorem measurable_lenBelow (γ t : ℝ) (n : ℕ) : Measurable (lenBelow γ t n) := by
  have hb : ∀ q : ℚ, MeasurableSet {D : BeadSequence | t < (D n).2.bank .left q} := fun q =>
    measurableSet_lt measurable_const (measurable_bank n q)
  refine Measurable.ite ?_ ?_ (measurable_len γ .univ n)
  · rw [setOf_exists]
    exact MeasurableSet.iUnion hb
  · exact Measurable.iInf fun q => Measurable.ite (hb q) (measurable_len γ measurableSet_Ioi n)
      measurable_const

def clockSum (γ t : ℝ) (D : BeadSequence) : ℝ := (∑' n, lenBelow γ t n D).toReal

theorem measurable_clockSum (γ t : ℝ) : Measurable (clockSum γ t) :=
  (Measurable.ennreal_tsum (measurable_lenBelow γ t)).ennreal_toReal

theorem clockSum_eq {γ : ℝ} {D : BeadSequence} {A : Curve} (h : GoodBanks γ D A)
    (htimes : Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1) (t : ℝ) :
    clockSum γ t D = shoreClock γ D .left t := by
  have hch : ∀ n, BeadChart (D n).2 A := fun n => beadChart (h.geo n)
  unfold clockSum shoreClock alongShore
  rw [Measure.sum_apply _ measurableSet_Icc]
  refine congrArg ENNReal.toReal (tsum_congr fun n => ?_)
  rw [Measure.map_apply ((hch n).bank_cont .left).measurable measurableSet_Icc]
  have hS : (D n).2.bank .left ⁻¹' Icc 0 t = {y | (D n).2.bank .left y ≤ t} := by
    ext y
    exact ⟨fun h => h.2, fun h => ⟨((hch n).bank_mem .left y).1.le, h⟩⟩
  rw [hS]
  have hanti : ∀ y y', (D n).2.bank .left y' ≤ (D n).2.bank .left y ↔ y ≤ y' :=
    fun y y' => (hch n).bank_le .left y y'
  -- finiteness of the far parts
  have hfin : ∀ y, (D n).2.length γ .left (Ioi y) ≠ ⊤ := by
    intro y
    have hlt := (h.weld.1 .left).2.2.2.1 _ (Ioo_subset_Ico_self ((hch n).bank_mem .left y))
    rw [alongShore, Measure.sum_apply _ measurableSet_Icc] at hlt
    refine ne_top_of_le_ne_top hlt.ne (le_trans ?_ (ENNReal.le_tsum n))
    rw [Measure.map_apply ((hch n).bank_cont .left).measurable measurableSet_Icc]
    exact measure_mono fun z hz =>
      ⟨((hch n).bank_mem .left z).1.le, (hanti y z).2 (le_of_lt hz)⟩
  unfold lenBelow
  split_ifs with hex
  swap
  · have : {y | (D n).2.bank .left y ≤ t} = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨q, hq⟩ := exists_rat_lt y
      have h1 := (hanti q y).2 hq.le
      exact h1.trans (not_lt.1 fun hc => hex ⟨q, hc⟩)
    rw [this]
  obtain ⟨q0, hq0⟩ := hex
  have hinf : (⨅ q : ℚ, (if t < (D n).2.bank .left q then (D n).2.length γ .left (Ioi (q:ℝ))
      else ⊤)) = ⨅ q : {q : ℚ // t < (D n).2.bank .left q},
        (D n).2.length γ .left (Ioi (q.1:ℝ)) := by
    exact (iInf_subtype.trans (iInf_congr fun q : ℚ =>
      (iInf_eq_if (p := t < (D n).2.bank .left q)
        ((D n).2.length γ .left (Ioi (q:ℝ))) :))).symm
  have hset : {y | (D n).2.bank .left y ≤ t} =
      ⋂ q : {q : ℚ // t < (D n).2.bank .left q}, Ioi (q.1:ℝ) := by
    ext y
    simp only [mem_setOf_eq, mem_iInter, mem_Ioi, Subtype.forall]
    constructor
    · intro hy q hq
      by_contra hc
      exact absurd (lt_of_lt_of_le hq ((hanti y q).2 (not_lt.1 hc))) (not_lt.2 hy)
    · intro hy
      by_contra hc
      rw [not_le] at hc
      have hopen : IsOpen {z | t < (D n).2.bank .left z} :=
        isOpen_lt continuous_const ((hch n).bank_cont .left)
      obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hopen y hc
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < y + d by linarith)
      have hqm : t < (D n).2.bank .left q := by
        refine hball ?_
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith, hq2⟩
      exact absurd (hy q hqm) (not_lt.2 hq1.le)
  rw [hinf, hset]
  haveI : Nonempty {q : ℚ // t < (D n).2.bank .left q} := ⟨⟨q0, hq0⟩⟩
  refine (Antitone.measure_iInter ?_ (fun _ => measurableSet_Ioi.nullMeasurableSet)
    ⟨⟨q0, hq0⟩, hfin _⟩).symm
  intro a b hab
  exact Ioi_subset_Ioi (Rat.cast_le.2 hab)

/-- The mark, as an infimum over rational times. -/
def markSum (γ ℓ : ℝ) (D : BeadSequence) : ℝ :=
  (⨅ q : ℚ, if (q:ℝ) ∈ Ico (0:ℝ) 1 ∧ ℓ ≤ clockSum γ q D then ENNReal.ofReal q else ⊤).toReal

theorem measurable_markSum (γ : ℝ) {α : Type*} [MeasurableSpace α] {d : α → BeadSequence}
    {l : α → ℝ} (hd : Measurable d) (hl : Measurable l) :
    Measurable fun a => markSum γ (l a) (d a) := by
  refine (Measurable.iInf fun q => Measurable.ite ?_ measurable_const
    measurable_const).ennreal_toReal
  exact (MeasurableSet.const _).inter
    (measurableSet_le hl ((measurable_clockSum γ q).comp hd))

theorem markSum_eq {γ ℓ : ℝ} (hℓ : 0 < ℓ) {D : BeadSequence} {A : Curve} (h : GoodBanks γ D A)
    (htimes : Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1) :
    markSum γ ℓ D = markClock γ D ℓ := by
  set c : ℝ → ℝ := shoreClock γ D .left with hc
  have hcc : ContinuousOn c (Ico 0 1) := (h.weld.1 .left).1
  have hcm : StrictMonoOn c (Ico 0 1) := (h.weld.1 .left).2.1
  have hc0 : c 0 = 0 := (h.weld.1 .left).2.2.1
  obtain ⟨t1, ht1, ht1v⟩ : ∃ t1 ∈ Ioo (0:ℝ) 1, ℓ < c t1 :=
    (Filter.Eventually.and (show ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 from
      Ioo_mem_nhdsLT zero_lt_one) ((h.weld.1 .left).2.2.2.2.eventually_gt_atTop ℓ)).exists
  have hsub : Icc 0 t1 ⊆ Ico (0:ℝ) 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht1.2⟩
  obtain ⟨u, hu, huc⟩ := intermediate_value_Icc ht1.1.le (hcc.mono hsub)
    (show ℓ ∈ Icc (c 0) (c t1) by rw [hc0]; exact ⟨hℓ.le, ht1v.le⟩)
  have huI : u ∈ Ico (0:ℝ) 1 := hsub hu
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne huI.1 fun h => ?_
    rw [← h, hc0] at huc
    exact hℓ.ne huc
  have hmark : markClock γ D ℓ = u := by
    refine IsLeast.csInf_eq ⟨⟨⟨huI.1, huI.2.le⟩, huc.ge⟩, fun t ht => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have htI : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.1, hlt.trans huI.2⟩
    have h1 := hcm htI huI hlt
    rw [huc] at h1
    exact absurd ht.2 (not_le.2 h1)
  have hinf : (⨅ q : ℚ, if (q:ℝ) ∈ Ico (0:ℝ) 1 ∧ ℓ ≤ clockSum γ q D then ENNReal.ofReal q
      else ⊤) = ENNReal.ofReal u := by
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
      have hm : ENNReal.ofReal u < min a (ENNReal.ofReal 1) :=
        lt_min ha ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 huI.2)
      obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hm
      have hur : u < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).1 hr1
      have hr3 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).1
        (hr2.trans_le (min_le_right _ _))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hur
      have hqI : (q:ℝ) ∈ Ico (0:ℝ) 1 := ⟨(hu0.trans hq1).le, hq2.trans hr3⟩
      refine iInf_le_of_le q ?_
      have hle : ℓ ≤ clockSum γ q D := by
        rw [clockSum_eq h htimes, ← huc]
        exact hcm.monotoneOn huI hqI hq1.le
      rw [ite_eq_left (And.intro hqI hle)]
      exact (ENNReal.ofReal_le_ofReal hq2.le).trans (hr2.le.trans (min_le_left _ _))
    · refine le_iInf fun q => ?_
      split_ifs with hq
      swap
      · exact le_top
      refine ENNReal.ofReal_le_ofReal ?_
      rw [clockSum_eq h htimes, ← huc] at hq
      exact (hcm.le_iff_le huI hq.1).1 hq.2
  rw [markSum, hinf, hmark, ENNReal.toReal_ofReal hu0.le]

/-! ### Scaling a curve is measurable -/

section Scale

open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem continuous_scale :
    Continuous fun x : {c : ℂ // c ≠ 0} × Sph => atInfinity (fun z => z / (x.1:ℂ)) x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨c0, w0⟩
  induction w0 using OnePoint.rec with
  | coe z0 =>
    have e : IsOpenEmbedding (Prod.map (id : {c : ℂ // c ≠ 0} → _) (fun z : ℂ => (z : Sph))) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (e.continuousAt_iff (x := (c0, z0))).1 ?_
    have h : ContinuousAt (fun x : {c : ℂ // c ≠ 0} × ℂ => ((x.2 / (x.1:ℂ) : ℂ) : Sph)) (c0, z0) :=
      OnePoint.continuous_coe.continuousAt.comp
        (continuous_snd.continuousAt.div
          (continuous_subtype_val.comp continuous_fst).continuousAt c0.2)
    exact h
  | infty =>
    show Tendsto _ (𝓝 (c0, (OnePoint.infty : Sph))) (𝓝 (OnePoint.infty : Sph))
    refine (OnePoint.hasBasis_nhds_infty.tendsto_right_iff).2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.2.isBounded.subset_closedBall (0:ℂ)
    set M : ℝ := max R 0 * (‖(c0:ℂ)‖ + 1) with hM
    have h1 : ∀ᶠ c : {c : ℂ // c ≠ 0} in 𝓝 c0, ‖(c:ℂ)‖ < ‖(c0:ℂ)‖ + 1 :=
      (continuous_norm.comp continuous_subtype_val).continuousAt.eventually_lt_const
        (lt_add_one _)
    have h2 : ∀ᶠ w : Sph in 𝓝 OnePoint.infty,
        w ∈ ((↑) : ℂ → Sph) '' (closedBall 0 M)ᶜ ∪ {OnePoint.infty} :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem (i := closedBall (0:ℂ) M)
        ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    rw [nhds_prod_eq]
    filter_upwards [h1.prod_mk h2] with x hx
    rcases hx.2 with ⟨z, hz, hzx⟩ | h
    swap
    · refine Or.inr ?_
      rw [mem_singleton_iff] at h ⊢
      rw [h]
      rfl
    refine Or.inl ⟨z / (x.1:ℂ), fun hc => ?_, by rw [← hzx]; rfl⟩
    have h3 := mem_closedBall_zero_iff.1 (hR hc)
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 x.1.2)] at h3
    refine absurd hz (not_lt.2 (h3.trans ?_))
    exact mul_le_mul (le_max_left _ _) hx.1.le (norm_nonneg _) (le_max_right _ _)

/-- Scaling by a fixed nonzero number, as a continuous map of the sphere. -/
def scaleMap : C({c : ℂ // c ≠ 0}, C(Sph, Sph)) :=
  ContinuousMap.curry ⟨_, continuous_scale⟩

theorem measurable_scale_zero :
    Measurable fun A : Curve => A.map (atInfinity fun z => z / (0:ℂ)) := by
  set h0 : Sph → Sph := atInfinity fun z => z / (0:ℂ) with hh0
  have h0coe : ∀ z : ℂ, h0 (z : Sph) = pt 0 := fun z => by
    show ((z / (0:ℂ) : ℂ) : Sph) = pt 0
    rw [div_zero]
    rfl
  have h0inf : h0 OnePoint.infty = OnePoint.infty := rfl
  have hne : pt 0 ≠ (OnePoint.infty : Sph) := OnePoint.coe_ne_infty _
  have hS1 : MeasurableSet {A : Curve | ∀ u, A.rep u ≠ OnePoint.infty} := by
    have : IsOpen {p : RawCurve | ∀ u, p u ≠ OnePoint.infty} := by
      have h := ContinuousMap.isOpen_setOf_mapsTo (X := unitInterval) (Y := Sph) isCompact_univ
        (OnePoint.isClosed_infty (X := ℂ)).isOpen_compl
      simpa [MapsTo] using h
    exact measurable_rep this.measurableSet
  have hS2 : MeasurableSet {A : Curve | ∀ u, A.rep u = OnePoint.infty} := by
    have : IsClosed {p : RawCurve | ∀ u, p u = OnePoint.infty} := by
      rw [setOf_forall]
      exact isClosed_iInter fun u => isClosed_eq (continuous_eval_const u) continuous_const
    exact measurable_rep this.measurableSet
  have key : (fun A : Curve => A.map h0) = fun A =>
      if (∀ u, A.rep u ≠ OnePoint.infty) then Curve.ofFun (fun _ => pt 0)
      else if (∀ u, A.rep u = OnePoint.infty) then Curve.ofFun (fun _ => OnePoint.infty)
      else Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False) := by
    funext A
    have hr : ∀ u : unitInterval, A.run u = A.rep u := N1_2.run_eq_rep A
    unfold Curve.map
    split_ifs with h1 h2
    · have e : ∀ u : unitInterval, (ContinuousMap.const unitInterval (pt 0)) u =
          (h0 ∘ A.run) u := by
        intro u
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (h1 u)
        show pt 0 = h0 (A.run u)
        rw [hr, ← hz, h0coe]
      rw [N17_2Chart.ofFun_eq e, N17_2Chart.ofFun_eq (F := fun _ => pt 0)
        (p := ContinuousMap.const unitInterval (pt 0)) fun _ => rfl]
    · have e : ∀ u : unitInterval, (ContinuousMap.const unitInterval (OnePoint.infty : Sph)) u =
          (h0 ∘ A.run) u := by
        intro u
        show (OnePoint.infty : Sph) = h0 (A.run u)
        rw [hr, h2 u, h0inf]
      rw [N17_2Chart.ofFun_eq e, N17_2Chart.ofFun_eq (F := fun _ => OnePoint.infty)
        (p := ContinuousMap.const unitInterval (OnePoint.infty : Sph)) fun _ => rfl]
    · unfold Curve.ofFun
      refine congrArg Curve.ofRaw (congrArg Classical.epsilon ?_)
      funext p
      refine propext ⟨fun hp => ?_, fun h => h.elim⟩
      push Not at h1 h2
      obtain ⟨u1, hu1⟩ := h1
      obtain ⟨u2, hu2⟩ := h2
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hu2
      have hp1 : p u1 = OnePoint.infty := by
        rw [hp u1, Function.comp, hr, hu1, h0inf]
      have hp2 : p u2 = pt 0 := by rw [hp u2, Function.comp, hr, ← hz, h0coe]
      have hcl : IsClopen (p ⁻¹' {pt 0}) := by
        have e : p ⁻¹' {pt 0} = (p ⁻¹' {OnePoint.infty})ᶜ := by
          ext u
          simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
          refine ⟨fun h => h ▸ hne, fun h => ?_⟩
          rw [hp u, Function.comp] at h ⊢
          rcases eq_or_ne (A.run u) OnePoint.infty with h3 | h3
          · exact absurd (by rw [h3, h0inf]) h
          · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h3
            rw [← hz, h0coe]
        refine ⟨isClosed_singleton.preimage p.continuous, ?_⟩
        rw [e]
        exact (isClosed_singleton.preimage p.continuous).isOpen_compl
      rcases isClopen_iff.1 hcl with h | h
      · exact (show u2 ∈ (∅ : Set unitInterval) from h ▸ hp2).elim
      · have : u1 ∈ p ⁻¹' {pt 0} := h ▸ mem_univ _
        exact hne (this.symm.trans hp1)
  rw [key]
  exact Measurable.ite hS1 measurable_const (Measurable.ite hS2 measurable_const measurable_const)

theorem measurable_scale :
    Measurable fun x : Curve × ℂ => x.1.map (atInfinity fun z => z / x.2) := by
  have hs : MeasurableSet {x : Curve × ℂ | x.2 = 0} := measurable_snd (measurableSet_singleton 0)
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have e : ({x : Curve × ℂ | x.2 = 0}.domRestrict fun x => x.1.map (atInfinity fun z => z / x.2)) =
        fun x => x.1.1.map (atInfinity fun z => z / (0:ℂ)) := by
      funext x
      have h : x.1.2 = 0 := x.2
      show x.1.1.map (atInfinity fun z => z / x.1.2) = _
      rw [h]
    rw [e]
    exact measurable_scale_zero.comp (measurable_fst.comp measurable_subtype_coe)
  · set T := ({x : Curve × ℂ | x.2 = 0}ᶜ : Set _) with hT
    set g : T → RawCurve := fun x => (scaleMap ⟨x.1.2, x.2⟩).comp x.1.1.rep with hg
    have e : (T.domRestrict fun x => x.1.map (atInfinity fun z => z / x.2)) =
        fun x => Curve.ofRaw (g x) := by
      funext x
      exact N17_2Chart.ofFun_eq fun u => by
        show atInfinity (fun z => z / x.1.2) (x.1.1.rep u) =
          atInfinity (fun z => z / x.1.2) (x.1.1.run u)
        rw [N1_2.run_eq_rep]
    rw [e]
    refine continuous_ofRaw.measurable.comp ?_
    have h1 : Measurable fun x : T => scaleMap ⟨x.1.2, x.2⟩ :=
      scaleMap.continuous.measurable.comp
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
    have h2 : Measurable fun x : T => x.1.1.rep :=
      measurable_rep.comp (measurable_fst.comp measurable_subtype_coe)
    have h3 : Continuous fun p : C(Sph, Sph) × RawCurve => p.1.comp p.2 :=
      ContinuousMap.continuous_comp'.comp continuous_swap
    exact h3.measurable.comp (h1.prodMk h2)

end Scale

/-! ### Pieces of the theorem -/

theorem measurable_eval_raw {α : Type*} [MeasurableSpace α] {p : α → RawCurve}
    {t : α → unitInterval} (hp : Measurable p) (ht : Measurable t) :
    Measurable fun a => p a (t a) := by
  letI := IGBlueprint.Lib.CurveBorel.sphMetric
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := ⟨rfl⟩
  have h : Continuous fun x : RawCurve × unitInterval => x.1 x.2 := continuous_eval
  exact h.measurable.comp (hp.prodMk ht)

local instance planeFieldStandard : StandardBorelSpace PlaneField :=
  LQGMetric.standardBorelSpace_distOn ⊤

theorem measurable_value_sph : Measurable value := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have e : value = Function.extend ((↑) : ℂ → Sph) id (fun _ => 0) := by
    funext p
    induction p using OnePoint.rec with
    | infty =>
      rw [Function.extend_apply' _ _ _ (fun ⟨z, hz⟩ => OnePoint.coe_ne_infty z hz)]
      rfl
    | coe z =>
      rw [show (z : Sph) = ((↑) : ℂ → Sph) z from rfl, OnePoint.coe_injective.extend_apply]
      rfl
  rw [e]
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding.measurable_extend
    measurable_id measurable_const

theorem measurable_bridge (t : ℝ) : Measurable (bridgeConfiguration t) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : (fun D => bridgeConfiguration t D S) = fun D : BeadSequence =>
      ∑' n, if (D n).1 ∈ Ioo 0 t then
        S.indicator (1 : BeadPt → ℝ≥0∞) ((D n).1, (D n).2.field) else 0 := by
    funext D
    rw [← lintegral_indicator_one hS]
    exact lintegral_bridge t D (measurable_one.indicator hS)
  rw [e]
  refine Measurable.ennreal_tsum fun n => ?_
  have hp : Measurable fun D : BeadSequence => beadPoint D n := measurable_beadPoint n
  exact Measurable.ite ((measurableSet_lt measurable_const hp.fst).inter
    (measurableSet_lt hp.fst measurable_const))
    ((measurable_one.indicator hS).comp hp) measurable_const

theorem mixing_prob {γ : ℝ} {P : Measure BeadSequence} {q : ℝ → ℝ × ℝ → ℝ}
    (hq : hasBeadDensities γ P q) :
    IsProbabilityMeasure (mixing q) ∧ ∀ᵐ p ∂mixing q, p ∈ square := by
  have hsq : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  have hcp : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hvol : volume square = 1 := by
    rw [square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  set w : ℝ × ℝ → ℝ := fun u => q u.1 (u.2, u.2) with hw
  have hwc : ContinuousOn w square := by
    have h1 : ContinuousOn (fun u : ℝ × ℝ => (u.1, (u.2, u.2))) square :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)).continuousOn
    exact hq.1.comp h1 fun u hu =>
      ⟨show (0:ℝ) < u.1 from lt_of_lt_of_le one_pos hu.1.1, mem_univ _⟩
  have hwpos : ∀ u ∈ square, 0 < w u := fun u hu =>
    hq.2.2.2 u.1 u.2 u.2 (lt_of_lt_of_le one_pos hu.1.1) (lt_of_lt_of_le one_pos hu.2.1)
      (lt_of_lt_of_le one_pos hu.2.1)
  obtain ⟨c, hc0, hc⟩ := hcp.exists_forall_le' (a := 0) hwc hwpos
  obtain ⟨C, hC⟩ := hcp.exists_bound_of_continuousOn hwc
  set m := weight (volume.restrict square) w with hm
  have huniv : m univ = ∫⁻ u in square, ENNReal.ofReal (w u) := by
    rw [hm, weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlo : ENNReal.ofReal c ≤ m univ := by
    have h1 : ∫⁻ _ in square, ENNReal.ofReal c ≤ ∫⁻ u in square, ENNReal.ofReal (w u) :=
      setLIntegral_mono' hsq fun u hu => ENNReal.ofReal_le_ofReal (hc u hu)
    rwa [setLIntegral_const, hvol, mul_one, ← huniv] at h1
  have hhi : m univ ≤ ENNReal.ofReal C := by
    have h1 : ∫⁻ u in square, ENNReal.ofReal (w u) ≤ ∫⁻ _ in square, ENNReal.ofReal C :=
      setLIntegral_mono' hsq fun u hu => ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (hC u hu))
    rwa [setLIntegral_const, hvol, mul_one, ← huniv] at h1
  have h0 : m univ ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc0) hlo).ne'
  have htop : m univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have e : mixing q = (m univ)⁻¹ • m := rfl
  refine ⟨⟨?_⟩, ?_⟩
  · rw [e, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]
  · have hac : mixing q ≪ volume.restrict square := by
      rw [e]
      exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    exact hac.ae_le (ae_restrict_mem hsq)

section Fd

open IGBlueprint.Lib.CurveBorel

attribute [-instance] curveTopology

theorem fd_facts {f : Curve → ℝ} (hfc : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y, Curve.fd x y < δ → |f x - f y| < ε) :
    Measurable f ∧ ∀ (x : Curve) (a : ℕ → Curve),
      Tendsto (fun j => Curve.fd (a j) x) atTop (𝓝 0) →
      Tendsto (fun j => f (a j)) atTop (𝓝 (f x)) := by
  have hf : Continuous f := by
    refine Metric.continuous_iff.2 fun b ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hfc b ε hε
    refine ⟨δ, hδ, fun a ha => ?_⟩
    rw [dist_comm] at ha
    rw [dist_comm, Real.dist_eq]
    exact h a ha
  exact ⟨hf.measurable, fun x a ha =>
    (hf.tendsto x).comp (tendsto_iff_dist_tendsto_zero.2 ha)⟩

end Fd

/-- A total variation below one half between a zero or probability measure and a probability
measure forces the first to be a probability measure, and bounds all sets. -/
theorem of_tv_lt {Z : Type} [MeasurableSpace Z] {μ ν : Measure Z} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {τ : ℝ} (h : tv μ ν < τ) :
    (∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ τ) ∧ (τ < 1 → μ ≠ 0) := by
  have hb : BddAbove {r | ∃ A, MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal|} := by
    refine ⟨μ.real univ + ν.real univ, ?_⟩
    rintro r ⟨A, -, rfl⟩
    have h1 : μ.real A ≤ μ.real univ := measureReal_mono (subset_univ _)
    have h2 : ν.real A ≤ ν.real univ := measureReal_mono (subset_univ _)
    have h3 : 0 ≤ μ.real A := measureReal_nonneg
    have h4 : 0 ≤ ν.real A := measureReal_nonneg
    show |μ.real A - ν.real A| ≤ _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hA : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ τ := fun A hA =>
    (le_csSup hb ⟨A, hA, rfl⟩).trans h.le
  refine ⟨hA, fun hτ h0 => ?_⟩
  have h1 : |μ.real univ - ν.real univ| ≤ tv μ ν := le_csSup hb ⟨univ, MeasurableSet.univ, rfl⟩
  rw [h0] at h h1
  simp only [measureReal_zero_apply, probReal_univ, zero_sub, abs_neg, abs_one] at h1
  linarith

theorem measurable_scaled {α : Type*} [MeasurableSpace α] {A : α → Curve} {c : α → ℂ}
    (hA : Measurable A) (hc : Measurable c) :
    Measurable fun a => (A a).map (atInfinity fun z => z / c a) := by
  have h := measurable_scale.comp (hA.prodMk hc)
  rw [Function.comp_def] at h
  exact h

/-! ### The theorem -/

set_option maxHeartbeats 800000 in
theorem seamLimit : SeamLimit := by
  intro γ W P D q K hS hloops hIS hpre hL h764 f hfc hfb
  obtain ⟨L, hLm, hLeq⟩ := hL
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨hfm, hft⟩ := fd_facts hfc
  haveI : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  set J := (zipperOrientedLaw γ W).prod P with hJ
  set B := J.map D with hB
  haveI hBp : IsProbabilityMeasure B := hS.hLaw.1
  haveI hJp : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hS.hD).1 hBp
  obtain ⟨hmix, hsq⟩ := mixing_prob hS.hq
  haveI := hmix
  -- the diagonal bridges
  have hK : ∀ p ∈ square, ∃ R A, bridgeBeads γ p.1 p.2 B q R ∧ K p = R.map A ∧
      ∀ᵐ X ∂ R, diagonalWeld γ p.2 X p.1 (A X) := fun p hp => hS.hK p.1 p.2 hp.1 hp.2
  choose! R A hRb hKR hAd using hK
  have hAm : ∀ p ∈ square, AEMeasurable (A p) (R p) := fun p hp =>
    h764 γ W p.1 p.2 hS.hγ hS.hW hp.1 hp.2 B q hS.hLaw hS.hq (R p) (hRb p hp) (A p) (hAd p hp)
  have hAhat : ∀ p, ∃ Ah : BeadSequence → Curve, Measurable Ah ∧
      (p ∈ square → A p =ᵐ[R p] Ah) := by
    intro p
    by_cases hp : p ∈ square
    · exact ⟨(hAm p hp).mk _, (hAm p hp).measurable_mk, fun _ => (hAm p hp).ae_eq_mk⟩
    · exact ⟨fun _ => Classical.arbitrary Curve, measurable_const, fun h => absurd h hp⟩
  choose Ah hAhm hAhe using hAhat
  obtain ⟨G, hGae, hG⟩ := hIS γ W hS.hγ hS.hW P hS.hP D hS.hD hS.hWeld hS.hField hS.hLaw
  have hHH : ∀ p, ∃ H : Set BeadSequence, p ∈ square → (∀ᵐ D' ∂(R p), D' ∈ H) ∧
      ∀ D' ∈ H, ∀ E, weldsWith γ p.2 D' p.1 (A p D') E → ∃ h : PlaneField,
        NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h) ∧
        (∀ n, (D' n).1 ∈ Ioo 0 p.1 → (E n).pullsField γ (A p D') h) ∧
        ∀ x ∈ G, ∀ s ∈ Ioo 0 p.1, bridgeConfiguration s (D x) = bridgeConfiguration s D' →
        ∀ (m n : ℕ) (x₀ yL yR : ℝ), (D' m).1 < s → (D x n).1 = (D' m).1 →
          OverlapAt γ D' m x₀ yL yR →
          let U' := connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0)
          let U := connectedComponentIn (overlapLoop (D x n).2 yL yR)ᶜ (pt 0)
          ∃ f : SphereMap, IsUniformization f U' U ∧ f (pt 0) = pt 0 ∧
            (∀ k i, (D' k).1 = (D x i).1 → (D' k).1 ≤ (D' m).1 → ∀ z ∈ closure stripArea,
              (E k).strip (pt z) ∈ closure U' →
                f ((E k).strip (pt z)) = (D x i).2.strip (pt z)) ∧
            FieldAgrees γ 1 f U' h x.2.2 := by
    intro p
    by_cases hp : p ∈ square
    · obtain ⟨H, hH⟩ := hG p.1 p.2 hp.1 hp.2 q hS.hq (R p) (hRb p hp) (A p) (hAd p hp)
      exact ⟨H, fun _ => hH⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose H hH using hHH
  -- the cone sample
  set D' := hS.hD.mk D with hD'
  have hD'm : Measurable D' := hS.hD.measurable_mk
  have htimes : ∀ᵐ x ∂J, Function.Injective (fun n => (D x n).1) ∧ ∀ n, 0 < (D x n).1 := by
    obtain ⟨-, N, -, h, -⟩ := hS.hLaw
    exact ae_of_ae_map hS.hD h
  set Fact : Curve × C(ℝ, ℝ) × PlaneField → Prop := fun ω =>
    ω ∈ G ∧ D ω = D' ω ∧ weldedSeam γ (D ω) ω.1 ∧ (∀ n, ((D ω n).2).geometry ω.1) ∧
      (Function.Injective (fun n => (D ω n).1) ∧ ∀ n, 0 < (D ω n).1) with hFact
  have hFact_ae : ∀ᵐ ω ∂J, Fact ω := by
    filter_upwards [hGae, hS.hD.ae_eq_mk, hS.hWeld, hS.hField, htimes] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, fun n => (h4 n).1.1, h5⟩
  set N0 : Set (Curve × C(ℝ, ℝ) × PlaneField) := toMeasurable J {ω | ¬ Fact ω} with hN0
  have hN00 : J N0 = 0 := by
    rw [hN0, measure_toMeasurable]
    exact ae_iff.1 hFact_ae
  set GS : Set MarkedConeSample := {x | x.1 ∉ N0 ∧ x.2 ∈ Icc (1:ℝ) 2} with hGS
  have hGSm : MeasurableSet GS :=
    ((measurableSet_toMeasurable _ _).compl.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  have hGSf : ∀ x ∈ GS, Fact x.1 := fun x hx => by
    by_contra h
    exact hx.1 (subset_toMeasurable _ _ h)
  set U1 : Measure ℝ := normalize (volume.restrict (Icc (1:ℝ) 2)) with hU1
  have hU1v : (volume.restrict (Icc (1:ℝ) 2)) = U1 := by
    have h : (volume.restrict (Icc (1:ℝ) 2)) univ = 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    rw [hU1, normalize, h, inv_one, one_smul]
  haveI : IsProbabilityMeasure U1 := ⟨by
    rw [← hU1v, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩
  have hmk : marked γ W P = J.prod U1 := rfl
  haveI : IsProbabilityMeasure (marked γ W P) := by rw [hmk]; infer_instance
  have hGSae : ∀ᵐ x ∂marked γ W P, x ∈ GS := by
    rw [hmk]
    have h1 : ∀ᵐ ω ∂J, ω ∉ N0 := measure_eq_zero_iff_ae_notMem.1 hN00
    have h2 : ∀ᵐ l ∂U1, l ∈ Icc (1:ℝ) 2 := by
      rw [← hU1v]
      exact ae_restrict_mem measurableSet_Icc
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and
      (Measure.quasiMeasurePreserving_snd.ae h2)
  set Y : MarkedConeSample → Curve := fun x => markNormalized γ (D x.1) x.1.1 x.2 with hY
  set Yh : MarkedConeSample → Curve := fun x => x.1.1.map (atInfinity fun z =>
    z / value (x.1.1.run (markSum γ (x.2/2) (D' x.1)))) with hYh
  have hYhm : Measurable Yh := by
    have h1 : Measurable fun x : MarkedConeSample => markSum γ (x.2/2) (D' x.1) :=
      measurable_markSum γ (hD'm.comp measurable_fst) (measurable_snd.div_const 2)
    have hA : Measurable fun x : MarkedConeSample => x.1.1 := measurable_fst.comp measurable_fst
    have h2 : Measurable fun x : MarkedConeSample =>
        x.1.1.run (markSum γ (x.2/2) (D' x.1)) := by
      have e : (fun x : MarkedConeSample => x.1.1.run (markSum γ (x.2/2) (D' x.1))) =
          fun x => x.1.1.rep (projIcc 0 1 zero_le_one (markSum γ (x.2/2) (D' x.1))) := by
        funext x
        exact N17_2Window.run_eq _ _
      rw [e]
      have h3 : Measurable fun x : MarkedConeSample => x.1.1.rep :=
        IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp hA
      have h4 : Measurable fun x : MarkedConeSample =>
          projIcc (0:ℝ) 1 zero_le_one (markSum γ (x.2/2) (D' x.1)) :=
        continuous_projIcc.measurable.comp h1
      exact measurable_eval_raw h3 h4
    exact measurable_scaled hA (measurable_value_sph.comp h2)
  have hYY : ∀ x ∈ GS, Y x = Yh x := by
    intro x hx
    obtain ⟨-, hDD, hw, hgeo, ht⟩ := hGSf x hx
    have hl : 0 < x.2/2 := by have := hx.2.1; linarith
    have e : markSum γ (x.2/2) (D' x.1) = markClock γ (D x.1) (x.2/2) := by
      rw [← hDD]
      exact markSum_eq hl ⟨hw, hgeo⟩ ht
    show x.1.1.map _ = x.1.1.map _
    rw [e]
  have hac : ∀ r, conditioned γ W P D r ≪ marked γ W P := fun r => by
    have h1 : conditioned γ W P D r ≪ (marked γ W P).restrict (event γ r D) :=
      Measure.smul_absolutelyContinuous
    exact h1.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hcond : ∀ r, IsFiniteMeasure (conditioned γ W P D r) ∧
      (conditioned γ W P D r ≠ 0 → IsProbabilityMeasure (conditioned γ W P D r)) := by
    intro r
    set m := (marked γ W P).restrict (event γ r D) with hm
    have e : conditioned γ W P D r = (m univ)⁻¹ • m := rfl
    by_cases h0 : m univ = 0
    · have : m = 0 := Measure.measure_univ_eq_zero.1 h0
      have e0 : conditioned γ W P D r = 0 := by rw [e, this, smul_zero]
      rw [e0]
      exact ⟨inferInstance, fun h => absurd rfl h⟩
    · have hp : IsProbabilityMeasure (conditioned γ W P D r) := ⟨by
        rw [e, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
      exact ⟨inferInstance, fun _ => hp⟩
  -- the limit measure
  have hKp : ∀ p ∈ square, IsProbabilityMeasure (K p) := by
    intro p hp
    haveI := (hRb p hp).1
    rw [hKR p hp]
    exact (Measure.isProbabilityMeasure_map_iff (hAm p hp)).2 inferInstance
  have hKL : K =ᵐ[mixing q] L := hsq.mono fun p hp => (hLeq hp).symm
  have hbindK : Measure.bind (mixing q) K = Measure.bind (mixing q) L :=
    Measure.bind_congr_right hKL
  have hLp : ∀ᵐ p ∂mixing q, IsProbabilityMeasure (L p) := by
    filter_upwards [hsq] with p hp
    rw [hLeq hp]
    exact hKp p hp
  have hfbound : ∀ x, ‖f x‖ ≤ Cf := fun x => by simpa [Real.norm_eq_abs] using hCf x
  have hRHS : ∫ x, f x ∂Measure.bind (mixing q) K =
      ∫ p, ∫ E, f (Ah p E) ∂(R p) ∂mixing q := by
    rw [hbindK]
    have hbp : IsProbabilityMeasure (Measure.bind (mixing q) L) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ hLm.aemeasurable]
      rw [lintegral_congr_ae (g := fun _ => 1) (hLp.mono fun p h => h.measure_univ)]
      simp
    set κ0 : Kernel Unit (ℝ × ℝ) := Kernel.const Unit (mixing q) with hκ0
    set η : Kernel (ℝ × ℝ) Curve := ⟨L, hLm⟩ with hη
    have e : (η ∘ₖ κ0) () = Measure.bind (mixing q) L := by
      rw [Kernel.comp_apply]
      rfl
    have hint : Integrable f ((η ∘ₖ κ0) ()) := by
      rw [e]
      exact Integrable.of_bound hfm.aestronglyMeasurable Cf (ae_of_all _ hfbound)
    have h1 := Kernel.integral_comp hint
    rw [e] at h1
    rw [h1]
    refine integral_congr_ae ?_
    show ∀ᵐ p ∂mixing q, ∫ z, f z ∂L p = ∫ E, f (Ah p E) ∂(R p)
    filter_upwards [hsq] with p hp
    rw [hLeq hp, hKR p hp, Measure.map_congr (hAhe p hp)]
    exact integral_map (hAhm p).aemeasurable hfm.aestronglyMeasurable
  -- the subsequence
  show Tendsto (fun r => ∫ x, f x ∂(conditioned γ W P D r).map Y) atTop
    (𝓝 (∫ x, f x ∂Measure.bind (mixing q) K))
  have hLHS : ∀ r, ∫ x, f x ∂(conditioned γ W P D r).map Y =
      ∫ x, f (Yh x) ∂conditioned γ W P D r := by
    intro r
    have h1 : Y =ᵐ[conditioned γ W P D r] Yh := (hac r).ae_le (hGSae.mono hYY)
    rw [Measure.map_congr h1]
    exact integral_map hYhm.aemeasurable hfm.aestronglyMeasurable
  simp only [hLHS]
  rw [hRHS]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set κc : ℕ → ℝ := fun j => 1 - 1/((j:ℝ)+2) with hκc
  have hκI : ∀ j, κc j ∈ Ioo (0:ℝ) 1 := by
    intro j
    have h2 : (2:ℝ) ≤ (j:ℝ)+2 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    have h3 : 1/((j:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le two_pos h2
    have h4 : (0:ℝ) < 1/((j:ℝ)+2) := by positivity
    constructor <;> simp only [hκc] <;> linarith
  have hκt : Tendsto κc atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun j => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    have := h1.const_sub 1
    rwa [sub_zero] at this
  have hev : ∀ j, ∀ᶠ n in atTop,
      AEMeasurable (markedPrefix γ (ns n) (κc j) D) (conditioned γ W P D (ns n)) ∧
      tv ((conditioned γ W P D (ns n)).map (markedPrefix γ (ns n) (κc j) D))
        (Measure.bind (mixing q) (diagonalPrefix γ (κc j) B q)) < (1/2 : ℝ)^(j+1) := by
    intro j
    obtain ⟨h1, -, h3⟩ := hpre (κc j) (hκI j)
    exact (hns.eventually h1).and ((h3.comp hns).eventually_lt_const (by positivity))
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_eventually hev
  refine ⟨φ, ?_⟩
  set rr : ℕ → ℝ := fun j => ns (φ j) with hrr
  -- the diagonal prefixes
  set ν : ℕ → Measure ((ℝ × ℝ) × Measure BeadPt) := fun j =>
    Measure.bind (mixing q) (diagonalPrefix γ (κc j) B q) with hν
  have hdm : ∀ j, AEMeasurable (diagonalPrefix γ (κc j) B q) (mixing q) := fun j =>
    (hpre (κc j) (hκI j)).2.1
  have hdiag : ∀ j, ∀ p ∈ square, diagonalPrefix γ (κc j) B q p =
      (R p).map (fun E => (p, bridgeConfiguration (κc j * p.1) E)) := by
    intro j p hp
    have hp1 : (0:ℝ) < p.1 := lt_of_lt_of_le one_pos hp.1.1
    have ht : κc j * p.1 ∈ Ioo 0 p.1 :=
      ⟨mul_pos (hκI j).1 hp1, by
        have := mul_lt_mul_of_pos_right (hκI j).2 hp1
        rwa [one_mul] at this⟩
    have h1 := (hRb p hp).2.2 _ ht
    have h2 : (weight B (prefixDensity γ q p.1 (κc j * p.1) (p.2, p.2))).map
        (bridgeConfiguration (κc j * p.1)) =
        (R p).map (bridgeConfiguration (κc j * p.1)) := h1.symm
    unfold diagonalPrefix
    rw [h2, Measure.map_map measurable_prodMk_left (measurable_bridge _)]
    rfl
  have hdp : ∀ j p, p ∈ square → IsProbabilityMeasure (diagonalPrefix γ (κc j) B q p) := by
    intro j p hp
    haveI := (hRb p hp).1
    rw [hdiag j p hp]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_prodMk_left.comp (measurable_bridge _)).aemeasurable).2 inferInstance
  have hνp : ∀ j, IsProbabilityMeasure (ν j) := by
    intro j
    constructor
    show (Measure.bind (mixing q) (diagonalPrefix γ (κc j) B q)) univ = 1
    rw [Measure.bind_apply MeasurableSet.univ (hdm j)]
    rw [lintegral_congr_ae (g := fun _ => 1)
      (hsq.mono fun p hp => (hdp j p hp).measure_univ)]
    simp
  -- the conditioned laws
  set μ : ℕ → Measure MarkedConeSample := fun j => conditioned γ W P D (rr j) with hμ
  set Φ : (ℝ × ℝ) × Measure BeadPt → (ℝ × ℝ) × (ℕ × Option ℚ → ℝ≥0∞) :=
    Prod.map id (code γ) with hΦ
  have hΦm : Measurable Φ := measurable_id.prodMap (measurable_code γ)
  have htv : ∀ j, (∀ A0, MeasurableSet A0 →
      |((μ j).map (markedPrefix γ (rr j) (κc j) D)).real A0 - (ν j).real A0| ≤ (1/2 : ℝ)^(j+1)) ∧
      IsProbabilityMeasure (μ j) := by
    intro j
    haveI := (hcond (rr j)).1
    haveI := hνp j
    haveI : IsFiniteMeasure (μ j) := (hcond (rr j)).1
    obtain ⟨h1, h2⟩ := of_tv_lt (hP j).2
    refine ⟨h1, (hcond (rr j)).2 fun h0 => ?_⟩
    have h3 : (1/2 : ℝ)^(j+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
    refine h2 h3 ?_
    show (conditioned γ W P D (rr j)).map _ = 0
    rw [h0, Measure.map_zero]
  haveI : ∀ j, IsProbabilityMeasure (μ j) := fun j => (htv j).2
  have hcX : ∀ j, AEMeasurable (fun x => Φ (markedPrefix γ (rr j) (κc j) D x)) (μ j) := fun j =>
    hΦm.comp_aemeasurable (hP j).1
  set cX : ℕ → MarkedConeSample → (ℝ × ℝ) × (ℕ × Option ℚ → ℝ≥0∞) := fun j => (hcX j).mk _
    with hcXdef
  set cD : ℕ → ℝ × ℝ → BeadSequence → (ℕ × Option ℚ → ℝ≥0∞) := fun j p E =>
    code γ (bridgeConfiguration (κc j * p.1) E) with hcD
  have hcDm : ∀ j p, Measurable (cD j p) := fun j p =>
    (measurable_code γ).comp (measurable_bridge _)
  -- the kernels
  set dp : ℕ → ℝ × ℝ → Measure ((ℝ × ℝ) × Measure BeadPt) := fun j => (hdm j).mk _ with hdpdef
  have hdpm : ∀ j, Measurable (dp j) := fun j => (hdm j).measurable_mk
  set mm : ℕ → ℝ × ℝ → Measure (ℕ × Option ℚ → ℝ≥0∞) := fun j p =>
    ((dp j p).map Prod.snd).map (code γ) with hmm
  have hmmm : ∀ j, Measurable (mm j) := fun j =>
    (Measure.measurable_map _ (measurable_code γ)).comp
      ((Measure.measurable_map _ measurable_snd).comp (hdpm j))
  have hker : ∀ j, ∃ κ : Kernel (ℝ × ℝ) (ℕ × Option ℚ → ℝ≥0∞), IsMarkovKernel κ ∧
      ∀ᵐ p ∂mixing q, κ p = (R p).map (cD j p) := by
    intro j
    set S : Set (ℝ × ℝ) := {p | mm j p univ = 1} with hSdef
    have hSm : MeasurableSet S :=
      measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp (hmmm j))
        measurable_const
    set k : ℝ × ℝ → Measure (ℕ × Option ℚ → ℝ≥0∞) := fun p =>
      if p ∈ S then mm j p else Measure.dirac (fun _ => 0) with hk
    have hkm : Measurable k := Measurable.ite hSm (hmmm j) measurable_const
    refine ⟨⟨k, hkm⟩, ⟨fun p => ?_⟩, ?_⟩
    · show IsProbabilityMeasure (k p)
      simp only [hk]
      split_ifs with h
      · exact ⟨h⟩
      · infer_instance
    · filter_upwards [hsq, (hdm j).ae_eq_mk] with p hp he
      haveI := (hRb p hp).1
      have e1 : mm j p = (R p).map (cD j p) := by
        have e2 : dp j p = (R p).map (fun E => (p, bridgeConfiguration (κc j * p.1) E)) :=
          he.symm.trans (hdiag j p hp)
        have e3 : (dp j p).map Prod.snd = (R p).map (bridgeConfiguration (κc j * p.1)) := by
          have hg : Measurable fun E => (p, bridgeConfiguration (κc j * p.1) E) :=
            measurable_prodMk_left.comp (measurable_bridge _)
          rw [e2, Measure.map_map measurable_snd hg]
          rfl
        simp only [hmm]
        rw [e3, Measure.map_map (measurable_code γ) (measurable_bridge _)]
        rfl
      have h1 : p ∈ S := by
        show mm j p univ = 1
        rw [e1, Measure.map_apply (hcDm j p) MeasurableSet.univ, preimage_univ, measure_univ]
      show k p = _
      simp only [hk, if_pos h1, e1]
  choose κk hκm hκ using hker
  haveI := hκm
  have hcomp : ∀ j, mixing q ⊗ₘ κk j = (ν j).map Φ := by
    intro j
    ext A0 hA0
    have hbd : ν j = Measure.bind (mixing q) (dp j) :=
      Measure.bind_congr_right (hdm j).ae_eq_mk
    rw [Measure.compProd_apply hA0, Measure.map_apply hΦm hA0, hbd,
      Measure.bind_apply (hΦm hA0) (hdpm j).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hsq, (hdm j).ae_eq_mk, hκ j] with p hp he hk
    have e2 : dp j p = (R p).map (fun E => (p, bridgeConfiguration (κc j * p.1) E)) :=
      he.symm.trans (hdiag j p hp)
    rw [hk, e2, Measure.map_apply (hcDm j p) (measurable_prodMk_left hA0),
      Measure.map_apply (f := fun E => (p, bridgeConfiguration (κc j * p.1) E))
        (measurable_prodMk_left.comp (measurable_bridge _)) (hΦm hA0)]
    rfl
  have hτ : ∀ j A0, MeasurableSet A0 →
      |((μ j).map (cX j)).real A0 - (mixing q ⊗ₘ κk j).real A0| ≤ (1/2 : ℝ)^(j+1) := by
    intro j A0 hA0
    have e1 : (μ j).map (cX j) = ((μ j).map (markedPrefix γ (rr j) (κc j) D)).map Φ := by
      rw [AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable (hP j).1]
      exact Measure.map_congr (hcX j).ae_eq_mk.symm
    rw [e1, hcomp j]
    simp only [measureReal_def, Measure.map_apply hΦm hA0]
    exact (htv j).1 _ (hΦm hA0)
  have hτs : Summable fun j : ℕ => (1/2 : ℝ)^(j+1) := by
    have := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (1/2)
    simpa [pow_succ'] using this
  -- good samples
  set Bd : ℕ → Set MarkedConeSample := fun j =>
    toMeasurable (μ j) {x | ¬ Φ (markedPrefix γ (rr j) (κc j) D x) = cX j x} with hBd
  have hBd0 : ∀ j, μ j (Bd j) = 0 := fun j => by
    simp only [hBd, measure_toMeasurable]
    exact ae_iff.1 (hcX j).ae_eq_mk
  set Good : ℕ → Set MarkedConeSample := fun j => GS \ Bd j with hGood
  have hGoodm : ∀ j, MeasurableSet (Good j) := fun j =>
    hGSm.diff (measurableSet_toMeasurable _ _)
  have hGoodae : ∀ j, ∀ᵐ x ∂μ j, x ∈ Good j := fun j => by
    have h1 : ∀ᵐ x ∂μ j, x ∈ GS := (hac (rr j)).ae_le hGSae
    exact h1.and (measure_eq_zero_iff_ae_notMem.1 (hBd0 j))
  refine tendsto_of_prefix (mixing q) R (hsq.mono fun p hp => (hRb p hp).1) μ cX
    (fun j => (hcX j).measurable_mk) cD hcDm κk hκ (fun j => (1/2 : ℝ)^(j+1)) hτs hτ
    (fun x => f (Yh x)) (hfm.comp hYhm) Cf (fun x => hCf _) Good hGoodm hGoodae
    (fun p E => f (Ah p E)) (fun p => hfm.comp (hAhm p)) ?_
  filter_upwards [hsq] with p hp
  haveI := (hRb p hp).1
  have hp1 : (0:ℝ) < p.1 := lt_of_lt_of_le one_pos hp.1.1
  have hp2 : (0:ℝ) < p.2 := lt_of_lt_of_le one_pos hp.2.1
  have hlo := hloops γ W p.1 p.2 hS.hγ hS.hW hp.1 hp.2 B q hS.hLaw hS.hq (R p) (hRb p hp)
    (A p) (hAd p hp)
  filter_upwards [(hRb p hp).2.1, hAd p hp, (hH p hp).1, hlo, hAhe p hp] with E hE hEd hEH hEl hEA
  intro x hx
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 hx
  rw [← tendsto_add_atTop_iff_nat j0]
  set y : ℕ → MarkedConeSample := fun j => x (j+j0) with hy
  set sj : ℕ → ℝ := fun j => κc (j+j0) * p.1 with hsj
  have hy1 : ∀ j, y j ∈ GS := fun j => (hj0 (j+j0) (Nat.le_add_left _ _)).1.1
  have hy2 : ∀ j, Φ (markedPrefix γ (rr (j+j0)) (κc (j+j0)) D (y j)) = (p, cD (j+j0) p E) := by
    intro j
    obtain ⟨h1, h2⟩ := hj0 (j+j0) (Nat.le_add_left _ _)
    have h3 : Φ (markedPrefix γ (rr (j+j0)) (κc (j+j0)) D (y j)) = cX (j+j0) (y j) := by
      by_contra h
      exact h1.2 (subset_toMeasurable _ _ h)
    rw [h3]
    exact h2
  have hbt : ∀ j, beadTime γ (rr (j+j0)) (D (y j).1) (y j).2 = p.1 ∧ (y j).2 = p.2 := by
    intro j
    have h := congrArg Prod.fst (hy2 j)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨hmass, hinj⟩ := hE
  obtain ⟨hAp, Eb, hEb⟩ := hEd
  have hsI : ∀ j, sj j ∈ Ioo 0 p.1 := fun j =>
    ⟨mul_pos (hκI _).1 hp1, by
      have := mul_lt_mul_of_pos_right (hκI (j+j0)).2 hp1
      rwa [one_mul] at this⟩
  have hbr : ∀ j, bridgeConfiguration (sj j) (D (y j).1) = bridgeConfiguration (sj j) E := by
    intro j
    obtain ⟨-, -, hw, hgeo, ht⟩ := hGSf (y j) (hy1 j)
    have hc : code γ (bridgeConfiguration (sj j) (D (y j).1)) =
        code γ (bridgeConfiguration (sj j) E) := by
      have h := congrArg Prod.snd (hy2 j)
      have h' : code γ (bridgeConfiguration
          (κc (j+j0) * beadTime γ (rr (j+j0)) (D (y j).1) (y j).2) (D (y j).1)) =
          cD (j+j0) p E := h
      rw [(hbt j).1] at h'
      exact h'
    have hm : ∀ s : Side, sideMass γ E s (Ioo 0 (sj j)) ≠ ⊤ := fun s => by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_le_of_eq ?_ (hmass s))
      exact sideMass_mono γ E s (Ioo_subset_Ioo_right (hsI j).2.le)
    have hs2 : sj j ≤ 2 := (hsI j).2.le.trans hp.1.2
    refine eq_of_code hc (bridge_piece_ne_top γ _ E (hm .left) (hm .right))
      (bridge_compl_piece γ _ hs2 E fun n hn => ?_)
      (bridge_compl_piece γ _ hs2 _ fun n _ => cone_len_ne_zero hw hgeo ht n)
    exact diag_len_ne_zero hEb hinj ⟨hn.1, hn.2.trans (hsI j).2⟩
  have hfin : sideMass γ E .left (Ioo 0 p.1) = ENNReal.ofReal p.2 := hmass .left
  obtain ⟨nk, x0, yL, yR, hnk, hmono, htend, hov, hloop⟩ := hEl Eb hEb
  have hsT : Tendsto sj atTop (𝓝 p.1) := by
    have := (hκt.comp (tendsto_add_atTop_nat j0)).mul_const p.1
    rwa [one_mul] at this
  have hagree : ∀ j m n x₀ yL' yR', (E m).1 < sj j → (D (y j).1 n).1 = (E m).1 →
      OverlapAt γ E m x₀ yL' yR' →
      let U' := connectedComponentIn (overlapLoop (Eb m) yL' yR')ᶜ (pt 0)
      let U := connectedComponentIn (overlapLoop (D (y j).1 n).2 yL' yR')ᶜ (pt 0)
      ∃ g : SphereMap, IsUniformization g U' U ∧ g (pt 0) = pt 0 ∧
        ∀ k i, (E k).1 = (D (y j).1 i).1 → (E k).1 ≤ (E m).1 → ∀ z ∈ closure stripArea,
          (Eb k).strip (pt z) ∈ closure U' →
            g ((Eb k).strip (pt z)) = (D (y j).1 i).2.strip (pt z) := by
    intro j m n x₀ yL' yR' hm hn ho
    obtain ⟨h, -, -, hh⟩ := (hH p hp).2 E hEH Eb hEb
    obtain ⟨g, hg1, hg2, hg3, -⟩ :=
      hh (y j).1 (hGSf (y j) (hy1 j)).1 (sj j) (hsI j) (hbr j) m n x₀ yL' yR' hm hn ho
    exact ⟨g, hg1, hg2, hg3⟩
  have key := tendsto_markNormalized γ p.1 p.2 hp2 E Eb (A p E) hEb hAp hinj hfin nk x0 yL yR
    hnk hmono htend hov hloop (fun j => (y j).1.1) (fun j => D (y j).1)
    (fun j => (hGSf (y j) (hy1 j)).2.2.1) (fun j => (hGSf (y j) (hy1 j)).2.2.2.1)
    (fun j => (hGSf (y j) (hy1 j)).2.2.2.2) sj (fun j => (hsI j).2) hsT hbr hagree
  have h2 := hft (A p E) _ key
  rw [← hEA]
  refine h2.congr fun j => ?_
  show f (markNormalized γ (D (y j).1) (y j).1.1 p.2) = f (Yh (y j))
  rw [← hYY (y j) (hy1 j), ← (hbt j).2]

end IGBlueprint.Lib.N76_5Seam
