import IGBlueprint.Lib.N2_7
import IGBlueprint.Lib.N2_7Contact

/-!
# Node 2.7: contact at every swallowing time, and transfer of the core to the experiments

* `contact_of_swallows_lt`: step 1 of the printed route (IG.tex 957-961) with the force-point
  equation assumed only strictly before the swallowing time. This covers a swallowing at the
  lifetime: continuity of the frozen paths closes the equation at the endpoint when the gap is
  positive there, and then `N2_7Contact.contact_of_swallows` applies.
* `ae_contact`: on every run, a swallowed right mark meets the driver exactly at its swallowing
  time, and stays strictly above it before.
* `sig`: the swallowing time read from the driver through rational times (measurable, by Leo's
  `LP3.aliveSet`); `swallows_iff_sig` identifies it on continuous drivers.
* `core_of_runs`: `N2_7.Core` follows from the same statement on every run, since the event
  "the mark `x` is the farthest one swallowed at its swallowing time" is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_7Life

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7 IGBlueprint.Lib.N2_7Contact
  InteractingSLE.MartChar.RealFlow

/-! ### Step 1 with the equation only before the swallowing time -/

theorem continuous_gapF {V W : ℝ≥0 → ℝ} (hV : Continuous V) (hW : Continuous W) :
    Continuous (gapF V W) :=
  (hV.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal)

/-- **The gap closes at the swallowing**, with the force-point equation, the ordering and the
integrability assumed only strictly before the swallowing time (e.g. a swallowing at the
lifetime). -/
theorem contact_of_swallows_lt (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {V : ℝ≥0 → ℝ} (hVc : Continuous V) {x : ℝ} (hx : 0 < x) (hV0 : V 0 = x) {t : ℝ≥0}
    (hle : ∀ v : ℝ≥0, v < t → a.W v ≤ V v)
    (hV : ∀ v : ℝ≥0, v < t → V v = x + ∫ s in (0 : ℝ)..v, 2 / gapF V a.W s)
    (hint : ∀ v : ℝ≥0, v < t → IntervalIntegrable (fun s => 2 / gapF V a.W s) volume 0 v)
    (hs : a.swallows x t) : V t = a.W t ∧ ∀ v : ℝ≥0, v < t → a.W v < V v := by
  have hbefore : ∀ v : ℝ≥0, v < t → a.W v < V v := fun v hv =>
    lt_of_le_of_ne (hle v hv) fun he =>
      not_exposed_of_contact_local a hW hW0 hVc hx hV0 (fun u hu => hV u (lt_of_le_of_lt hu hv))
        (hint v hv) he.symm (hs.2.2.2 v hv)
  refine ⟨?_, hbefore⟩
  have ht0 : 0 < t := pos_iff_ne_zero.2 hs.1
  have ht0' : (0 : ℝ) < t := NNReal.coe_pos.2 ht0
  have hleT : a.W t ≤ V t := by
    have hcl : IsClosed {v : ℝ≥0 | a.W v ≤ V v} := isClosed_le hW hVc
    have hsub : Iio t ⊆ {v : ℝ≥0 | a.W v ≤ V v} := fun v hv => hle v hv
    have hmem : t ∈ closure (Iio t) := by
      rw [closure_Iio' (a := t) ⟨0, ht0⟩]
      exact Set.mem_Iic.2 le_rfl
    exact hcl.closure_subset_iff.2 hsub hmem
  by_contra hne
  have hgt : 0 < V t - a.W t := sub_pos.2 (lt_of_le_of_ne hleT fun h => hne h.symm)
  have hgc := continuous_gapF hVc hW
  have hgt' : 0 < gapF V a.W t := by
    show 0 < V (t : ℝ).toNNReal - a.W (t : ℝ).toNNReal
    rw [Real.toNNReal_coe]
    exact hgt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hgc.continuousAt (x := (t : ℝ))).preimage_mem_nhds (Ioi_mem_nhds hgt'))
  set r : ℝ := max 0 ((t : ℝ) - ε / 2) with hr
  have hr0 : 0 ≤ r := le_max_left _ _
  have hrt : r < t := max_lt ht0' (by linarith)
  have hpos : ∀ s ∈ Icc r (t : ℝ), 0 < gapF V a.W s := fun s hs => by
    have hmem : s ∈ Metric.ball (t : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : (t : ℝ) - ε / 2 ≤ r := le_max_right _ _
      constructor
      · linarith [hs.1]
      · linarith [hs.2]
    exact hball hmem
  have hrN : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr0).2 hrt
  have hint1 : IntervalIntegrable (fun s => 2 / gapF V a.W s) volume 0 r := by
    have := hint r.toNNReal hrN
    rwa [Real.coe_toNNReal _ hr0] at this
  have hint2 : IntervalIntegrable (fun s => 2 / gapF V a.W s) volume r t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hrt.le]
    exact continuousOn_const.div hgc.continuousOn fun s hs => (hpos s hs).ne'
  have hintT : IntervalIntegrable (fun s => 2 / gapF V a.W s) volume 0 t := hint1.trans hint2
  have hVt : V t = x + ∫ s in (0 : ℝ)..t, 2 / gapF V a.W s := by
    have hIon : IntegrableOn (fun s => 2 / gapF V a.W s) (uIcc 0 (t : ℝ)) volume := by
      rw [uIcc_of_le t.coe_nonneg]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).1 hintT
    have hcp : ContinuousOn (fun v : ℝ => ∫ s in (0 : ℝ)..v, 2 / gapF V a.W s)
        (Icc 0 (t : ℝ)) := by
      have := intervalIntegral.continuousOn_primitive_interval hIon
      rwa [uIcc_of_le t.coe_nonneg] at this
    have hEq : EqOn (fun v : ℝ => V v.toNNReal)
        (fun v => x + ∫ s in (0 : ℝ)..v, 2 / gapF V a.W s) (Ico 0 (t : ℝ)) := fun v hv => by
      have hvN : v.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hv.1).2 hv.2
      have := hV v.toNNReal hvN
      rwa [Real.coe_toNNReal _ hv.1] at this
    have hEq' := hEq.of_subset_closure (hVc.comp continuous_real_toNNReal).continuousOn
      (continuousOn_const.add hcp) Ico_subset_Icc_self
      (fun z hz => by rw [closure_Ico ht0'.ne]; exact hz)
    have h := hEq' ⟨t.coe_nonneg, le_rfl⟩
    simp only [Real.toNNReal_coe] at h
    exact h
  have hc := contact_of_swallows a hW hW0 hVc hx hV0
    (fun v hv => hv.lt_or_eq.elim (hle v) fun h => by rw [h]; exact hleT)
    (fun v hv => hv.lt_or_eq.elim (hV v) fun h => by rw [h]; exact hVt)
    (fun v hv => hv.lt_or_eq.elim (hint v) fun h => by rw [h]; exact hintT) hs
  exact hne hc.1

/-- **Step 1 on a run**: a swallowed right mark meets the driver exactly at its swallowing time
(also at the lifetime), and stays strictly above the driver before. -/
theorem ae_contact {q : ℝ} {w : Word} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Stage} (hR : Runs q w P X) :
    ∀ᵐ ω ∂P, ∀ i : Fin w.right.length, 0 < w.xR i → ∀ t : ℝ≥0,
      (X ω).toDrive.swallows (w.xR i) t →
        (X ω).V .right i t = (X ω).W t ∧ ∀ v : ℝ≥0, v < t → (X ω).W v < (X ω).V .right i v := by
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hE.2.2.2.2, hae] with ω hp hfg
  obtain ⟨hw0, -, hvR0, -, -, -, -, -, hwle, -, -, hintR, -, -, hvReq, -⟩ := hp
  intro i hx t hs
  have hlt : ∀ v : ℝ≥0, v < t → (v : ℝ≥0∞) < (X ω).life := fun v hv =>
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv) hs.2.1
  refine contact_of_swallows_lt (X ω).toDrive hfg.1.1 hw0 (hfg.1.2.1 .right i) hx (hvR0 i)
    (fun v hv => hwle v (hlt v hv) i) (fun v hv => hvReq v (hlt v hv) i) (fun v hv => ?_) hs
  refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlt v hv) i).const_mul (-2))
  show -2 * ((X ω).W s.toNNReal - (X ω).V .right i s.toNNReal)⁻¹ =
    2 / ((X ω).V .right i s.toNNReal - (X ω).W s.toNNReal)
  rw [show (X ω).V .right i s.toNNReal - (X ω).W s.toNNReal =
    -((X ω).W s.toNNReal - (X ω).V .right i s.toNNReal) by ring, div_neg, div_eq_mul_inv]
  ring

/-! ### The swallowing time read through rational times -/

/-- The swallowing time of `x > 0` read from the driver path at rational times. -/
def sig (x : ℝ) (hx : 0 < x) (W : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ c : ℚ, if W ∈ InteractingSLE.LP.LP3.aliveSet 1 x hx (c : ℝ).toNNReal then (⊤ : ℝ≥0∞)
    else (((c : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞)

theorem measurable_sig (x : ℝ) (hx : 0 < x) : Measurable (sig x hx) :=
  Measurable.iInf fun _ => Measurable.ite
    (InteractingSLE.LP.LP3.measurableSet_aliveSet 1 x hx _) measurable_const measurable_const

theorem mem_aliveSet_iff_exposed (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ}
    (hx : 0 < x) (T : ℝ≥0) :
    a.W ∈ InteractingSLE.LP.LP3.aliveSet 1 x hx T ↔ a.exposed x T := by
  have hd : InteractingSLE.LP.LP3.pathDrive 1 a.W = a.realDriver := funext fun s => one_mul _
  simp only [InteractingSLE.LP.LP3.mem_aliveSet_iff hW hW0, hd]
  rfl

/-- Exposure is open to the right. -/
theorem exposed_extend (a : Drive) (hW : Continuous a.W) {x : ℝ} (hx : a.W 0 < x) {v : ℝ≥0}
    (h : a.exposed x v) : ∃ u : ℝ≥0, v < u ∧ a.exposed x u := by
  obtain ⟨δ, hδ, hδa⟩ := alive_extend (hW.comp continuous_real_toNNReal) v.2
    ((exposed_iff_alive a hW hx v).1 h)
  refine ⟨v + δ.toNNReal, lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ), ?_⟩
  refine (exposed_iff_alive a hW hx _).2 ?_
  rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
  exact hδa

theorem sig_eq_iff (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) :
    sig x hx a.W = t ↔ (¬ a.exposed x t ∧ ∀ v : ℝ≥0, v < t → a.exposed x v) := by
  have hx' : a.W 0 < x := by rw [hW0]; exact hx
  have hA := mem_aliveSet_iff_exposed a hW hW0 hx
  have hs : sig x hx a.W = ⨅ c : ℚ, if a.exposed x (c : ℝ).toNNReal then (⊤ : ℝ≥0∞)
      else (((c : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    unfold sig
    refine iInf_congr fun c => ?_
    by_cases h : a.exposed x (c : ℝ).toNNReal
    · rw [if_pos ((hA _).2 h), if_pos h]
    · rw [if_neg (mt (hA _).1 h), if_neg h]
  rw [hs]
  set f : ℚ → ℝ≥0∞ := fun c => if a.exposed x (c : ℝ).toNNReal then (⊤ : ℝ≥0∞)
      else (((c : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) with hf
  have hlow : ∀ u : ℝ≥0, (∀ v : ℝ≥0, v < u → a.exposed x v) → (u : ℝ≥0∞) ≤ iInf f := by
    intro u hu
    refine le_iInf fun c => ?_
    show (u : ℝ≥0∞) ≤ if a.exposed x (c : ℝ).toNNReal then ⊤ else _
    split_ifs with h
    · exact le_top
    · exact ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => h (hu _ hlt))
  have hup : ∀ c : ℚ, ¬ a.exposed x (c : ℝ).toNNReal →
      iInf f ≤ (((c : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    intro c hc
    refine (iInf_le f c).trans ?_
    show (if a.exposed x (c : ℝ).toNNReal then ⊤ else _) ≤ _
    exact (if_neg hc).le
  constructor
  · intro hσ
    have hbel : ∀ v : ℝ≥0, v < t → a.exposed x v := by
      intro v hv
      by_contra hnv
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hv)
      have hc0 : (0 : ℝ) ≤ c := v.2.trans hc1.le
      have hcv : v ≤ (c : ℝ).toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]; exact hc1.le
      have hct : (c : ℝ).toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hc0).2 hc2
      have h1 := hup c fun he => hnv (exposed_mono a he hcv)
      rw [hσ] at h1
      exact absurd (ENNReal.coe_le_coe.1 h1) (not_le.2 hct)
    refine ⟨fun he => ?_, hbel⟩
    obtain ⟨u, htu, hu⟩ := exposed_extend a hW hx' he
    have h1 := hlow u fun v hv => exposed_mono a hu hv.le
    rw [hσ] at h1
    exact absurd (ENNReal.coe_le_coe.1 h1) (not_le.2 htu)
  · rintro ⟨hnt, hbel⟩
    refine le_antisymm ?_ (hlow t hbel)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
    have hc0 : (0 : ℝ) ≤ c := t.2.trans hc1.le
    have htc : t ≤ (c : ℝ).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]; exact hc1.le
    refine (hup c fun he => hnt (exposed_mono a he htc)).trans ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0,
      NNReal.coe_add]
    exact hc2.le

theorem swallows_iff_sig (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ}
    (hx : 0 < x) (t : ℝ≥0) :
    a.swallows x t ↔ t ≠ 0 ∧ (t : ℝ≥0∞) ≤ a.life ∧ sig x hx a.W = t := by
  rw [sig_eq_iff a hW hW0 hx t]
  rfl

/-- `sig` with the positivity made a case. -/
def sigR (y : ℝ) (W : ℝ≥0 → ℝ) : ℝ≥0∞ := if hy : 0 < y then sig y hy W else ⊤

theorem measurable_sigR (y : ℝ) : Measurable (sigR y) := by
  unfold sigR
  by_cases hy : 0 < y
  · simp only [dif_pos hy]; exact measurable_sig y hy
  · simp only [dif_neg hy]; exact measurable_const

theorem swallows_iff_sigR (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {y : ℝ}
    (hy : 0 < y) (t : ℝ≥0) :
    a.swallows y t ↔ t ≠ 0 ∧ (t : ℝ≥0∞) ≤ a.life ∧ sigR y a.W = t := by
  rw [swallows_iff_sig a hW hW0 hy t, show sigR y a.W = sig y hy a.W from dif_pos hy]

theorem mem_sites_right {w : Word} {y : ℝ} :
    y ∈ w.sites .right ↔ ∃ i : Fin w.right.length, w.xR i = y := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (y, b) ∈ w.right from hb)
    exact ⟨i, by show (w.right.get i).1 = y; rw [hi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨w.ρR i, show (w.xR i, w.ρR i) ∈ w.right from List.mem_iff_get.2 ⟨i, rfl⟩⟩

/-! ### The last-swallowed event is measurable -/

/-- The mark `x` is swallowed at a finite positive time, no later than the lifetime, and no
farther right mark is swallowed at that time. -/
def Ev (w : Word) (x : ℝ) : Set Stage :=
  {a | sigR x a.W ≠ 0 ∧ sigR x a.W ≠ ⊤ ∧ sigR x a.W ≤ a.life ∧
    ∀ i : Fin w.right.length, x < w.xR i → sigR (w.xR i) a.W ≠ sigR x a.W}

theorem measurable_W : Measurable fun a : Stage => a.W :=
  measurable_fst.comp (measurable_driveObs.comp (measurable_fst.comp measurable_stageObs))

theorem measurable_life : Measurable fun a : Stage => a.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_driveObs.comp (measurable_fst.comp measurable_stageObs))))

theorem measurableSet_ev (w : Word) (x : ℝ) : MeasurableSet (Ev w x) := by
  have h1 : Measurable fun a : Stage => sigR x a.W := (measurable_sigR x).comp measurable_W
  have h2 : ∀ i : Fin w.right.length, Measurable fun a : Stage => sigR (w.xR i) a.W :=
    fun i => (measurable_sigR _).comp measurable_W
  have hA : MeasurableSet {a : Stage | sigR x a.W ≠ 0} := (h1 (measurableSet_singleton 0)).compl
  have hB : MeasurableSet {a : Stage | sigR x a.W ≠ ⊤} := (h1 (measurableSet_singleton ⊤)).compl
  have hC : MeasurableSet {a : Stage | sigR x a.W ≤ a.life} := measurableSet_le h1 measurable_life
  have hI : MeasurableSet {a : Stage | ∀ i : Fin w.right.length, x < w.xR i →
      sigR (w.xR i) a.W ≠ sigR x a.W} := by
    have e : {a : Stage | ∀ i : Fin w.right.length, x < w.xR i →
        sigR (w.xR i) a.W ≠ sigR x a.W} =
        ⋂ i : Fin w.right.length, {a : Stage | x < w.xR i → sigR (w.xR i) a.W ≠ sigR x a.W} := by
      ext a
      simp only [mem_setOf_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun i =>
      (MeasurableSet.const _).imp (measurableSet_eq_fun (h2 i) h1).compl
  exact hA.inter (hB.inter (hC.inter hI))

/-- On a continuous driver started at `0`, `x > 0` is last swallowed at some time iff the
measurable event `Ev` holds. -/
theorem exists_lastSw_iff (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {w : Word}
    (hw : w.ordered) {x : ℝ} (hx : 0 < x) (hxs : x ∈ w.sites .right) :
    (∃ t, LastSw a w .right x t) ↔ (sigR x a.W ≠ 0 ∧ sigR x a.W ≠ ⊤ ∧ sigR x a.W ≤ a.life ∧
      ∀ i : Fin w.right.length, x < w.xR i → sigR (w.xR i) a.W ≠ sigR x a.W) := by
  constructor
  · rintro ⟨t, -, hst, hmax⟩
    obtain ⟨ht0, htl, he⟩ := (swallows_iff_sigR a hW hW0 hx t).1 hst
    refine ⟨by rw [he]; exact ENNReal.coe_ne_zero.2 ht0, by rw [he]; exact ENNReal.coe_ne_top,
      by rw [he]; exact htl, fun i hi heq => ?_⟩
    have hy : 0 < w.xR i := hx.trans hi
    have hsy : a.swallows (w.xR i) t := (swallows_iff_sigR a hW hW0 hy t).2 ⟨ht0, htl, heq.trans he⟩
    have h := hmax (w.xR i) (mem_sites_right.2 ⟨i, rfl⟩) hsy
    rw [abs_of_pos hy, abs_of_pos hx] at h
    linarith
  · rintro ⟨h0, htop, hl, hne⟩
    have he : sigR x a.W = ((sigR x a.W).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
    refine ⟨(sigR x a.W).toNNReal, hxs, (swallows_iff_sigR a hW hW0 hx _).2 ⟨fun h => ?_, ?_, he⟩,
      fun y hy hsy => ?_⟩
    · apply h0
      rw [he, h, ENNReal.coe_zero]
    · rw [← he]; exact hl
    · have hy0 : 0 ≤ y := sites_right_nonneg hw hy
      by_contra hlt
      have hxy : x < y := by
        rw [not_le, abs_of_nonneg hy0, abs_of_pos hx] at hlt
        exact hlt
      obtain ⟨i, rfl⟩ := mem_sites_right.1 hy
      have hs := (swallows_iff_sigR a hW hW0 (hx.trans hxy) _).1 hsy
      exact hne i hxy (hs.2.2.trans he.symm)

/-! ### The core from the runs -/

/-- The deterministic conditions under which a last swallowing of `x` must be ruled out. -/
def Bad (q : ℝ) (w : Word) (x : ℝ) : Prop :=
  w.nearerLegal .right x ∧ 0 < x ∧ crit q < w.cum .right x ∧ -2 < w.cum .right x ∧
    avoid q ≤ w.cum .right x

/-- Stages on which the mark `i` causes no violation. -/
def Safe (q : ℝ) (w : Word) (i : Fin w.right.length) : Set Stage :=
  Good ∩ {a | Bad q w (w.xR i) → a ∉ Ev w (w.xR i)}

theorem measurableSet_safe (q : ℝ) (w : Word) (i : Fin w.right.length) :
    MeasurableSet (Safe q w i) :=
  measurableSet_good.inter ((MeasurableSet.const _).imp (measurableSet_ev w (w.xR i)).compl)

/-- **`N2_7.Core` from the runs**: it suffices to prove the core statement on every run. -/
theorem core_of_runs {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X →
      ∀ᵐ ω ∂e.law, ∀ (x : ℝ) (t : ℝ≥0), LastSw (X ω).toDrive w .right x t →
        w.nearerLegal .right x → 0 < x → crit q < w.cum .right x → -2 < w.cum .right x →
        w.cum .right x < avoid q) :
    Core q w := by
  have hrun : ∀ i, ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X →
      ∀ᵐ ω ∂e.law, X ω ∈ Safe q w i := by
    intro i e X hR
    have hG : ∀ᵐ ω ∂e.law, X ω ∈ Good := by
      obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
      filter_upwards [hae, hE.2.2.2.2] with ω hfg hp
      exact ⟨decide_eq_true ⟨hfg.1.1, hfg.1.2.1⟩, hp.1⟩
    filter_upwards [hG, h e X hR] with ω hg hω
    refine ⟨hg, fun hb hev => ?_⟩
    have hWc : Continuous (X ω).W := (of_decide_eq_true hg.1).1
    obtain ⟨t, ht⟩ := (exists_lastSw_iff (X ω).toDrive hWc hg.2 hw hb.2.1
      (mem_sites_right.2 ⟨i, rfl⟩)).2 hev
    exact absurd (hω _ t ht hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1) (not_lt.2 hb.2.2.2.2)
  have hall : ∀ᵐ a ∂stageLaw q w, ∀ i, a ∈ Safe q w i := by
    rw [ae_all_iff]
    intro i
    obtain ⟨e, X, hR, hX, hmap⟩ := isStageLaw_stageLaw hq hw
    rw [← hmap]
    exact (ae_map_iff hX (p := fun a => a ∈ Safe q w i) (measurableSet_safe q w i)).2
      (hrun i e X hR)
  unfold Core
  filter_upwards [hall] with a ha
  intro x t hl hn hx h1 h2
  obtain ⟨i, rfl⟩ := mem_sites_right.1 hl.1
  by_contra hc
  have hb : Bad q w (w.xR i) := ⟨hn, hx, h1, h2, not_lt.1 hc⟩
  have hg := (ha i).1
  have hWc : Continuous a.W := (of_decide_eq_true hg.1).1
  exact (ha i).2 hb ((exists_lastSw_iff a.toDrive hWc hg.2 hw hx hl.1).1 ⟨t, hl⟩)

end IGBlueprint.Lib.N2_7Life
