import IGBlueprint.Lib.N76_5Loops
import IGBlueprint.Lib.N76_4Totals
import IGBlueprint.Lib.N76_4Reverse

/-! Fact `ExhaustingLoops` of 76.5: overlapping beads at late times under the bridge follow from
overlapping beads at early times under the wedge and the reversibility of the bridge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4 IGBlueprint.Lib.N76_4Poisson

/-- Under the bridge, overlapping beads occur at times arbitrarily close to `T`. -/
def BridgeLateOverlaps : Prop :=
  ∀ (γ W T ℓ : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) → T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
  ∀ (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ), quantumWedge γ W P → hasBeadDensities γ P q →
  ∀ R, bridgeBeads γ T ℓ P q R → ∀ᵐ D ∂ R, LateOverlaps γ D T

theorem exhaustingLoops_of (h : BridgeLateOverlaps) : ExhaustingLoops := by
  intro γ W T ℓ hγ hW hT hℓ P q hP hq R hR A hA
  filter_upwards [h γ W T ℓ hγ hW hT hℓ P q hP hq R hR, hR.2.1, hA] with D hlate hD hAD
  intro E hw
  exact loops_of_welding hw hAD.1 hD.2 (lt_of_lt_of_le one_pos hℓ.1)
    (lt_of_lt_of_le one_pos hT.1) hlate

/-- Overlapping beads occur at times arbitrarily close to `0`. -/
def EarlyOverlaps (γ : ℝ) (D : BeadSequence) : Prop :=
  ∀ t > (0:ℝ), ∃ n, (D n).1 ∈ Ioo 0 t ∧ Straddles γ D n

def WedgeEarlyOverlaps : Prop :=
  ∀ (γ W : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
  ∀ P : Measure BeadSequence, quantumWedge γ W P → ∀ᵐ D ∂P, EarlyOverlaps γ D

def BridgeReverses : Prop :=
  ∀ (γ W T ℓ : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) → T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
  ∀ (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ), quantumWedge γ W P → hasBeadDensities γ P q →
  ∀ R, bridgeBeads γ T ℓ P q R →
    AEMeasurable (revBeads T) R ∧ bridgeBeads γ T ℓ P q (R.map (revBeads T))

/-! ### A countable description of an overlap before a time, read off the point measure -/

/-- The shore length of the points of `μ` before the time `t`. -/
def massBefore (γ : ℝ) (s : Side) (t : ℝ) (μ : Measure (ℝ × Fld quantumStrip)) : ℝ≥0∞ :=
  IGBlueprint.Lib.N76_4Poisson.mass γ s (μ.restrict (Iio t ×ˢ univ))

theorem measurable_massBefore (γ : ℝ) (s : Side) (t : ℝ) : Measurable (massBefore γ s t) :=
  (IGBlueprint.Lib.N76_4Poisson.measurable_mass γ s).comp (measurable_restrict (measurableSet_Iio.prod MeasurableSet.univ))

theorem massBefore_config (γ : ℝ) (s : Side) {t t0 : ℝ} (ht : t ≤ t0) (D : BeadSequence) :
    massBefore γ s t (bridgeConfiguration t0 D) = sideMass γ D s (Ioo 0 t) := by
  have e : Iio t ×ˢ univ ∩ Ioo 0 t0 ×ˢ (univ : Set (Fld quantumStrip)) = Ioo 0 t ×ˢ univ := by
    rw [prod_inter_prod, univ_inter]
    congr 1
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le ht⟩⟩
  rw [← IGBlueprint.Lib.N76_4Poisson.mass_part γ s D measurableSet_Ioo]
  unfold massBefore
  rw [config_part, part, part,
    Measure.restrict_restrict (measurableSet_Iio.prod MeasurableSet.univ), e]

def LowAt (γ : ℝ) (a t : ℝ) (μ : Measure (ℝ × Fld quantumStrip)) : Prop :=
  massBefore γ .left t μ ≤ ENNReal.ofReal a ∧ massBefore γ .right t μ ≤ ENNReal.ofReal a

def HighAt (γ : ℝ) (b t : ℝ) (μ : Measure (ℝ × Fld quantumStrip)) : Prop :=
  ENNReal.ofReal b ≤ massBefore γ .left t μ ∧ ENNReal.ofReal b ≤ massBefore γ .right t μ

def Crossing (γ t0 : ℝ) (μ : Measure (ℝ × Fld quantumStrip)) : Prop :=
  ∃ a b : ℚ, (0 ≤ a ∧ a < b) ∧
    (∀ s : ℚ, (s:ℝ) ∈ Ioo 0 t0 → LowAt γ a s μ ∨ HighAt γ b s μ) ∧
    ∃ s : ℚ, (s:ℝ) ∈ Ioo 0 t0 ∧ HighAt γ b s μ

theorem measurableSet_crossing (γ t0 : ℝ) : MeasurableSet {μ | Crossing γ t0 μ} := by
  have hlow : ∀ a t : ℝ, MeasurableSet {μ | LowAt γ a t μ} := fun a t =>
    (measurableSet_le (measurable_massBefore _ _ _) measurable_const).inter
      (measurableSet_le (measurable_massBefore _ _ _) measurable_const)
  have hhigh : ∀ b t : ℝ, MeasurableSet {μ | HighAt γ b t μ} := fun b t =>
    (measurableSet_le measurable_const (measurable_massBefore _ _ _)).inter
      (measurableSet_le measurable_const (measurable_massBefore _ _ _))
  have e : {μ | Crossing γ t0 μ} = ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : 0 ≤ a ∧ a < b),
      (⋂ s : ℚ, ⋂ (_ : (s:ℝ) ∈ Ioo 0 t0), {μ | LowAt γ a s μ} ∪ {μ | HighAt γ b s μ}) ∩
        ⋃ s : ℚ, ⋃ (_ : (s:ℝ) ∈ Ioo 0 t0), {μ | HighAt γ b s μ} := by
    ext μ
    simp only [Crossing, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union,
      exists_prop]
  rw [e]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => (hlow _ _).union (hhigh _ _)
  · exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hhigh _ _

theorem crossing_of_straddles {γ t0 : ℝ} {D : BeadSequence} {n : ℕ} (hn : (D n).1 ∈ Ioo 0 t0)
    (hs : Straddles γ D n) : Crossing γ t0 (bridgeConfiguration t0 D) := by
  have h0 : 0 ≤ max (before γ D .left n) (before γ D .right n) :=
    le_max_of_le_left ENNReal.toReal_nonneg
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hs
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  have ha0 : (0:ℝ) ≤ a := h0.trans ha1.le
  have hup : ∀ s, sideMass γ D s (Ioc 0 (D n).1) ≠ ⊤ ∧ (b:ℝ) < upTo γ D s n := by
    intro s
    have h1 : (b:ℝ) < upTo γ D s n := by
      cases s
      · exact hb2.trans_le (min_le_left _ _)
      · exact hb2.trans_le (min_le_right _ _)
    refine ⟨fun h => ?_, h1⟩
    unfold upTo at h1
    rw [h, ENNReal.toReal_top] at h1
    linarith
  have hlow : ∀ s, sideMass γ D s (Ioo 0 (D n).1) ≤ ENNReal.ofReal a := by
    intro s
    have h1 : before γ D s n < a := by
      cases s
      · exact (le_max_left _ _).trans_lt ha1
      · exact (le_max_right _ _).trans_lt ha1
    have hfin : sideMass γ D s (Ioo 0 (D n).1) ≠ ⊤ :=
      ne_top_of_le_ne_top (hup s).1 (sideMass_mono γ D s Ioo_subset_Ioc_self)
    exact (ENNReal.le_ofReal_iff_toReal_le hfin ha0).2 h1.le
  have hhigh : ∀ s, ENNReal.ofReal b ≤ sideMass γ D s (Ioc 0 (D n).1) := fun s =>
    (ENNReal.ofReal_le_iff_le_toReal (hup s).1).2 (hup s).2.le
  have hbig : ∀ t : ℝ, (D n).1 < t → t ≤ t0 → HighAt γ b t (bridgeConfiguration t0 D) := by
    intro t h1 h2
    unfold HighAt
    rw [massBefore_config γ _ h2, massBefore_config γ _ h2]
    exact ⟨(hhigh _).trans (sideMass_mono γ D _ fun x hx => ⟨hx.1, hx.2.trans_lt h1⟩),
      (hhigh _).trans (sideMass_mono γ D _ fun x hx => ⟨hx.1, hx.2.trans_lt h1⟩)⟩
  refine ⟨a, b, ⟨by exact_mod_cast ha0, by exact_mod_cast hb1⟩, fun s hsm => ?_, ?_⟩
  · rcases le_or_gt (s:ℝ) (D n).1 with h | h
    · refine Or.inl ?_
      unfold LowAt
      rw [massBefore_config γ _ hsm.2.le, massBefore_config γ _ hsm.2.le]
      exact ⟨(sideMass_mono γ D _ (Ioo_subset_Ioo_right h)).trans (hlow _),
        (sideMass_mono γ D _ (Ioo_subset_Ioo_right h)).trans (hlow _)⟩
    · exact Or.inr (hbig _ h hsm.2.le)
  · obtain ⟨s, h1, h2⟩ := exists_rat_btwn hn.2
    exact ⟨s, ⟨hn.1.trans h1, h2⟩, hbig _ h1 h2.le⟩

/-- The shore lengths as a measure on the times. -/
def sideMeasure (γ : ℝ) (D : BeadSequence) (s : Side) : Measure ℝ :=
  Measure.sum fun m => (D m).2.length γ s univ • Measure.dirac (D m).1

theorem sideMeasure_apply (γ : ℝ) (D : BeadSequence) (s : Side) {S : Set ℝ}
    (hS : MeasurableSet S) : sideMeasure γ D s S = sideMass γ D s S := by
  rw [sideMeasure, Measure.sum_apply _ hS]
  refine tsum_congr fun m => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases h : (D m).1 ∈ S <;> simp [h]

theorem straddles_of_crossing {γ t0 : ℝ} {D : BeadSequence}
    (hfin : ∀ s, sideMass γ D s (Ioo 0 t0) ≠ ⊤)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 t0})
    (h : Crossing γ t0 (bridgeConfiguration t0 D)) :
    ∃ n, (D n).1 ∈ Ioo 0 t0 ∧ Straddles γ D n := by
  obtain ⟨a, b, ⟨ha0, hab⟩, hall, s0, hs0, hhigh0⟩ := h
  have ha0' : (0:ℝ) ≤ a := by exact_mod_cast ha0
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hb0 : (0:ℝ) < b := ha0'.trans_lt hab'
  have hab'' : ENNReal.ofReal a < ENNReal.ofReal b := (ENNReal.ofReal_lt_ofReal_iff hb0).2 hab'
  set B : Set ℝ := {x | ∃ s : ℚ, (s:ℝ) = x ∧ x ∈ Ioo 0 t0 ∧
    HighAt γ b x (bridgeConfiguration t0 D)} with hB
  have hBne : B.Nonempty := ⟨s0, s0, rfl, hs0, hhigh0⟩
  have hBbdd : BddBelow B := ⟨0, fun x ⟨_, _, hx, _⟩ => hx.1.le⟩
  set τ := sInf B with hτ
  have hτ0 : τ < t0 := (csInf_le hBbdd ⟨s0, rfl, hs0, hhigh0⟩).trans_lt hs0.2
  have hbelow : ∀ s, sideMass γ D s (Ioo 0 τ) ≤ ENNReal.ofReal a := by
    intro s
    unfold sideMass
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    set F' := F.filter fun m => (D m).1 ∈ Ioo 0 τ with hF'
    rcases F'.eq_empty_or_nonempty with he | hne
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun m hm => ?_) zero_le
      refine if_neg fun hmem => ?_
      have : m ∈ F' := Finset.mem_filter.2 ⟨hm, hmem⟩
      rw [he] at this
      exact Finset.notMem_empty _ this
    · obtain ⟨m0, hm0, hmax⟩ := F'.exists_max_image (fun m => (D m).1) hne
      have hm0' := (Finset.mem_filter.1 hm0).2
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hm0'.2
      have hr : (r:ℝ) ∈ Ioo 0 t0 := ⟨hm0'.1.trans hr1, hr2.trans hτ0⟩
      have hlowr : LowAt γ a r (bridgeConfiguration t0 D) := by
        rcases hall r hr with h | h
        · exact h
        · exact absurd (csInf_le hBbdd ⟨r, rfl, hr, h⟩) hr2.not_ge
      have h1 : sideMass γ D s (Ioo 0 r) ≤ ENNReal.ofReal a := by
        unfold LowAt at hlowr
        rw [massBefore_config γ _ hr.2.le, massBefore_config γ _ hr.2.le] at hlowr
        cases s
        · exact hlowr.1
        · exact hlowr.2
      refine le_trans ?_ h1
      refine le_trans (Finset.sum_le_sum fun m hm => ?_) (ENNReal.sum_le_tsum F)
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd ⟨h2.1, (hmax m (Finset.mem_filter.2 ⟨hm, h2⟩)).trans_lt hr1⟩ h3
      · exact zero_le
      · exact le_rfl
  have habove : ∀ s, ENNReal.ofReal b ≤ sideMass γ D s (Ioc 0 τ) := by
    intro s
    set S : ℕ → Set ℝ := fun k => Ioo 0 (min (τ + 1/((k:ℝ)+1)) t0) with hS
    have hτnn : 0 ≤ τ := le_csInf hBne fun x ⟨_, _, hx, _⟩ => hx.1.le
    have hSI : ⋂ k, S k = Ioc 0 τ := by
      ext x
      simp only [hS, mem_iInter, mem_Ioo, mem_Ioc, lt_min_iff]
      constructor
      · intro h
        refine ⟨(h 0).1, le_of_forall_pos_lt_add fun ε hε => ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        linarith [(h k).2.1]
      · intro h k
        have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
        exact ⟨h.1, by linarith [h.2], h.2.trans_lt hτ0⟩
    have hSge : ∀ k, ENNReal.ofReal b ≤ sideMeasure γ D s (S k) := by
      intro k
      have h1 : τ < min (τ + 1/((k:ℝ)+1)) t0 := by
        have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
        exact lt_min (by linarith) hτ0
      obtain ⟨y, ⟨_, _, hy, hyh⟩, hylt⟩ := exists_lt_of_csInf_lt hBne h1
      rw [sideMeasure_apply γ D s measurableSet_Ioo]
      refine le_trans ?_ (sideMass_mono γ D s (Ioo_subset_Ioo_right hylt.le))
      unfold HighAt at hyh
      rw [massBefore_config γ _ hy.2.le, massBefore_config γ _ hy.2.le] at hyh
      cases s
      · exact hyh.1
      · exact hyh.2
    have hanti : Antitone S := fun i j hij => by
      refine Ioo_subset_Ioo_right (min_le_min_right _ ?_)
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      gcongr
    have h1 := tendsto_measure_iInter_atTop (μ := sideMeasure γ D s) (s := S)
      (fun _ => measurableSet_Ioo.nullMeasurableSet) hanti
      ⟨0, by
        rw [sideMeasure_apply γ D s measurableSet_Ioo]
        exact ne_top_of_le_ne_top (hfin s)
          (sideMass_mono γ D s (Ioo_subset_Ioo_right (min_le_right _ _)))⟩
    rw [hSI, sideMeasure_apply γ D s measurableSet_Ioc] at h1
    exact ge_of_tendsto' h1 hSge
  have hatom : ∃ n, (D n).1 = τ ∧ 0 < τ := by
    by_contra hno
    have e : sideMass γ D .left (Ioc 0 τ) = sideMass γ D .left (Ioo 0 τ) := by
      refine tsum_congr fun m => ?_
      have e1 : (D m).1 ∈ Ioc 0 τ ↔ (D m).1 ∈ Ioo 0 τ :=
        ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 fun e => hno ⟨m, e, e ▸ h.1⟩⟩, fun h => ⟨h.1, h.2.le⟩⟩
      by_cases h : (D m).1 ∈ Ioo 0 τ <;> simp [e1, h]
    have := (habove .left).trans (e ▸ hbelow .left)
    exact this.not_gt hab''
  obtain ⟨n, hn, hτpos⟩ := hatom
  have hnm : (D n).1 ∈ Ioo 0 t0 := by rw [hn]; exact ⟨hτpos, hτ0⟩
  have hbef : ∀ s, before γ D s n ≤ a := by
    intro s
    unfold before
    rw [hn]
    exact ENNReal.toReal_le_of_le_ofReal ha0' (hbelow s)
  have haft : ∀ s, (b:ℝ) ≤ upTo γ D s n := by
    intro s
    unfold upTo
    rw [hn]
    have hf : sideMass γ D s (Ioc 0 τ) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin s) (sideMass_mono γ D s fun x hx => ⟨hx.1, hx.2.trans_lt hτ0⟩)
    exact (ENNReal.ofReal_le_iff_le_toReal hf).1 (habove s)
  refine ⟨n, hnm, ?_⟩
  unfold Straddles
  exact (max_le (hbef _) (hbef _)).trans_lt (hab'.trans_le (le_min (haft _) (haft _)))

/-! ### From the wedge to the bridge -/

theorem bridge_early (hE : WedgeEarlyOverlaps) {γ W T ℓ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hW : W ∈ Ioo 0 (γ^2/2)) (hT : 0 < T) {P : Measure BeadSequence} {q : ℝ → ℝ × ℝ → ℝ}
    (hP : quantumWedge γ W P) {R : Measure BeadSequence} (hR : bridgeBeads γ T ℓ P q R) :
    ∀ᵐ D ∂ R, EarlyOverlaps γ D := by
  have h1 : ∀ k : ℕ, ∀ᵐ D ∂ R, Crossing γ (T/((k:ℝ)+2)) (bridgeConfiguration (T/((k:ℝ)+2)) D) := by
    intro k
    set t0 := T/((k:ℝ)+2) with ht0
    have ht0m : t0 ∈ Ioo 0 T := by
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      refine ⟨by positivity, ?_⟩
      rw [ht0, div_lt_iff₀ (by positivity)]
      nlinarith
    have hm := config_measurable t0
    have hPc : ∀ᵐ μ ∂P.map (bridgeConfiguration t0), Crossing γ t0 μ := by
      rw [ae_map_iff hm.aemeasurable (measurableSet_crossing γ t0)]
      filter_upwards [hE γ W hγ hW P hP] with D hD
      obtain ⟨n, hn, hs⟩ := hD t0 ht0m.1
      exact crossing_of_straddles hn hs
    have hRc : ∀ᵐ μ ∂ R.map (bridgeConfiguration t0), Crossing γ t0 μ := by
      rw [hR.2.2 t0 ht0m]
      exact (Measure.AbsolutelyContinuous.map (withDensity_absolutelyContinuous P _) hm).ae_le hPc
    exact ae_of_ae_map hm.aemeasurable hRc
  filter_upwards [ae_all_iff.2 h1, hR.2.1] with D hD hmass
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (T/t)
  set t0 := T/((k:ℝ)+2) with ht0
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have htT : t0 ≤ T := by
    rw [ht0, div_le_iff₀ (by positivity)]
    nlinarith
  have htt : t0 < t := by
    rw [ht0, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht] at hk
    nlinarith
  have hfin : ∀ s, sideMass γ D s (Ioo 0 t0) ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top (by rw [hmass.1 s]; exact ENNReal.ofReal_ne_top)
      (sideMass_mono γ D s (Ioo_subset_Ioo_right htT))
  have hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 t0} :=
    hmass.2.mono fun n hn => Ioo_subset_Ioo_right htT hn
  obtain ⟨n, hn, hs⟩ := straddles_of_crossing hfin hinj (hD k)
  exact ⟨n, Ioo_subset_Ioo_right htt.le hn, hs⟩

/-! ### Reversal -/

theorem lateOverlaps_of_rev {γ T ℓ : ℝ} {D : BeadSequence} (hT : 0 < T) (hℓ : 0 ≤ ℓ)
    (htot : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (h : EarlyOverlaps γ (revBeads T D)) : LateOverlaps γ D T := by
  intro t ht
  obtain ⟨n, hn, hs⟩ := h (T - max t 0) (sub_pos.2 (max_lt ht hT))
  set s := (D n).1 with hsn
  have hn' : T - s ∈ Ioo 0 (T - max t 0) := hn
  have hsm : s ∈ Ioo 0 T := by
    have := le_max_right t 0
    exact ⟨by linarith [hn'.2], by linarith [hn'.1]⟩
  refine ⟨n, hsm, (le_max_left t 0).trans_lt (by linarith [hn'.2]), ?_⟩
  have hfin : ∀ side (X : Set ℝ), X ⊆ Ioo 0 T → sideMass γ D side X ≠ ⊤ := fun side X hX =>
    ne_top_of_le_ne_top (by rw [htot side]; exact ENNReal.ofReal_ne_top)
      (sideMass_mono γ D side hX)
  have split : ∀ (side : Side) (X Y : Set ℝ), Disjoint X Y → X ∪ Y = Ioo 0 T →
      (sideMass γ D side X).toReal + (sideMass γ D side Y).toReal = ℓ := by
    intro side X Y hd hu
    rw [← ENNReal.toReal_add (hfin side X (hu ▸ subset_union_left))
      (hfin side Y (hu ▸ subset_union_right)), ← sideMass_union γ D side hd, hu, htot,
      ENNReal.toReal_ofReal hℓ]
  have hb : ∀ side, before γ (revBeads T D) side n = ℓ - upTo γ D side.opp n := by
    intro side
    have e : sideMass γ (revBeads T D) side (Ioo 0 (T - s)) =
        sideMass γ D side.opp (Ioo s T) :=
      sideMass_rev γ T D side fun x => by
        simp only [mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have h1 := split side.opp (Ioc 0 s) (Ioo s T)
      (disjoint_left.2 fun x h1 h2 => h1.2.not_gt h2.1) (Ioc_union_Ioo_eq_Ioo hsm.1.le hsm.2)
    show (sideMass γ (revBeads T D) side (Ioo 0 (T - s))).toReal = _
    rw [e]
    show _ = ℓ - (sideMass γ D side.opp (Ioc 0 s)).toReal
    linarith
  have hu : ∀ side, upTo γ (revBeads T D) side n = ℓ - before γ D side.opp n := by
    intro side
    have e : sideMass γ (revBeads T D) side (Ioc 0 (T - s)) =
        sideMass γ D side.opp (Ico s T) :=
      sideMass_rev γ T D side fun x => by
        simp only [mem_Ioc, mem_Ico]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have h1 := split side.opp (Ioo 0 s) (Ico s T)
      (disjoint_left.2 fun x h1 h2 => h1.2.not_ge h2.1) (Ioo_union_Ico_eq_Ioo hsm.1 hsm.2.le)
    show (sideMass γ (revBeads T D) side (Ioc 0 (T - s))).toReal = _
    rw [e]
    show _ = ℓ - (sideMass γ D side.opp (Ioo 0 s)).toReal
    linarith
  unfold Straddles at hs ⊢
  rw [hb, hb, hu, hu] at hs
  simp only [Side.opp, max_lt_iff, lt_min_iff] at hs ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem bridgeLateOverlaps_of (hE : WedgeEarlyOverlaps) (hrev : BridgeReverses) :
    BridgeLateOverlaps := by
  intro γ W T ℓ hγ hW hT hℓ P q hP hq R hR
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT.1
  have hr := hrev γ W T ℓ hγ hW hT hℓ P q hP hq R hR
  have h1 := bridge_early hE hγ hW hT0 hP hr.2
  filter_upwards [ae_of_ae_map hr.1 h1, hR.2.1] with D hD hmass
  exact lateOverlaps_of_rev hT0 (zero_le_one.trans hℓ.1) hmass.1 hD

end IGBlueprint.N765
