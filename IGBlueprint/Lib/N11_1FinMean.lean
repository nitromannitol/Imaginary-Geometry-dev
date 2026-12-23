import IGBlueprint.Lib.N11_1FinRecB
import IGBlueprint.Lib.N4_1DiffStop
import IGBlueprint.Lib.N4_1DiffMean
import IGBlueprint.Lib.N4_1DiffTwo
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit

/-! # Node 11.1: the conditional mean is a limit of the active means at late times -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinRec

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Kernel IGBlueprint.Lib.N11_1FinKer
open IGBlueprint.Lib.N11_1FinHit IGBlueprint.Lib.N11_1FinMar
open IGBlueprint.Lib.N2_2Integrand (filt meanD integrand goodSet drvW drvζ meanD_apply cmT)
open IGBlueprint.Lib.N2_2Adapt (testPk pkW)
open IGBlueprint.Lib.N4_1Diff hiding ev_of_good
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

/-- A connected set off the trace is swallowed at once. -/
theorem disj {a : Stage} (ha : a.generated) {K : Set ℂ} (hK : IsPreconnected K) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hKt : K ⊆ IGBlueprint.H \ a.track t) {z : ℂ} (hzK : z ∈ K)
    (hz : z ∉ a.toDrive.hull t) : Disjoint K (a.toDrive.hull t) := by
  obtain ⟨⟨x, hx, hcomp⟩, -⟩ := ha.1.2.2 t ht
  have hz' : z ∈ connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 t) x := by
    rw [hcomp]; exact ⟨(hKt hzK).1, hz⟩
  have hsub : K ⊆ connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 t) z :=
    hK.subset_connectedComponentIn hzK hKt
  rw [← connectedComponentIn_eq hz'] at hsub
  exact Set.disjoint_left.2 fun y hy hy' => (hcomp ▸ hsub hy : y ∈ QuantumZipper.H \ _).2 hy'

/-- The curves which are not in `G` do not visit `O`. -/
def Off (G : Set Curve) (O : Set ℂ) : Prop := ∀ c : Curve, c ∉ G → Disjoint (pt '' O) c.trace

theorem Off.track {G : Set Curve} {O : Set ℂ} (hO : Off G O) (hOo : IsOpen O)
    (hOH : O ⊆ QuantumZipper.H) (hup : Upward G)
    {a : Stage} (ha : Reg a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ stop G a) : Disjoint O (a.track t) := by
  have hη := N4_3Start.eta_continuous ha.gen
  have h1 : ∀ s : ℝ≥0, s < t → a.η s ∉ O := by
    intro s hs h
    have hs' : (s : ℝ≥0∞) < stop G a := (ENNReal.coe_lt_coe.2 hs).trans_le ht
    have h2 := hO _ (notMem_of_lt_hit hup ha (hs'.trans_le (min_le_left _ _))
      (hs'.trans_le (min_le_right _ _)))
    rw [N4_6PrefixGeom.trace_segment_generated ha.gen] at h2
    exact Set.disjoint_left.1 h2 ⟨_, h, rfl⟩ ⟨_, ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩
  rw [Set.disjoint_right]
  rintro _ ⟨s, hs, rfl⟩ h
  rcases hs.2.lt_or_eq with hst | rfl
  · exact h1 s hst h
  · rcases eq_or_ne s 0 with rfl | h0
    · have h2 : 0 < (a.η 0).im := hOH h
      rw [ha.gen.1.1] at h2
      exact lt_irrefl 0 h2
    · have h2 : ∀ᶠ r in 𝓝[<] s, a.η r ∈ O :=
        (hη.continuousAt.mono_left nhdsWithin_le_nhds).eventually (hOo.mem_nhds h)
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      obtain ⟨r, hr, hr'⟩ := (h2.and self_mem_nhdsWithin).exists
      exact h1 r hr' hr

/-- Times up to the record, before the swallowing of `K`, which come close to the last one. -/
structure Late (K : Set ℂ) (a : Stage) (S : ℝ≥0∞) (s : ℕ → ℝ≥0) : Prop where
  le : ∀ j, (s j : ℝ≥0∞) ≤ S
  lt : ∀ j, (s j : ℝ≥0∞) < a.life
  off : ∀ j, Disjoint K (a.toDrive.hull (s j))
  late : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ S → (t : ℝ≥0∞) < a.life → Disjoint K (a.toDrive.hull t) →
    ∀ᶠ j in atTop, t ≤ s j

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem hasMean_of {hE : Ev k w P F X β} {σ : Ω → ℝ≥0}
    {hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)} {φ : HTest} {m : Ω → ℝ}
    (hm : MeanAt hE σ hσ φ m) : HasMean k w P X β σ φ m := by
  refine (tendsto_predictableSum_ev hE hσ φ).congr_right ?_
  filter_upwards [hm.eq] with ω h
  rw [h, meanD_apply]
  show _ = against (w.mean k) φ - (against (w.mean k) φ - _)
  ring

theorem cmT_eq {T : Ω → ℝ≥0} {φ : HTest} {ω : Ω} (hW : Continuous (X ω).W)
    (h : Disjoint (tsupport φ) ((X ω).toDrive.hull (T ω))) :
    cmT k w X T φ ω = ∫ z, activeMean k w (X ω) (T ω) z * φ z := by
  unfold cmT activeMean
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  have hz1 : z ∈ tsupport φ := subset_tsupport _ hz
  have h1 : (X ω).toDrive.centered (T ω) z ∈ QuantumZipper.H :=
    im_centered_pos hW (φ.tsupport_subset hz1) (Set.disjoint_left.1 h hz1)
  have h2 := eqOn_uExt k w X ω (T ω) h1
  show (N2_2Integrand.uExt k w X ω (T ω) ((X ω).toDrive.centered (T ω) z) - _) * φ z =
    (((X ω).reword w (T ω)).mean k ((X ω).toDrive.centered (T ω) z) - _) * φ z
  rw [h2]
  rfl

/-- **The conditional mean at a finite stop from the active means.** -/
theorem exists_late (hk : 0 < k) (hw : w.ready) (hG : Good k w P F X β) {G : Set Curve}
    (hup : Upward G) {O K : Set ℂ} (hO : Off G O) (hOo : IsOpen O) (hOH : O ⊆ QuantumZipper.H)
    (hK : IsCompact K) (hKp : IsPreconnected K) (hKO : K ⊆ O) (hKn : K.Nonempty) {φ : HTest}
    (hφ : tsupport φ ⊆ K) (n : ℕ) {M : Ω → ℝ}
    (hM : MeanAt (ev_of_good hG) (fun ω => stopN G n (X ω)) (stops hk hw hG hup n) φ M) :
    ∀ᵐ ω ∂P, ∃ s : ℕ → ℝ≥0, Late K (X ω) (stopN G n (X ω) : ℝ≥0∞) s ∧
      Tendsto (fun j => ∫ z, activeMean k w (X ω) (s j) z * φ z) atTop (𝓝 (M ω)) := by
  have hP : IsProbabilityMeasure P := hG.evol.1
  have hE := ev_of_good hG
  have hσ := stops hk hw hG hup n
  obtain ⟨T, hT, hTl⟩ := exists_guard_levels hE hk hw
  have hKH := hKO.trans hOH
  let S : ℕ → Ω → ℝ≥0 := fun j ω => min (T j K ω) (stopN G n (X ω))
  have hSs : ∀ j, IsStoppingTime (filt F P) (N2_2Integrand.stopE (S j)) := fun j => by
    have h1 := (hT j K hK hKH).1.min hσ
    exact h1
  have hS : ∀ j, Guard P F w X β K (S j) := fun j =>
    (hT j K hK hKH).inf hKH hE (hSs j) (Eventually.of_forall fun ω => min_le_left _ _)
  have hlim := tendsto_sum_cmT (ι := fun _ => Unit) (ψ := fun _ _ => φ) (T := fun j _ => S j)
    hE hk hσ (hasMean_of hM) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun j _ => (hS j).isProt hE hφ) (fun j _ => Eventually.of_forall fun ω => min_le_right _ _) ?_
  · obtain ⟨ns, hns, hae⟩ := hlim.exists_seq_tendsto_ae
    have hsafe : ∀ᵐ ω ∂P, ∀ j, (S j ω : ℝ≥0∞) < (X ω).life ∧
        Disjoint K ((X ω).toDrive.hull (S j ω)) := by
      refine ae_all_iff.2 fun j => ?_
      obtain ⟨-, δ, R, N, hδ, h1⟩ := hS j
      filter_upwards [h1, ae_reg hk hw hG] with ω h2 h3
      refine ⟨h2.1, Set.disjoint_left.2 fun z hz => ?_⟩
      exact (YuanCorollary13.not_mem_fwdHull_iff (continuous_realDriver h3.cont)
        (S j ω).coe_nonneg (hKH hz)).2 (h2.2.2.2 z hz).1
    filter_upwards [hae, hsafe, hTl, ae_reg hk hw hG] with ω h1 h2 h3 h4
    refine ⟨fun j => S (ns j) ω, ⟨fun j => ENNReal.coe_le_coe.2 (min_le_right _ _),
      fun j => (h2 _).1, fun j => (h2 _).2, fun t ht htl htK => ?_⟩, ?_⟩
    · obtain ⟨N, hN⟩ := h3 t htl K hK hKH htK
      filter_upwards [hns.tendsto_atTop.eventually_ge_atTop N] with j hj
      exact le_min (hN _ hj K subset_rfl) (ENNReal.coe_le_coe.1 ht)
    · refine h1.congr fun j => ?_
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact cmT_eq h4.cont ((h2 _).2.mono_left hφ)
  · filter_upwards [hTl, ae_reg hk hw hG] with ω h3 h4 u hu huσ z hz hpk
    have hzK : z ∈ K := hφ (subset_tsupport _ hz)
    have hu' : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.le
    have huσ' : u.toNNReal < stopN G n (X ω) := by
      rw [← NNReal.coe_lt_coe, hu']; exact huσ
    have h5 : z ∉ (X ω).toDrive.hull u.toNNReal ∧ (u.toNNReal : ℝ≥0∞) < (X ω).life := by
      unfold pkW at hpk
      split_ifs at hpk with hc
      · obtain ⟨-, hc1, hc2⟩ := hc
        refine ⟨fun hh => hpk ?_, hc1⟩
        unfold N2_2Green.pk
        refine ite_eq_right fun h6 => ?_
        have h7 := hh.2
        rw [hu'] at h7
        simp only [max_eq_left hu.le] at h6
        exact absurd h6 (not_lt.2 h7)
      · exact absurd rfl hpk
    obtain ⟨t, htu, htσ⟩ := exists_between huσ'
    obtain ⟨v, hv1, hv2, hv3⟩ := exists_gt_notMem_hull htu (hKH hzK) h5.1
    have hvS : (v : ℝ≥0∞) ≤ stop G (X ω) :=
      (ENNReal.coe_le_coe.2 (hv2.le.trans htσ.le)).trans (stopN_le G n _)
    have hvl : (v : ℝ≥0∞) < (X ω).life := (ENNReal.coe_lt_coe.2 (hv2.trans htσ)).trans_le
      ((stopN_le G n _).trans (stop_le_life G _))
    have h6 := disj h4.gen hKp hvl (fun y hy => ⟨hKH hy, fun h =>
      Set.disjoint_left.1 (hO.track hOo hOH hup h4 hvS) (hKO hy) h⟩) hzK hv3
    obtain ⟨N, hN⟩ := h3 v hvl K hK hKH h6
    filter_upwards [eventually_ge_atTop N] with j hj i _
    have h7 : v ≤ S j ω := le_min (hN _ hj K subset_rfl) (hv2.trans htσ).le
    rw [← hu']
    exact NNReal.coe_lt_coe.2 (hv1.trans_le h7)

end IGBlueprint.Lib.N11_1FinRec
