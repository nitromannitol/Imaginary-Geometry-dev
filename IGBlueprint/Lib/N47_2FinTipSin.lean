import IGBlueprint.Lib.N43_1FinFut
import IGBlueprint.Lib.N15_1RetF
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N36_2FinSyn

/-!
# Node 47.2, points of the chord that are visited in one short window only: deterministic part

`SV S F`: in every time window the curve `F` has a point in the set `S` which it does not visit outside the
window. The property passes to the clock of the curve (`sv_ofFun`) and to images (`sv_map`), and it is measurable
(`measurableSet_sv`). `sv_stage`: it holds for the path of a stage of infinite lifetime whose restarted paths at a dense
set of times do not return to their start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (phr phr_zero phr_one phr_mem run_phr monotone_phr)
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PathTip IGBlueprint.Lib.N4_6Zip

local notation "I" => unitInterval

/-- In every window there is a point of the set `S` that is not visited outside the window. -/
def SV (S : Set Sph) (F : ℝ → Sph) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
  ∃ t ∈ Ioo a b, F t ∈ S ∧ F t ∉ F '' Icc 0 a ∧ F t ∉ F '' Icc b 1

/-- `SV` on the clock of the curve. -/
theorem sv_ofFun {S : Set Sph} {F : ℝ → Sph} (hF : ContinuousOn F I) (h : SV S F) : SV S (Curve.ofFun F).run := by
  obtain ⟨p, hp, he⟩ := N36_2Fin.exists_raw hF
  have hne : ∃ t : ℝ, t ∈ I ∧ F t ≠ F 0 := by
    obtain ⟨t, ht, -, h2, -⟩ := h 0 1 le_rfl one_pos le_rfl
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, fun e => h2 ⟨0, ⟨le_rfl, le_rfl⟩, e.symm⟩⟩
  have hL : 0 < Curve.clock p 1 := by
    obtain ⟨t, ht, h1⟩ := hne
    rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h2 | h2
    · exact h2
    · refine absurd ?_ h1
      have h3 := N6_2.const_of_clock_one h2.symm ⟨t, ht⟩
      rw [hp, hp] at h3
      exact h3
  have hr : ∀ x ∈ I, (Curve.ofFun F).run (phr p x) = F x := fun x hx => by
    rw [he, run_phr hL, projIcc_of_mem zero_le_one hx, hp]
  have hs : ∀ y ∈ I, ∃ x ∈ I, phr p x = y := fun y hy =>
    intermediate_value_Icc zero_le_one (StrongMarkov.continuous_phr p).continuousOn
      (show y ∈ Icc (phr p 0) (phr p 1) by rw [phr_zero hL, phr_one hL]; exact hy)
  intro a b ha hab hb
  obtain ⟨x, hx, rfl⟩ := hs a ⟨ha, hab.le.trans hb⟩
  obtain ⟨y, hy, rfl⟩ := hs b ⟨ha.trans hab.le, hb⟩
  have hxy : x < y := by
    by_contra hn
    exact absurd (monotone_phr p (not_lt.1 hn)) (not_le.2 hab)
  obtain ⟨t, ht, h1, h2, h3⟩ := h x y hx.1 hxy hy.2
  have htI : t ∈ I := ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
  have e := hr t htI
  refine ⟨phr p t, ⟨lt_of_le_of_ne (monotone_phr p ht.1.le) fun h4 => ?_,
    lt_of_le_of_ne (monotone_phr p ht.2.le) fun h4 => ?_⟩, by rw [e]; exact h1, ?_, ?_⟩
  · refine h2 ⟨x, ⟨hx.1, le_rfl⟩, ?_⟩
    rw [← hr x hx, h4, e]
  · refine h3 ⟨y, ⟨le_rfl, hy.2⟩, ?_⟩
    rw [← hr y hy, ← h4, e]
  · rw [e]
    rintro ⟨v, hv, h5⟩
    obtain ⟨s, hs, rfl⟩ := hs v ⟨hv.1, hv.2.trans (phr_mem p x).2⟩
    rw [hr s hs] at h5
    rcases le_or_gt s x with h6 | h6
    · exact h2 ⟨s, ⟨hs.1, h6⟩, h5⟩
    · have h7 : phr p s = phr p x := le_antisymm hv.2 (monotone_phr p h6.le)
      exact h2 ⟨x, ⟨hx.1, le_rfl⟩, by rw [← h5, ← hr x hx, ← hr s hs, h7]⟩
  · rw [e]
    rintro ⟨v, hv, h5⟩
    obtain ⟨s, hs, rfl⟩ := hs v ⟨(phr_mem p y).1.trans hv.1, hv.2⟩
    rw [hr s hs] at h5
    rcases le_or_gt y s with h6 | h6
    · exact h3 ⟨s, ⟨h6, hs.2⟩, h5⟩
    · have h7 : phr p s = phr p y := le_antisymm (monotone_phr p h6.le) hv.1
      exact h3 ⟨y, ⟨le_rfl, hy.2⟩, by rw [← h5, ← hr y hy, ← hr s hs, h7]⟩

/-- `SV` of an image. -/
theorem sv_map {S S' : Set Sph} {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hS : MapsTo f S S') (h : SV S c.run) :
    SV S' (c.map f).run := by
  have hm : ∀ t ∈ I, c.run t ∈ closure half := fun t ht => hc ⟨t, ht, rfl⟩
  refine sv_ofFun (hf.comp (N17_2Window.continuous_run c).continuousOn hm) fun a b ha hab hb => ?_
  obtain ⟨t, ht, h1, h2, h3⟩ := h a b ha hab hb
  have htI : t ∈ I := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  refine ⟨t, ht, hS h1, ?_, ?_⟩
  · rintro ⟨s, hs, h4⟩
    exact h2 ⟨s, hs, hi (hm s ⟨hs.1, hs.2.trans (hab.le.trans hb)⟩) (hm t htI) h4⟩
  · rintro ⟨s, hs, h4⟩
    exact h3 ⟨s, hs, hi (hm s ⟨(ha.trans hab.le).trans hs.1, hs.2⟩) (hm t htI) h4⟩

/-- **A set of points of the curve whose closure contains the points of `S` has first visits in every window.** -/
theorem firstTime_of_sv {S D : Set Sph} {c : Curve} (h : SV S c.run) (hD : ∀ p ∈ c.trace, p ∈ S → p ∈ closure D)
    (hDc : D ⊆ c.trace) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ p ∈ D, c.firstTime {p} ∈ Ioo a b := by
  obtain ⟨t, ht, h1, h2, h3⟩ := h a b ha hab hb
  have hc := N17_2Window.continuous_run c
  have ho : IsOpen ((c.run '' Icc 0 a)ᶜ ∩ (c.run '' Icc b 1)ᶜ) :=
    (isCompact_Icc.image hc).isClosed.isOpen_compl.inter (isCompact_Icc.image hc).isClosed.isOpen_compl
  obtain ⟨p, hp, hpD⟩ := mem_closure_iff.1 (hD _ ⟨t, ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, rfl⟩ h1) _ ho ⟨h2, h3⟩
  refine ⟨p, hpD, ?_⟩
  have h4 : {s ∈ I | c.run s ∈ ({p} : Set Sph)} ⊆ Ioo a b := fun s hs => by
    refine ⟨not_le.1 fun h => hp.1 ⟨s, ⟨hs.1.1, h⟩, hs.2⟩, not_le.1 fun h => hp.2 ⟨s, ⟨h, hs.1.2⟩, hs.2⟩⟩
  obtain ⟨s, hs, hsp⟩ := hDc hpD
  have h5 : IsCompact {s ∈ I | c.run s ∈ ({p} : Set Sph)} :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨m, hm, hle⟩ := h5.exists_isLeast ⟨s, hs, hsp⟩
  have h6 : c.firstTime {p} = m := by
    refine IsLeast.csInf_eq ⟨Or.inr hm, ?_⟩
    rintro x (rfl | hx)
    · exact hm.1.2
    · exact hle hx
  rw [h6]
  exact h4 hm

/-! ### Measurability -/

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem measurableSet_miss (t : ℝ) (u v : ℚ) :
    MeasurableSet {c : Curve | c.run t ∉ c.run '' Icc (u : ℝ) v} := by
  have e : {c : Curve | c.run t ∉ c.run '' Icc (u : ℝ) v} =
      ⋃ n : ℕ, ⋂ r : ℚ, {c : Curve | (r : ℝ) ∈ Icc (u : ℝ) v → 1 / ((n : ℝ) + 1) ≤ dist (c.run t) (c.run r)} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    have hc := N17_2Window.continuous_run c
    constructor
    · intro h
      have h1 : IsClosed (c.run '' Icc (u : ℝ) v) := (isCompact_Icc.image hc).isClosed
      obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1.isOpen_compl _ h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun r hr => ?_⟩
      by_contra h3
      have h4 : c.run r ∈ Metric.ball (c.run t) ε := by
        rw [Metric.mem_ball, dist_comm]
        exact (not_le.1 h3).trans hn
      exact h2 h4 ⟨r, hr, rfl⟩
    · rintro ⟨n, hn⟩ ⟨s, hs, h1⟩
      have h2 : s ∈ closure {x : ℝ | (∃ r : ℚ, (r : ℝ) = x) ∧ x ∈ Icc (u : ℝ) v} := by
        rcases eq_or_lt_of_le (hs.1.trans hs.2) with h3 | h3
        · have h4 : s = u := le_antisymm (h3 ▸ hs.2) hs.1
          rw [h4]
          exact subset_closure ⟨⟨u, rfl⟩, ⟨le_rfl, h3.le⟩⟩
        · have h4 : s ∈ closure (Ioo (u : ℝ) v) := by rw [closure_Ioo h3.ne]; exact hs
          have h5 : Ioo (u : ℝ) v ⊆ closure (Ioo (u : ℝ) v ∩ range ((↑) : ℚ → ℝ)) :=
            Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
          refine closure_mono ?_ (closure_minimal h5 isClosed_closure h4)
          rintro x ⟨hx, r, hr⟩
          exact ⟨⟨r, hr⟩, Ioo_subset_Icc_self hx⟩
      have h3 : IsClosed {x : ℝ | 1 / ((n : ℝ) + 1) ≤ dist (c.run t) (c.run x)} :=
        isClosed_le continuous_const (continuous_const.dist hc)
      have h4 := closure_minimal (s := {x : ℝ | (∃ r : ℚ, (r : ℝ) = x) ∧ x ∈ Icc (u : ℝ) v}) (by
        rintro x ⟨⟨r, rfl⟩, hx⟩; exact hn r hx) h3 h2
      have h5 : 1 / ((n : ℝ) + 1) ≤ dist (c.run t) (c.run s) := h4
      rw [h1, dist_self] at h5
      exact absurd h5 (not_le.2 (by positivity))
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r => ?_
  by_cases hr : (r : ℝ) ∈ Icc (u : ℝ) v
  · simp only [hr, true_imp_iff]
    exact measurableSet_le measurable_const
      ((N1_1.measurable_run t).dist (N1_1.measurable_run (r : ℝ)))
  · simp only [hr, false_imp_iff, ofPred_true]
    exact MeasurableSet.univ

theorem sv_iff_rat (c : Curve) : SV half c.run ↔ ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 →
    ∃ t : ℚ, a < t ∧ t < b ∧ c.run t ∈ half ∧ c.run t ∉ c.run '' Icc ((0 : ℚ) : ℝ) a ∧ c.run t ∉ c.run '' Icc (b : ℝ) (1 : ℚ) := by
  have hc := N17_2Window.continuous_run c
  constructor
  · intro h a b ha hab hb
    obtain ⟨t, ht, h1, h2, h3⟩ := h a b (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hb)
    set O : Set ℝ := Ioo (a : ℝ) b ∩ c.run ⁻¹' (half ∩ ((c.run '' Icc ((0 : ℚ) : ℝ) a)ᶜ ∩ (c.run '' Icc (b : ℝ) (1 : ℚ))ᶜ)) with hO
    have h4 : IsOpen O := isOpen_Ioo.inter (((N17_2Far.isOpen_half).inter
      ((isCompact_Icc.image hc).isClosed.isOpen_compl.inter
        (isCompact_Icc.image hc).isClosed.isOpen_compl)).preimage hc)
    obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open h4 ⟨t, ht, h1, by push_cast; exact h2, by push_cast; exact h3⟩
    exact ⟨r, by exact_mod_cast hr.1.1, by exact_mod_cast hr.1.2, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · intro h a b ha hab hb
    obtain ⟨a', h1, h2⟩ := exists_rat_btwn hab
    obtain ⟨b', h3, h4⟩ := exists_rat_btwn h2
    obtain ⟨t, t1, t2, t3, t4, t5⟩ := h a' b' (by exact_mod_cast ha.trans h1.le) (by exact_mod_cast h3)
      (by exact_mod_cast h4.le.trans hb)
    refine ⟨t, ⟨h1.trans (by exact_mod_cast t1), lt_trans (by exact_mod_cast t2) h4⟩, t3, fun h5 => t4 ?_, fun h5 => t5 ?_⟩
    · push_cast; exact image_mono (Icc_subset_Icc_right h1.le) h5
    · push_cast; exact image_mono (Icc_subset_Icc_left h4.le) h5

theorem measurableSet_sv : MeasurableSet {c : Curve | SV half c.run} := by
  simp only [sv_iff_rat]
  refine measurableSet_setOfPred.2 (Measurable.forall fun a : ℚ => Measurable.forall fun b : ℚ => measurable_const.imp
    (measurable_const.imp (measurable_const.imp (Measurable.exists fun t : ℚ => measurable_const.and (measurable_const.and
      ((measurableSet_setOfPred.1 (N1_1.measurable_run (t : ℝ) N17_2Far.isOpen_half.measurableSet)).and
        ((measurableSet_setOfPred.1 (measurableSet_miss t 0 a)).and (measurableSet_setOfPred.1 (measurableSet_miss t b 1)))))))))

end Meas

/-! ### The path of a stage -/

/-- The half-plane part of a cut is off the past. -/
theorem image_off {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < a.life) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    a.unzip T z ∈ IGBlueprint.H ∧ a.unzip T z ∉ a.η '' Icc 0 T := by
  have h1 : a.unzip T '' IGBlueprint.H = IGBlueprint.H \ QuantumZipper.fwdHull a.toDrive.realDriver T :=
    QuantumZipper.RS.image_fwdMapInv_H (hW.comp continuous_real_toNNReal)
      (show a.W (0 : ℝ).toNNReal = 0 by rw [Real.toNNReal_zero, hW0]) T.coe_nonneg
  obtain ⟨⟨z₀, -, hc⟩, -⟩ := hg.1.2.2 T hT
  have hc' : connectedComponentIn (IGBlueprint.H \ a.η '' Icc 0 T) z₀ =
    IGBlueprint.H \ QuantumZipper.fwdHull a.toDrive.realDriver T := hc
  have h2 : a.unzip T z ∈ connectedComponentIn (IGBlueprint.H \ a.η '' Icc 0 T) z₀ := by
    rw [hc', ← h1]; exact ⟨z, hz, rfl⟩
  exact connectedComponentIn_subset (IGBlueprint.H \ a.η '' Icc 0 T) z₀ h2

/-- A path that does not return to its start: the trace is not at its start after time `0`. -/
theorem eta_ne {b : Stage} (hg : b.generated) (hW : Continuous b.W) (hW0 : b.W 0 = 0) (hl : b.life = ⊤)
    (h : N15_3R.NoReturn b.path) {v : ℝ≥0} (hv : 0 < v) : b.η v ≠ 0 := by
  intro he
  have hgd := PathMeasurable.good_of_generated hg
  have hL := StrongMarkov.clock_raw_pos hgd hl hg.1.1
  have hr : ∀ x : ℝ≥0, b.path.run (phr (PathMeasurable.raw b) ((x : ℝ) / (1 + x))) = pt (b.η x) := fun x => by
    have hx : (x : ℝ) / (1 + x) ∈ I := ⟨by positivity, (N15_1.phi_lt_one x.coe_nonneg).le⟩
    rw [PathMeasurable.path_eq_raw hgd, run_phr hL, projIcc_of_mem zero_le_one hx, PathMeasurable.raw_apply,
      ite_eq_left hgd, N15_1.fromTime_phi]
  have h1 : phr (PathMeasurable.raw b) ((v : ℝ) / (1 + v)) = 0 := by
    by_contra hn
    exact h _ (phr_mem _ _) (lt_of_le_of_ne (phr_mem _ _).1 (Ne.symm hn)) (by rw [hr, he])
  obtain ⟨u, hu, huH⟩ := N4_6LiftDense.exists_interior_between hg hW hW0 hv (by rw [hl]; exact ENNReal.coe_lt_top)
  have h2 : phr (PathMeasurable.raw b) ((u : ℝ) / (1 + u)) = 0 := le_antisymm
    (h1 ▸ monotone_phr _ (N15_1.phi_le u.coe_nonneg (NNReal.coe_le_coe.2 hu.2.le))) (phr_mem _ _).1
  have h3 := hr u
  rw [h2, ← h1, hr v, he] at h3
  rw [← OnePoint.coe_injective h3] at huH
  exact lt_irrefl (0 : ℝ) huH

theorem sv_stage {w : Word} {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hW0 : a.W 0 = 0) (hl : a.life = ⊤) (hT : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ →
      ∃ T : ℝ≥0, s₁ < T ∧ (T : ℝ) < s₂ ∧ N15_3R.NoReturn (StageMarkov.rpath w T a)) : SV half a.fromTime := by
  intro x y hx hxy hy
  obtain ⟨β, hβ1, hβ2⟩ := exists_between hxy
  have hβ := hβ2.trans_le hy
  have hx1 : x < 1 := hxy.trans_le hy
  obtain ⟨T, hT1, hT2, hT3⟩ := hT (x / (1 - x)) (β / (1 - β)) (div_nonneg hx (by linarith)) (by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  have hT0 : 0 < T := NNReal.coe_pos.1 (lt_of_le_of_lt (div_nonneg hx (by linarith)) hT1)
  obtain ⟨bg, bl, -⟩ := N6_3.rstage (w := w) (t := T) hW hV hW0 hg hl
  have bW := N15_3.psi_W (w := w) (t := T) hl hW hV
  set b : Stage := N61_1.mkStage (N2_1.Ψ w (StageMarkov.stSh w T a)) with hb
  have hbW : ∀ s, b.W s = a.W (T + s) - a.W T := fun s => by
    show (N2_1.Ψ w (StageMarkov.stSh w T a)).W s = _
    rw [bW]
  have hbc : Continuous b.W := by
    rw [show b.W = fun s => a.W (T + s) - a.W T from funext hbW]
    exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : b.W 0 = 0 := by rw [hbW, add_zero, sub_self]
  have hTl : (T : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have hnr : N15_3R.NoReturn b.path := by
    rw [← show StageMarkov.rpath w T a = b.path from N15_1.rpath_eq (PathMeasurable.good_of_generated bg)]
    exact hT3
  have htip : ∀ s, a.zipChart T (pt (b.η s)) = pt (a.η (T + s)) := fun s =>
    tip_eq_all hg bg hW hbc hW0 hb0 hT0 hTl (by rw [bl, hl, ENNReal.top_sub_coe]) (fun s _ => hbW s) s
  obtain ⟨r, V, γ, hr, hV', hV0, hγ, hVE, -⟩ := exists_global_prefix hg hW hW0 hTl
  have h1 := zipChart_of_global hT0 hγ hV' hV0 hr hVE
  have hinv : QuantumZipper.fwdMapInv V T = a.unzip T := InteractingSLE.fwdMapInv_eq_of_eqOn T.coe_nonneg hr hVE
  have hz : ∀ z ∈ IGBlueprint.H, a.zipChart T (pt z) = pt (a.unzip T z) := fun z hz => by
    rw [h1.2 (subset_closure ⟨z, hz, rfl⟩), N6_3Inv.uzChart_pt hV' hV0 T.coe_nonneg hz, hinv]
  -- the late part of the restarted path stays away from its start
  have hv1 : 0 < (β / (1 - β) - T).toNNReal := Real.toNNReal_pos.2 (sub_pos.2 hT2)
  set v₁ := (β / (1 - β) - T).toNNReal with hv1d
  have hv1c : (v₁ : ℝ) = β / (1 - β) - T := Real.coe_toNNReal _ (sub_pos.2 hT2).le
  set S := b.fromTime '' Icc ((v₁ : ℝ) / (1 + v₁)) 1 with hS
  have hSc : IsClosed S := ((isCompact_Icc.image_of_continuousOn ((N4_3Start.fromTime_continuousOn bg).mono
    (Icc_subset_Icc_left (by positivity))))).isClosed
  have hS0 : pt (b.η 0) ∉ S := by
    rw [show b.η 0 = 0 from bg.1.1]
    rintro ⟨s, hs, h2⟩
    rcases hs.2.lt_or_eq with h3 | h3
    · rw [N6_2.fromTime_of_lt h3] at h2
      refine eta_ne bg hbc hb0 bl hnr (Real.toNNReal_pos.2 (div_pos ?_ (by linarith))) (OnePoint.coe_injective h2)
      exact (div_pos (NNReal.coe_pos.2 hv1) (by positivity)).trans_le hs.1
    · rw [h3, N6_2.fromTime_one] at h2
      unfold Stage.endPoint at h2
      rw [ite_eq_left bl] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hnear : ∀ᶠ v in 𝓝 (0 : ℝ≥0), pt (b.η v) ∉ S :=
    ((OnePoint.continuous_coe.comp (N4_3Start.eta_continuous bg)).tendsto 0).eventually (hSc.isOpen_compl.mem_nhds hS0)
  obtain ⟨δ, hδ, hδS⟩ := (nhds_bot_basis_Iic (α := ℝ≥0)).eventually_iff.1 hnear
  obtain ⟨v₀, hv0, hv0H⟩ := N4_6LiftDense.exists_interior_between bg hbc hb0 (lt_min hδ hv1) (by rw [bl]; exact ENNReal.coe_lt_top)
  have hoff : pt (b.η v₀) ∉ S := hδS (hv0.2.le.trans (min_le_left _ _))
  have hv01 : v₀ < v₁ := hv0.2.trans_le (min_le_right _ _)
  have he : pt (a.η (T + v₀)) = pt (a.unzip T (b.η v₀)) := by rw [← htip, hz _ hv0H]
  obtain ⟨ho1, ho2⟩ := image_off hg hW hW0 hTl hv0H
  refine ⟨((T + v₀ : ℝ≥0) : ℝ) / (1 + (T + v₀ : ℝ≥0)), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← N15_1.phi_tau hx1]
    exact N15_1.phi_lt (div_nonneg hx (by linarith)) (hT1.trans_le (by rw [NNReal.coe_add]; linarith [v₀.coe_nonneg]))
  · refine lt_trans ?_ hβ2
    rw [← N15_1.phi_tau hβ]
    refine N15_1.phi_lt (NNReal.coe_nonneg _) ?_
    have := NNReal.coe_lt_coe.2 hv01
    rw [NNReal.coe_add]; linarith
  · rw [N15_1.fromTime_phi, he]
    exact ⟨_, ho1, rfl⟩
  · rw [N15_1.fromTime_phi, he]
    rintro ⟨s, hs, h2⟩
    have hs1 : s < 1 := hs.2.trans_lt hx1
    rw [N6_2.fromTime_of_lt hs1] at h2
    refine ho2 ⟨_, ⟨bot_le, ?_⟩, OnePoint.coe_injective h2⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs.1 (by linarith))]
    refine le_trans ?_ hT1.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [hs.2]
  · rw [N15_1.fromTime_phi]
    rintro ⟨s, hs, h2⟩
    rcases hs.2.lt_or_eq with h3 | h3
    · have hs0 : 0 ≤ s := hx.trans (hxy.le.trans hs.1)
      have h4 : β / (1 - β) ≤ s / (1 - s) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [hs.1]
      have h5 : (s / (1 - s)).toNNReal = T + (s / (1 - s) - T).toNNReal := by
        rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ (div_nonneg hs0 (by linarith)),
          Real.coe_toNNReal _ (by linarith)]
        ring
      set v := (s / (1 - s) - T).toNNReal with hv
      have h6 : (v₁ : ℝ) ≤ v := by rw [hv1c, hv, Real.coe_toNNReal _ (by linarith)]; linarith
      rw [N6_2.fromTime_of_lt h3, h5, ← htip, ← htip] at h2
      have h7 := zipChart_unique_interior hT0 hγ hV' hV0 hr hVE ⟨_, hv0H, rfl⟩
        (N1_1.pt_mem_cl (bg.2.1 v (by rw [bl]; exact le_top))) h2
      refine hoff ⟨(v : ℝ) / (1 + v), ⟨N15_1.phi_le v₁.coe_nonneg h6, (N15_1.phi_lt_one v.coe_nonneg).le⟩, ?_⟩
      rw [N15_1.fromTime_phi, h7]
    · rw [h3, N6_2.fromTime_one] at h2
      unfold Stage.endPoint at h2
      rw [ite_eq_left hl] at h2
      exact OnePoint.infty_ne_coe _ h2

end IGBlueprint.Lib.N47_2FinTip
