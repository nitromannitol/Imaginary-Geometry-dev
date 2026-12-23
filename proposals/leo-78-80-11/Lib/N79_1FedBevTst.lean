import IGBlueprint.Lib.N79_1FedBevDor

/-!
# `BadEvent` of node 79.1: the contact of a curve with a door

`AtQ`: `Door.At` with rational times and closed half discs. `at_iff`: they are the same for an injective chart. `AtQ_meas`: `AtQ` is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1FedPsd

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {c ε : ℚ}

theorem ex_zero {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T] {F : Ω → T → ℝ} [SecondCountableTopology T] [SigmaCompactSpace T]
    (h0 : ∀ ω t, 0 ≤ F ω t) (hc : ∀ ω, Continuous (F ω)) (hm : ∀ t, Measurable fun ω => F ω t) : MeasurableSet {ω | ∃ t, F ω t = 0} := by
  have e : {ω | ∃ t, F ω t = 0} = {ω | ∀ t, 0 < F ω t}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_lt]
    exact exists_congr fun t => ⟨fun h => h.le, fun h => h.antisymm (h0 ω t)⟩
  rw [e]; exact (all_pos hc hm).compl

/-- The closed half discs in the core. -/
def crn (c ε : ℚ) (n : ℕ) : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ ≤ (ε : ℝ) - 1 / ((n : ℝ) + 1)}

theorem disc_compact (c : ℚ) (r : ℝ) : IsCompact {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ ≤ r} := by
  refine (isCompact_closedBall (-((c : ℝ) : ℂ)) r).of_isClosed_subset ?_ fun ζ h => ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le (f := fun ζ : ℂ => ‖ζ + ((c : ℝ) : ℂ)‖) (by fun_prop) continuous_const)
  · rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]; exact h.2

theorem crn_low (h0 : 0 < ε) (n : ℕ) : crn c ε n ⊆ lowS c ε := fun ζ h => ⟨h.1, h.2.trans_lt (by
  have h1 : (0 : ℝ) < ε := by exact_mod_cast h0
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith)⟩

theorem near_low (h0 : 0 < ε) {y : ℝ} (h : |y + c| < (ε : ℝ)) : (y : ℂ) ∈ lowS c ε :=
  real_low (h.trans (by have : (0 : ℝ) < ε := by exact_mod_cast h0
                        linarith))

/-- `Door.At` with rational times and closed half discs. -/
def AtQ (h0 : 0 < ε) (f : Sph → Sph) (Θ : Th c ε) (C : Curve) (t : ℝ) : Prop :=
  (∃ y : {y : ℝ // |y + c| < (ε : ℝ)}, dist (C.run t) (f (pt (Θ ⟨((y : ℝ) : ℂ), near_low h0 y.2⟩))) = 0) ∧
    ∃ (a b : ℚ) (n : ℕ), (a : ℝ) < t ∧ t < b ∧ ∀ u : ℚ, (a : ℝ) < u → (u : ℝ) < b → ∃ ζ : crn c ε n, dist (C.run u) (f (pt (Θ ⟨ζ, crn_low h0 n ζ.2⟩))) = 0

theorem at_iff (h0 : 0 < ε) {f : Sph → Sph} (hf : Continuous f) (hi : Function.Injective f) {Θ : Th c ε} (hΘ : Function.Injective Θ) {C : Curve} {t : ℝ} :
    (drs Θ 0).At f C t ↔ AtQ h0 f Θ C t := by
  set g : ℂ → Sph := fun ζ => f (pt (exv Θ ζ)) with hg
  have hgc : ContinuousOn g (lowS c ε) := (hf.comp pt_cont).comp_continuousOn (exv_cont Θ)
  have hgi : InjOn g (lowS c ε) := fun ζ hζ ζ' hζ' e => by
    have h1 := OnePoint.coe_injective (hi e)
    rw [exv_of Θ hζ, exv_of Θ hζ'] at h1
    exact congrArg Subtype.val (hΘ h1)
  have hε : (0 : ℝ) < ε := by exact_mod_cast h0
  have hrun := N17_2Window.continuous_run C
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨y, hy, h⟩
      have h : C.run t = g y := h
      refine ⟨⟨y, hy⟩, dist_eq_zero.2 ?_⟩
      rw [h, hg]; simp only; rw [exv_of Θ (near_low h0 hy)]
    · rintro ⟨y, h⟩
      refine ⟨y, y.2, ?_⟩
      show C.run t = g ((y : ℝ) : ℂ)
      rw [dist_eq_zero.1 h, hg]; simp only; rw [exv_of Θ (near_low h0 y.2)]
  have hK : ∀ n, IsCompact (g '' crn c ε n) := fun n => (disc_compact c _).image_of_continuousOn (hgc.mono (crn_low h0 n))
  have hmem : ∀ (n : ℕ) (u : ℝ), (∃ ζ : crn c ε n, dist (C.run u) (f (pt (Θ ⟨ζ, crn_low h0 n ζ.2⟩))) = 0) ↔ C.run u ∈ g '' crn c ε n := fun n u => by
    constructor
    · rintro ⟨ζ, h⟩
      refine ⟨ζ, ζ.2, ?_⟩
      rw [dist_eq_zero.1 h, hg]; simp only; rw [exv_of Θ (crn_low h0 n ζ.2)]
    · rintro ⟨ζ, hζ, h⟩
      refine ⟨⟨ζ, hζ⟩, dist_eq_zero.2 ?_⟩
      rw [← h, hg]; simp only; rw [exv_of Θ (crn_low h0 n hζ)]
  simp only [hmem]
  constructor
  · intro h
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlr.1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hlr.2
    have hcore : ∀ u ∈ Icc (a : ℝ) b, ∃ ζ, (0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < (ε : ℝ)) ∧ g ζ = C.run u := fun u hu =>
      hsub ⟨ha1.trans_le hu.1, hu.2.trans_lt hb2⟩
    suffices hn : ∃ n : ℕ, ∀ u ∈ Icc (a : ℝ) b, C.run u ∈ g '' crn c ε n by
      obtain ⟨n, hn⟩ := hn
      exact ⟨a, b, n, ha2, hb1, fun u h1 h2 => hn u ⟨h1.le, h2.le⟩⟩
    by_contra hcon
    push Not at hcon
    choose u hu hun using hcon
    choose ζ hζ hgζ using fun n => hcore (u n) (hu n)
    have hKc : IsCompact (Icc (a : ℝ) b ×ˢ {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ ≤ (ε : ℝ)}) := isCompact_Icc.prod (disc_compact c _)
    obtain ⟨⟨u', ζ'⟩, ⟨hu', hζ'⟩, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun n => (u n, ζ n)) fun n => ⟨hu n, (hζ n).1, (hζ n).2.le⟩
    have hl1 : Tendsto (fun n => u (φ n)) atTop (𝓝 u') := (continuous_fst.tendsto _).comp hlim
    have hl2 : Tendsto (fun n => ζ (φ n)) atTop (𝓝 ζ') := (continuous_snd.tendsto _).comp hlim
    have hlow : ∀ {ξ : ℂ}, 0 ≤ ξ.im → ‖ξ + ((c : ℝ) : ℂ)‖ ≤ (ε : ℝ) → ξ ∈ lowS c ε := fun h1 h2 => ⟨h1, h2.trans_lt (by linarith)⟩
    have e1 : g ζ' = C.run u' := by
      refine tendsto_nhds_unique ((hgc ζ' (hlow hζ'.1 hζ'.2)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hl2, .of_forall fun n => hlow (hζ _).1 (hζ _).2.le⟩)) ?_
      exact ((hrun.tendsto u').comp hl1).congr fun n => (hgζ (φ n)).symm
    have e2 : (ε : ℝ) ≤ ‖ζ' + ((c : ℝ) : ℂ)‖ := by
      have h3 : Tendsto (fun n : ℕ => (ε : ℝ) - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 ((ε : ℝ) - 0)) :=
        tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
      rw [sub_zero] at h3
      refine le_of_tendsto_of_tendsto' h3 ((hl2.add_const _).norm) fun n => ?_
      refine le_of_not_ge fun h4 => hun (φ n) ⟨_, ⟨(hζ _).1, h4⟩, hgζ _⟩
    obtain ⟨ζ₂, h5, h6⟩ := hcore u' hu'
    have := hgi (hlow hζ'.1 hζ'.2) (hlow h5.1 h5.2.le) (e1.trans h6.symm)
    have this : ζ' = ζ₂ := this
    rw [this] at e2
    exact absurd h5.2 e2.not_gt
  · rintro ⟨a, b, n, ha, hb, h⟩
    have h1 : Icc (a : ℝ) b ⊆ {u | C.run u ∈ g '' crn c ε n} := rat_closed ((hK n).isClosed.preimage hrun) (ha.trans hb) h
    filter_upwards [Ioo_mem_nhds ha hb] with u hu
    obtain ⟨ζ, hζ, e⟩ := h1 ⟨hu.1.le, hu.2.le⟩
    exact ⟨ζ, ⟨hζ.1, hζ.2.trans_lt (sub_lt_self _ (by positivity))⟩, e⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem AtQ_meas (h0 : 0 < ε) {f : Sph → Sph} (hf : Continuous f) {Θ : Ω → Th c ε} (hΘ : Measurable Θ) {C : Ω → Curve} (hC : Measurable C) {t : Ω → ℝ}
    (ht : Measurable t) : MeasurableSet {ω | AtQ h0 f (Θ ω) (C ω) (t ω)} := by
  have hfp : Continuous fun z : ℂ => f (pt z) := hf.comp pt_cont
  have s1 : SigmaCompactSpace {y : ℝ // |y + c| < (ε : ℝ)} :=
    sigma_of_locallyClosed (S := {y : ℝ | |y + c| < (ε : ℝ)}) (isOpen_lt (by fun_prop) continuous_const).isLocallyClosed
  have s2 : ∀ n, SigmaCompactSpace (crn c ε n) := fun n => sigma_of_locallyClosed (disc_compact c _).isClosed.isLocallyClosed
  have h1 : MeasurableSet {ω | ∃ y : {y : ℝ // |y + c| < (ε : ℝ)}, dist ((C ω).run (t ω)) (f (pt (Θ ω ⟨((y : ℝ) : ℂ), near_low h0 y.2⟩))) = 0} := by
    refine ex_zero (fun _ _ => dist_nonneg) (fun ω => ?_) fun y => (run_meas hC ht).dist (hfp.measurable.comp (th_ev hΘ _))
    exact continuous_const.dist (hfp.comp ((Θ ω).continuous.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _)))
  have h2 : ∀ (n : ℕ) (u : ℚ), MeasurableSet {ω | ∃ ζ : crn c ε n, dist ((C ω).run u) (f (pt (Θ ω ⟨ζ, crn_low h0 n ζ.2⟩))) = 0} := fun n u => by
    refine ex_zero (fun _ _ => dist_nonneg) (fun ω => ?_) fun ζ => (run_meas hC measurable_const).dist (hfp.measurable.comp (th_ev hΘ _))
    exact continuous_const.dist (hfp.comp ((Θ ω).continuous.comp (continuous_subtype_val.subtype_mk _)))
  have h3 : ∀ (a b : ℚ) (n : ℕ), MeasurableSet {ω | ∀ u : ℚ, (a : ℝ) < u → (u : ℝ) < b →
      ∃ ζ : crn c ε n, dist ((C ω).run u) (f (pt (Θ ω ⟨ζ, crn_low h0 n ζ.2⟩))) = 0} := fun a b n => by
    simp only [ofPred_forall]
    exact .iInter fun u => .iInter fun _ => .iInter fun _ => h2 n u
  have h4 : MeasurableSet {ω | ∃ (a b : ℚ) (n : ℕ), (a : ℝ) < t ω ∧ t ω < b ∧ ∀ u : ℚ, (a : ℝ) < u → (u : ℝ) < b →
      ∃ ζ : crn c ε n, dist ((C ω).run u) (f (pt (Θ ω ⟨ζ, crn_low h0 n ζ.2⟩))) = 0} := by
    simp only [ofPred_exists]
    exact .iUnion fun a => .iUnion fun b => .iUnion fun n => (measurableSet_lt measurable_const ht).inter ((measurableSet_lt ht measurable_const).inter (h3 a b n))
  exact h1.inter h4

end IGBlueprint.Lib.N79_1FedBev
