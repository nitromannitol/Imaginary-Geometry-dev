import IGBlueprint.Lib.N72_7FinKmoHit
import IGBlueprint.Lib.N72_7FinKfa
import IGBlueprint.Lib.N72_5FinTpi
import IGBlueprint.Lib.N72_3FinNulDefs

/-!
# Node 72.7, `MisLo`: the event of a return, and its law

`Ev`: at the time `u` there is at most one access `x ∈ [a, b]` to the point of the mark, the gap stays inside `(0, 2π)` up to `u + q`, and the path comes to the access `x` before.
`ev_null`: this has probability `0` (Markov property at `u`; given the past the access is a fixed point, `hit_real`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kmo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Kfa (Bas bas_ae mark_char)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N20_1T (tipM measurable_tipM tipM_eq measurable_W)
open IGBlueprint.Lib.N72_3Fin (invM measurable_invM invM_eq)

variable {K μ : ℝ} {r : Radial}

/-! ### A zero in a window -/

theorem null_ex {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : ℝ → Ω → ℝ} (hF : ∀ x, AEMeasurable (F x) P) (hc : ∀ᵐ g ∂P, Continuous fun x => F x g)
    (h0 : ∀ x g, 0 ≤ F x g) {a b : ℝ} (hab : a < b) : NullMeasurableSet {g | ∃ x ∈ Icc a b, F x g = 0} P := by
  have h1 : NullMeasurableSet (⋂ k : ℕ, ⋃ x : {x : ℚ // (x : ℝ) ∈ Icc a b}, {g | F (x.1 : ℝ) g < 1 / ((k : ℝ) + 1)}) P :=
    NullMeasurableSet.iInter fun k => NullMeasurableSet.iUnion fun x => (hF _).nullMeasurable measurableSet_Iio
  refine h1.congr ?_
  filter_upwards [hc] with g hg
  refine propext ?_
  show g ∈ ⋂ k : ℕ, ⋃ x : {x : ℚ // (x : ℝ) ∈ Icc a b}, {g | F (x.1 : ℝ) g < 1 / ((k : ℝ) + 1)} ↔ ∃ x ∈ Icc a b, F x g = 0
  simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hg.continuousOn
    refine ⟨x, hx, le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (h0 x g)⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, hy⟩ := h k
    rw [zero_add]
    exact (hm y.2).trans_lt (hy.trans hk)
  · rintro ⟨x, hx, e⟩ k
    have h2 : {y | F y g < 1 / ((k : ℝ) + 1)} ∈ 𝓝 x := (isOpen_lt hg continuous_const).mem_nhds (by show F x g < _; rw [e]; positivity)
    rw [← closure_Ioo hab.ne] at hx
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx _ (interior_mem_nhds.2 h2)
    obtain ⟨z', hz1⟩ := DenseRange.exists_mem_open (Rat.denseRange_cast (𝕜 := ℝ)) (isOpen_interior.inter isOpen_Ioo) ⟨y, hy1, hy2⟩
    have hz2 : (z' : ℝ) ∈ {y | F y g < 1 / ((k : ℝ) + 1)} := interior_subset hz1.1
    exact ⟨⟨z', Ioo_subset_Icc_self hz1.2⟩, hz2⟩

/-! ### The event -/

/-- At the time `u` the angle `x` from the driver is an access to the point of the mark. -/
def Acs (r : Radial) (u : ℝ≥0) (x : ℝ) : Prop := r.inv u (cis (r.W u + x)) = r.inv u (cis (r.V 0 u))

/-- **A return to the point of the mark** through the only access in the window `[a, b]`. -/
def Ev (u q : ℝ≥0) (δ a b : ℝ) : Set Radial := {r | ∀ s ≤ q, r.oneGap (u + s) ∈ Icc δ (2 * π - δ)} ∩ ({r | r.oneGap u ∉ Icc a b} ∩
  ((⋂ b₁ : ℚ, ⋂ a₂ : ℚ, {r | a < b₁ → b₁ < a₂ → (a₂ : ℝ) < b → ¬ ((∃ x ∈ Icc a (b₁ : ℝ), Acs r u x) ∧ ∃ x ∈ Icc (a₂ : ℝ) b, Acs r u x)}) ∩
    {r | ∃ T ∈ Icc (0 : ℝ) q, ∃ x ∈ Icc a b, radialTip (shiftW r.W u) T.toNNReal = cis (r.W u + x) ∧ Acs r u x}))

/-- The arc of the window. -/
def arc (a b : ℝ) : Set ℂ := cis '' Icc a b

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

theorem turn (w x : ℝ) : cis (-w) * cis (w + x) = cis x := by rw [← N61_2Fin.cis_add]; congr 1; ring

theorem inv_aem {P : Measure Radial} (hB : ∀ᵐ r ∂P, Bas r) (u : ℝ≥0) {f : Radial → ℝ} (hf : Measurable f) : AEMeasurable (fun r : Radial => r.inv u (cis (f r))) P := by
  have h1 : Measurable fun r : Radial => invM r.W u (cis (f r)) := measurable_invM measurable_W measurable_const (cis_cont.measurable.comp hf)
  refine h1.aemeasurable.congr ?_
  filter_upwards [hB] with r hr
  exact invM_eq hr.gen.cont (hr.whole.gen u).1 _

theorem ev_meas {P : Measure Radial} (hB : ∀ᵐ r ∂P, Bas r) (u : ℝ≥0) {q : ℝ≥0} (hq : 0 < q) (δ : ℝ) {a b : ℝ} (hab : a < b) : NullMeasurableSet (Ev u q δ a b) P := by
  have mW : ∀ s : ℝ≥0, Measurable fun r : Radial => r.W s := fun s => (measurable_pi_apply s).comp measurable_W
  have mV : ∀ s : ℝ≥0, Measurable fun r : Radial => r.V 0 s := fun s => (measurable_pi_apply s).comp ((measurable_pi_apply 0).comp N20_1Z.measurable_V)
  have mG : ∀ s : ℝ≥0, Measurable fun r : Radial => r.oneGap s := fun s => (mV s).sub (mW s)
  have mA : ∀ {a b : ℝ}, a < b → NullMeasurableSet {r | ∃ x ∈ Icc a b, Acs r u x} P := fun {a b} hab => by
    have h1 := null_ex (P := P) (F := fun x r => ‖r.inv u (cis (r.W u + x)) - r.inv u (cis (r.V 0 u))‖)
      (fun x => ((inv_aem hB u ((mW u).add_const x)).sub (inv_aem hB u (mV u))).norm) (by
        filter_upwards [hB] with r hr
        have h2 : Continuous fun x : ℝ => r.inv u (cis (r.W u + x)) := by
          rw [← continuousOn_univ]
          exact (hr.whole.gen u).1.comp (cis_cont.comp (continuous_const.add continuous_id)).continuousOn fun x _ => RadSew.mem_closure_D_cis _
        exact (h2.sub continuous_const).norm) (fun _ _ => norm_nonneg _) hab
    refine h1.congr (ae_of_all _ fun r => propext ?_)
    exact exists_congr fun x => and_congr_right fun _ => norm_sub_eq_zero_iff
  have m1 : NullMeasurableSet {r : Radial | ∀ s ≤ q, r.oneGap (u + s) ∈ Icc δ (2 * π - δ)} P :=
    N61_2Fin.null_window (f := fun s r => r.oneGap (u + s)) (fun s => (mG _).aemeasurable)
      (hB.mono fun r hr => ((hr.cset.2 0).sub hr.cset.1).comp (continuous_const.add continuous_id)) isClosed_Icc q
  have m2 : NullMeasurableSet {r : Radial | r.oneGap u ∉ Icc a b} P := ((mG u) measurableSet_Icc).compl.nullMeasurableSet
  have m3 : ∀ b₁ a₂ : ℚ, NullMeasurableSet {r : Radial | a < b₁ → b₁ < a₂ → (a₂ : ℝ) < b → ¬ ((∃ x ∈ Icc a (b₁ : ℝ), Acs r u x) ∧ ∃ x ∈ Icc (a₂ : ℝ) b, Acs r u x)} P := fun b₁ a₂ => by
    by_cases h : a < b₁ ∧ b₁ < a₂ ∧ (a₂ : ℝ) < b
    · have h2 := ((mA h.1).inter (mA h.2.2)).compl
      refine h2.congr (ae_of_all _ fun r => propext ?_)
      exact ⟨fun h3 _ _ _ h4 => h3 h4, fun h3 h4 => h3 h.1 h.2.1 h.2.2 h4⟩
    · have : {r : Radial | a < b₁ → b₁ < a₂ → (a₂ : ℝ) < b → ¬ ((∃ x ∈ Icc a (b₁ : ℝ), Acs r u x) ∧ ∃ x ∈ Icc (a₂ : ℝ) b, Acs r u x)} = univ :=
        eq_univ_of_forall fun r h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
      rw [this]; exact MeasurableSet.univ.nullMeasurableSet
  refine m1.inter (m2.inter ((NullMeasurableSet.iInter fun b₁ => NullMeasurableSet.iInter fun a₂ => m3 b₁ a₂).inter ?_))
  · have hS : Measurable fun r : Radial => shiftW r.W u := measurable_pi_iff.2 fun s => mW (u + s)
    have h1 := null_ex (P := P) (F := fun T r => Metric.infDist (cis (-r.W u) * radialTip (shiftW r.W u) T.toNNReal) (arc a b) + ‖r.tip (u + T.toNNReal) - r.inv u (cis (r.V 0 u))‖)
      (fun T => ?_) ?_ (fun _ _ => add_nonneg Metric.infDist_nonneg (norm_nonneg _)) (show (0 : ℝ) < q from hq)
    · refine h1.congr ?_
      filter_upwards [hB] with r hr
      refine propext (exists_congr fun T => and_congr_right fun hT => ?_)
      have hA := hr.gen
      have hc : IsClosed (arc a b) := (isCompact_Icc.image cis_cont).isClosed
      have hn : (arc a b).Nonempty := (nonempty_Icc.2 hab.le).image _
      have e1 : r.tip (u + T.toNNReal) = r.inv u (radialTip (shiftW r.W u) T.toNNReal) :=
        RadSew.radialTip_add hA.cont (hr.whole.gen u).1 ((N61_2Fin.whole_rest hr.whole hA u).gen T.toNNReal).1
      rw [add_eq_zero_iff_of_nonneg Metric.infDist_nonneg (norm_nonneg _), ← hc.mem_iff_infDist_zero hn, norm_eq_zero, sub_eq_zero, e1]
      constructor
      · rintro ⟨⟨x, hx, e⟩, e2⟩
        have e3 : radialTip (shiftW r.W u) T.toNNReal = cis (r.W u + x) :=
          mul_left_cancel₀ (N61_2Fin.cis_ne (-r.W u)) (by rw [turn, e])
        exact ⟨x, hx, e3, by unfold Acs; rw [← e3, e2]⟩
      · rintro ⟨x, hx, e3, e4⟩
        exact ⟨⟨x, hx, by rw [e3, turn]⟩, by rw [e3]; exact e4⟩
    · have m1 : AEMeasurable (fun r : Radial => cis (-r.W u) * radialTip (shiftW r.W u) T.toNNReal) P := by
        have : Measurable fun r : Radial => cis (-r.W u) * tipM T.toNNReal (shiftW r.W u) := (cis_cont.measurable.comp (mW u).neg).mul ((measurable_tipM _).comp hS)
        refine this.aemeasurable.congr ?_
        filter_upwards [hB] with r hr
        rw [tipM_eq (N28_1Fin.allGen_shift hr.gen u).cont (hr.gen.gen u _)]
      have m2 : AEMeasurable (fun r : Radial => r.tip (u + T.toNNReal)) P := by
        have : Measurable fun r : Radial => tipM (u + T.toNNReal) r.W := (measurable_tipM _).comp measurable_W
        refine this.aemeasurable.congr ?_
        filter_upwards [hB] with r hr
        exact tipM_eq hr.gen.cont (hr.gen.gen0 _)
      exact ((Metric.continuous_infDist_pt _).measurable.comp_aemeasurable m1).add ((m2.sub (inv_aem hB u (mV u))).norm)
    · filter_upwards [hB] with r hr
      have c1 : Continuous fun T : ℝ => radialTip (shiftW r.W u) T.toNNReal := (N28_1Fin.allGen_shift hr.gen u).tip0.comp continuous_real_toNNReal
      have c2 : Continuous fun T : ℝ => r.tip (u + T.toNNReal) := hr.gen.tip0.comp (continuous_const.add continuous_real_toNNReal)
      exact ((Metric.continuous_infDist_pt _).comp (continuous_const.mul c1)).add (c2.sub continuous_const).norm

/-! ### Its law -/

/-- The mark is free as long as the gap is inside `(0, 2π)`. -/
theorem mark_free (h : Bas r) {u T : ℝ≥0} (hin : ∀ s ∈ Icc u (u + T), r.oneGap s ∈ Ioo 0 (2 * π)) : N49_3Fin.Free (shiftW r.W u) T (r.V 0 u) := by
  have h1 := mark_char h hin
  have h2 := N58_1Fin.free_of_mark (N28_1Fin.allGen_shift h.gen u) (le_refl T) (fun s hs => (h1 s hs).1) fun s hs => (h1 s hs).2
  have e : r.W (u + (0 : ℝ).toNNReal) + r.oneGap (u + (0 : ℝ).toNNReal) = r.V 0 u := by
    rw [Real.toNNReal_zero, add_zero]; unfold Radial.oneGap; ring
  rw [e] at h2
  exact ⟨fun s hs => h2.1 s hs, h2.2⟩

theorem acs_past {r₀ : Radial} {u : ℝ≥0} (e2 : ∀ s ≤ u, r.W s = r₀.W s) (e3 : ∀ i, r.V i u = r₀.V i u) (x : ℝ) : Acs r u x ↔ Acs r₀ u x := by
  have h1 : r.inv u = r₀.inv u := N23_1.radialInv_eq_of_prefix fun s hs => e2 s hs
  unfold Acs; rw [h1, e2 u le_rfl, e3 0]

/-- **There is no return** through a single access. -/
theorem ev_null (hK : 4 < K) (hK8 : K < 8) (u : ℝ≥0) {q : ℝ≥0} (hq : 0 < q) {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a < b) (hb : b < 2 * π) :
    ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), r ∉ Ev u q δ a b := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  have hl : (CircleWord.one 0 0 (crit K)).legal := by
    have := N35_2Fin.one_legal (w := 0) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ hc
    rwa [add_zero] at this
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hl
  have hB := bas_ae (μ := μ) hK0 hc
  refine N72_5Fin.markov_null hK0 hε hcl u (ev_meas hB u hq δ hab) hB fun J r₀ hJ _ hpast hm hlaw hA => ?_
  have hcut : r₀.atCut (.one 0 0 (crit K)) u = .one (r₀.W u) (r₀.W u + r₀.oneGap u) (crit K) := by
    rw [show r₀.W u + r₀.oneGap u = r₀.V 0 u by unfold Radial.oneGap; ring]; exact RMk.atCut_one r₀ 0 0 (crit K) u
  rw [hcut] at hlaw
  have hcont : ∀ᵐ c ∂J, Continuous ((N21_1Pair.decodeRadial c).rest u).W := by
    filter_upwards [hA] with c hc using hc.gen.cont.comp (continuous_const.add continuous_id)
  -- the same accesses for the past `r₀`
  have hgap : ∀ c, (N21_1Pair.decodeRadial c).past u = r₀.past u → (N21_1Pair.decodeRadial c).oneGap u = r₀.oneGap u := fun c h => by
    obtain ⟨-, e2, e3⟩ := N72_5Fin.cut_past h (.one 0 0 (crit K))
    unfold Radial.oneGap; rw [e2 u le_rfl, e3 0]
  have huniq : ∀ c, (N21_1Pair.decodeRadial c).past u = r₀.past u → N21_1Pair.decodeRadial c ∈ Ev u q δ a b → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → Acs r₀ u x → ¬ Acs r₀ u y :=
    fun c h hE x hx y hy hxy h1 h2 => by
      obtain ⟨-, e2, e3⟩ := N72_5Fin.cut_past h (.one 0 0 (crit K))
      obtain ⟨b₁, h3, h4⟩ := exists_rat_btwn hxy
      obtain ⟨a₂, h5, h6⟩ := exists_rat_btwn h4
      have h7 := mem_iInter.1 (mem_iInter.1 hE.2.2.1 b₁) a₂ (hx.1.trans_lt h3) (by exact_mod_cast h5) (h6.trans_le hy.2)
      exact h7 ⟨⟨x, ⟨hx.1, h3.le⟩, (acs_past e2 e3 x).2 h1⟩, ⟨y, ⟨h6.le, hy.2⟩, (acs_past e2 e3 y).2 h2⟩⟩
  by_cases hex : ∃ x ∈ Icc a b, Acs r₀ u x ∧ r₀.oneGap u ∈ Ioo 0 (2 * π)
  swap
  · filter_upwards [hpast] with c h hE
    obtain ⟨-, e2, e3⟩ := N72_5Fin.cut_past h (.one 0 0 (crit K))
    obtain ⟨T, -, x, hx, -, h1⟩ := hE.2.2.2
    have h2 := hE.1 0 zero_le
    rw [add_zero, hgap c h] at h2
    exact hex ⟨x, hx, (acs_past e2 e3 x).1 h1, by linarith [h2.1], by linarith [h2.2]⟩
  obtain ⟨x, hx, hxA, hg⟩ := hex
  have hx0 : x ∈ Ioo 0 (2 * π) := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  by_cases hne : x = r₀.oneGap u
  · filter_upwards [hpast] with c h hE
    exact hE.2.1 (by show Radial.oneGap _ u ∈ _; rw [hgap c h, ← hne]; exact hx)
  filter_upwards [hit_real hK hK8 (w := r₀.W u) hg hx0 hne hm hlaw hcont, hpast, hA] with c h1 h h2 hE
  set r := N21_1Pair.decodeRadial c with hr
  obtain ⟨-, e2, e3⟩ := N72_5Fin.cut_past h (.one 0 0 (crit K))
  obtain ⟨T, hT, y, hy, e, h3⟩ := hE.2.2.2
  have hyx : y = x := by
    have h4 := (acs_past e2 e3 y).1 h3
    rcases lt_trichotomy y x with h5 | h5 | h5
    · exact (huniq c h hE y hy x hx h5 h4 hxA).elim
    · exact h5
    · exact (huniq c h hE x hx y hy h5 hxA h4).elim
  subst hyx
  have hTq : T.toNNReal ≤ q := Real.toNNReal_le_iff_le_coe.2 hT.2
  have h6 := mark_free h2 (u := u) (T := T.toNNReal) fun s hs => by
    have h7 := hE.1 (s - u) ((tsub_le_iff_left.2 hs.2).trans hTq)
    rw [add_tsub_cancel_of_le hs.1] at h7
    exact ⟨by linarith [h7.1], by linarith [h7.2]⟩
  rw [e2 u le_rfl] at e
  refine h1 T.toNNReal ?_ e
  rw [show r₀.W u + r₀.oneGap u = r₀.V 0 u by unfold Radial.oneGap; ring, ← e3 0]
  exact h6

end IGBlueprint.Lib.N72_7Fin.Kmo
