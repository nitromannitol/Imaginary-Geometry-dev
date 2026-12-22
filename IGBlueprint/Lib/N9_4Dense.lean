import IGBlueprint.Lib.N9_4Cuts
import IGBlueprint.Lib.N9_4Conjugate
import IGBlueprint.Lib.N8_1_n8_1_strict
import IGBlueprint.Lib.N8_2Half
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.N7_2Girsanov
import IGBlueprint.Lib.Koebe

/-!
# Node 9.4: from the standard chart to every side

The identity `Neutral`, proved for the left side at every wall, holds for the downward
walk in pocket coordinates for a dense set of pocket walls (one reference curve reads
all rational walls), hence for every wall by the continuity of node 8.1. This gives the
identity on both sides at every middle curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N7_4 (N7_3At)

attribute [-instance] IGBlueprint.curveTopology

/-- The downward walk marginal in pocket coordinates. -/
def denseLaw (k : ℝ) (s : Side) (w : Wall) : Measure Curve := (directWalkLaw k s w).map shield

/-- The reversal identity in pocket coordinates. -/
def DenseStd (k : ℝ) (s : Side) (w : Wall) : Prop :=
  reverseLaw (denseLaw k s w) = denseLaw k s.opp w.flip

theorem finite_denseLaw {k : ℝ} (hk : 0 < k) (s : Side) (w : Wall) :
    IsFiniteMeasure (denseLaw k s w) := by
  have := N7_3Base.isProbabilityMeasure_word_field hk (passWord k s w)
  unfold denseLaw directWalkLaw
  infer_instance

theorem curve_continuous_changeEnds : Continuous changeEnds :=
  (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).comp N17_2Rev.continuous_rev

theorem reverseLaw_reverseLaw (μ : Measure Curve) : reverseLaw (reverseLaw μ) = μ := by
  unfold reverseLaw
  rw [Measure.map_map curve_continuous_changeEnds.measurable
    curve_continuous_changeEnds.measurable]
  have e : changeEnds ∘ changeEnds = (id : Curve → Curve) :=
    funext N6_5.changeEnds_changeEnds
  rw [e, Measure.map_id]

theorem weakFor_curve_unique {μ : ℕ → Measure Curve} {ν ν' : Measure Curve}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : WeakFor Curve.fd atTop μ ν) (h' : WeakFor Curve.fd atTop μ ν') : ν = ν' := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y, Curve.fd x y < δ → |f x - f y| < ε := by
    intro x ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.1 f.continuous x ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have := hfδ y (by rw [dist_comm]; exact hy)
    rwa [Real.dist_eq, abs_sub_comm] at this
  have hb : ∃ C, ∀ x, |f x| ≤ C := ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩
  exact tendsto_nhds_unique (h f hf hb) (h' f hf hb)

/-! ### Moving walls -/

theorem top_eq_sum (w : Wall) : w.top = w.bottom + (w.steps.map Prod.snd).sum := by
  unfold Wall.top Wall.diff
  congr 1
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem w.steps Prod.snd

theorem moving_flip {u : Wall} {v : ℕ → Wall} (h : N8_1StageAlign.WallMoving u v) :
    N8_1StageAlign.WallMoving u.flip (fun n => (v n).flip) := by
  obtain ⟨hu, hv, hpos⟩ := h
  have hf : ∀ w : Wall, w.valid →
      w.flip = ⟨-w.top, w.steps.reverse.map fun m => (m.1⁻¹, m.2)⟩ :=
    fun w hw => N7_4.Wall.flip_eq hw
  have hlen : ∀ n, (v n).steps.length = u.steps.length := fun n => by
    simpa using congrArg List.length (hv n).2.2
  have htop : ∀ n, (v n).top = u.top := fun n => by
    rw [top_eq_sum, top_eq_sum, (hv n).2.1, (hv n).2.2]
  refine ⟨N7_4.Wall.valid_flip hu, fun n => ⟨N7_4.Wall.valid_flip (hv n).1, ?_, ?_⟩,
    fun i => ?_⟩
  · change (v n).flip.bottom = u.flip.bottom
    rw [hf _ (hv n).1, hf _ hu]
    exact congrArg Neg.neg (htop n)
  · change (v n).flip.steps.map Prod.snd = u.flip.steps.map Prod.snd
    rw [hf _ (hv n).1, hf _ hu]
    have e : (Prod.snd ∘ fun m : ℝ × ℝ => (m.1⁻¹, m.2)) = Prod.snd := rfl
    simp only [List.map_map, e, List.map_reverse]
    exact congrArg List.reverse (hv n).2.2
  · by_cases hi : i < u.steps.length
    · have hj : u.steps.length - 1 - i < u.steps.length := by omega
      have e : ∀ w : Wall, w.valid → w.steps.length = u.steps.length →
          (w.flip.steps.getD i (0, 0)).1 =
            ((w.steps.getD (u.steps.length - 1 - i) (0, 0)).1)⁻¹ := by
        intro w hw hl
        rw [hf w hw]
        have h1 : i < w.steps.reverse.length := by rw [List.length_reverse]; omega
        have h2 : u.steps.length - 1 - i < w.steps.length := by omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h1),
          List.getD_eq_getElem _ _ h2, List.getElem_map, List.getElem_reverse]
        simp only [hl]
      simp only [fun n => e _ (hv n).1 (hlen n), e u hu rfl]
      refine (hpos _).inv₀ ?_
      have h0 := hu.2 ⟨_, hj⟩
      rw [List.getD_eq_getElem _ _ hj]
      exact h0.ne'
    · have e : ∀ w : Wall, w.valid → w.steps.length = u.steps.length →
          w.flip.steps.getD i (0, 0) = (0, 0) := by
        intro w hw hl
        rw [hf w hw]
        apply List.getD_eq_default
        rw [List.length_map, List.length_reverse]
        omega
      simp only [fun n => e _ (hv n).1 (hlen n), e u hu rfl]
      exact tendsto_const_nhds

theorem denseStd_of_moving {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {v : ℕ → Wall}
    (h : N8_1StageAlign.WallMoving u v) (hv : ∀ n, DenseStd k s (v n)) : DenseStd k s u := by
  have h1 := ((N8_1StageAlign.n8_1_strict k hk).2 u v s h).1
  have h2 := ((N8_1StageAlign.n8_1_strict k hk).2 u.flip _ s.opp (moving_flip h)).1
  have h3 := N8_2Shield.weakFor_map curve_continuous_changeEnds h1
  have e : (fun n => (denseLaw k s (v n)).map changeEnds) =
      fun n => denseLaw k s.opp (v n).flip := funext hv
  change WeakFor Curve.fd atTop (fun n => (denseLaw k s (v n)).map changeEnds)
    ((denseLaw k s u).map changeEnds) at h3
  rw [e] at h3
  have := finite_denseLaw hk.1 s u
  have := finite_denseLaw hk.1 s.opp u.flip
  have : IsFiniteMeasure (reverseLaw (denseLaw k s u)) := by
    unfold reverseLaw; infer_instance
  exact weakFor_curve_unique h3 h2

theorem denseStd_right {k : ℝ} (h : ∀ w : Wall, w.valid → DenseStd k .left w) {w : Wall}
    (hw : w.valid) : DenseStd k .right w := by
  have h1 := h w.flip (N7_4.Wall.valid_flip hw)
  unfold DenseStd at h1
  rw [N7_4.Wall.flip_flip hw] at h1
  change reverseLaw (denseLaw k .right w) = denseLaw k .left w.flip
  change reverseLaw (denseLaw k .left w.flip) = denseLaw k .right w at h1
  rw [← h1]
  exact reverseLaw_reverseLaw _

/-! ### The identity at a middle curve -/

theorem map_cancel {F : Curve → Curve} (hF : Continuous F) {T : Set Curve}
    (hT : MeasurableSet T) (hi : InjOn F T) {A B : Measure Curve}
    (hA : ∀ᵐ d ∂A, d ∈ T) (hB : ∀ᵐ d ∂B, d ∈ T) (h : A.map F = B.map F) : A = B := by
  ext S hS
  have key : ∀ m : Measure Curve, (∀ᵐ d ∂m, d ∈ T) → m S = (m.map F) (F '' (S ∩ T)) := by
    intro m hm
    have hm' : MeasurableSet (F '' (S ∩ T)) :=
      (hS.inter hT).image_of_continuousOn_injOn hF.continuousOn (hi.mono inter_subset_right)
    rw [Measure.map_apply hF.measurable hm']
    refine measure_congr ?_
    filter_upwards [hm] with d hd
    change (d ∈ S) = (d ∈ F ⁻¹' (F '' (S ∩ T)))
    apply propext
    constructor
    · intro hdS
      exact ⟨d, ⟨hdS, hd⟩, rfl⟩
    · rintro ⟨e, he, hed⟩
      rw [← hi he.2 hd hed]
      exact he.1
  rw [key A hA, key B hB, h]

theorem n73All {k : ℝ} (hk : ordinary k) : N7_3At k :=
  fun s u hu => N7_3.n7_3_strict k s u hk hu

theorem ae_inHalf {k : ℝ} (hk : ordinary k) (s : Side) {w : Wall} (hw : w.valid) :
    ∀ᵐ ab ∂directWalkLaw k s w, N8_2Shield.InHalf ab :=
  N8_2Half.walksInHalf_of_n73 (fun k s u hk hu => N7_3.n7_3_strict k s u hk hu) hk s hw
    (N7_4.passes_aemeasurable hk hw (n73All hk)).2.2.2

theorem ae_trace_denseLaw {k : ℝ} (hk : ordinary k) (s : Side) {w : Wall} (hw : w.valid) :
    ∀ᵐ d ∂denseLaw k s w, d.trace ⊆ closure half := by
  have hshield : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
  have hT := (N17_2Chart.isClosed_traceIn (isClosed_closure (s := half))).measurableSet
  refine (ae_map_iff hshield.aemeasurable hT).2 ?_
  filter_upwards [ae_inHalf hk s hw] with ab hab
  change ab.2.rev.trace ⊆ closure half
  rw [N7_3Base.curve_trace_rev]
  exact hab.2

theorem shieldLaw_dense {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} {M : Curve}
    (hch : ContinuousOn (incident M s.sign).chart (closure half))
    (hv : (u.inSide (incident M s.sign)).valid) :
    shieldLaw k s u M = (denseLaw k s (u.inSide (incident M s.sign))).map
      (fun d => d.map (N6_3.foldChart (incident M s.sign).chart)) := by
  have hρ : Continuous (N6_3.foldChart (incident M s.sign).chart) :=
    N6_3.continuous_foldChart hch
  have hm : Measurable fun d : Curve => d.map (N6_3.foldChart (incident M s.sign).chart) :=
    (N17_2Chart.continuous_mapCurve hρ).measurable
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hshield : Measurable shield := hrev.comp measurable_snd
  rw [N8_2Shield.shieldLaw_eq k s u hch (ae_inHalf hk s hv)]
  unfold denseLaw
  rw [Measure.map_map (N8_2Shield.continuous_readDown hch).measurable measurable_snd,
    Measure.map_map hm hshield]
  refine congrArg (fun f => Measure.map f _) (funext fun ab => ?_)
  exact N3_2.rev_map isCompact_univ (subset_univ _) hρ.continuousOn

/-- **The identity at a middle curve is the identity in pocket coordinates.** -/
theorem identity_iff {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid)
    {c : Curve} (hm : Middle c) :
    reverseLaw (shieldLaw k s u c) = shieldLaw k s.opp u.flip (changeEnds c) ↔
      DenseStd k s (u.inSide (incident c s.sign)) := by
  have hfree := freeOn_of_middle hm s
  have hdisj : Disjoint c.trace s.physicalRay := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨y, hy, rfl⟩
    exact disjoint_left.1 hfree.disj (show y ∈ c.realTrace from hx) hy
  obtain ⟨-, heq, hinv⟩ := N7_2Pocket.full_ray_pocket_changeEnds hm.2.1 hm.1 hdisj
  have hside := N7_4.incident_side_of_free hfree.simple hfree.chord hfree.disj
  have hq : (incident c s.sign).ofChord c := hside.2.1
  have hqs : (incident c s.sign).side = s := hside.2.2.1
  have hdisj' : Disjoint (changeEnds c).realTrace s.opp.ray := by
    refine disjoint_left.2 fun y hy hyr => ?_
    have h1 : realPt y ∈ (changeEnds c).trace := hy
    rw [N6_6Pocket.trace_changeEnds] at h1
    have h2 : realPt y ∈ exchange '' s.physicalRay := by
      rw [N7_4.exchange_physicalRay]
      exact ⟨y, hyr, rfl⟩
    obtain ⟨z, hz, hzy⟩ := h1
    obtain ⟨z', hz', hz'y⟩ := h2
    have hzz : z' = z := by
      have := congrArg exchange (hz'y.trans hzy.symm)
      rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    exact disjoint_left.1 hdisj hz (hzz ▸ hz')
  have hside' := N7_4.incident_side_of_free (N6_6Pocket.simple_changeEnds hm.2.1)
    (N6_5.halfChord_changeEnds hm.1) hdisj'
  have hqs' : (incident (changeEnds c) s.opp.sign).side = s.opp := hside'.2.2.1
  have hw : (u.inSide (incident c s.sign)).valid :=
    N7_4.inSide_valid_of_free hu hfree.simple hfree.chord hfree.disj
  have hflip : u.flip.inSide (incident (changeEnds c) s.opp.sign) =
      (u.inSide (incident c s.sign)).flip := by
    rw [N7_4.Wall.flip_eq hw, N7_4.Wall.flip_eq hu, N7_4.Wall.inSide_top_eq]
    unfold Wall.inSide
    simp only [List.map_reverse, List.map_map, Wall.mk.injEq, true_and]
    refine congrArg List.reverse (List.map_congr_left fun m hmem => ?_)
    have hm0 : 0 < m.1 := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      rw [← hi]
      exact hu.2 i
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    have hss : s.sign * s.sign = 1 := N4_5G.sign_sq s
    have hopp : s.opp.sign = -s.sign := by cases s <;> norm_num [Side.sign, Side.opp]
    have hy : s.opp.sign * m.1⁻¹ ∈ s.opp.ray := by
      change 0 < s.opp.sign * (s.opp.sign * m.1⁻¹)
      rw [hopp]
      have : -s.sign * (-s.sign * m.1⁻¹) = m.1⁻¹ := by linear_combination m.1⁻¹ * hss
      rw [this]
      positivity
    rw [hqs', hqs, hinv _ hy]
    have hinv1 : s.sign⁻¹ = s.sign := inv_eq_of_mul_eq_one_right hss
    have e : -(s.opp.sign * m.1⁻¹)⁻¹ = s.sign * m.1 := by
      rw [hopp, mul_inv, inv_inv, inv_neg, hinv1]
      ring
    rw [e, abs_neg, abs_inv]
  have hch : ContinuousOn (incident c s.sign).chart (closure half) :=
    N8_2Pocket.continuousOn_incident hm s
  have hch' : ContinuousOn (incident (changeEnds c) s.opp.sign).chart (closure half) := by
    refine ContinuousOn.congr ?_ heq
    exact N17_2Rev.continuous_exchange.comp_continuousOn
      (hch.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
  have hρ : Continuous (N6_3.foldChart (incident c s.sign).chart) :=
    N6_3.continuous_foldChart hch
  have hρ' : Continuous (N6_3.foldChart (incident (changeEnds c) s.opp.sign).chart) :=
    N6_3.continuous_foldChart hch'
  set w := u.inSide (incident c s.sign) with hwdef
  set ρ := N6_3.foldChart (incident c s.sign).chart with hρdef
  set G : SphereMap := exchange ∘ ρ with hGdef
  have hG : Continuous G := N17_2Rev.continuous_exchange.comp hρ
  set F : Curve → Curve := fun d => d.map G with hFdef
  have hF : Continuous F := N17_2Chart.continuous_mapCurve hG
  set E : Curve → Curve := fun d => d.map exchange with hEdef
  have hE : Continuous E := N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  set A := (denseLaw k s w).map Curve.rev with hAdef
  set B := (denseLaw k s.opp w.flip).map E with hBdef
  have hTm : MeasurableSet {d : Curve | d.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn (isClosed_closure (s := half))).measurableSet
  have hA : ∀ᵐ d ∂A, d.trace ⊆ closure half := by
    refine (ae_map_iff hrev.aemeasurable hTm).2 ?_
    filter_upwards [ae_trace_denseLaw hk s hw] with d hd
    rwa [N7_3Base.curve_trace_rev]
  have hwf : w.flip.valid := N7_4.Wall.valid_flip hw
  have hB : ∀ᵐ d ∂B, d.trace ⊆ closure half := by
    refine (ae_map_iff hE.measurable.aemeasurable hTm).2 ?_
    filter_upwards [ae_trace_denseLaw hk s.opp hwf] with d hd
    change (d.map exchange).trace ⊆ closure half
    rw [N7_1C.trace_map d N17_2Rev.continuous_exchange]
    rintro _ ⟨z, hz, rfl⟩
    exact N3_2.mapsTo_exchange (hd hz)
  have hL : reverseLaw (shieldLaw k s u c) = A.map F := by
    unfold reverseLaw
    rw [shieldLaw_dense hk s hch hw, ← hwdef, ← hρdef, hAdef,
      Measure.map_map curve_continuous_changeEnds.measurable
        (N17_2Chart.continuous_mapCurve hρ).measurable,
      Measure.map_map hF.measurable hrev]
    refine congrArg (fun f => Measure.map f _) (funext fun d => ?_)
    change (d.map ρ).rev.map exchange = d.rev.map G
    rw [N3_2.rev_map isCompact_univ (subset_univ _) hρ.continuousOn]
    exact N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hρ.continuousOn
      (mapsTo_univ _ _) N17_2Rev.continuous_exchange.continuousOn
  have hR : shieldLaw k s.opp u.flip (changeEnds c) = B.map F := by
    have hv' : (u.flip.inSide (incident (changeEnds c) s.opp.sign)).valid := by
      rw [hflip]; exact hwf
    rw [shieldLaw_dense hk s.opp hch' hv', hflip, hBdef,
      Measure.map_map hF.measurable hE.measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_trace_denseLaw hk s.opp hwf] with d hd
    change d.map (N6_3.foldChart (incident (changeEnds c) s.opp.sign).chart) =
      (d.map exchange).map G
    rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
      N17_2Rev.continuous_exchange.continuousOn (mapsTo_univ _ _) hG.continuousOn]
    refine N17_2Chart.map_congr hd fun z hz => ?_
    have hz' : exchange z ∈ closure half := N3_2.mapsTo_exchange hz
    rw [N6_3.foldChart_of_mem _ hz, heq hz]
    change exchange ((incident c s.sign).chart (exchange z)) = exchange (ρ (exchange z))
    rw [hρdef, N6_3.foldChart_of_mem _ hz']
  have hstd : DenseStd k s w ↔ A = B := by
    have h1 : reverseLaw (denseLaw k s w) = A.map E := by
      unfold reverseLaw
      rw [hAdef, Measure.map_map hE.measurable hrev]
      rfl
    have hEE : ∀ m : Measure Curve, (m.map E).map E = m := by
      intro m
      rw [Measure.map_map hE.measurable hE.measurable]
      have e : E ∘ E = (id : Curve → Curve) := by
        funext d
        change (d.map exchange).map exchange = d
        rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
          N17_2Rev.continuous_exchange.continuousOn (mapsTo_univ _ _)
          N17_2Rev.continuous_exchange.continuousOn]
        have e2 : exchange ∘ exchange = (id : SphereMap) := funext N3_2.exchange_exchange
        rw [e2]
        exact N7_3Base.curve_map_id d
      rw [e, Measure.map_id]
    unfold DenseStd
    rw [h1]
    constructor
    · intro h
      rw [hBdef, ← h, hEE]
    · intro h
      rw [h, hBdef, hEE]
  rw [hL, hR, hstd]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  refine map_cancel hF hTm ?_ hA hB h
  intro a ha b hb hab
  refine N7_4.map_injective_on (isClosed_closure (s := half)).isCompact ha hb
    hG.continuousOn ?_ hab
  intro x hx y hy hxy
  have h1 : ρ x = ρ y := by
    have := congrArg exchange hxy
    simpa only [hGdef, Function.comp_apply, N3_2.exchange_exchange] using this
  rw [hρdef, N6_3.foldChart_of_mem _ hx, N6_3.foldChart_of_mem _ hy] at h1
  exact N6_4.chart_inj hq hx hy h1

/-! ### Equivalence of the reference laws under moved positions -/

/-- The wall with bottom `β`, increments `d` at positions `x`. -/
def wallOf (β : ℝ) {n : ℕ} (d x : Fin n → ℝ) : Wall := ⟨β, List.ofFn fun i => (x i, d i)⟩

theorem wallOf_self (w : Wall) :
    wallOf w.bottom (fun i => (w.steps.get i).2) (fun i => (w.steps.get i).1) = w := by
  unfold wallOf
  have : (List.ofFn fun i => ((w.steps.get i).1, (w.steps.get i).2)) = w.steps :=
    List.ofFn_get w.steps
  rw [this]

theorem sum_ofFn_idx {n : ℕ} (g : Fin n → ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    ∑ i : Fin (List.ofFn g).length, f ((List.ofFn g).get i) = ∑ i, f (g i) := by
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem, List.map_ofFn, List.sum_ofFn]
  rfl

theorem wallOf_valid {β : ℝ} {n : ℕ} {d x : Fin n → ℝ} (hx : StrictMono x)
    (h0 : ∀ i, 0 < x i) : (wallOf β d x).valid := by
  have hl : (wallOf β d x).steps.length = n := List.length_ofFn
  have hg : ∀ i : Fin (wallOf β d x).steps.length,
      (wallOf β d x).pos i = x (Fin.cast hl i) := by
    intro i
    have h : ∀ (j : ℕ) (hj : j < (List.ofFn fun i => (x i, d i)).length),
        ((List.ofFn fun i => (x i, d i))[j]'hj).1 = x ⟨j, List.length_ofFn (f := fun i => (x i, d i)) ▸ hj⟩ :=
      fun j hj => congrArg Prod.fst (List.getElem_ofFn (f := fun i => (x i, d i)) hj)
    exact h i.1 i.2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [hg, hg]
    exact hx (show Fin.cast hl i < Fin.cast hl j from hij)
  · rw [hg]
    exact h0 _

theorem valid_strictMono {w : Wall} (hw : w.valid) :
    StrictMono (fun i => (w.steps.get i).1) ∧ ∀ i, 0 < (w.steps.get i).1 :=
  ⟨hw.1, hw.2⟩

/-- The protected increment at the `i`-th position of an ordered wall. -/
def protInc (β : ℝ) {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  |β + ∑ j, if j ≤ i then d j else 0| - |β + ∑ j, if j < i then d j else 0|

def protWord (k β : ℝ) {n : ℕ} (d x : Fin n → ℝ) : Word :=
  ⟨(0, avoid k + |β|) :: List.ofFn (fun i => (-x i, protInc β d i)), [(0, avoid k + |0|)]⟩

theorem protectedWord_wallOf (k β : ℝ) {n : ℕ} (d x : Fin n → ℝ) (hx : StrictMono x) :
    (twoWalls (wallOf β d x) (.constant 0)).protectedWord k = protWord k β d x := by
  have hval : ∀ r, (wallOf β d x).val r = β + ∑ j, if x j ≤ r then d j else 0 := by
    intro r
    change β + ∑ i : Fin (List.ofFn fun i => (x i, d i)).length,
      (fun m : ℝ × ℝ => if m.1 ≤ r then m.2 else 0)
        ((List.ofFn fun i => (x i, d i)).get i) = _
    exact congrArg (β + ·) (sum_ofFn_idx (fun i => (x i, d i))
      (fun m : ℝ × ℝ => if m.1 ≤ r then m.2 else 0))
  have hprior : ∀ r, (wallOf β d x).prior r = β + ∑ j, if x j < r then d j else 0 := by
    intro r
    change β + ∑ i : Fin (List.ofFn fun i => (x i, d i)).length,
      (fun m : ℝ × ℝ => if m.1 < r then m.2 else 0)
        ((List.ofFn fun i => (x i, d i)).get i) = _
    exact congrArg (β + ·) (sum_ofFn_idx (fun i => (x i, d i))
      (fun m : ℝ × ℝ => if m.1 < r then m.2 else 0))
  have hl : (twoWalls (wallOf β d x) (.constant 0)).required .left := Or.inl rfl
  have hr : (twoWalls (wallOf β d x) (.constant 0)).required .right := Or.inl rfl
  unfold Profile.protectedWord Profile.wordFor Profile.wallWeights protWord
  rw [if_pos hl, if_pos hr]
  congr 1
  change (0, avoid k + |β|) :: ((List.ofFn fun i => (x i, d i)).map fun m =>
      (m.1, (avoid k + |(wallOf β d x).val m.1|) -
        (avoid k + |(wallOf β d x).prior m.1|))).map
        (fun m => (Side.left.sign * m.1, m.2)) = _
  rw [List.map_ofFn, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have h1 : (∑ j, if x j ≤ x i then d j else 0) = ∑ j, if j ≤ i then d j else 0 :=
    Finset.sum_congr rfl fun j _ => by simp only [hx.le_iff_le]
  have h2 : (∑ j, if x j < x i then d j else 0) = ∑ j, if j < i then d j else 0 :=
    Finset.sum_congr rfl fun j _ => by simp only [hx.lt_iff_lt]
  simp only [Function.comp_apply, Prod.mk.injEq]
  refine ⟨by simp [Side.sign], ?_⟩
  rw [hval, hprior, h1, h2]
  unfold protInc
  ring

theorem mem_marks {w : Word} {y : ℝ} (hy : y ∈ w.marks) :
    y = 0 ∨ y ∈ w.left.map Prod.fst ∨ y ∈ w.right.map Prod.fst := by
  rcases hy with h | h | h
  · exact Or.inl h
  · obtain ⟨j, rfl⟩ := h
    exact Or.inr (Or.inl (List.mem_map_of_mem (List.get_mem _ _)))
  · obtain ⟨j, rfl⟩ := h
    exact Or.inr (Or.inr (List.mem_map_of_mem (List.get_mem _ _)))

theorem protWord_marks {k β : ℝ} {n : ℕ} {d x : Fin n → ℝ} {y : ℝ}
    (hy : y ∈ (protWord k β d x).marks) : y = 0 ∨ ∃ i, y = -x i := by
  rcases mem_marks hy with h | h | h
  · exact Or.inl h
  · simp only [protWord, List.map_cons, List.map_ofFn, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      exact Or.inr ⟨i, hi.symm⟩
  · simp only [protWord, List.map_cons, List.map_nil, List.mem_singleton] at h
    exact Or.inl h

theorem word_cum_eq (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun m => if |m.1| ≤ r then m.2 else 0)

theorem protWord_cum_left (k β : ℝ) {n : ℕ} (d x : Fin n → ℝ) (h0 : ∀ i, 0 < x i) {r : ℝ}
    (hr : 0 ≤ r) :
    (protWord k β d x).cum .left r =
      (avoid k + |β|) + ∑ i, if x i ≤ r then protInc β d i else 0 := by
  rw [word_cum_eq]
  change (((0, avoid k + |β|) :: List.ofFn (fun i => (-x i, protInc β d i))).map
    fun m => if |m.1| ≤ r then m.2 else 0).sum = _
  rw [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  congr 1
  · simp [hr]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, abs_neg, abs_of_pos (h0 i)]

/-- Positions separated from zero and from each other by more than `3ρ`. -/
def Spread {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 3 * ρ < x i) ∧ ∀ i j, i < j → 3 * ρ < x j - x i

theorem Spread.strictMono {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x : Fin n → ℝ} (h : Spread ρ x) :
    StrictMono x := fun i j hij => by have := h.2 i j hij; linarith

theorem Spread.pos {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x : Fin n → ℝ} (h : Spread ρ x) (i : Fin n) :
    0 < x i := by have := h.1 i; linarith

theorem Spread.gap {n : ℕ} {ρ : ℝ} {x : Fin n → ℝ} (h : Spread ρ x) {i j : Fin n}
    (hij : i ≠ j) : 3 * ρ < |x i - x j| := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rw [abs_sub_comm]
    exact lt_of_lt_of_le (h.2 i j hlt) (le_abs_self _)
  · exact lt_of_lt_of_le (h.2 j i hlt) (le_abs_self _)

theorem Spread.combo {n : ℕ} {ρ : ℝ} {x y : Fin n → ℝ} (hx : Spread ρ x) (hy : Spread ρ y)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Spread ρ (fun i => (1 - t) * x i + t * y i) := by
  have key : ∀ a b : ℝ, 3 * ρ < a → 3 * ρ < b → 3 * ρ < (1 - t) * a + t * b := by
    intro a b ha hb
    have h := (convex_Ioi (3 * ρ)) (mem_Ioi.2 ha) (mem_Ioi.2 hb) (sub_nonneg.2 ht1) ht0
      (by ring)
    simpa only [smul_eq_mul, mem_Ioi] using h
  refine ⟨fun i => key _ _ (hx.1 i) (hy.1 i), fun i j hij => ?_⟩
  have h := key _ _ (hx.2 i j hij) (hy.2 i j hij)
  have e : (1 - t) * (x j - x i) + t * (y j - y i) =
      ((1 - t) * x j + t * y j) - ((1 - t) * x i + t * y i) := by ring
  rwa [e] at h

theorem profile_valid {β : ℝ} {n : ℕ} {d x : Fin n → ℝ} (hx : StrictMono x)
    (h0 : ∀ i, 0 < x i) : (twoWalls (wallOf β d x) (.constant 0)).valid := by
  refine ⟨fun s => ?_, fun h => (h rfl).elim⟩
  cases s
  · exact wallOf_valid hx h0
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- **One small move of the positions preserves the null sets off the moved segments.** -/
theorem small_move {k β : ℝ} (hk : ordinary k) {n : ℕ} {d x y : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : Spread ρ x) (hy : Spread ρ y) (hxy : ∀ i, |y i - x i| ≤ ρ / 4)
    {T : Set Sph} (hT : IsClosed T)
    (hsub : ∀ p ∈ closure half, p ≠ pole → ∀ i, ‖value p + (x i : ℂ)‖ ≤ ρ → p ∈ T)
    {A : Set Curve} (hA : MeasurableSet A)
    (h : chordal k (protWord k β d x) (A ∩ {c | Disjoint c.trace T}) = 0) :
    chordal k (protWord k β d y) (A ∩ {c | Disjoint c.trace T}) = 0 := by
  let L : Boxes := ⟨n, fun i => -x i, fun _ => ρ⟩
  have hready : ∀ z : Fin n → ℝ, Spread ρ z → (protWord k β d z).ready := by
    intro z hz
    rw [← protectedWord_wallOf k β d z (hz.strictMono hρ)]
    exact N7_2Algebra.Profile.protectedWord_ready
      (profile_valid (hz.strictMono hρ) (hz.pos hρ)) hk.1
  have hxpos := hx.pos hρ
  have hρx : ∀ i, ρ < x i := fun i => by have := hx.1 i; linarith
  have hcomp : L.comparison (protWord k β d x) (protWord k β d y) (1 / 4) := by
    refine ⟨⟨fun i => ⟨hρ, ?_⟩, fun i j hij => ?_⟩, by norm_num, le_rfl, hready x hx,
      hready y hy, ?_, ?_, ?_, ?_⟩
    · change ρ < |-x i|
      rw [abs_neg, abs_of_pos (hxpos i)]
      exact hρx i
    · change ρ + ρ < |-x i - -x j|
      have e : -x i - -x j = -(x i - x j) := by ring
      rw [e, abs_neg]
      have := hx.gap (show i ≠ j from hij)
      linarith
    · intro m hm i hmi
      change |m - -x i| ≤ ρ at hmi
      change |m - -x i| ≤ 1 / 4 * ρ
      rcases protWord_marks hm with rfl | ⟨j, rfl⟩
      · rw [zero_sub, neg_neg, abs_of_pos (hxpos i)] at hmi
        exact absurd hmi (not_le.2 (hρx i))
      · have e : -x j - -x i = x i - x j := by ring
        rw [e] at hmi ⊢
        by_cases hij : i = j
        · subst hij
          rw [sub_self, abs_zero]
          positivity
        · have := hx.gap hij
          linarith
    · intro m hm i hmi
      change |m - -x i| ≤ ρ at hmi
      change |m - -x i| ≤ 1 / 4 * ρ
      rcases protWord_marks hm with rfl | ⟨j, rfl⟩
      · rw [zero_sub, neg_neg, abs_of_pos (hxpos i)] at hmi
        exact absurd hmi (not_le.2 (hρx i))
      · have e : -y j - -x i = x i - y j := by ring
        rw [e] at hmi ⊢
        by_cases hij : i = j
        · subst hij
          rw [abs_sub_comm]
          exact (hxy i).trans_eq (by ring)
        · have h1 := hx.gap hij
          have h2 := hxy j
          have h3 := abs_sub_le (x i) (y j) (x j)
          linarith
    · intro s
      cases s
      · rw [protWord_cum_left k β d x hxpos le_rfl,
          protWord_cum_left k β d y (hy.pos hρ) le_rfl]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_neg (not_le.2 (hxpos i)), if_neg (not_le.2 (hy.pos hρ i))]
      · rfl
    · intro s z hz hun
      cases s
      · have hz0 : z < 0 := by
          have h1 : 0 < Side.left.sign * z := hz
          norm_num [Side.sign] at h1
          exact h1
        rw [protWord_cum_left k β d x hxpos (abs_nonneg z),
          protWord_cum_left k β d y (hy.pos hρ) (abs_nonneg z)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfar : ρ < |(|z|) - x i| := by
          by_contra hcon
          rw [not_lt] at hcon
          apply hun
          refine ⟨?_, OnePoint.coe_ne_infty _, i, ?_⟩
          · refine N9_8.realPt_mem_closure_half z
          · change ‖(z : ℂ) - ((-x i : ℝ) : ℂ)‖ ≤ ρ
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [abs_of_neg hz0] at hcon
            have e : z - -x i = -(-z - x i) := by ring
            rw [e, abs_neg]
            exact hcon
        have hsm := abs_le.1 (hxy i)
        have : (x i ≤ |z|) ↔ (y i ≤ |z|) := by
          rcases lt_abs.1 hfar with h | h
          · exact ⟨fun _ => by linarith [hsm.2], fun _ => by linarith⟩
          · exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith [hsm.1])⟩
        simp only [this]
      · rfl
  obtain ⟨K, -, hK⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  have heqv := (N6_1.n6_1_of_distortion k hk.1 hK).1 L _ _ _ hcomp
  have hU : IsClosed L.union := N6_1.isClosed_union L
  have hUT : L.union ⊆ T := by
    rintro p ⟨hp, hpole, i, hi⟩
    refine hsub p hp hpole i ?_
    have e : value p - ((L.x i : ℝ) : ℂ) = value p + (x i : ℂ) := by
      change value p - ((-x i : ℝ) : ℂ) = _
      push_cast
      ring
    rwa [e] at hi
  set E : Set Curve := A ∩ {c | Disjoint c.trace T} with hEdef
  have hEm : MeasurableSet E := hA.inter (N7_2Girsanov.measurableSet_disjoint_trace hT)
  have hEU : E ⊆ {c | Disjoint c.trace L.union} := fun c hc => hc.2.mono_right hUT
  have hstop : ∀ w : Word, L.stopped k w E = chordal k w E := by
    intro w
    unfold Boxes.stopped
    rw [Measure.map_apply (N6_1C.measurable_through hU) hEm,
      N7_2Girsanov.preimage_through_eq_of_subset_disjoint hU hEU]
  rw [← hstop]
  exact heqv.2 (by rw [hstop]; exact h)

/-- The closed `ρ`-neighbourhood, in the closed upper half, of the segments swept by the
moved positions. -/
def swept {n : ℕ} (x y : Fin n → ℝ) (ρ : ℝ) : Set Sph :=
  closure half ∩ (OnePoint.some '' ⋃ i, (fun q : ℝ × ℂ => q.2 - (q.1 : ℂ)) ''
    (uIcc (x i) (y i) ×ˢ Metric.closedBall 0 ρ))

theorem isClosed_swept {n : ℕ} (x y : Fin n → ℝ) (ρ : ℝ) : IsClosed (swept x y ρ) := by
  refine isClosed_closure.inter (IsCompact.isClosed ?_)
  refine (isCompact_iUnion fun i => ?_).image OnePoint.continuous_coe
  exact (isCompact_uIcc.prod (isCompact_closedBall _ _)).image
    (continuous_snd.sub (Complex.continuous_ofReal.comp continuous_fst))

theorem mem_swept {n : ℕ} {x y : Fin n → ℝ} {ρ : ℝ} {p : Sph} (hp : p ∈ closure half)
    (hpole : p ≠ pole) (i : Fin n) {t : ℝ} (ht : t ∈ uIcc (x i) (y i))
    (hn : ‖value p + (t : ℂ)‖ ≤ ρ) : p ∈ swept x y ρ := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpole
  refine ⟨hp, z, mem_iUnion.2 ⟨i, (t, z + (t : ℂ)), ⟨ht, ?_⟩, by simp⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact hn

/-- **Moving the positions preserves the null sets off the swept segments.** -/
theorem large_move {k β : ℝ} (hk : ordinary k) {n : ℕ} {d x y : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : Spread ρ x) (hy : Spread ρ y) {A : Set Curve} (hA : MeasurableSet A)
    (h : chordal k (protWord k β d x) (A ∩ {c | Disjoint c.trace (swept x y ρ)}) = 0) :
    chordal k (protWord k β d y) (A ∩ {c | Disjoint c.trace (swept x y ρ)}) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (∑ i, |y i - x i|) / ρ + 1)
  have hsum : 0 ≤ ∑ i, |y i - x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h4 : 4 * (∑ i, |y i - x i|) ≤ ρ * N := by
    have h1 : 4 * (∑ i, |y i - x i|) / ρ ≤ N := by linarith
    rw [div_le_iff₀ hρ] at h1
    linarith [h1]
  set z : ℕ → Fin n → ℝ := fun j i => (1 - (j : ℝ) / N) * x i + (j : ℝ) / N * y i with hz
  have ht : ∀ j ≤ N, 0 ≤ (j : ℝ) / N ∧ (j : ℝ) / N ≤ 1 := fun j hj =>
    ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hj)⟩
  have hsp : ∀ j ≤ N, Spread ρ (z j) := fun j hj => hx.combo hy (ht j hj).1 (ht j hj).2
  have chain : ∀ j ≤ N, chordal k (protWord k β d (z j))
      (A ∩ {c | Disjoint c.trace (swept x y ρ)}) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : z 0 = x := by
        funext i
        simp [hz]
      rwa [e]
    | succ j ih =>
      intro hj
      have hj' : j ≤ N := by omega
      refine small_move hk hρ (hsp j hj') (hsp (j + 1) hj) (fun i => ?_)
        (isClosed_swept x y ρ) (fun p hp hpole i hpi => ?_) hA (ih hj')
      · have e : z (j + 1) i - z j i = (y i - x i) / N := by
          simp only [hz]
          push_cast
          ring
        rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
        have h1 : |y i - x i| ≤ ∑ i, |y i - x i| :=
          Finset.single_le_sum (f := fun i => |y i - x i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
        linarith
      · refine mem_swept hp hpole i ?_ hpi
        rw [← segment_eq_uIcc]
        exact ⟨1 - (j : ℝ) / N, (j : ℝ) / N, sub_nonneg.2 (ht j hj').2, (ht j hj').1,
          by ring, rfl⟩
  have e : z N = y := by
    funext i
    simp [hz, div_self hN0.ne']
  simpa only [e] using chain N le_rfl

theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (P : ι → Prop)
    (h : ∀ i, P i → 0 < f i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, P i → δ ≤ f i := by
  classical
  have := Fintype.ofFinite ι
  by_cases hne : (Finset.univ.filter P).Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ f hne
    refine ⟨f i, h i (Finset.mem_filter.1 hi).2, fun j hj => ?_⟩
    exact hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  · refine ⟨1, one_pos, fun i hi => (hne ⟨i, ?_⟩).elim⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩

theorem exists_spread {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (h0 : ∀ i, 0 < x i) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, ρ ≤ r → Spread ρ x := by
  obtain ⟨a, ha, hax⟩ := exists_pos_le x (fun _ => True) (fun i _ => h0 i)
  obtain ⟨b, hb, hbx⟩ := exists_pos_le (fun p : Fin n × Fin n => x p.2 - x p.1)
    (fun p => p.1 < p.2) (fun p hp => sub_pos.2 (hx hp))
  refine ⟨min a b / 4, by positivity, fun ρ hρ => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · have h1 := hax i trivial
    have h2 := min_le_left a b
    have h3 := lt_min ha hb
    linarith
  · have h1 : b ≤ x j - x i := hbx (i, j) hij
    have h2 := min_le_right a b
    have h3 := lt_min ha hb
    linarith

/-- **The protected reference laws of moved positions are absolutely continuous.** -/
theorem reference_ac {k β : ℝ} (hk : ordinary k) {n : ℕ} {d x y : Fin n → ℝ}
    (hx : StrictMono x) (hx0 : ∀ i, 0 < x i) (hy : StrictMono y) (hy0 : ∀ i, 0 < y i) :
    (twoWalls (wallOf β d y) (.constant 0)).reference k ≪
      (twoWalls (wallOf β d x) (.constant 0)).reference k := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
  obtain ⟨r, hr, hrx⟩ := exists_spread hx hx0
  obtain ⟨r', hr', hry⟩ := exists_spread hy hy0
  set ρ : ℕ → ℝ := fun m => min r r' / (m + 1) with hρdef
  have hρ : ∀ m, 0 < ρ m := fun m => div_pos (lt_min hr hr') (by positivity)
  have hρle : ∀ m, ρ m ≤ min r r' := fun m =>
    div_le_self (lt_min hr hr').le (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
  have hmove : ∀ m, (twoWalls (wallOf β d y) (.constant 0)).reference k
      (A ∩ {c | Disjoint c.trace (swept x y (ρ m))}) = 0 := by
    intro m
    unfold Profile.reference
    rw [protectedWord_wallOf k β d y hy]
    refine large_move hk (hρ m) (hrx _ ((hρle m).trans (min_le_left _ _)))
      (hry _ ((hρle m).trans (min_le_right _ _))) hA ?_
    refine measure_mono_null inter_subset_left ?_
    unfold Profile.reference at h
    rwa [protectedWord_wallOf k β d x hx] at h
  have hmid := N7_2Pocket.ae_isMiddle_reference (p := twoWalls (wallOf β d y) (.constant 0))
    hk (profile_valid hy hy0)
  have hfar : ∀ᵐ c ∂(twoWalls (wallOf β d y) (.constant 0)).reference k,
      ∃ m, Disjoint c.trace (swept x y (ρ m)) := by
    filter_upwards [hmid] with c hc
    by_contra hcon
    rw [not_exists] at hcon
    have hcpt : IsCompact c.trace := N4_1.isCompact_trace c
    set C : ℕ → Set Sph := fun m => c.trace ∩ swept x y (ρ m) with hC
    have hmono : ∀ m, C (m + 1) ⊆ C m := by
      intro m p hp
      refine ⟨hp.1, hp.2.1, ?_⟩
      obtain ⟨z, hz, hzp⟩ := hp.2.2
      refine ⟨z, ?_, hzp⟩
      obtain ⟨i, q, hq, hqz⟩ := mem_iUnion.1 hz
      refine mem_iUnion.2 ⟨i, q, ⟨hq.1, Metric.closedBall_subset_closedBall ?_ hq.2⟩, hqz⟩
      exact div_le_div_of_nonneg_left (lt_min hr hr').le (by positivity)
        (by push_cast; linarith)
    have hne : ∀ m, (C m).Nonempty := fun m => not_disjoint_iff_nonempty_inter.1 (hcon m)
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hmono
      hne (hcpt.inter_right (isClosed_swept _ _ _))
      (fun m => hcpt.isClosed.inter (isClosed_swept _ _ _))
    rw [mem_iInter] at hp
    set K0 : Set ℂ := ⋃ i, (fun t : ℝ => -(t : ℂ)) '' uIcc (x i) (y i) with hK0
    have hK0c : IsClosed K0 := (isCompact_iUnion fun i => isCompact_uIcc.image
      (Complex.continuous_ofReal.neg)).isClosed
    have hdist : ∀ m, ∃ z : ℂ, OnePoint.some z = p ∧ ∃ w ∈ K0, dist z w ≤ ρ m := by
      intro m
      obtain ⟨z, hz, hzp⟩ := (hp m).2.2
      obtain ⟨i, q, hq, hqz⟩ := mem_iUnion.1 hz
      refine ⟨z, hzp, -(q.1 : ℂ), mem_iUnion.2 ⟨i, q.1, hq.1, rfl⟩, ?_⟩
      rw [dist_eq_norm, sub_neg_eq_add, ← hqz]
      simpa using mem_closedBall_zero_iff.1 hq.2
    obtain ⟨z, hzp, -⟩ := hdist 0
    have hzK : z ∈ K0 := by
      have hne0 : K0.Nonempty := by
        obtain ⟨-, -, w, hw, -⟩ := hdist 0
        exact ⟨w, hw⟩
      rw [hK0c.mem_iff_infDist_zero hne0]
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hle : ∀ m, Metric.infDist z K0 ≤ ρ m := by
        intro m
        obtain ⟨z', hz', w, hw, hd⟩ := hdist m
        have e : z' = z := OnePoint.coe_injective (hz'.trans hzp.symm)
        exact (Metric.infDist_le_dist_of_mem hw).trans (e ▸ hd)
      have ht : Tendsto ρ atTop (𝓝 0) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min r r')
        rw [mul_zero] at h1
        exact h1.congr fun m => by rw [hρdef]; ring
      exact ge_of_tendsto' ht hle
    obtain ⟨i, t, ht, htz⟩ := mem_iUnion.1 hzK
    have ht0 : 0 < t := by
      have : min (x i) (y i) ≤ t := ht.1
      exact lt_of_lt_of_le (lt_min (hx0 i) (hy0 i)) this
    have hmem : realPt (-t) ∈ c.trace := by
      have e : realPt (-t) = p := by
        rw [← hzp]
        change OnePoint.some ((-t : ℝ) : ℂ) = OnePoint.some z
        rw [← htz]
        push_cast
        rfl
      rw [e]
      exact (hp 0).1
    refine disjoint_left.1 (hc.2.2.2 .left (Or.inl rfl)) hmem ⟨-t, ?_, rfl⟩
    change 0 < Side.left.sign * -t
    norm_num [Side.sign]
    exact ht0
  have hsub : A ≤ᵐ[(twoWalls (wallOf β d y) (.constant 0)).reference k]
      (⋃ m, A ∩ {c | Disjoint c.trace (swept x y (ρ m))} : Set Curve) := by
    filter_upwards [hfar] with c hc hcA
    obtain ⟨m, hm⟩ := hc
    exact mem_iUnion.2 ⟨m, hcA, hm⟩
  exact measure_mono_null_ae hsub (measure_iUnion_null hmove)

/-! ### All walls -/

theorem reference_ac_Q {k : ℝ} (hk : ordinary k) (hg : AllGood k) {p : Profile} (hp : p.valid)
    (hone : p.one = none) : p.reference k ≪ p.Q k := by
  obtain ⟨⟨hint, -, -, hQ⟩, -⟩ := (hg p hp hone).1
  have hpos : ∀ᵐ c ∂p.reference k, ENNReal.ofReal (p.density k c) ≠ 0 := by
    filter_upwards [N7_2Pocket.ae_isMiddle_and_density_pos hk hp] with c hc
    exact (ENNReal.ofReal_pos.2 hc.2).ne'
  have h1 : p.reference k ≪ weight (p.reference k) (p.density k) :=
    withDensity_absolutelyContinuous' hint.aemeasurable.ennreal_ofReal hpos
  have h2 : (weight (p.reference k) (p.density k)) univ ≠ ∞ := by
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hint.lintegral_lt_top.ne
  rw [hQ]
  exact h1.trans (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 h2))

/-- **The identity in pocket coordinates holds at every wall, on the left side.** -/
theorem denseStd_left {k : ℝ} (hk : ordinary k) (hg : AllGood k) (ha : Neutral k) (w : Wall)
    (hw : w.valid) : DenseStd k .left w := by
  set n := w.steps.length with hn
  set d : Fin n → ℝ := fun i => (w.steps.get i).2 with hd
  set z : Fin n → ℝ := fun i => (w.steps.get i).1 with hzdef
  have hzm : StrictMono z := (valid_strictMono hw).1
  have hz0 : ∀ i, 0 < z i := (valid_strictMono hw).2
  have hwz : wallOf w.bottom d z = w := wallOf_self w
  let I := {q : Fin n → ℚ // StrictMono (fun i => (q i : ℝ)) ∧ ∀ i, 0 < (q i : ℝ)}
  let u : I → Wall := fun q => wallOf w.bottom d (fun i => (q.1 i : ℝ))
  have hu : ∀ q, (u q).valid := fun q => wallOf_valid q.2.1 q.2.2
  have hprof : (twoWalls w (.constant 0)).valid := by
    rw [← hwz]; exact profile_valid hzm hz0
  have hall : ∀ q : I, ∀ᵐ c ∂(twoWalls w (.constant 0)).reference k,
      reverseLaw (shieldLaw k .left (u q) c) =
        shieldLaw k .right (u q).flip (changeEnds c) := by
    intro q
    have hac : (twoWalls w (.constant 0)).reference k ≪ (twoWalls (u q) (.constant 0)).Q k := by
      have h1 := reference_ac (β := w.bottom) (d := d) hk q.2.1 q.2.2 hzm hz0
      rw [hwz] at h1
      exact h1.trans (reference_ac_Q hk hg (profile_valid q.2.1 q.2.2) rfl)
    exact hac.ae_le (ha (u q) (hu q))
  have : IsProbabilityMeasure ((twoWalls w (.constant 0)).reference k) :=
    N7_2Pocket.isProbabilityMeasure_reference hk hprof
  obtain ⟨M, hMmid, hMid⟩ := ((N7_2Pocket.ae_isMiddle_reference hk hprof).and
    (ae_all_iff.2 hall)).exists
  have hM : Middle M := (conj_middle rfl hMmid).2.2
  set q0 := incident M Side.left.sign with hq0
  have hfree := freeOn_of_middle hM .left
  have hstd : ∀ q : I, DenseStd k .left ((u q).inSide q0) := fun q =>
    (identity_iff hk .left (hu q) hM).1 (hMid q)
  obtain ⟨b, bi, hb, -, hin, -⟩ := N7_4.exists_rayMap
    (show N7_4.FreeChord .left M from ⟨hfree.simple, hfree.chord, hfree.disj⟩)
  have hbimono : ∀ r1 r2 : ℝ, 0 < r1 → r1 < r2 → bi r1 < bi r2 := by
    intro r1 r2 h1 h12
    let x2 : Fin 2 → ℝ := ![r1, r2]
    have hx2 : StrictMono x2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x2]
    have hx20 : ∀ i, 0 < x2 i := by
      intro i
      fin_cases i
      · exact h1
      · exact h1.trans h12
    have hv := N7_4.inSide_valid_of_free (s := .left) (M := M)
      (wallOf_valid (β := 0) (d := fun _ => 0) hx2 hx20) hfree.simple hfree.chord hfree.disj
    rw [hin] at hv
    have h := hv.1 (show (⟨0, by simp [wallOf]⟩ : Fin _) < ⟨1, by simp [wallOf]⟩ by
      exact Fin.mk_lt_mk.2 Nat.zero_lt_one)
    simpa [Wall.pos, wallOf, x2] using h
  have hbpos : ∀ r, 0 < r → 0 < b r := fun r hr => (hb r hr).1
  have hbib : ∀ r, 0 < r → bi (b r) = r := fun r hr => (hb r hr).2.2.1
  have hbmono : ∀ r1 r2 : ℝ, 0 < r1 → r1 < r2 → b r1 < b r2 := by
    intro r1 r2 h1 h12
    have h2 := h1.trans h12
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h | h
    · have h' := hbimono _ _ (hbpos _ h2) h
      rw [hbib _ h2, hbib _ h1] at h'
      linarith
    · have h' := congrArg bi h
      rw [hbib _ h2, hbib _ h1] at h'
      linarith
  set xs : Fin n → ℝ := fun i => b (z i) with hxs
  have hxsm : StrictMono xs := fun i j hij => hbmono _ _ (hz0 i) (hzm hij)
  have hxs0 : ∀ i, 0 < xs i := fun i => hbpos _ (hz0 i)
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_le (fun p : Fin n × Fin n => xs p.2 - xs p.1)
    (fun p => p.1 < p.2) (fun p hp => sub_pos.2 (hxsm hp))
  have happ : ∀ (m : ℕ) (i : Fin n), ∃ r : ℚ, xs i < r ∧ (r : ℝ) < xs i + δ / (m + 1) :=
    fun m i => exists_rat_btwn (lt_add_of_pos_right _ (div_pos hδ (by positivity)))
  choose r hr1 hr2 using happ
  have hrI : ∀ m, StrictMono (fun i => (r m i : ℝ)) ∧ ∀ i, 0 < (r m i : ℝ) := by
    intro m
    refine ⟨fun i j hij => ?_, fun i => (hxs0 i).trans (hr1 m i)⟩
    have h1 : δ ≤ xs j - xs i := hδx (i, j) hij
    have h2 : δ / (m + 1) ≤ δ := div_le_self hδ.le (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
    have h3 := hr2 m i
    have h4 := hr1 m j
    change (r m i : ℝ) < r m j
    linarith
  let qm : ℕ → I := fun m => ⟨r m, hrI m⟩
  have hlim : ∀ i, Tendsto (fun m => bi (r m i)) atTop (𝓝 (z i)) := by
    intro i
    have ht : Tendsto (fun m => (r m i : ℝ)) atTop (𝓝 (xs i)) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ).const_add (xs i)
      rw [mul_zero, add_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun m => (hr1 m i).le) (fun m => ?_)
      rw [mul_one_div]
      exact (hr2 m i).le
    have hc := (hb (xs i) (hxs0 i)).2.2.2.2.2.1
    have h := hc.tendsto.comp ht
    rwa [show bi (xs i) = z i from hbib _ (hz0 i)] at h
  have hsteps : ∀ q : I, ((u q).inSide q0).steps = List.ofFn fun i => (bi (q.1 i), d i) := by
    intro q
    rw [hin]
    change (List.ofFn fun i => ((q.1 i : ℝ), d i)).map (fun m => (bi m.1, m.2)) = _
    rw [List.map_ofFn]
    rfl
  have hwsteps : w.steps = List.ofFn fun i => (z i, d i) :=
    (congrArg Wall.steps hwz).symm
  have hmov : N8_1StageAlign.WallMoving w (fun m => (u (qm m)).inSide q0) := by
    refine ⟨hw, fun m => ⟨N7_4.inSide_valid_of_free (hu _) hfree.simple hfree.chord hfree.disj,
      rfl, ?_⟩, fun i => ?_⟩
    · rw [hsteps, congrArg (List.map Prod.snd) hwsteps, List.map_ofFn, List.map_ofFn]
      rfl
    · have e1 : ∀ m, ((u (qm m)).inSide q0).steps = List.ofFn fun i => (bi (r m i), d i) :=
        fun m => hsteps (qm m)
      simp only [e1]
      rw [hwsteps]
      by_cases hi : i < n
      · have hl : ∀ g : Fin n → ℝ × ℝ, (List.ofFn g).getD i (0, 0) = g ⟨i, hi⟩ := fun g => by
          rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
        simp only [hl]
        exact hlim _
      · have hl : ∀ g : Fin n → ℝ × ℝ, (List.ofFn g).getD i (0, 0) = (0, 0) := fun g =>
          List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)
        simp only [hl]
        exact tendsto_const_nhds
  exact denseStd_of_moving hk hmov fun m => hstd (qm m)

/-- **The left identity at every wall gives both sides at every middle curve.** -/
theorem densePositions {k : ℝ} (hk : ordinary k) (hg : AllGood k) (ha : Neutral k) :
    EachSide k := by
  intro s u hu c hm
  have hfree := freeOn_of_middle hm s
  have hw := N7_4.inSide_valid_of_free hu hfree.simple hfree.chord hfree.disj
  refine (identity_iff hk s hu hm).2 ?_
  cases s
  · exact denseStd_left hk hg ha _ hw
  · exact denseStd_right (denseStd_left hk hg ha) hw

end IGBlueprint.Lib.N9_4
