import IGBlueprint.Lib.N9_4FinTgt
import IGBlueprint.Lib.N15_8FinFirst
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.S04Path
import IGBlueprint.Lib.N7_2FinDens
import IGBlueprint.Lib.N8_1FinVal

/-!
# Node 9.4: a chord which avoids both rays has large totals

`landing`: a chord to the pole which avoids both rays is seen from the target `1` as a path with a fresh
landing at `-1`. `tops`: by node 4.3 this happens only if both total weights are at least `k/2 - 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_8Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {k : ℝ} {w : Word}

/-- **A chord to the pole is a fresh landing from the other target.** -/
theorem landing {e d : Curve} (hec : e.trace ⊆ closure half) (he0 : e.run 0 = pt 0)
    (hfin : e.finish = pole) (hoff : ∀ s : Side, Disjoint e.trace s.physicalRay)
    (hdc : d.trace ⊆ closure half) (hd0 : d.run 0 = pt 0) (hdi : InjOn d.run (Ico 0 1))
    (hAl : ∀ m, Along (koe (-1) 1) (koe 1 1) e d (rad (3 / 4) m)) : FreshLanding d (-1) := by
  -- the first arrival at the pole
  have hcl : IsCompact (I ∩ e.run ⁻¹' {pole}) := by
    have h1 : IsClosed (I ∩ e.run ⁻¹' {pole}) :=
      (run_cont e).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact isCompact_Icc.of_isClosed_subset h1 inter_subset_left
  obtain ⟨τ₀, ⟨hτI, hτp⟩, hmin⟩ := hcl.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, hfin⟩
  have hτp' : e.run τ₀ = pole := hτp
  have hτ0 : 0 < τ₀ := by
    refine lt_of_le_of_ne hτI.1 fun h0 => ?_
    rw [← h0, he0] at hτp'
    exact OnePoint.coe_ne_infty _ hτp'
  have hnr : ∀ t ∈ I, ∀ x : ℝ, e.run t = realPt x → x = 0 := by
    intro t ht x h
    by_contra hx
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne hx with h1 | h1
      · exact ⟨.left, by show 0 < (-1 : ℝ) * x; linarith⟩
      · exact ⟨.right, by show 0 < (1 : ℝ) * x; linarith⟩
    exact disjoint_left.1 (hoff s) ⟨t, ht, rfl⟩ ⟨x, hs, h.symm⟩
  have hlt : ∀ t ∈ Ico 0 τ₀, t ∈ I := fun t ht => ⟨ht.1, ht.2.le.trans hτI.2⟩
  have hoff' : ∀ t ∈ Ico 0 τ₀, e.run t ≠ pole := fun t ht h =>
    absurd (hmin ⟨hlt t ht, h⟩) (not_le.2 ht.2)
  have hin : ∀ t ∈ Ico 0 τ₀, ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
    intro t ht
    have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < -1 * ζ.re) → e.run t = pt (ζ + 1) →
        ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
      intro ζ hζ he
      obtain ⟨z, hz, -, hze⟩ := koe_surj (σ := -1) (by norm_num) one_pos hζ
      refine ⟨z, hz, he.trans ?_⟩
      rw [← hze]
      congr 1
      push_cast
      ring
    rcases closure_cases (hec ⟨t, hlt t ht, rfl⟩) with h | ⟨ζ, hζ, h⟩ | ⟨x, h⟩
    · exact absurd h (hoff' t ht)
    · refine key (ζ - 1) (Or.inl ?_) ?_
      · have : 0 < ζ.im := hζ
        simpa using this
      · rw [sub_add_cancel]; exact h.symm
    · have h2 := hnr t (hlt t ht) x h
      refine key ((x : ℂ) - 1) (Or.inr ⟨by simp, ?_⟩) ?_
      · simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        linarith
      · rw [sub_add_cancel]; exact h
  have hcov := cover_disk (e := e) (σ := -1) (by norm_num) (rad_mono (θ := 3 / 4) (by norm_num))
    (fun x hx => by
      obtain ⟨m, hm⟩ := rad_exists hx
      exact ⟨m, hm.trans (rad_lt (by norm_num) m)⟩) hτI hin
  have hMc : Continuous (up ∘ turn) := cont_up.comp cont_turn
  have hchg : ∀ m, ∀ z ∈ N6_3Nest.cdisk (rad (3 / 4) m), up (turn (pt (koe 1 1 z))) = pt (koe (-1) 1 z) := by
    intro m z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.2.trans_lt (rad_lt_one (by norm_num) m))
    obtain ⟨h1, h2⟩ := koe_change hzb
    rw [up_turn h1, h2]
  obtain ⟨υ, hυ, h1, h2⟩ := reach_gen (e := e) (d := d) (A := id) (B := up ∘ turn)
    (run_cont e) (hMc.comp_continuousOn (run_cont d)) hτ0 hτI fun S hS => by
      obtain ⟨m, hm⟩ := hcov S hS
      obtain ⟨s, hs, ⟨z, hz, hz1, hz2⟩, h3⟩ := hAl m S ⟨hS.1, hS.2.le.trans hτI.2⟩ hm
      refine ⟨s, hs, ?_, fun u hu => ?_⟩
      · show up (turn (d.run s)) = e.run S
        rw [hz1, hz2, hchg m z hz]
      · obtain ⟨u', hu', z', hz', h4, h5⟩ := h3 u hu
        refine ⟨u', hu', ?_⟩
        show up (turn (d.run u)) = e.run u'
        rw [h4, h5, hchg m z' hz']
  have hinj : Function.Injective (up ∘ turn) := inj_up.comp inj_turn
  have hvυ : d.run υ = realPt (-1) := hinj (by
    show up (turn (d.run υ)) = up (turn (realPt (-1)))
    rw [turn_mark, up_pole]
    exact h1.trans hτp')
  have hυ0 : 0 < υ := by
    refine lt_of_le_of_ne hυ.1 fun h => ?_
    rw [← h, hd0] at hvυ
    have := N9_8.realPt_injective (show realPt 0 = realPt (-1) from hvυ)
    linarith
  -- the path before the landing
  have hbef : ∀ u ∈ Ico 0 υ, d.run u ∈ half ∨ d.run u = pt 0 := by
    intro u hu
    obtain ⟨u', hu', h3⟩ := h2 u hu
    have h3' : up (turn (d.run u)) = e.run u' := h3
    rcases closure_cases (hdc ⟨u, ⟨hu.1, hu.2.le.trans hυ.2⟩, rfl⟩) with h | h | ⟨t, h⟩
    · rw [h, turn_pole, up_zero] at h3'
      exact absurd (hnr u' (hlt u' hu') 1 h3'.symm) one_ne_zero
    · exact .inl h
    · by_cases ht : t = -1
      · rw [h, ht, turn_mark, up_pole] at h3'
        exact absurd h3'.symm (hoff' u' hu')
      · rw [h, up_turn_real ht] at h3'
        have h4 := hnr u' (hlt u' hu') _ h3'.symm
        refine .inr ?_
        have h5 : t + 1 ≠ 0 := fun h => ht (by linarith)
        have h6 : t = 0 := by
          have : (t + 1)⁻¹ = 1 := by linarith
          have := inv_eq_one.1 this
          linarith
        rw [h, h6]
        rfl
  have hne : ∀ u ∈ Ico 0 υ, d.run u ≠ realPt (-1) := by
    intro u hu h
    rcases hbef u hu with ⟨z, hz, h3⟩ | h3
    · have h4 : pt z = pt ((-1 : ℝ) : ℂ) := h3.trans h
      have h5 := OnePoint.coe_injective h4
      have h6 : 0 < z.im := hz
      rw [h5, Complex.ofReal_im] at h6
      exact lt_irrefl _ h6
    · have := N9_8.realPt_injective (show realPt 0 = realPt (-1) from h3.symm.trans h)
      linarith
  have hI : InjOn d.run (Icc 0 υ) := by
    intro x hx y hy h
    rcases hx.2.lt_or_eq with h3 | rfl
    · rcases hy.2.lt_or_eq with h4 | rfl
      · exact hdi ⟨hx.1, h3.trans_le hυ.2⟩ ⟨hy.1, h4.trans_le hυ.2⟩ h
      · exact absurd (h.trans hvυ) (hne x ⟨hx.1, h3⟩)
    · rcases hy.2.lt_or_eq with h4 | rfl
      · exact absurd (h.symm.trans hvυ) (hne y ⟨hy.1, h4⟩)
      · rfl
  have hhalf : ∀ u ∈ Ioo 0 υ, d.run u ∈ half := by
    intro u hu
    rcases hbef u ⟨hu.1.le, hu.2⟩ with h | h
    · exact h
    · exact absurd (hI ⟨hu.1.le, hu.2.le⟩ ⟨le_rfl, hυ0.le⟩ (h.trans hd0.symm)) hu.1.ne'
  refine ⟨0, υ, le_rfl, hυ0, hυ.2, hvυ, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, hu, h⟩
    exact hne u hu h
  · rw [N4_5B.part_eq]
    exact N4_5B.simple_ofRaw (N30_1Arc.partP_injective hυ0 hI)
  · rintro _ ⟨u, hu, rfl⟩
    exact hhalf u hu
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨x, hx, h⟩
    have h3 : x = 0 := le_antisymm hx.2 hx.1
    subst h3
    exact hu.1.ne' (hI ⟨hu.1.le, hu.2.le⟩ ⟨le_rfl, hυ0.le⟩ h.symm)

/-- Sums over the places of a side as sums over a list. -/
theorem fin_sum (l : Marks) (P : ℝ → Prop) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => P (l.get i).1), (l.get i).2 =
      (l.map fun m => if P m.1 then m.2 else 0).sum := by
  rw [Finset.sum_filter]
  exact Fin.sum_univ_fun_getElem l (fun p => if P p.1 then p.2 else 0)

/-- The two readings of the new word at the old target are the two totals. -/
theorem readings (hk : 0 < k) (hw : w.ordered) : terminalLeft (tgt k w) k (-1) = tot w .left ∧
    terminalRight (tgt k w) k (-1) = tot w .right := by
  obtain ⟨h1, h2⟩ := N4_3.heights_left (tgt k w) k (show (-1 : ℝ) < 0 by norm_num)
  have hl := (N4_3.lam_pos hk).ne'
  have e0 : (w.right.map fun m => if 1 < m.1 then (if -1 < m.1 / (1 - m.1) then m.2 else 0) else 0).sum = 0 ∧
      (w.right.map fun m => if 1 < m.1 then (if -1 ≤ m.1 / (1 - m.1) then m.2 else 0) else 0).sum = 0 := by
    constructor <;>
    · refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha
      by_cases h : 1 < m.1
      · have := chg_high h
        simp only [ite_eq_left h]
        exact ite_eq_right (by linarith)
      · simp only [ite_eq_right h]
  have e1 : (∑ i ∈ Finset.univ.filter (fun i => -1 < (tgt k w).xL i), (tgt k w).ρL i) = tot w .left := by
    refine (fin_sum (tgt k w).left (fun y => -1 < y)).trans ?_
    rw [tgt_left_sum (fun y => -1 < y), e0.1, ite_eq_right (lt_irrefl _), add_zero, add_zero]
    exact sum_congr' fun m hm => ite_eq_left (chg_low (by linarith [left_le hw hm]))
  have e2 : (∑ i ∈ Finset.univ.filter (fun i => -1 ≤ (tgt k w).xL i), (tgt k w).ρL i) =
      k - 6 - tot w .right := by
    refine (fin_sum (tgt k w).left (fun y => -1 ≤ y)).trans ?_
    rw [tgt_left_sum (fun y => -1 ≤ y), e0.2, ite_eq_left le_rfl, add_zero,
      show (w.left.map fun m => if -1 ≤ m.1 / (1 - m.1) then m.2 else 0).sum = tot w .left from
        sum_congr' fun m hm => ite_eq_left (chg_low (by linarith [left_le hw hm])).le]
    ring
  constructor
  · show -(limUnder _ _ + _) / lam k - 1 = _
    rw [h1, e1, ite_eq_right (by norm_num)]
    field_simp
    ring
  · show (limUnder _ _ - _) / lam k - 1 = _
    rw [h2, e2, ite_eq_left (by norm_num), sub_div, N4_3.period_div_lam hk]
    field_simp
    ring

/-- Almost sure statements on the chord hold for the path of the field. -/
theorem ae_field (hk : 0 < k) (hw : w.ordered) {Q : Curve → Prop} (h : ∀ᵐ c ∂chordal k w, Q c) :
    ∀ᵐ g ∂w.field k, Q (graphPath k w g) := by
  rw [← N15_6.paired_fst hk hw] at h
  exact ae_graph hk hw (ae_of_ae_map measurable_fst.aemeasurable h)

theorem field_chord (hk : 0 < k) (hw : w.ordered) :
    Measurable (graphPath k w) ∧ (w.field k).map (graphPath k w) = chordal k w := by
  have h1 := (N15_6.fieldGraph_graphPath hk hw).1
  refine ⟨h1, ?_⟩
  have h2 : Measurable fun g : HField => (graphPath k w g, g) := h1.prodMk measurable_id
  rw [← N15_6.paired_fst hk hw, ← graph_pair hk hw, Measure.map_map measurable_fst h2]
  rfl

/-- The chord does not come back before its end. -/
theorem ae_inj (hk : ordinary k) (hw : w.ready) : ∀ᵐ c ∂chordal k w, InjOn c.run (Ico 0 1) := by
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec hk hw
  have h4 := N6_2Assembly.ae_life_pos hk hw
  rw [← h2] at h4
  filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c hc hl
  have := N5_2Fin.run_inj hc.2.gen hc.2.simple hl
  rwa [hc.1] at this

/-- **A chord which avoids both rays has large totals.** -/
theorem tops (hk : ordinary k) (hw : w.ready) (ht : ¬ (avoid k ≤ tot w .left ∧ avoid k ≤ tot w .right)) :
    ∀ᵐ c ∂chordal k w, ¬ (c.finish = pole ∧ ∀ s : Side, Disjoint c.trace s.physicalRay) := by
  have hv := tgt_ready (k := k) hw
  have hT := turned_tgt hk.1 hw.1
  have h1 := ae_field hk.1 hv.1 (ae_inj hk hv)
  have h2 := ae_field hk.1 hv.1 (n4_3 k (-1) (tgt k w) hk hv.1)
  rw [← turned_law hT] at h1 h2
  have h3 := target_steps hk.1 (local41 hk.1) hw hv hT
  obtain ⟨m1, m2⟩ := field_chord hk.1 hw.1
  have hm : MeasurableSet {c : Curve | ¬ (c.finish = pole ∧ ∀ s : Side, Disjoint c.trace s.physicalRay)} := by
    have h4 := (N7_2Fin.measurableSet_avS fun _ => True).compl
    refine (congrArg MeasurableSet ?_).mp h4
    ext c
    simp [N7_2Fin.avS]
  rw [← m2, ae_map_iff m1.aemeasurable hm]
  filter_upwards [ae_of_ae_map (measurable_through _).aemeasurable h1,
    ae_of_ae_map (measurable_through _).aemeasurable h2, h3] with g g1 g2 g3
  rintro ⟨a1, a2⟩
  obtain ⟨b1, b2, b3⟩ := g2 (landing g3.1.2 g3.1.1 a1 a2 g3.2.1.2 g3.2.1.1 g1 g3.2.2)
  obtain ⟨r1, r2⟩ := readings (k := k) hk.1 hw.1
  rw [r1] at b2
  rw [r2] at b3
  exact ht ⟨b2, b3⟩

/-- **A chord which avoids a ray does not start with a small weight.** -/
theorem bottoms (hk : ordinary k) (ho : w.ordered) {s : Side} (hs : w.cum s 0 < avoid k) :
    ∀ᵐ c ∂chordal k w, ¬ (c.finish = pole ∧ Disjoint c.trace s.physicalRay) := by
  by_cases hw : w.ready
  · filter_upwards [N6_2Germ.n6_2_full k w s hk hw hs] with c hc
    rintro ⟨-, h⟩
    obtain ⟨t, ht, h1⟩ := hc 1 one_pos
    rw [min_self] at ht
    exact disjoint_left.1 h ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ h1
  · have hthr : InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR := by
      by_contra h
      exact hw ⟨ho, h⟩
    have hS : IsStageLaw k w (stageLaw k w) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 ho)
    obtain ⟨e, X, ⟨-, ⟨F, B, hE⟩, hae⟩, hXa, hlaw⟩ := hS
    have hp : AEMeasurable Stage.path (e.law.map X) := by
      rw [hlaw]; exact PathMeasurable.aemeasurable_path hk.1 ho
    have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
      unfold chordal
      rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]
    have hm : MeasurableSet {c : Curve | c.finish ≠ pole} :=
      (N1_1.measurable_run 1 (measurableSet_singleton pole)).compl
    have h1 : ∀ᵐ c ∂chordal k w, c.finish ≠ pole := by
      rw [hch, ae_map_iff (hp.comp_aemeasurable hXa) hm]
      filter_upwards [hE.2.2.2.2.2, hae] with ω hpa hfg
      have hfp := hpa.isForcePath
      have hl0 : (X ω).life = 0 := by
        by_contra hne
        have h5 := hfp.not_threshold (t := 0) (by simpa using pos_iff_ne_zero.2 hne)
        refine h5 ?_
        have e0 : (X ω).W 0 = 0 := hpa.1
        have e1 : (fun i => (X ω).toDrive.left w i 0) = w.xL := funext fun i => hfp.vL_zero i
        have e2 : (fun j => (X ω).toDrive.right w j 0) = w.xR := funext fun j => hfp.vR_zero j
        show InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR ((X ω).W 0)
          (fun i => (X ω).toDrive.left w i 0) fun j => (X ω).toDrive.right w j 0
        rw [e0, e1, e2]
        exact hthr
      show (X ω).path.finish ≠ pole
      rw [show (X ω).path.finish = (X ω).endPoint from N6_3Fin.path_finish_eq hfg.2, Stage.endPoint,
        ite_eq_right (by rw [hl0]; exact ENNReal.zero_ne_top)]
      exact OnePoint.coe_ne_infty _
    exact h1.mono fun c hc h => hc h.1

end IGBlueprint.Lib.N9_4Fin
