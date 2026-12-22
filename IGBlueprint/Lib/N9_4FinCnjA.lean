import IGBlueprint.Lib.N9_4FinMirD
import IGBlueprint.Lib.N9_4FinPkt

/-!
# Node 9.4: the shield of the zero wall is the ray

`simple_eq`: simple curves with the same trace and the same ends are equal. `dir_zero`, `shield_zero`:
the shield drawn from the zero wall is the ray of that side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N7_3Fin (Walk last_alongRay alongRay_simple)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side}

theorem simple_eq {c d : Curve} (hc : c.Simple) (hd : d.Simple) (ht : c.trace = d.trace)
    (h0 : c.start = d.start) (h1 : c.finish = d.finish) : c = d := by
  have he := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hc) (N7_1C.injective_rep hd)
    (by rw [← N7_1C.trace_eq_range, ← N7_1C.trace_eq_range, ht])
    (by rw [N7_1C.rep_zero, N7_1C.rep_zero]; exact h0) (by rw [N7_1C.rep_one, N7_1C.rep_one]; exact h1)
  rwa [N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep] at he

theorem finish_rev' (c : Curve) : c.rev.finish = c.start := by
  have := N6_3.start_rev c.rev
  rw [N6_5Fin.rev_rev] at this
  exact this.symm

theorem zero_valid : (Wall.constant 0).valid := (N7_3Fin.valid_iff _).2
  ⟨List.Pairwise.nil, fun _ hm => absurd hm List.not_mem_nil⟩

theorem val_const (x r : ℝ) : (Wall.constant x).val r = x := by
  show x + ∑ i : Fin 0, _ = x
  simp

theorem flip_zero : (Wall.constant 0).flip = Wall.constant 0 := by
  have h : (Wall.constant 0).top = 0 := by
    show (0 : ℝ) + ∑ i : Fin 0, _ = 0
    rw [zero_add]
    exact Finset.sum_empty
  simp [Wall.flip, Wall.reverse, Wall.change, h]
  simp [Wall.constant]

/-- The remaining wall of the zero wall. -/
theorem rem_zero (s : Side) (A : Curve) : remOf s (Wall.constant 0) A = Wall.constant 0 := by
  have e : ∀ v : Wall, (v.valid ∧ (∀ i, v.diff i ≠ 0) ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r =
        if ∀ᶠ a in 𝓝 r, (incident A s.opp.sign).chart (realPt (s.sign*a)) ∈ s.physicalRay then
          (Wall.constant 0).val |(incident A s.opp.sign).atReal (s.sign*r)| else 0)) ↔
      (v.valid ∧ (∀ i, v.diff i ≠ 0) ∧ ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = 0) := fun v => by
    simp only [val_const, ite_self]
  have h0 : ∀ i : (Wall.constant 0).Idx, (Wall.constant 0).diff i ≠ 0 := fun i => i.elim0
  have h123 : (remOf s (Wall.constant 0) A).valid ∧ (∀ i, (remOf s (Wall.constant 0) A).diff i ≠ 0) ∧
      ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), (remOf s (Wall.constant 0) A).val r = 0 := by
    refine (e _).1 ?_
    unfold remOf
    exact Classical.epsilon_spec (p := fun v : Wall => v.valid ∧ (∀ i, v.diff i ≠ 0) ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r =
        if ∀ᶠ a in 𝓝 r, (incident A s.opp.sign).chart (realPt (s.sign*a)) ∈ s.physicalRay then
          (Wall.constant 0).val |(incident A s.opp.sign).atReal (s.sign*r)| else 0))
      ⟨Wall.constant 0, (e _).2 ⟨zero_valid, h0, .of_forall fun r => val_const 0 r⟩⟩
  obtain ⟨h1, h2, h3⟩ := h123
  refine wall_ext h1 zero_valid h2 h0 fun r hr => ?_
  rw [val_const]
  have h4 := N7_3Fin.val_right (remOf s (Wall.constant 0) A) r
  obtain ⟨b, hb, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h4
  have h6 : ∀ᵐ z ∂volume.restrict (Ioo r b), (remOf s (Wall.constant 0) A).val z = 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun z hz => lt_of_le_of_lt hr hz.1) h3
  have h7 : (volume.restrict (Ioo r b)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact hb
  have : NeZero (volume.restrict (Ioo r b)) := ⟨h7⟩
  obtain ⟨z, hz, hz'⟩ := (h6.and (ae_restrict_mem measurableSet_Ioo)).exists
  rw [← h5 hz', hz]

theorem zero_state (k : ℝ) (s : Side) : ¬ (ini k s (Wall.constant 0)).2.1.ready ∧
    sit s (ini k s (Wall.constant 0)).2.1 = ∅ := by
  have e : (passWord k s (Wall.constant 0)).atSide s = [(0, -2 + 0)] := by
    cases s <;> rfl
  constructor
  · intro h
    have h1 := (N42_1Fin.ready_iff.1 h).2 s
    have h2 : (passWord k s (Wall.constant 0)).cum s 0 = -2 := by
      unfold Word.cum
      rw [e]
      simp
    have h3 : (ini k s (Wall.constant 0)).2.1.cum s 0 = -2 := h2
    linarith
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨b, hb⟩, hx⟩
    change (x, b) ∈ (passWord k s (Wall.constant 0)).atSide s at hb
    rw [e, List.mem_singleton] at hb
    have : x = 0 := congrArg Prod.fst hb
    rw [this] at hx
    simp [Side.ray] at hx

theorem ini_arc (s : Side) : arcOf (ini k s (Wall.constant 0)) (alongRay s) = alongRay s := by
  have hl := last_alongRay s
  have hi := inv_ini (k := k) (s := s) zero_valid
  obtain ⟨h1, h2, h3, h4⟩ := hi.trav.ext hl.walk (alongRay_simple s)
  have hid := ch_ini (k := k) (s := s) (Wall.constant 0)
  refine simple_eq h1 (alongRay_simple s) ?_ (h2.start.trans hl.walk.start.symm) ?_
  · refine h4.trans ?_
    rw [(hid.mono hl.walk.sub).image_eq, image_id]
    have : (ini k s (Wall.constant 0)).1.trace = {pt 0} := by
      show (Curve.const (pt 0)).trace = _
      exact DefectA06.trace_const _
    rw [this]
    exact union_eq_self_of_subset_left (singleton_subset_iff.2 (hl.walk.start ▸ N7_3Fin.start_mem _))
  · rw [show (arcOf (ini k s (Wall.constant 0)) (alongRay s)).finish = _ from h3, hl.fin]
    exact hid N17_2Chart.pole_mem

theorem ray_split (s : Side) : (alongRay s).trace = {pt 0, pole} ∪ s.physicalRay := by
  have hw := (last_alongRay s).walk
  rw [← ray_open_trace s]
  ext p
  constructor
  · intro hp
    rcases N9_3Fin.trace_split _ hp with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl (h.trans hw.start))
    · exact Or.inl (Or.inr (h.trans (last_alongRay s).fin))
  · rintro ((h | h) | h)
    · rw [h, ← hw.start]; exact N7_3Fin.start_mem _
    · rw [show p = pole from h, ← (last_alongRay s).fin]; exact N7_3Fin.finish_mem _
    · exact image_mono Ioo_subset_Icc_self h

/-- A chart of the ray `s` onto itself fixes the ray. -/
theorem ray_map {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    (h0 : f (pt 0) = pt 0) (h1 : f pole = pole) (hr : f '' s.physicalRay = s.physicalRay) :
    (alongRay s).map f = alongRay s := by
  have hw := (last_alongRay s).walk
  have hs := alongRay_simple s
  obtain ⟨a1, a2, a3⟩ := N7_3Fin.map_facts hw.sub hf
  have ht := ray_split s
  refine simple_eq (N7_3Fin.simple_map hs hw.sub hf hi) hs ?_ (by rw [a1, hw.start, h0]) ?_
  · rw [a3, ht, image_union, hr, image_pair, h0, h1]
  · rw [a2, (last_alongRay s).fin, h1]

theorem zero_W (hk : ordinary k) (g : Curve → ℝ≥0∞) (n m : ℕ) :
    W k s g (n + 1) (m + 1) (Wall.constant 0) = g (alongRay s) := by
  obtain ⟨h1, h2⟩ := zero_state k s
  obtain ⟨h1', h2'⟩ := zero_state k s.opp
  obtain ⟨-, hS⟩ := arc_spec (s := s) (A := alongRay s)
    ⟨(last_alongRay s).walk, alongRay_simple s, (last_alongRay s).fin⟩
  have hp0 : ret s (alongRay s) (pt 0) = pt 0 := hS.ends.1
  have hp1 : ret s (alongRay s) pole = pole := hS.emb.inf
  unfold W
  rw [val, ite_eq_right h1, ite_eq_left h2, ini_arc]
  unfold Ψ
  rw [rem_zero, flip_zero, val, ite_eq_right h1', ite_eq_left h2', ini_arc]
  unfold dnPay
  congr 1
  have hw := (last_alongRay s.opp).walk
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hc : ContinuousOn (ret s (alongRay s) ∘ exchange) (closure half) :=
    hS.emb.cont.comp hex N17_2Raw.mapsTo_exchange
  have hinj : InjOn (ret s (alongRay s) ∘ exchange) (closure half) := fun a ha b hb h => by
    have := hS.emb.inj (N17_2Raw.mapsTo_exchange ha) (N17_2Raw.mapsTo_exchange hb) h
    rw [← N3_2.exchange_exchange a, this, N3_2.exchange_exchange]
  obtain ⟨a1, a2, a3⟩ := N7_3Fin.map_facts hw.sub hc
  have hex_ray : exchange '' s.opp.physicalRay = s.physicalRay := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have := N7_3Fin.exchange_ray (s := s.opp) (z := exchange q) (by rwa [N3_2.exchange_exchange])
      rwa [opp2] at this
    · intro hp
      exact ⟨exchange p, N7_3Fin.exchange_ray (by rwa [N3_2.exchange_exchange]),
        N3_2.exchange_exchange p⟩
  have hb : ret s (alongRay s) '' s.physicalRay = s.physicalRay :=
    (N9_3Fin.S1.bank_opp hS).trans (ray_open_trace s)
  have hir : ((alongRay s.opp).map (ret s (alongRay s) ∘ exchange)).rev = alongRay s := by
    refine simple_eq (N14_1.simple_rev (N7_3Fin.simple_map (alongRay_simple s.opp) hw.sub hc hinj))
      (alongRay_simple s) ?_ ?_ ?_
    · rw [N14_1.trace_rev_eq, a3, ray_split, ray_split, image_union, image_pair, image_comp, hex_ray, hb]
      show {ret s (alongRay s) (exchange (pt 0)), ret s (alongRay s) (exchange pole)} ∪ _ = _
      rw [N7_1C.exchange_zero, N17_2Ends.exchange_pole, hp1, hp0, pair_comm]
    · rw [N6_3.start_rev, a2, (last_alongRay s.opp).fin]
      show ret s (alongRay s) (exchange pole) = _
      rw [N17_2Ends.exchange_pole]
      exact hS.ends.1.trans (last_alongRay s).walk.start.symm
    · rw [finish_rev', a1, hw.start]
      show ret s (alongRay s) (exchange (pt 0)) = _
      rw [N7_1C.exchange_zero, hp1, (last_alongRay s).fin]
  exact hir

theorem dir_zero (hk : ordinary k) (s : Side) : dirLaw k s (Wall.constant 0) = Measure.dirac (alongRay s) := by
  have hD : Dbl k s (Wall.constant 0) := dbl_of ((fam hk).base s _ zero_valid)
  have := dirLaw_prob hD
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : Continuous fun c => (f c : ℝ≥0∞) := ENNReal.continuous_coe.comp f.continuous
  rw [dirLaw_test hD hf, lintegral_dirac' _ hf.measurable]
  refine le_antisymm (le_of_forall_lt fun c hc => ?_) ?_
  · obtain ⟨n, m, h⟩ := reach hk hD hf hc
    rcases n with _ | n
    · exact absurd h not_lt_zero
    rcases m with _ | m
    · refine absurd h ?_
      obtain ⟨h1, h2⟩ := zero_state k s
      unfold W
      rw [val, ite_eq_right h1, ite_eq_left h2]
      exact not_lt_zero
    · rwa [zero_W hk] at h
  · rw [← zero_W (k := k) (s := s) hk (fun c => (f c : ℝ≥0∞)) 0 0]
    exact N8_1Fin.low hk hD hf 1 1

/-- **The shield of the zero wall is the ray.** -/
theorem shield_zero (hk : ordinary k) {M : Curve} (hM : Middle M) (s : Side) :
    shieldLaw k s (Wall.constant 0) M = Measure.dirac (alongRay s) := by
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hM s
  have h1 := middle_opp hM s
  have hc := h1.emb.cont
  have hm : Measurable fun d : Curve => (d.rev.map ((incident M s.sign).chart ∘ fold)).rev :=
    (continuous_shield.comp ((N17_2Chart.continuous_mapCurve
      (hc.comp_continuous continuous_fold fold_mem)).comp continuous_shield)).measurable
  rw [shieldLaw_eq (fun u hu => (fam hk).base s u hu) h0 hT hc zero_valid,
    show mvU T (Wall.constant 0) = Wall.constant 0 from rfl, dir_zero hk s, Measure.map_dirac' hm]
  congr 1
  have hw := (last_alongRay s).walk
  have hr : (alongRay s).rev.trace ⊆ closure half := by rw [N14_1.trace_rev_eq]; exact hw.sub
  have hbase : (incident M s.sign).chart '' s.physicalRay = s.physicalRay := by
    have := h1.base
    rwa [Pocket.base, h1.side, opp_opp'] at this
  rw [N17_2Chart.map_congr hr (g := (incident M s.sign).chart) fun p hp => by
      show (incident M s.sign).chart (fold p) = _
      rw [fold_eq hp],
    ← N3_2.rev_map isClosed_closure.isCompact hw.sub hc, N6_5Fin.rev_rev]
  exact ray_map hc h1.emb.inj h1.ends.1 h1.emb.inf hbase

end IGBlueprint.Lib.N9_4Fin
