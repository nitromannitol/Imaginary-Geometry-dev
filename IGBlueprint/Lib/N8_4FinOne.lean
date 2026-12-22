import IGBlueprint.Lib.N8_4FinTwo
import IGBlueprint.Lib.N8_2FinFar
import IGBlueprint.Lib.N8_3FinGlue
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N7_1Curve

/-!
# Node 8.4: the first piece of the changed wall

`one_cp`: the first piece of the wall with changed bottom displacement at `a` is coupled with the first
piece of the word with two marks, dilated by `a`; they agree up to a probability that tends to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N6_3Fin (Miss measurableSet_miss)
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB far_meas)
open IGBlueprint.Lib.N6_1 (massTot absMass)
open IGBlueprint.Lib.N8_3Fin (fiber_coupling)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {β : ℝ}

/-- A chord with a finite end point stays in a ball. -/
theorem exists_miss {c : Curve} (hc : pole ∉ c.trace) : ∃ N : ℕ, c ∈ Miss (outB N) := by
  have h1 : IsCompact c.trace := N37_3.isCompact_trace c
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl pole hc
  obtain ⟨R, hR⟩ := far_near hε
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨N, disjoint_left.2 fun p hp h => ?_⟩
  rcases h with rfl | h
  · exact hc hp
  · by_cases h3 : p = pole
    · exact hc (h3 ▸ hp)
    · refine h2 (?_ : p ∈ Metric.ball pole ε) hp
      rw [← N17_2Chart.pt_value h3]
      exact hR _ (hN.trans h)

theorem miss_dil {c : Curve} {R d : ℝ} (hd : 0 < d) (h : c ∈ Miss (outB R)) :
    c.map (dilation d) ∈ Miss (outB (d * R)) := by
  refine disjoint_left.2 fun p hp h2 => ?_
  rw [N7_1C.trace_map c (N61_1.continuous_dilation hd.ne')] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  refine disjoint_left.1 h hq ?_
  induction q using OnePoint.rec with
  | infty => exact .inl rfl
  | coe z =>
    right
    have e : dilation d (z : Sph) = pt ((d : ℂ) * z) := by
      rw [N17_2Chart.dilation_eq]
      show pt _ = pt _
      push_cast
      rw [add_zero]
    rcases h2 with h2 | h2
    · rw [e] at h2
      exact absurd h2 (OnePoint.coe_ne_infty _)
    · rw [e] at h2
      have h3 : d * R ≤ ‖(d : ℂ) * z‖ := h2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le] at h3
      exact le_of_mul_le_mul_left h3 hd

theorem mass_list (l : Marks) : absMass l = (l.map fun a => |a.2|).sum := by
  unfold absMass
  rw [← List.sum_ofFn, ← List.ofFn_get (l.map fun a => |a.2|)]
  congr 1
  exact List.ext_get (by simp) fun i h1 h2 => by simp

theorem mass_const (k : ℝ) (s : Side) {u : Wall} {a : ℝ} (h0 : 0 < a) (hv : (u.changeBottom a).valid) :
    massTot (tw k s u.bottom a) (passWord k s (u.changeBottom a)) =
      ((|-2 + -u.bottom| + |2 * u.bottom|) + |avoid k|) +
        ((|-2 + -u.bottom| + (|2 * u.bottom| + (u.steps.map fun x => |x.2|).sum)) + |avoid k|) := by
  obtain ⟨e1, e2⟩ := tw_side k s u.bottom h0
  obtain ⟨e3, e4⟩ := pw_side (k := k) s hv
  have h : ∀ w v : Word, massTot w v = (absMass (w.atSide s) + absMass (w.atSide s.opp)) +
      (absMass (v.atSide s) + absMass (v.atSide s.opp)) := fun w v => by
    unfold massTot
    cases s
    · show _ = (absMass w.left + absMass w.right) +
        (absMass v.left + absMass v.right)
      ring
    · show _ = (absMass w.right + absMass w.left) +
        (absMass v.right + absMass v.left)
      ring
  rw [h, e1, e2, e3, e4]
  simp only [mass_list, Wall.changeBottom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, List.map_map, Function.comp_def]

/-- The reader of the word with two marks. -/
theorem die_fit (hk : ordinary k) (s : Side) (hβ : β < 0) : ∀ᵐ c ∂chordal k (tw k s β 1),
    (rdr k (tw k s β 1) c).path = c ∧ N7_3Fin.Facts (tw k s β 1) (rdr k (tw k s β 1) c) ∧
      N7_3Fin.Fit s (tw k s β 1) (rdr k (tw k s β 1) c) ∧ (rdr k (tw k s β 1) c).life ≠ ⊤ := by
  have hw := tw_ready hk s hβ one_pos
  obtain ⟨g1, g2, g3, -⟩ := rdr_spec hk hw
  filter_upwards [g3, ae_of_ae_map (f := rdr k (tw k s β 1)) (μ := chordal k (tw k s β 1)) g1.aemeasurable
    (by
      rw [g2]
      exact N8_1Fin.aeFit hk s _ hw fun r hr => (tw_cum (k := k) (β := β) s one_pos hr).2.2.ge),
    die hk s hβ] with c h1 h2 h3
  refine ⟨h1.1, h1.2, h2, fun hl => h3 ?_⟩
  rw [← h1.1]
  exact StrongMarkov.path_finish' h1.2.gen hl

theorem fit_pole {w : Word} {a : Stage} (ha : N7_3Fin.Fit s w a) (hl : a.life ≠ ⊤) :
    pole ∉ a.path.trace := by
  obtain ⟨xa, Sa, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  rw [Sa.tr]
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty _ h

theorem exists_low : ∀ l : Marks, (∀ m ∈ l, 0 < m.1) → ∃ X : ℝ, 0 < X ∧ ∀ m ∈ l, X ≤ m.1
  | [], _ => ⟨1, one_pos, by simp⟩
  | m :: l, h => by
    obtain ⟨X, h1, h2⟩ := exists_low l fun n hn => h n (List.mem_cons_of_mem _ hn)
    refine ⟨min X m.1, lt_min h1 (h m List.mem_cons_self), fun n hn => ?_⟩
    rcases List.mem_cons.1 hn with rfl | hn
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 n hn)

theorem val_low_part {u : Wall} {X : ℝ} (hX : ∀ m ∈ u.steps, X ≤ m.1) {r : ℝ} (hr : r < X) :
    u.val r = u.bottom := by
  rw [N7_3Fin.val_eq]
  have : (u.steps.map fun m => if m.1 ≤ r then m.2 else 0) = u.steps.map fun _ => (0 : ℝ) :=
    List.map_congr_left fun m hm => ite_eq_right (not_le.2 (hr.trans_le (hX m hm)))
  rw [this]
  simp

variable {u : Wall} {a : ℕ → ℝ}

/-- **The first pieces are close in total variation.** -/
theorem one_tv (hk : ordinary k) (s : Side) (hu : u.valid) (hβ : u.bottom < 0)
    (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ A, MeasurableSet A →
      chordal k (tw k s u.bottom 1) ((fun c => c.map (dilation (a j))) ⁻¹' A) ≤
        chordal k (passWord k s (u.changeBottom (a j))) A + δ := by
  have hw := tw_ready hk s hβ one_pos
  have hP : IsProbabilityMeasure (chordal k (tw k s u.bottom 1)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hmono : ∀ {R R' : ℝ}, R ≤ R' → Miss (outB R) ⊆ Miss (outB R') := fun h =>
    N6_3Fin.miss_mono fun p hp => hp.imp id h.trans
  -- the ball
  obtain ⟨N, hN⟩ : ∃ N : ℕ, chordal k (tw k s u.bottom 1) (Miss (outB N))ᶜ < δ / 2 := by
    have h1 : Tendsto (fun N : ℕ => chordal k (tw k s u.bottom 1) (Miss (outB N))ᶜ) atTop
        (𝓝 (chordal k (tw k s u.bottom 1) (⋂ N : ℕ, (Miss (outB N))ᶜ))) :=
      tendsto_measure_iInter_atTop (fun N => (measurableSet_miss (isClosed_outB _)).compl.nullMeasurableSet)
        (fun N M h => compl_subset_compl.2 (hmono (Nat.cast_le.2 h))) ⟨0, measure_ne_top _ _⟩
    have h2 : chordal k (tw k s u.bottom 1) (⋂ N : ℕ, (Miss (outB N))ᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [die_fit hk s hβ] with c hc h
      obtain ⟨M, hM⟩ := exists_miss (c := c) (by
        have := fit_pole hc.2.2.1 hc.2.2.2
        rwa [hc.1] at this)
      exact mem_iInter.1 h M hM
    rw [h2] at h1
    exact (h1.eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
  set R : ℝ := N + 1 with hR
  have hR0 : 0 < R := by positivity
  have hNR : chordal k (tw k s u.bottom 1) (Miss (outB R))ᶜ ≤ δ / 2 :=
    (measure_mono (compl_subset_compl.2 (hmono (by rw [hR]; linarith)))).trans hN.le
  obtain ⟨X, hX0, hX⟩ := exists_low u.steps ((N7_3Fin.valid_iff u).1 hu).2
  -- the bound
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ δ / 2 := by
    have h1 : min (δ / 2) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨(min (δ / 2) 1).toReal, ENNReal.toReal_pos (lt_min (ENNReal.half_pos hδ.ne') one_pos).ne' h1, ?_⟩
    rw [ENNReal.ofReal_toReal h1]
    exact min_le_left _ _
  set C := ((|-2 + -u.bottom| + |2 * u.bottom|) + |avoid k|) +
        ((|-2 + -u.bottom| + (|2 * u.bottom| + (u.steps.map fun x => |x.2|).sum)) + |avoid k|) with hC
  have hlim : Tendsto (fun j => √(Real.exp (2 * (C * (a j * R) / X) ^ 2 / k) - 1)) atTop (𝓝 0) := by
    have h1 : Continuous fun t : ℝ => √(Real.exp (2 * (C * (t * R) / X) ^ 2 / k) - 1) := by fun_prop
    have h2 := (h1.tendsto 0).comp ha0
    have h3 : √(Real.exp (2 * (C * (0 * R) / X) ^ 2 / k) - 1) = 0 := by simp
    beta_reduce at h2
    rw [h3] at h2
    exact h2
  have h10 : Tendsto (fun j => 10 * (a j * R)) atTop (𝓝 0) := by
    simpa using (ha0.mul_const R).const_mul 10
  filter_upwards [hlim.eventually (gt_mem_nhds hε), h10.eventually (gt_mem_nhds hX0)] with j h1 h2 A hA
  obtain ⟨haj, haj'⟩ := ha j
  have hv := cb_valid hu haj haj'
  have hvr : (passWord k s (u.changeBottom (a j))).ready :=
    (pw_ready hk s hv).2 (by show 0 < -u.bottom; linarith)
  have hwr := tw_ready hk s hβ haj
  have hm : MeasurableSet (A ∩ Miss (outB (a j * R))) := hA.inter (measurableSet_miss (isClosed_outB _))
  have h3 := far_meas hk.1 hwr hvr (mul_pos haj hR0) h2.le (fun σ r hr hrX => ?_) hm inter_subset_right
  · rw [mass_const k s haj hv] at h3
    have hP1 : IsProbabilityMeasure (chordal k (tw k s u.bottom (a j))) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 hwr.1
    have hP2 : IsProbabilityMeasure (chordal k (passWord k s (u.changeBottom (a j)))) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 hvr.1
    have h4 : chordal k (tw k s u.bottom (a j)) (A ∩ Miss (outB (a j * R))) ≤
        chordal k (passWord k s (u.changeBottom (a j))) (A ∩ Miss (outB (a j * R))) + δ / 2 := by
      refine le_trans ?_ (add_le_add_right hεδ _)
      rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k (tw k s u.bottom (a j))) _),
        ← ENNReal.ofReal_toReal (measure_ne_top (chordal k (passWord k s (u.changeBottom (a j)))) _),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (h3.trans h1.le)).2])
    rw [tw_dil hk s hβ haj, Measure.map_apply (measurable_dil haj.ne') hm] at h4
    calc _ ≤ chordal k (tw k s u.bottom 1) ((fun c => c.map (dilation (a j))) ⁻¹'
          (A ∩ Miss (outB (a j * R))) ∪ (Miss (outB R))ᶜ) := by
          refine measure_mono fun c hc => ?_
          by_cases h : c ∈ Miss (outB R)
          · exact .inl ⟨hc, miss_dil haj h⟩
          · exact .inr h
      _ ≤ _ := measure_union_le _ _
      _ ≤ (chordal k (passWord k s (u.changeBottom (a j))) A + δ / 2) + δ / 2 :=
          add_le_add (h4.trans (add_le_add_left (measure_mono inter_subset_left) _)) hNR
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  · obtain ⟨g1, g2, g3⟩ := tw_cum (k := k) (β := u.bottom) s haj hr
    obtain ⟨g4, g5⟩ := pw_cum (k := k) s hv hr
    obtain ⟨g6, g7⟩ := cb_val haj' r
    have key : (tw k s u.bottom (a j)).cum s r = (passWord k s (u.changeBottom (a j))).cum s r := by
      rw [g4]
      rcases lt_or_ge r (a j) with h | h
      · rw [g1 h, g6 h]; ring
      · rw [g2 h, g7 h, val_low_part hX hrX]
    have key' : (tw k s u.bottom (a j)).cum s.opp r = (passWord k s (u.changeBottom (a j))).cum s.opp r := by
      rw [g3, g5]
    cases s <;> cases σ <;> assumption

/-- **The coupling of the first pieces.** -/
theorem one_cp (hk : ordinary k) (s : Side) (hu : u.valid) (hβ : u.bottom < 0)
    (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0)) :
    ∃ J : ℕ → Measure (Curve × Curve), (∀ j, (J j).map Prod.fst = chordal k (tw k s u.bottom 1) ∧
      (J j).map Prod.snd = chordal k (passWord k s (u.changeBottom (a j)))) ∧
      Tendsto (fun j => J j {p | p.1.map (dilation (a j)) ≠ p.2}) atTop (𝓝 0) := by
  set ε : ℕ → ℝ≥0∞ := fun j => ⨆ (A : Set Curve) (_ : MeasurableSet A),
    chordal k (tw k s u.bottom 1) ((fun c => c.map (dilation (a j))) ⁻¹' A) -
      chordal k (passWord k s (u.changeBottom (a j))) A with hε
  have hlim : Tendsto ε atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun δ hδ => by
    filter_upwards [one_tv hk s hu hβ ha ha0 hδ] with j hj
    exact iSup₂_le fun A hA => tsub_le_iff_left.2 (hj A hA)
  have hP : IsProbabilityMeasure (chordal k (tw k s u.bottom 1)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (tw_ready hk s hβ one_pos).1
  have hP2 : ∀ j, IsProbabilityMeasure (chordal k (passWord k s (u.changeBottom (a j)))) := fun j =>
    StageLaw.isProbabilityMeasure_chordal hk.1
      (N7_3Fin.passWord_ordered (cb_valid hu (ha j).1 (ha j).2))
  choose J hJ1 hJ2 hJ3 using fun j => fiber_coupling (chordal k (tw k s u.bottom 1))
    (chordal k (passWord k s (u.changeBottom (a j)))) (measurable_dil (ha j).1.ne') measurable_id
    measurableSet_diagonal (ε := ε j) fun A hA => tsub_le_iff_left.1
      (le_iSup₂ (f := fun (A : Set Curve) (_ : MeasurableSet A) =>
        chordal k (tw k s u.bottom 1) ((fun c => c.map (dilation (a j))) ⁻¹' A) -
          chordal k (passWord k s (u.changeBottom (a j))) A) A hA)
  exact ⟨J, fun j => ⟨hJ1 j, hJ2 j⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hJ3⟩

end IGBlueprint.Lib.N8_4Fin
