import IGBlueprint.Lib.N10_7FinCut
import IGBlueprint.Lib.N8_1FinWall

/-!
# Node 10.7: the remaining wall at the two ends

`pole_end`: from some point on, the bank of the completed arc is the last piece; the remaining wall has no
marks beyond that point, and its last value is the last value of the wall when the last piece is a
connector and `0` otherwise. `zero_end`: the same at the first piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open N17_2Chart (aff)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub val_left val_jump)

theorem ae_pick {q : ℝ → Prop} (h : ∀ᵐ r ∂(volume : Measure ℝ), q r) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Ioo x y, q z := by
  by_contra hc
  push Not at hc
  have h1 : volume (Ioo x y) = 0 := measure_mono_null (fun z hz => hc z hz) (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

theorem ae_fin {S : Set ℝ} (hS : S.Finite) {q : ℝ → Prop} (h : ∀ r ∉ S, q r) :
    ∀ᵐ r ∂(volume : Measure ℝ), q r := by
  filter_upwards [hS.measure_zero volume |> measure_eq_zero_iff_ae_notMem.1] with r hr using h r hr

variable {u : Wall} {v : ℝ}

/-- A wall that is constant around a point has no step there. -/
theorem no_jump (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0) {a b : ℝ}
    (h : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo a b → u.val r = v) (m : ℝ × ℝ) (hm : m ∈ u.steps) :
    ¬ (a < m.1 ∧ m.1 < b) := by
  rintro ⟨h1, h2⟩
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have hpos : u.pos i = m.1 := congrArg Prod.fst hi
  have hj := val_jump hu i
  rw [hpos] at hj
  obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h1).1 (val_left u m.1)
  obtain ⟨r, hr, hr'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h2).1 (val_right u m.1)
  obtain ⟨z, hz, hzq⟩ := ae_pick h (max_lt hl h1 : max l a < m.1)
  obtain ⟨z', hz', hzq'⟩ := ae_pick h (lt_min hr h2 : m.1 < min r b)
  have e1 : u.val z = u.prior m.1 := hl' ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
  have e2 : u.val z' = u.val m.1 := hr' ⟨hz'.1, hz'.2.trans_le (min_le_left _ _)⟩
  have e3 := hzq ⟨(le_max_right _ _).trans_lt hz.1, hz.2.trans h2⟩
  have e4 := hzq' ⟨h1.trans hz'.1, hz'.2.trans_le (min_le_right _ _)⟩
  exact hd i (by linarith)

theorem wall_top (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0) {z₀ : ℝ}
    (h : ∀ᵐ r ∂(volume : Measure ℝ), z₀ < r → u.val r = v) :
    (∀ m ∈ u.steps, m.1 ≤ z₀) ∧ u.top = v := by
  constructor
  · intro m hm
    by_contra hc
    refine no_jump hu hd (a := z₀) (b := m.1 + 1) (v := v) ?_ m hm ⟨not_le.1 hc, lt_add_one _⟩
    filter_upwards [h] with r hr hr' using hr hr'.1
  · obtain ⟨b, hb⟩ := eventually_atTop.1 (val_top (u := u))
    obtain ⟨z, hz, hq⟩ := ae_pick h (lt_add_one (max b z₀))
    rw [← hb z ((le_max_left _ _).trans hz.1.le)]
    exact hq ((le_max_right _ _).trans_lt hz.1)

theorem wall_bot (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0) {z₀ : ℝ} (hz : 0 < z₀)
    (h : ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → r < z₀ → u.val r = v) :
    (∀ m ∈ u.steps, z₀ ≤ m.1) ∧ u.bottom = v := by
  constructor
  · intro m hm
    by_contra hc
    refine no_jump hu hd (a := 0) (b := z₀) (v := v) ?_ m hm
      ⟨((valid_iff _).1 hu).2 m hm, not_le.1 hc⟩
    filter_upwards [h] with r hr hr' using hr hr'.1 hr'.2
  · obtain ⟨r, hr, hr'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hz).1 (val_right u 0)
    obtain ⟨z, hz', hq⟩ := ae_pick h (lt_min hr hz : 0 < min r z₀)
    have e1 : u.val z = u.val 0 := hr' ⟨hz'.1, hz'.2.trans_le (min_le_left _ _)⟩
    rw [← hq hz'.1 (hz'.2.trans_le (min_le_right _ _)), e1, N8_1Fin.val_zero hu]

variable {p : Pass}

theorem data_of_remaining (hg : p.good) : p.remaining.valid ∧
    (∀ i, p.remaining.diff i ≠ 0) ∧ Side1 p.side p.arc p.retained :=
  ⟨hg.2.2.2.2.2.2.1.1, hg.2.2.2.2.2.2.1.2.1,
    (side1_incident ⟨hg.2.1.1, hg.2.1.2.2, hg.2.2.2.1⟩ hg.2.2.1 hg.2.1.2.1).2⟩

/-- **The end of the bank at the pole.** -/
theorem pole_end (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true) :
    ∃ z₀ : ℝ, 0 ≤ z₀ ∧ (∀ z, 0 ≤ z → z ≤ z₀ → p.retained.chart (realPt (p.side.sign * z)) ∈
        (p.cursor m).past.trace) ∧
      (∀ i ∈ p.remaining.steps, i.1 ≤ z₀) ∧
      p.remaining.top = if (p.cursor m).w.ready then 0 else p.data.top := by
  obtain ⟨hg, harc, a, b, ha, he, -, S, hS, hv⟩ := end_at hk hu hR h0 h1
  obtain ⟨hrv, hrd, hS1⟩ := data_of_remaining hg
  have hSt := (st_all hk hu hR m h0).1
  have hl := last_of_done hk hu hR h0 h1
  obtain ⟨hL, -⟩ := last_facts hk hSt (hR m h0) hl
  set s := p.side with hs
  have hsg : ∀ z : ℝ, s.sign * (a * (s.sign * z) + b) = a * z + s.sign * b := by
    intro z
    have := sgn s z
    linear_combination a * this
  refine ⟨max 0 (-(s.sign * b) / a), le_max_left _ _, fun z hz hz0 => ?_, ?_⟩
  · rcases le_max_iff.1 hz0 with h2 | h2
    · have : z = 0 := le_antisymm h2 hz
      rw [this, mul_zero, realPt_zero, hS1.ends.1, ← hSt.trav.walk.start]
      exact start_mem _
    · rw [le_div_iff₀ ha] at h2
      have h3 : p.retained.chart (realPt (s.sign * z)) ∈ s.opp.physicalRay ∪ (p.cursor m).past.trace := by
        rw [he (realPt_mem _), ← hSt.trav.left]
        refine ⟨_, ?_, rfl⟩
        rw [← hL.left]
        refine ⟨_, ?_, rfl⟩
        rw [aff_realPt]
        refine ⟨_, ?_, rfl⟩
        show s.sign * (a * (s.sign * z) + b) ≤ 0
        rw [hsg]; linarith
      refine h3.resolve_left fun h4 => ?_
      exact disjoint_left.1 hS1.walk.off (hS1.right (x := s.sign * z) (by rwa [sgn])) h4
  · refine wall_top hrv hrd (ae_fin (S := (fun r => s.sign * r) ⁻¹' S ∪ {0} ∪
      ((fun m : ℝ × ℝ => m.1) '' {m | m ∈ p.remaining.steps})) ?_ ?_)
    · refine ((hS.preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e).union
        (finite_singleton 0)).union (Set.Finite.image _ (List.finite_toSet _))
    · intro r hr hr0
      simp only [mem_union, not_or, mem_preimage] at hr
      have hr1 : 0 < r := (le_max_left _ _).trans_lt hr0
      have hr2 : 0 < s.sign * (a * (s.sign * r) + b) := by
        have := (le_max_right _ _).trans_lt hr0
        rw [div_lt_iff₀ ha] at this
        rw [hsg]; linarith
      have hsr : 0 < s.sign * (s.sign * r) := by rwa [sgn]
      have h2 := hv _ hr.1.1
      have habs : |s.sign * r| = r := by rw [abs_sgn, abs_of_pos hr1]
      have h3 := (passWord_heights (k := p.k) (s := s) hrv (y := s.sign * r)
        (mul_ne_zero (sign_ne s) hr1.ne') (fun m hm e => hr.2 ⟨m, hm, e.trans habs⟩)).1 hsr
      rw [h3, habs] at h2
      have hlam := mul_ne_zero (sign_ne s) (lam_pos hk.1).ne'
      by_cases hrd' : (p.cursor m).w.ready
      · rw [ite_eq_left hrd']
        have h4 : lastHeights p.k s (p.cursor m) (a * (s.sign * r) + b) = s.sign * lam p.k * (0 - 1) := by
          unfold lastHeights
          rw [ite_eq_left hrd']
          have hF := hR m h0 hrd'
          have hfin : (sampleStage (p.k, (p.cursor m).w, (p.cursor m).h)).path.finish = pole :=
            StrongMarkov.path_finish' hF.gen (by
              have := hl; unfold isLast at this; rwa [ite_eq_left hrd'] at this)
          have h5 := (side1_incident hF.walk hF.simple hfin).2.side
          unfold Pocket.pocketHeights lastPocket
          rw [h5, ite_eq_right, sign_opp]
          · ring
          · show ¬ 0 < s.opp.sign * _
            rw [sign_opp]; linarith
        rw [h4] at h2
        linarith [mul_left_cancel₀ hlam h2]
      · rw [ite_eq_right hrd']
        have hE : (p.cursor m).w.sites s ∩ s.ray = ∅ := by
          have := hl; unfold isLast at this; rwa [ite_eq_right hrd'] at this
        have hz : ∀ i ∈ (p.cursor m).w.atSide s, i.1 = 0 := by
          intro i hi
          have h5 := signs hSt.ord s i hi
          rcases h5.eq_or_lt with h6 | h6
          · exact (mul_eq_zero.1 h6.symm).resolve_left (sign_ne s)
          · exact absurd (show i.1 ∈ (p.cursor m).w.sites s ∩ s.ray from ⟨⟨i.2, hi⟩, h6⟩)
              (by rw [hE]; exact notMem_empty _)
        have h4 : lastHeights p.k s (p.cursor m) (a * (s.sign * r) + b) =
            s.sign * lam p.k * (p.data.top - 1) := by
          unfold lastHeights
          rw [ite_eq_right hrd', heights_cum hSt.ord s hr2 (fun i hi e => by
            rw [hz i hi] at e
            rw [← e, mul_zero] at hr2
            exact lt_irrefl _ hr2), N10_6Fin.cum_far (fun i hi => by
              rw [hz i hi, abs_zero]; exact hr2.le), (total_eq hk hSt).1]
          ring
        rw [h4] at h2
        linarith [mul_left_cancel₀ hlam h2]

theorem flip_steps {u : Wall} (hu : u.valid) {i : ℝ × ℝ} (hi : i ∈ u.flip.steps) :
    ∃ m ∈ u.steps, i.1 = m.1⁻¹ := by
  rw [N8_1Fin.flip_eq hu] at hi
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
  exact ⟨m, List.mem_reverse.1 hm, rfl⟩

/-- What the part `S` of the arc shows of the wall: the value `v`. -/
def Shows (p : Pass) (S : Set Sph) (v : ℝ) : Prop :=
  (∀ q ∈ S, q ≠ pt 0 → ∃ x : ℝ, 0 < x ∧ q = realPt (p.side.sign * x) ∧ p.data.val x = v) ∨
    (v = 0 ∧ ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ S)

/-- **The end of the bank at the origin.** -/
theorem zero_end (hg : p.good) {S : Set Sph} (hSc : IsClosed S) (hSp : IsPreconnected S)
    (hsub : S ⊆ p.arc.trace) (h0 : pt 0 ∈ S) (hp : pole ∉ S) (hn : ∃ q ∈ S, q ≠ pt 0) {v : ℝ}
    (hv : Shows p S v) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ (∀ x, 0 ≤ x → (p.retained.chart (exchange (realPt (p.side.opp.sign * x))) ∈ S ↔
        x₀ ≤ x)) ∧ (∀ i ∈ p.remaining.flip.steps, i.1 ≤ x₀) ∧ p.remaining.bottom = v := by
  obtain ⟨hrv, hrd, hS1⟩ := data_of_remaining hg
  have hE := hS1.emb
  obtain ⟨z₀, hz0, hz⟩ := cut_zero hE.cont hE.inj hSc hSp (σ := p.side) (by rw [side_image hS1]; exact hsub)
    (by rw [hS1.ends.1]; exact h0) (by rw [hS1.ends.2]; exact hp)
  have hne : ∀ x : ℝ, 0 < x → p.retained.chart (realPt (p.side.sign * x)) ≠ pt 0 := by
    intro x hx e
    rw [← hS1.ends.1, ← realPt_zero] at e
    exact mul_ne_zero (sign_ne _) hx.ne' (realPt_inj (hE.inj (realPt_mem _) (realPt_mem _) e))
  have hz1 : 0 < z₀ := by
    obtain ⟨q, hq, hq0⟩ := hn
    obtain ⟨y, hy, e⟩ : q ∈ p.retained.chart '' Rim p.side := by rw [side_image hS1]; exact hsub hq
    rcases rim_cases hy with rfl | ⟨x, hx, rfl⟩
    · rw [hS1.ends.2] at e; exact absurd (e ▸ hq) hp
    · rcases hx.eq_or_lt with h1 | h1
      · have : x = 0 := (mul_eq_zero.1 h1.symm).resolve_left (sign_ne _)
        rw [this, realPt_zero, hS1.ends.1] at e
        exact absurd e.symm hq0
      · exact h1.trans_le ((hz _ h1.le).1 (by rw [sgn, e]; exact hq))
  have hexp : ∀ r, 0 < r → r < z₀ → p.exposed r = v := by
    intro r hr0 hr1
    have hnh : ∀ᶠ a in 𝓝 r, a ∈ Ioo 0 z₀ := Ioo_mem_nhds hr0 hr1
    rcases hv with hv | ⟨rfl, hv⟩
    · have hori : p.original r := by
        filter_upwards [hnh] with a ha
        obtain ⟨x, hx, e, -⟩ := hv _ ((hz a ha.1.le).2 ha.2.le) (hne a ha.1)
        rw [e]
        exact ⟨_, show 0 < p.side.sign * (p.side.sign * x) by rwa [sgn], rfl⟩
      obtain ⟨x, hx, e, e'⟩ := hv _ ((hz r hr0.le).2 hr1.le) (hne r hr0)
      unfold Pass.exposed
      rw [ite_eq_left hori]
      have h1 : p.retained.atReal (p.side.sign * r) = p.side.sign * x := by
        unfold Pocket.atReal
        rw [e]; rfl
      rw [h1, abs_sgn, abs_of_pos hx, e']
    · unfold Pass.exposed
      refine ite_eq_right fun hori => ?_
      obtain ⟨l, u, hr, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hori.and hnh)
      obtain ⟨d, hd1, hd2⟩ := exists_between hr.2
      set g : ℝ → ℝ := fun a => (value (p.retained.chart (realPt (p.side.sign * a)))).re with hg'
      have hreal : ∀ a ∈ Icc r d, p.retained.chart (realPt (p.side.sign * a)) = realPt (g a) := by
        intro a ha
        obtain ⟨x, -, hx⟩ := (hlu ⟨hr.1.trans_le ha.1, ha.2.trans_lt hd2⟩).1
        rw [hg']; simp only; rw [← hx]; rfl
      have hgc : ContinuousOn g (Icc r d) := by
        intro a ha
        have h1 : Continuous fun a : ℝ => realPt (p.side.sign * a) :=
          ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id)
        have h2 : ContinuousWithinAt (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a)))
            (Icc r d) a := ContinuousWithinAt.comp (g := p.retained.chart)
              (f := fun a : ℝ => realPt (p.side.sign * a)) (hE.cont _ (realPt_mem _))
              h1.continuousWithinAt fun z _ => realPt_mem _
        have h3 : ContinuousAt (fun q : Sph => (value q).re)
            (p.retained.chart (realPt (p.side.sign * a))) := by
          rw [hreal a ha]
          exact Complex.continuous_re.continuousAt.comp (N1_1.continuousAt_value _)
        exact ContinuousAt.comp_continuousWithinAt (g := fun q : Sph => (value q).re)
          (f := fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) h3 h2
      have hgne : g r ≠ g d := by
        intro e
        have h1 : realPt (g r) = realPt (g d) := by rw [e]
        rw [← hreal r ⟨le_rfl, hd1.le⟩, ← hreal d ⟨hd1.le, le_rfl⟩] at h1
        exact hd1.ne (mul_left_cancel₀ (sign_ne _) (realPt_inj (hE.inj (realPt_mem _) (realPt_mem _) h1)))
      have hall : ∀ z ∈ uIcc (g r) (g d), realPt z ∈ S := by
        intro z hz'
        rw [← uIcc_of_le hd1.le] at hgc
        obtain ⟨a, ha, rfl⟩ := intermediate_value_uIcc hgc hz'
        rw [uIcc_of_le hd1.le] at ha
        rw [← hreal a ha]
        have := (hlu ⟨hr.1.trans_le ha.1, ha.2.trans_lt hd2⟩).2
        exact (hz a this.1.le).2 this.2.le
      rcases lt_or_gt_of_ne hgne with h1 | h1
      · obtain ⟨z, hz', hz''⟩ := hv _ _ h1
        exact hz'' (hall z (Icc_subset_uIcc hz'))
      · obtain ⟨z, hz', hz''⟩ := hv _ _ h1
        exact hz'' (hall z (Icc_subset_uIcc' hz'))
  obtain ⟨hw1, hw2⟩ := wall_bot hrv hrd hz1 (v := v) (by
    have h1 := (ae_restrict_iff' measurableSet_Ioi).1 hg.2.2.2.2.2.2.1.2.2
    filter_upwards [h1] with r hr hr0 hr1
    rw [hr hr0, hexp r hr0 hr1])
  refine ⟨z₀⁻¹, inv_pos.2 hz1, fun x hx => ?_, fun i hi => ?_, hw2⟩
  · rcases hx.eq_or_lt with rfl | h1
    · rw [mul_zero, realPt_zero, N17_2Ends.exchange_pt_zero, hS1.ends.2]
      exact ⟨fun h => absurd h hp, fun h => absurd h (not_le.2 (inv_pos.2 hz1))⟩
    · rw [exch_bank p.side h1, hz _ (inv_pos.2 h1).le, inv_le_comm₀ h1 hz1]
  · obtain ⟨m, hm, e⟩ := flip_steps hrv hi
    rw [e]
    exact inv_anti₀ hz1 (hw1 m hm)

end IGBlueprint.Lib.N10_7Fin
