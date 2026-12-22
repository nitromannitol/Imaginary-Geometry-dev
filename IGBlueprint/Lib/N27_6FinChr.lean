import IGBlueprint.Lib.N27_4FinPairing
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N2_4Land
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N42_1FinThr

/-!
# Node 27.6: a chord with a weight outside the contact range

One mark at distance `b > 0` on the side `e`, of weight `ρ`. If `ρ` is outside
`(crit k, avoid k)`, the chord does not meet the real line beyond the mark: for `avoid k ≤ ρ` it
does not meet the side at all, for `ρ ≤ crit k` it stops at the mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint.Lib.N1_1 (cmap iso_mirror mirror_mirror)
open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N2_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The chord does not meet the ray beyond `b` on the side `e`. -/
def Off (e : Side) (b : ℝ) (c : Curve) : Prop := ∀ x : ℝ, b < e.sign * x → realPt x ∉ c.trace

theorem measurableSet_off (b : ℝ) : MeasurableSet {c : Curve | Off .right b c} := by
  have e : {c : Curve | Off .right b c} =
      ⋂ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' Icc (b + 1 / ((n : ℝ) + 1)) n)} := by
    ext c
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h n
      rw [disjoint_right]
      rintro _ ⟨x, hx, rfl⟩
      refine h x ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [show Side.right.sign = 1 from rfl]
      linarith [hx.1]
    · intro h x hx hm
      rw [show Side.right.sign = 1 from rfl, one_mul] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      obtain ⟨m, hm'⟩ := exists_nat_ge x
      refine disjoint_left.1 (h (max n m)) hm ⟨x, ⟨?_, ?_⟩, rfl⟩
      · have h1 : 1 / (((max n m : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : (n : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_left n m
          linarith
        linarith
      · exact hm'.trans (by exact_mod_cast le_max_right n m)
  rw [e]
  exact MeasurableSet.iInter fun n =>
    N4_1.measurableSet_disjoint_trace (isCompact_Icc.image N61_1.continuous_realPt)

theorem one_cum_right {b ρ r : ℝ} : (Word.one .right b ρ).cum .right r = if |b| ≤ r then ρ else 0 := by
  rw [N14_1.cum_list']
  simp [Word.one, Word.atSide, Side.select]

theorem one_cum_left {b ρ r : ℝ} : (Word.one .right b ρ).cum .left r = 0 := by
  rw [N14_1.cum_list']
  simp [Word.one, Word.atSide, Side.select]

theorem one_ready {b ρ : ℝ} (hb : 0 < b) : (Word.one .right b ρ).ready := by
  refine N42_1Fin.ready_iff.2 ⟨by rw [one_right]; exact ordered_one hb.le, fun s => ?_⟩
  cases s
  · rw [one_cum_left]; norm_num
  · rw [one_cum_right, abs_of_pos hb, ite_eq_right (not_le.2 hb)]; norm_num

/-- At or above `avoid k` the chord does not meet the side of the mark. -/
theorem off_avoid {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) (hρ : avoid k ≤ ρ) :
    ∀ᵐ c ∂chordal k (.one .right b ρ), Off .right b c := by
  have hr := one_ready (ρ := ρ) hb
  have hc : ∀ (s : Side) (r : ℝ), avoid k ≤ (Word.one .right b ρ).cum s r := by
    have h0 : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
    intro s r
    cases s
    · rw [one_cum_left]; exact h0
    · rw [one_cum_right]; split_ifs
      exacts [hρ, h0]
  have hs := ae_strand hk hr fun s x _ => (N2_7.crit_lt_avoid k).trans_le (hc s |x|)
  have hthr := ae_good hk hr fun s x _ => (N2_7.crit_lt_avoid k).trans_le (hc s |x|)
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k (.one .right b ρ), StrandOK k (.one .right b ρ) (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  have hl : (Word.one .right b ρ).legal := by
    have h2 : -2 < avoid k := by unfold avoid; linarith [hk.1]
    exact ⟨hr.1, fun s r _ => h2.trans_le (hc s r)⟩
  filter_upwards [hae, h1] with c h2 h3 x hx hmem
  rw [show Side.right.sign = 1 from rfl, one_mul] at hx
  have hx0 : 0 < x := hb.trans hx
  rw [← h2.1, N9_2Path.trace_path h3.reg.gen] at hmem
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (G c).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    have h7 := h3.visit _ (pos_iff_ne_zero.2 fun h8 => by
      rw [h8, h3.reg.gen.1.1] at h6
      exact hx0.ne' (by exact_mod_cast h6.symm)) (by rw [h2.2.2.2.2.2.2 hl]; exact le_top)
      .right x (by show 0 < Side.right.sign * x; rw [show Side.right.sign = 1 from rfl, one_mul]; exact hx0) h6
    exact absurd h7.2 (not_lt.2 (hc _ _))
  · rw [Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hl)] at h4
    exact OnePoint.infty_ne_coe _ h4

/-- At or below `crit k` the chord stops at the mark. -/
theorem off_crit {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) (hρ : ρ ≤ crit k) :
    ∀ᵐ c ∂chordal k (.one .right b ρ), Off .right b c := by
  have hρ' : ρ < avoid k := hρ.trans_lt (N2_7.crit_lt_avoid k)
  have hρ2 : ρ ≤ -2 := by unfold crit at hρ; linarith [hk.2]
  have ho : (w1 b ρ).ordered := ordered_one hb.le
  have hS : IsStageLaw k (w1 b ρ) (stageLaw k (w1 b ρ)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 ho)
  rw [one_right]
  obtain ⟨e, X, hR, hXa, hlaw⟩ := hS
  rw [N6_3.chordal_eq_raw hk.1 ho hR]
  have hP : AEMeasurable (fun ω => Curve.ofRaw (PathMeasurable.raw (X ω))) e.law :=
    (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
  refine (ae_map_iff hP (measurableSet_off b)).2 ?_
  have hexp := ae_rat_exposed_general hk.1 hρ hb hR
  have htip := N2_4Swallow.ae_tip_of_runs hk.1 hb hρ' hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hE.2.2.2.2, hae, hexp, htip] with ω hp hfg hq ht x hx hmem
  obtain ⟨-, τ, -, hcon, hre, hbel, -⟩ := ht
  rw [show Side.right.sign = 1 from rfl, one_mul] at hx
  have hW : Continuous (X ω).W := hfg.1.1
  have hW0 : (X ω).W 0 = 0 := hp.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hthr, -⟩ := hp
  have hex : ∀ y : ℝ, b < y → (X ω).toDrive.exposed y τ := fun y hy => by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hy
    exact N2_5.exposed_of_lt _ hW (by rw [hW0]; exact hb.trans hr1) hr2 (hq τ hcon r hr1)
  have hlife : (X ω).life = τ := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hcon.1
    refine hthr τ hlt (Or.inr ?_)
    let i0 : Fin (w1 b ρ).right.length := ⟨0, by simp [w1]⟩
    have : (Finset.univ.filter fun i : Fin (w1 b ρ).right.length =>
        (X ω).toDrive.right (w1 b ρ) i τ = (X ω).W τ) = {i0} := by
      ext i
      have hi : i = i0 := Fin.ext (by have := i.2; simp [w1] at this; simpa [i0] using this)
      subst hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      exact hcon.2.1
    refine le_of_eq_of_le ?_ hρ2
    refine Eq.trans (b := ∑ i ∈ ({i0} : Finset (Fin (w1 b ρ).right.length)), (w1 b ρ).ρR i) ?_ ?_
    · exact Finset.sum_congr this fun _ _ => rfl
    · exact Finset.sum_singleton _ _
  have hx0 : (X ω).W 0 < x := by rw [hW0]; exact hb.trans hx
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hfg.2), N9_2Path.trace_path hfg.2] at hmem
  have hη : ∀ s : ℝ≥0, s ≤ τ → (X ω).η s ≠ (x : ℂ) := by
    intro s hs he
    rcases hs.lt_or_eq with h1 | h1
    · refine N5_4Fin.eta_ne_of_alive hfg.2 hW hW0 (by rw [hlife]; exact_mod_cast h1) ?_ he
      exact N2_6.exposed_mono _ (hex x hx) hs
    · have h2 := hbel x hx (hex x hx)
      rw [← h1, he, Complex.ofReal_re] at h2
      exact lt_irrefl _ h2
  have hfz : ∀ s : ℝ≥0, τ ≤ s → (X ω).η s = (X ω).η τ := fun s hs => by
    have := hfg.2.2.2.1 s (by rw [hlife]; exact_mod_cast hs)
    rwa [hlife, ENNReal.toNNReal_coe] at this
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (X ω).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    rcases le_total (u / (1 - u)).toNNReal τ with h7 | h7
    · exact hη _ h7 h6
    · rw [hfz _ h7] at h6
      exact hη τ le_rfl h6
  · rw [Stage.endPoint, ite_eq_right (by rw [hlife]; exact ENNReal.coe_ne_top), hlife,
      ENNReal.toNNReal_coe] at h4
    exact hη τ le_rfl (OnePoint.coe_injective h4)

/-- The mark at distance `b` on the side `e`. -/
def markW (e : Side) (b ρ : ℝ) : Word := Word.one e (e.sign * b) ρ

theorem markW_ready {e : Side} {b ρ : ℝ} (hb : 0 < b) : (markW e b ρ).ready := by
  cases e
  · have := N5_4.swap_ready _ (one_ready (ρ := ρ) hb)
    convert this using 1
    simp [markW, Word.swap, Word.one, Side.select, Side.sign]
  · convert one_ready (ρ := ρ) hb using 1
    simp [markW, Side.sign]

theorem off_mirror {b : ℝ} {c : Curve} : Off .left b c ↔ Off .right b (cmap iso_mirror c) := by
  have h : ∀ x : ℝ, realPt x ∈ (cmap iso_mirror c).trace ↔ realPt (-x) ∈ c.trace := by
    intro x
    constructor
    · rintro ⟨t, ht, h⟩
      rw [N1_3.run_cmap] at h
      refine ⟨t, ht, ?_⟩
      rw [← N5_4.mirror_realPt, ← h, mirror_mirror]
    · rintro ⟨t, ht, h⟩
      refine ⟨t, ht, ?_⟩
      rw [N1_3.run_cmap, h, N5_4.mirror_realPt, neg_neg]
  constructor
  · intro H x hx hm
    refine H (-x) ?_ ((h x).1 hm)
    simpa [Side.sign] using hx
  · intro H x hx hm
    refine H (-x) ?_ ((h (-x)).2 (by rwa [neg_neg]))
    simpa [Side.sign] using hx

/-- **The chord with a weight outside the contact range.** -/
theorem ae_off {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) (hρ : ρ ∉ Ioo (crit k) (avoid k)) (e : Side) :
    ∀ᵐ c ∂chordal k (markW e b ρ), (c.Simple ∧ c.start = pt 0 ∧ c.trace ⊆ closure half) ∧ Off e b c := by
  have hr := markW_ready (e := e) (ρ := ρ) hb
  have h1 : ∀ᵐ c ∂chordal k (.one .right b ρ), Off .right b c := by
    rcases le_or_gt ρ (crit k) with h | h
    · exact off_crit hk hb h
    · exact off_avoid hk hb (not_lt.1 fun h' => hρ ⟨h, h'⟩)
  have h2 : ∀ᵐ c ∂chordal k (markW e b ρ), Off e b c := by
    cases e
    · have e1 : markW .left b ρ = (Word.one .right b ρ).swap := by
        simp [markW, Word.swap, Word.one, Side.select, Side.sign]
      rw [e1, N15_3.chordal_swap hk.1 (one_ready hb).1]
      have hm := N1_1.measurable_cmap iso_mirror
      have h4 : ∀ c, Off .left b c ↔ Off .right b (cmap iso_mirror c) := fun c => off_mirror
      have h3 : MeasurableSet {c : Curve | Off .left b c} := by
        have := hm (measurableSet_off b)
        convert this using 1
        ext c
        exact h4 c
      refine (ae_map_iff hm.aemeasurable h3).2 (h1.mono fun c hc => ?_)
      refine (h4 _).2 ?_
      rwa [N1_1.cmap_invol iso_mirror mirror_mirror]
    · convert h1 using 2
      simp [markW, Side.sign]
  have h3 := N8_1Fin.ae_simple (s := e) ⟨hk.1, hk.2.le⟩ hr fun r _ => by
    have : (markW e b ρ).cum e.opp r = 0 := by
      rw [N14_1.cum_list']
      cases e <;> simp [markW, Word.one, Word.atSide, Side.select, Side.opp]
    rw [this]; norm_num
  have h4 := N4_1.ae_paired_geom hk.1 hr.1
  have h5 : ∀ᵐ c ∂chordal k (markW e b ρ), c.start = pt 0 ∧ c.trace ⊆ closure half := by
    rw [← N15_6.paired_fst hk.1 hr.1]
    have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
    exact (ae_map_iff measurable_fst.aemeasurable
      ((N4_3Start.measurableSet_start (pt 0)).inter hcl)).2 h4
  filter_upwards [h2, h3, h5] with c a1 a2 a3
  exact ⟨⟨a2, a3⟩, a1⟩

end IGBlueprint.Lib.N27_6Fin
