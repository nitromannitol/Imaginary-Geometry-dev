import IGBlueprint.Lib.N8_3FinMatch
import IGBlueprint.Lib.N8_3FinPair
import IGBlueprint.Lib.N7_2FinLife

/-!
# Node 8.3: the paths that survive

`survive`: under a coupling whose chords have, with probability tending to one, the same part up to
the exit from a ball of radius tending to infinity, a surviving first path shares with the second
one a part after which both stay outside a given ball, with probability close to one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.N6_3 IGBlueprint.Lib.N8_1Fin

variable {w : Word} {v : ℕ → Word} {L : ℕ → ℝ}

/-! ### The words -/

theorem ready_more {u : Word} (hu : u.ready) : (seeded u).ready :=
  N6_3Fin.ready_of_cum (ordered_more hu.1) fun s => by rw [cum_more]; exact cum_of_ready hu s

theorem ready_lw {u : Word} (hu : u.ready) {l : ℝ} (hl : 0 < l) (hb : ∀ m ∈ u.left, |m.1| < l) :
    (u.lastLeft l).ready ∧ (lw u l).ready :=
  have h := ready_last hu hl hb (cum_of_ready hu)
  ⟨h, ready_more h⟩

theorem total_last (u : Word) (l : ℝ) :
    (u.lastLeft l).total .left = -2 ∧ (u.lastLeft l).total .right = u.total .right := by
  refine ⟨?_, rfl⟩
  rw [total_eq_sum]
  show ((u.left ++ [(-l, -2 - u.total .left)]).map Prod.snd).sum = _
  have h : u.total .left = (u.left.map Prod.snd).sum := total_eq_sum u .left
  rw [List.map_append, List.sum_append, h]
  simp

theorem snd_lw (hM : Moving w v) (n : ℕ) (l l' : ℝ) (s : Side) :
    ((lw (v n) l).atSide s).map Prod.snd = ((lw w l').atSide s).map Prod.snd := by
  rw [lw, lw, atSide_more, atSide_more, List.map_cons, List.map_cons]
  congr 1
  cases s
  · show ((v n).left ++ [(-l, -2 - (v n).total .left)]).map Prod.snd =
      (w.left ++ [(-l', -2 - w.total .left)]).map Prod.snd
    rw [List.map_append, List.map_append, total_moving hM]
    congr 1
    exact hM.2.2.1 n .left
  · exact hM.2.2.1 n .right

/-- The marks of the moved words stay in a bounded set. -/
theorem marks_near (hM : Moving w v) {B : ℝ} (hB : Beyond w B) :
    ∀ᶠ n in atTop, ∀ e, ∀ m ∈ (v n).atSide e, |m.1| < B + 1 := by
  filter_upwards [unif_position hM.2.2.1 hM.2.2.2.2 one_pos] with n hn e m hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
  have h1 : position (v n) e i = m.1 := by rw [position_get, hi]
  have h2 : |position w e i| < B := by
    rcases lt_or_ge (i : ℕ) (w.atSide e).length with h | h
    · refine hB _ ?_
      rw [position_get w e ⟨i, h⟩]
      cases e
      · exact .inr (.inl ⟨⟨i, h⟩, rfl⟩)
      · exact .inr (.inr ⟨⟨i, h⟩, rfl⟩)
    · rw [position_ge w e h, abs_zero]
      exact beyond_pos hB
  have h3 := abs_sub_abs_le_abs_sub (position (v n) e i) (position w e i)
  rw [← h1]
  linarith [hn e i]

theorem dilation_one : dilation 1 = id := by
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]

/-- A chord that ends at the pole is not moved. -/
theorem shiftC_pole {w' : Word} {c : Curve} (h : c.finish = pole) : shiftC w w' c = c := by
  have h1 : fac w w' c.finish = 1 := fac_of_not fun ⟨q, _, hq⟩ => by
    rw [h] at hq
    exact OnePoint.coe_ne_infty _ hq
  rw [N8_1Fin.shiftC, h1, dilation_one]
  exact N1_1.map_id c

/-- **The paths that survive.** -/
theorem survive {k : ℝ} (hk : ordinary k) (hM : Moving w v) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) {ρ : ℕ → ℝ} {J : ℕ → Measure (Curve × Curve)}
    (hρ : Tendsto ρ atTop atTop)
    (hJ : ∀ n, (J n).map Prod.fst = chordal k w ∧
      (J n).map Prod.snd = chordal k ((v n).lastLeft (L n)))
    (hcut : Tendsto (fun n => J n {p | cut (ρ n) (shiftC w (v n) p.1) ≠ cut (ρ n) p.2}) atTop (𝓝 0))
    {G : Curve → Stage} (hG : Reads k (seeded w) G) {Gn : ℕ → Curve → Stage}
    (hGn : ∀ᶠ n in atTop, Reads k (lw (v n) (L n)) (Gn n)) {B : ℝ} (hB : Beyond w B)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ ∀ᶠ n in atTop,
      J n {p | (G p.1, Gn n p.2) ∉ Ok t (B + 1) (L n)} ≤ δ := by
  have hB0 := beyond_pos hB
  set R := B + 1 with hR
  have hR0 : 0 < R := by linarith
  set ε : ℝ≥0∞ := δ / 6 with hεdef
  have hε : 0 < ε := ENNReal.div_pos hδ.ne' (by norm_num)
  have hrw := ready_more hM.1
  set μ := stageLaw k (seeded w) with hμ
  have hPμ : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_stageLaw hk.1 hrw.1
  have hfacts : ∀ᵐ a ∂μ, N7_3Fin.Facts (seeded w) a :=
    (N7_2Fin.ae_facts hk hrw).mono fun a h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hcont : ∀ᵐ a ∂μ, Cont a := hfacts.mono fun a h => cont_of h
  obtain ⟨s, hs⟩ := exists_back (μ := μ) (hfacts.mono fun a h hl =>
    N2_8Transfer.tendsto_norm_of_pole (h.gen.2.2.2 hl)) R hε
  obtain ⟨N, hN⟩ := exists_big hcont s hε
  set Δ : ℝ := 4 * R + (24 * N + 8 * √s) + N + 1 with hΔ
  obtain ⟨B', -, hB'⟩ := limited_of (w := lw w 1)
  obtain ⟨K, hK0, hK⟩ := return_small hk (ht .left) (ht .right)
    ((lw w 1).left.length + (lw w 1).right.length) B' (A := R) (Δ := Δ) hR0.le hε
  obtain ⟨t, hst, hT⟩ := exists_sep hk.1 hM.1.1 ht hK0 hε s
  obtain ⟨M, hM'⟩ := exists_big hcont t hε
  have ht0 : 0 < t := lt_of_le_of_lt bot_le hst
  refine ⟨t, ht0, ?_⟩
  filter_upwards [hGn, marks_near hM hB, hρ.eventually_gt_atTop (M : ℝ),
    hL.eventually_ge_atTop (3 * M), hL.eventually_ge_atTop R,
    hcut.eventually (ge_mem_nhds hε)] with n hGn hmk hMρ hML hRL hcn
  have hL0 : 0 < L n := hR0.trans_le hRL
  have hmkL : ∀ m ∈ (v n).left, |m.1| < L n := fun m hm => (hmk .left m hm).trans_le hRL
  obtain ⟨hr1, hr2⟩ := ready_lw (hM.2.1 n) hL0 hmkL
  have hch : chordal k (lw (v n) (L n)) = chordal k ((v n).lastLeft (L n)) :=
    chordal_more hk.1 hr1.1
  have hJ1 : (J n).map Prod.fst = chordal k (seeded w) := by
    rw [chordal_more hk.1 hM.1.1]; exact (hJ n).1
  have hJ2 : (J n).map Prod.snd = chordal k (lw (v n) (L n)) := by rw [hch]; exact (hJ n).2
  -- the exceptional sets
  set S : Set Stage := (Back R s ∪ Big N s) ∪ (Big M t ∪ Stage.toDrive ⁻¹' Tight K t) with hS
  have hSm : MeasurableSet S := ((measurableSet_back _ _).union (measurableSet_big _ _)).union
    ((measurableSet_big _ _).union (measurable_stage_drive (measurableSet_tight_at K t)))
  have hSle : J n {p | G p.1 ∈ S} ≤ (ε + ε) + (ε + ε) := by
    have h1 : J n {p | G p.1 ∈ S} = μ S := by
      rw [hμ, ← hG.2.1, Measure.map_apply hG.1 hSm, ← hJ1,
        Measure.map_apply measurable_fst (hG.1 hSm)]
      rfl
    rw [h1]
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hs (hN _ le_rfl))) ((measure_union_le _ _).trans (add_le_add (hM' _ le_rfl) hT)))
  set E : Set Stage := {a | (t : ℝ≥0∞) < a.life ∧
    StageMarkov.stSt (lw (v n) (L n)) t a ∈ SG K R (i₀ (v n) (L n)) (iL (v n) (L n)) (j₀ (v n) (L n)) ∧
    StageMarkov.rpath (lw (v n) (L n)) t a ∈
      Hit ((StageMarkov.stSt (lw (v n) (L n)) t a).2 (j₀ (v n) (L n))) Δ ∪
      Hit ((StageMarkov.stSt (lw (v n) (L n)) t a).1 (i₀ (v n) (L n))) Δ} with hE
  have hEle : J n {p | Gn n p.2 ∈ E} ≤ ε := by
    have h1 : stageLaw k (lw (v n) (L n)) E ≤ ε := by
      refine hK (lw (v n) (L n)) _ _ _ hr2 (hB' _ fun e => snd_lw hM n _ _ e)
        (fun i => Nat.zero_le _) (fun j => Nat.zero_le _) ?_ ?_ ?_ t ht0
      · rw [← total_moving hM n .left]
        exact congrArg Prod.snd (lw_get (v n) (L n))
      · rw [sum_total_left, lw, total_more]
        exact (total_last _ _).1
      · rw [sum_total_right, lw, total_more, (total_last _ _).2]
        exact total_moving hM n .right
    refine le_trans ?_ h1
    rw [← hGn.2.1]
    refine le_trans ?_ (Measure.le_map_apply hGn.1.aemeasurable _)
    rw [← hJ2]
    exact Measure.le_map_apply (μ := J n) measurable_snd.aemeasurable (Gn n ⁻¹' E)
  -- almost every pair
  have h1 : ∀ᵐ p ∂J n, (G p.1).path = p.1 ∧ N7_3Fin.Facts (seeded w) (G p.1) := by
    have := hG.2.2
    rw [← hJ1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have h2 : ∀ᵐ p ∂J n, ((Gn n p.2).path = p.2 ∧ N7_3Fin.Facts (lw (v n) (L n)) (Gn n p.2)) ∧
      ((t : ℝ≥0∞) < (Gn n p.2).life → N15_1.RestartTraceAt (lw (v n) (L n)) t (Gn n p.2)) ∧
      (p.2.finish ≠ pole → ∃ z : ℂ, p.2.finish = pt z ∧
        InteractingSLE.Theorem14.SB.Vq.IsBadPoint ((v n).lastLeft (L n)).xL ((v n).lastLeft (L n)).xR
          ((v n).lastLeft (L n)).ρL ((v n).lastLeft (L n)).ρR z) := by
    have h3 := hGn.2.2.and ((ae_restart hk.1 hr2.1 hGn ht0).and
      (by rw [hch]; exact ae_finish hk hr1))
    rw [← hJ2] at h3
    exact ae_of_ae_map measurable_snd.aemeasurable h3
  have hsub : {p : Curve × Curve | (G p.1, Gn n p.2) ∉ Ok t R (L n)} ≤ᵐ[J n]
      (({p | cut (ρ n) (shiftC w (v n) p.1) ≠ cut (ρ n) p.2} ∪ {p | G p.1 ∈ S}) ∪
        {p | Gn n p.2 ∈ E} : Set (Curve × Curve)) := by
    filter_upwards [h1, h2] with p ⟨hp1, hfa⟩ ⟨⟨hp2, hfb⟩, hre, hfin⟩ hbad
    by_contra hno
    have hno' : (cut (ρ n) (shiftC w (v n) p.1) = cut (ρ n) p.2 ∧ G p.1 ∉ S) ∧
        Gn n p.2 ∉ E := by
      refine ⟨⟨?_, fun h => hno (.inl (.inr h))⟩, fun h => hno (.inr h)⟩
      by_contra h
      exact hno (.inl (.inl h))
    obtain ⟨⟨hc, hnS⟩, hnE⟩ := hno'
    simp only [hS, mem_union, not_or] at hnS
    obtain ⟨⟨hS1, hS2⟩, hS3, hS4⟩ := hnS
    refine hbad (ok_of (cont_of hfa) (cont_of hfb) fun hal => ?_)
    refine common_part hfa hfb (hM.2.1 n).1 hal hst.le (ρ := ρ n) (N := N) (M := M) (K := K) (Δ := Δ)
      ?_ hR0 hS2 hS3 hMρ hS1 hS4 hmk (by rw [hΔ]; linarith) hRL hML hnE hre
      (by rw [hp2]; exact hfin) fun e => by rw [total_moving hM]; exact ht e
    rw [hp1, hp2, ← hc, shiftC_pole]
    rw [← hp1, N6_3Fin.path_finish_eq hfa.gen]
    exact ite_eq_left hal
  calc J n {p | (G p.1, Gn n p.2) ∉ Ok t R (L n)}
      ≤ J n (({p | cut (ρ n) (shiftC w (v n) p.1) ≠ cut (ρ n) p.2} ∪ {p | G p.1 ∈ S}) ∪
        {p | Gn n p.2 ∈ E}) := measure_mono_ae hsub
    _ ≤ (ε + ((ε + ε) + (ε + ε))) + ε := (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hcn hSle)) hEle)
    _ = 6 * ε := by ring
    _ = δ := by rw [hεdef]; exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end IGBlueprint.Lib.N8_3Fin
