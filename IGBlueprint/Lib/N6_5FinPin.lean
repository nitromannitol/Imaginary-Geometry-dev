import IGBlueprint.Lib.N6_5FinTurn
import IGBlueprint.Lib.N6_5FinPairs

/-!
# Node 6.5: the first case, a constant holder side and one mark at unit distance

`pin_right`: reversal for the word with cumulative `b` on the left, `-2 < b < 0`, and with one mark
on the right, from the one-sided reversal and the two orders of a pair of flow lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)

/-- The one-sided reversal, in the exact form of the cited theorem. -/
def OneSided : Prop := ∀ (k : ℝ) (_ : 0 < k) (_ : k ≤ 4) (r : Marks)
    (_ : ∀ m ∈ r, 0 ≤ m.1) (_ : r.Pairwise (fun a b => a.1 < b.1))
    (_ : ∀ s : ℝ, 0 ≤ s → -2 < (⟨[], r⟩ : Word).cum .right s),
    IsTilt (reverseLaw (chordal k ⟨[], r⟩))
      (chordal k ⟨(⟨[], r⟩ : Word).checkSide .right, []⟩) (sideTilt k r)

/-- A constant shift of a cumulative is a constant shift after the exchange. -/
theorem check_shift {u v : Word} {s : Side} {d : ℝ}
    (h : ∀ r, 0 ≤ r → u.cum s r = v.cum s r + d) {r : ℝ} (hr : 0 ≤ r) :
    u.check.cum s.opp r = v.check.cum s.opp r + d := by
  have key : ∀ r, 0 < r → u.check.cum s.opp r = v.check.cum s.opp r + d := by
    intro r hr
    obtain ⟨t, ⟨e1, e2⟩, e3⟩ := (((check_left u s hr).and (check_left v s hr)).and
      (nhdsWithin_le_nhds (Ioi_mem_nhds (inv_pos.2 hr)))).exists
    rw [← e1, ← e2, h t (le_of_lt e3)]
  rcases hr.lt_or_eq with h1 | h1
  · exact key r h1
  · subst h1
    obtain ⟨r, ⟨e1, e2⟩, e3⟩ := (((N5_3.eventually_cum u.check s.opp 0).and
      (N5_3.eventually_cum v.check s.opp 0)).and self_mem_nhdsWithin).exists
    rw [← e1, ← e2, key r e3]

/-- The two words of the auxiliary pair. -/
def wY (m ρ : ℝ) : Word := ⟨[], [(0, m), (1, ρ)]⟩
def wC (b m ρ : ℝ) : Word := ⟨[(0, -(b + 2))], [(0, m + (b + 2)), (1, ρ)]⟩

theorem wY_cum (m ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (wY m ρ).cum .left r = 0 ∧ (wY m ρ).cum .right r = m + if 1 ≤ r then ρ else 0 := by
  refine ⟨?_, ?_⟩
  · rw [N5_3Fin.cum_list]; rfl
  · rw [N5_3Fin.cum_list]
    show ([((0 : ℝ), m), (1, ρ)].map _).sum = _
    simp [hr]

theorem wC_cum (b m ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) : (wC b m ρ).cum .left r = -(b + 2) ∧
    (wC b m ρ).cum .right r = m + (b + 2) + if 1 ≤ r then ρ else 0 := by
  refine ⟨?_, ?_⟩
  · rw [N5_3Fin.cum_list]
    show ([((0 : ℝ), -(b + 2))].map _).sum = _
    simp [hr]
  · rw [N5_3Fin.cum_list]
    show ([((0 : ℝ), m + (b + 2)), (1, ρ)].map _).sum = _
    simp [hr]

theorem wY_legal {m ρ : ℝ} (hm : -2 < m) (hρ : -2 < m + ρ) : (wY m ρ).legal := by
  refine ⟨?_, fun s r hr => ?_⟩
  · refine ordered_of_sorted (fun s => ?_) fun s => ?_ <;> cases s <;>
      simp [wY, Word.atSide, Side.sign, Side.select]
  · cases s
    · rw [(wY_cum m ρ hr).1]; norm_num
    · rw [(wY_cum m ρ hr).2]; split_ifs
      · exact hρ
      · rwa [add_zero]

theorem wC_legal {b m ρ : ℝ} (hb : -2 < b) (hb0 : b < 0) (hm : -2 < m) (hρ : -2 < m + ρ) :
    (wC b m ρ).legal := by
  refine ⟨?_, fun s r hr => ?_⟩
  · refine ordered_of_sorted (fun s => ?_) fun s => ?_ <;> cases s <;>
      simp [wC, Word.atSide, Side.sign, Side.select]
  · cases s
    · rw [(wC_cum b m ρ hr).1]; linarith
    · rw [(wC_cum b m ρ hr).2]; split_ifs <;> linarith

/-- The one-sided reversal for `wY`. -/
theorem wY_rev (hB : OneSided) {k m ρ : ℝ} (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ∞ ∧ reverseLaw (chordal k (wY m ρ)) =
      K • (chordal k (wY m ρ).check).withDensity
        fun x => ENNReal.ofReal (Tv k (wY m ρ).right x) := by
  have hl := wY_legal hm hρ
  have hcl := N7_1K.legal_check hl
  have h := hB k hk.1 hk.2.le (wY m ρ).right (by simp [wY]) (by simp [wY])
    fun s hs => hl.2 .right s hs
  have e : chordal k ⟨(wY m ρ).checkSide .right, []⟩ = chordal k (wY m ρ).check := by
    refine N14_1.chordal_eq_of_cum hk.1 ⟨hcl.1.1, hcl.1.2.1, fun i => i.elim0, fun i => i.elim0⟩
      hcl.1 fun s r hr => ?_
    cases s
    · rfl
    · rw [show (wY m ρ).check.cum .right r = 0 from
        check_const (s := .left) (fun r hr => (wY_cum m ρ hr).1) hr]
      rw [N5_3Fin.cum_list]; rfl
  have h' : IsTilt (reverseLaw (chordal k (wY m ρ))) (chordal k (wY m ρ).check)
      (sideTilt k (wY m ρ).right) := by rw [← e]; exact h
  exact smul_of_tilt ((ae_clear (flow_ordinary hk) hcl (wY m ρ)).mono fun x hx =>
    hx.tilt (k := k) .right) h'

/-- The laws of one branch. -/
theorem one_branch {k b x : ℝ} {c : Curve} {σ : Side} {v u : Word} {p q : Pocket}
    (hk : ordinary k) (hc : Good c) (hv : v.legal) (hb : -2 < b) (ht : Thin σ ∅ c)
    (ht' : Thin σ.opp ∅ (changeEnds c)) (hM : Mate c x p q) (hs : p.side = σ)
    (hu : u.legal ∧ p.readsWord v u b) :
    ((sample k v b σ c).map changeEnds).map q.branch = reverseLaw (chordal k u) ∧
    HasLawOn (sample k v.check b σ.opp (changeEnds c)) q.branch (chordal k u.check) ∧
    ∀ᵐ y ∂sample k v.check b σ.opp (changeEnds c), Pasted (changeEnds c) y σ.opp := by
  have hc' := good_changeEnds hc
  have me := N17_2Rev.measurable_changeEnds
  obtain ⟨hP1, hP2, hP3, -⟩ := sample_holder hk hc hv hb ht
  obtain ⟨hQ1, hQ2, hQ3, -⟩ := sample_holder hk hc' (N7_1K.legal_check hv) hb ht'
  have hq : q.side = σ.opp := by rw [hM.side, hs]
  obtain ⟨w', hw', hl⟩ := hP3 p hM.fst.1 hs
  rw [reads_chordal hk.1 hw' hu.2] at hl
  obtain ⟨w'', hw'', hl'⟩ := hQ3 q hM.snd.1 hq
  rw [reads_chordal hk.1 hw'' (hM.reads hu.2)] at hl'
  refine ⟨?_, hl', hQ2⟩
  have e : (fun y => changeEnds (p.branch y)) =ᵐ[sample k v b σ c]
      fun y => q.branch (changeEnds y) := by
    filter_upwards [hP2] with y hy using (hM.branch hc hy hs).symm
  have h1 : AEMeasurable q.branch ((sample k v b σ c).map changeEnds) := by
    have h2 : AEMeasurable (fun y => q.branch (changeEnds y))
        (((sample k v b σ c).map changeEnds).map changeEnds) := by
      rw [map_invol me changeEnds_invol]
      exact (me.comp_aemeasurable hl.1).congr e
    have h3 := h2.comp_measurable me
    have e : (fun y => q.branch (changeEnds y)) ∘ changeEnds = q.branch := by
      funext y; show q.branch (changeEnds (changeEnds y)) = _; rw [changeEnds_invol]
    rwa [e] at h3
  rw [AEMeasurable.map_map_of_aemeasurable h1 me.aemeasurable]
  show (sample k v b σ c).map (fun y => q.branch (changeEnds y)) = _
  rw [← Measure.map_congr e, reverseLaw, ← hl.2,
    AEMeasurable.map_map_of_aemeasurable me.aemeasurable hl.1]
  rfl

theorem map_density {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {Q : Measure Ω}
    {B : Ω → Z} (hB : AEMeasurable B Q) {h : Z → ℝ≥0∞} (hh : Measurable h) :
    (Q.withDensity fun y => h (B y)).map B = (Q.map B).withDensity h := by
  have hB' : AEMeasurable B (Q.withDensity fun y => h (B y)) :=
    hB.mono_ac (withDensity_absolutelyContinuous _ _)
  ext s hs
  have hn : NullMeasurableSet (B ⁻¹' s) Q := hB.nullMeasurable hs
  rw [Measure.map_apply_of_aemeasurable hB' hs, withDensity_apply₀ _ hn, withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_map' (hh.indicator hs).aemeasurable hB,
    ← lintegral_indicator₀ hn]
  rfl

end IGBlueprint.Lib.N6_5Fin
