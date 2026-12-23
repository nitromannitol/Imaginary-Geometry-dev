import IGBlueprint.Lib.N37_4FinTipAco
import IGBlueprint.Lib.N37_4FinTipRcd
import IGBlueprint.Lib.N37_4FinTipOwC
import IGBlueprint.Lib.N37_4FinTipChr
import IGBlueprint.Lib.N37_4FinTipGeo
import IGBlueprint.Lib.N56_3FinStrand

/-!
# Node 37.4: the reading of the field given the record at the time of an index

`exists_part`: the part of the ray up to the time of the index is a function of the record. `own_given`: given the record, almost every field is
flat at the base of the wide chart. `read_ac`: the law of the reading given the record is absolutely continuous to the reading of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive decR encR)

variable {p : Seed} {U C : Window} {a : Ray} {J : Measure (MaxPair U)} {n : ℕ} {i : Chx}

/-- **The part up to a fixed time as a function of the record.** -/
theorem exists_part (h : Fib p U a J) (s : ℝ) : ∃ j : ℝ × N28_2Fin.RayStd → Curve, Measurable j ∧
    ∀ᵐ y ∂J, s < Ray.endTime U y.1 n ∧ s ∈ Ray.inFace U y.1 C → Bt U C y.1 s = j (Rc U n s y) := by
  have := h.prob
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have h1 : NullMeasurableSet {y : MaxPair U | s < Ray.endTime U y.1 n} J := by
    refine (measurableSet_lt (measurable_const (a := s)) ((Cod.measurable_tm (U := U) n).comp measurable_wOf)).nullMeasurableSet.congr ?_
    exact h.good.mono fun y hy => propext (by
      show s < Cod.tm U n (wOf y) ↔ s < Ray.endTime U y.1 n
      rw [Cod.end_eq (wOf_eq hy)])
  have h2 : NullMeasurableSet {y : MaxPair U | s ∈ Ray.inFace U y.1 C} J := by
    refine (measurable_wOf (Cod.hm_live_open (U := U) C.isOpen (fun _ => s) (fun _ => s) measurable_const measurable_const)).nullMeasurableSet.congr ?_
    exact h.good.mono fun y hy => propext (by
      show (∃ t ∈ Cod.live U (points C) (wOf y), s ≤ t ∧ t ≤ s) ↔ s ∈ Ray.inFace U y.1 C
      rw [Cod.inFace_eq hy.fine (wOf_eq hy)]
      exact ⟨fun ⟨t, h1, h2, h3⟩ => le_antisymm h2 h3 ▸ h1, fun h => ⟨s, h, le_rfl, le_rfl⟩⟩)
  obtain ⟨-, j, hj, hje⟩ := factor_on h.std (h.aem_rec n s) (aem_bt (C := C) h.good s) (h1.inter h2) h.good (by
    intro y hy y' hy' he hc
    obtain ⟨h3, h4⟩ := rc_past (y := y) (y' := y') hy hy' hc.1 he.symm
    have hA := agree_of_sample hy.fine hy'.fine ⟨n, hc.1.le⟩ h3
    exact ⟨⟨h4, (hA.inFace le_rfl).1 hc.2⟩, (hA.bt hy.fine hy'.fine hc.2 le_rfl).symm⟩)
  exact ⟨j, hj, hje⟩

/-- **Given the record almost every field is flat at the base of the chart.** -/
theorem own_given (h : Fib p U a J) (hO : ∀ᵐ y ∂J, OwnR p U y) (hi : i.Ok) (hVU : points (exhauster U n) ⊆ points U)
    {κ : ℝ × N28_2Fin.RayStd → Measure (Fld U)} (hK : Given J (Rc U n i.s) Prod.snd κ) :
    ∀ᵐ y ∂J, (i.s : ℝ) < Ray.endTime U y.1 n → Fit p.ρ (y.1 n) (points (exhauster U n)) i →
      ∃ Λ α, Brs (i.χ p.ρ (y.1 n)) Λ α ∧ ∀ᵐ k ∂κ (Rc U n i.s y), fldIn p i.N₀ (i.χ p.ρ (y.1 n)) Λ α k ∈ Vn p.q i.N₀.middle.inside := by
  have := h.prob
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  obtain ⟨𝒳, -, hX⟩ := exists_read (p := p) (n := n) hi hVU
  have h1 := N40_4Fin.trans_ae hK h.std (stdAe_std _) (q := fun r k => (∃ y' : MaxPair U, TGd U y'.1 ∧ (i.s : ℝ) < Ray.endTime U y'.1 n ∧
      Fit p.ρ (y'.1 n) (points (exhauster U n)) i ∧ Rc U n i.s y' = r) → 𝒳 (r, k) ∈ Vn p.q i.N₀.middle.inside) (by
    filter_upwards [hO, h.good] with y h1 h2
    rintro ⟨y', h3, h4, h5, h6⟩
    obtain ⟨h7, h8⟩ := rc_past (y := y') (y' := y) h3 h2 h4 h6.symm
    have h9 : Fit p.ρ (y.1 n) (points (exhauster U n)) i := h5.past (congrFun h7 n)
    obtain ⟨Λ, α, hb, he⟩ := hX y h2 h8 h9
    rw [he]
    exact ((h1 n i hi h8 h9).2 Λ α hb).1)
  filter_upwards [ae_of_ae_map (h.aem_rec n i.s) h1, h.good] with y h2 h3 h4 h5
  obtain ⟨Λ, α, hb, he⟩ := hX y h3 h4 h5
  refine ⟨Λ, α, hb, h2.mono fun k hk => ?_⟩
  rw [← he]; exact hk ⟨y, h3, h4, h5, rfl⟩

/-- **The boundary values of the chart are off the window.** -/
theorem wall_off (h : Fib p U a J) {q : Ray} (hq : Fine U q) (hrg : N25_1Fin.Rg p U q) (hi : i.Ok) (hs : (i.s : ℝ) < Ray.endTime U q n) :
    ∀ z ∈ Hi, z.im = 0 → i.χ p.ρ (q n) z ∉ points (Wn U a q i.s) := by
  intro z hz h0 hn
  have hA : (i.s : ℝ) ∈ Alive U q := ⟨n, hs.le⟩
  rw [wn_points h hrg hA] at hn
  have h1 := chi_real (ρ := p.ρ) hi (hq.walks.geo n) hs.le hz h0
  refine hn.2 ?_
  by_cases h2 : i.χ p.ρ (q n) z = 0
  · rw [h2]; exact Or.inl h.org
  · rcases h1 with h1 | ⟨t, ht, h1⟩
    · exact absurd h1 h2
    · refine Or.inr ((seen_iff hq hA h2).2 ⟨t, ht, ?_⟩)
      rw [← h1]; exact (hq.walks.read (ht.trans hs.le)).2

/-- **The law of the reading given the record.** -/
theorem read_ac (hq : flowing p.q) (h : Fib p U a J) (hO : ∀ᵐ y ∂J, OwnR p U y) (hi : i.Ok) (hVU : points (exhauster U n) ⊆ points U)
    {κ : ℝ × N28_2Fin.RayStd → Measure (Fld U)} (hK : Given J (Rc U n i.s) Prod.snd κ)
    (hG : ∀ᵐ y ∂J, points (Wn U a y.1 (Tl U n i.s y.1)) = points U \ (Ray.rangeAt U 0 a ∪ (RayCut.cut (Tl U n i.s y.1)).pointsSeen U 0 y.1) ∧
      ∃ M : Fld U, HarmonicDist M (points (Wn U a y.1 (Tl U n i.s y.1))) ∧ Gau (Wn U a y.1 (Tl U n i.s y.1)) (κ (Rc U n i.s y)) id M) :
    ∀ᵐ y ∂J, (i.s : ℝ) < Ray.endTime U y.1 n → Fit p.ρ (y.1 n) (points (exhauster U n)) i →
      MapsTo (i.χ p.ρ (y.1 n)) H (points (Wn U a y.1 i.s)) → ∀ Λ α, Brs (i.χ p.ρ (y.1 n)) Λ α →
      (κ (Rc U n i.s y)).map (fun k => fldIn p i.N₀ (i.χ p.ρ (y.1 n)) Λ α k) ≪
        (coupled p.q Word.bare).map fun w => restrictField i.N₀.middle.inside w.2 := by
  have := h.prob
  obtain ⟨hw, -⟩ := hi.wide
  have hO' := own_given (i := i.wide) h hO hw hVU hK
  filter_upwards [hO', hG, h.good, h.rg, ae_of_ae_map (h.aem_rec n i.s) hK.2.2.2.1] with y h1 h2 h3 h4 h5 h6 h7 h8 Λ α hb
  have e1 : Tl U n i.s y.1 = i.s := min_eq_left h6.le
  rw [e1] at h2
  obtain ⟨e2, M, h9, h10⟩ := h2
  obtain ⟨Λ', α', hb', h11⟩ := h1 h6 h7.wide
  have hg := h3.fine.walks.geo n
  have hKo := N24_3Fin.hull_trace hg h6.le
  have hsub : points (Wn U a y.1 i.s) ⊆ points U := fun z hz => Wn_le hz
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hgr : Greenian (Wn U a y.1 i.s) := ⟨⟨_, h8 hI⟩, InteractingSLE.GFF.zbAdmissible_mono Wn_le h.adm⟩
  refine fld_ac hq h.adm Wn_le hgr hi hg h6.le h7 h8 (wall_off h h3.fine h4 hi h6) hb h9 h10 (h11.mono fun k hk => ?_)
  have h12 := fldIn_eq hw.valid₀ (h7.χ_diff hi hKo) (h7.χ_inj hi hKo) (fun z hz => hsub (h8 hz)) hb' hb hk
  exact h12 ▸ hk

end IGBlueprint.Lib.N37_4Fin
