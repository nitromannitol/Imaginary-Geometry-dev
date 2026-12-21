import IGBlueprint.Lib.N15_5CriticalExchange
import IGBlueprint.Lib.N3_2ActualLeft
import IGBlueprint.Lib.N3_2ActualBoth
import IGBlueprint.Lib.N3_2ActualBranchPath
import IGBlueprint.Lib.N3_2ActualField
import IGBlueprint.Lib.N25_2Pin

/-!
# Node 15.5 (strict follow-up draft): general two-parameter actual adjacent rectangle

Board-only draft generalizing W3's `N3_2ActualPair` / `N3_2ActualField` / `N3_2ActualLeft` /
`N3_2ActualBoth` / `N3_2ActualClose` from `c = 0` to arbitrary `a > -2`, `c > -2`, `b > -2`.

Key geometric observation: removing the `Free` / `hav` hypothesis from `actual_left_pocket_cover`
using `Theorem14.SB.ofReal_mem_rightSide` (and symmetrically `ofReal_mem_leftSide'` on the right)
yields BOTH `Pasted (L H) (R H) .right` and `Pasted (R H) (L H) .left` unconditionally for EVERY
legal adjacent pair `w = Word.adjacent a (c + b + 2)`, `v = Word.adjacent (a + b + 2) c` with
`a > -2`, `c > -2`, `b > -2`, reducing `AdjPairRect k a c b` strictly to the exact same
`actual_branch_paths` condition W3 is closing for `n3_2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N6_6Region
  InteractingSLE InteractingSLE.Supp9B

/-! ### Symmetric Jordan separation and general two-sided pasting (no `Free` hypothesis) -/

theorem notMem_closedLeftSide_of_mem_rightSide {γ : ℝ≥0 → ℂ}
    (hγ : IsProperCurve γ) (hγ0 : γ 0 = 0) {z : ℂ} (hz : z ∈ rightSide γ) :
    z ∉ closedLeftSide γ := by
  rintro (h | h)
  · exact Theorem14.SB.leftSide_inter_rightSide hγ hγ0 h hz
  · exact connectedComponentIn_subset _ _ hz h

theorem right_contains_real_contacts {L R : ℝ≥0 → ℂ} (hR : IsProperCurve R) (hR0 : R 0 = 0)
    (hOrder : range L ⊆ closedLeftSide R) :
    ∀ x ∈ Side.right.ray, (x : ℂ) ∈ range L → (x : ℂ) ∈ range R := by
  intro x hx hl
  by_contra h
  have hpos : 0 < x := by simpa [Side.ray, Side.sign] using hx
  exact notMem_closedLeftSide_of_mem_rightSide hR hR0
    (Theorem14.SB.ofReal_mem_rightSide hR hR0 hpos h) (hOrder hl)

/-- General left-pocket cover without any `Free` assumption on `L`: a positive real point of `L`
off `R` lies in `rightSide R`, contradicting `range L ⊆ closedLeftSide R`. -/
theorem general_actual_left_pocket_cover {L R : ℝ≥0 → ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hOrd : range L ⊆ closedLeftSide R) :
    let c := completedTrace R ⊤
    let y := completedTrace L ⊤
    y.trace ⊆ (c.trace ∩ sideShore .left) ∪
      ⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = .left), closure (onSphere p.dom) := by
  intro c y
  have hc : c.Simple ∧ halfChord c := by
    dsimp [c]
    rw [completedTrace_eq_properChord hR]
    exact ⟨N15_1.chordOf_simple hR, N15_1.chordOf_halfChord hR hR0⟩
  have hcF : c.finiteTrace = range R := by
    dsimp [c]
    rw [completedTrace_eq_properChord hR, N15_1.chordOf_finiteTrace]
  have hyF : y.finiteTrace = range L := by
    dsimp [y]
    rw [completedTrace_eq_properChord hL, N15_1.chordOf_finiteTrace]
  have hput {z : Sph} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .left)
      (hz : z ∈ closure (onSphere p.dom)) : z ∈ (c.trace ∩ sideShore .left) ∪
        ⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = .left), closure (onSphere p.dom) :=
    Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨⟨hp, hs⟩, hz⟩⟩)
  intro z hz
  by_cases hzc : z ∈ c.trace
  · by_cases hs : z ∈ sideShore .left
    · exact Or.inl ⟨hzc, hs⟩
    obtain ⟨t, ht, rfl⟩ := hzc
    obtain ⟨p, hp, hside, hi⟩ := interval_exists hc ht
      (show t ∉ sideContacts .left c from fun h => hs h.2)
    exact hput hp hside ((run_mem hp hc.1 ht).2 (Ioo_subset_Icc_self hi))
  have hzP : z ≠ pole := by
    intro h
    apply hzc
    rw [h, ← hc.2.2.1]
    exact N9_8.run_mem_trace c 1
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hzP
  have hw : w ∈ range L := hyF ▸ (show w ∈ y.finiteTrace from hz)
  have hwr : w ∉ range R := fun h => hzc (show w ∈ c.finiteTrace from hcF.symm ▸ h)
  have hord := hOrd hw
  obtain ⟨t, rfl⟩ := hw
  by_cases hH : L t ∈ QuantumZipper.H
  · have hleft : L t ∈ leftSide R := by
      rcases hord with h | h
      · exact h
      · rcases h with h | h
        · exact (hwr h).elim
        · rw [hR0] at h
          exact (not_lt_of_ge h.2 (show 0 < (L t).im from hH)).elim
    obtain ⟨hzH, x, hx, hxn, hxC⟩ := Theorem14.SB.leftSide_inter_H_subset_leftSideOf hR hR0 ⟨hleft, hH⟩
    obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      (fun h => hxn (hcF ▸ (show (x : ℂ) ∈ c.finiteTrace from h)))
    have hside : p.side = .left := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by simp [Side.sign]; linarith)
    rw [← hcF] at hxC hzH
    exact hput hp.1 hside (subset_closure ⟨L t, component_eq_incident hp hzH hxC, rfl⟩)
  · have him : (L t).im = 0 := le_antisymm (le_of_not_gt hH) (hL.2.2.1 t)
    have hre : ((L t).re : ℂ) = L t := by apply Complex.ext <;> simp [him]
    have hneg : (L t).re < 0 := by
      rcases lt_trichotomy (L t).re 0 with h | h | h
      · exact h
      · exact (hwr ⟨0, by rw [hR0, ← hre, h, Complex.ofReal_zero]⟩).elim
      · have hright : L t ∈ rightSide R := by
          rw [← hre]
          exact Theorem14.SB.ofReal_mem_rightSide hR hR0 h (by rwa [hre])
        exact (notMem_closedLeftSide_of_mem_rightSide hR hR0 hright hord).elim
    have hx : realPt (L t).re ∉ c.trace := by
      change pt (((L t).re : ℝ) : ℂ) ∉ c.trace
      rwa [hre]
    obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hx
    have hside : p.side = .left := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by simp [Side.sign]; linarith)
    apply hput hp.1 hside
    have h := base_closure hp.1 hp.2.1
    change pt (((L t).re : ℝ) : ℂ) ∈ closure (onSphere p.dom) at h
    rwa [hre] at h

/-- General right-pocket cover without any `Free` assumption on `L` or `R`. -/
theorem general_actual_right_pocket_cover {L R : ℝ≥0 → ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hOrd : range R ⊆ closedRightSide L) :
    let c := completedTrace L ⊤
    let y := completedTrace R ⊤
    y.trace ⊆ (c.trace ∩ sideShore .right) ∪
      ⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = .right), closure (onSphere p.dom) := by
  intro c y
  have hc : c.Simple ∧ halfChord c := by
    dsimp [c]
    rw [completedTrace_eq_properChord hL]
    exact ⟨N15_1.chordOf_simple hL, N15_1.chordOf_halfChord hL hL0⟩
  have hcF : c.finiteTrace = range L := by
    dsimp [c]
    rw [completedTrace_eq_properChord hL, N15_1.chordOf_finiteTrace]
  have hyF : y.finiteTrace = range R := by
    dsimp [y]
    rw [completedTrace_eq_properChord hR, N15_1.chordOf_finiteTrace]
  have hput {z : Sph} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right)
      (hz : z ∈ closure (onSphere p.dom)) : z ∈ (c.trace ∩ sideShore .right) ∪
        ⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = .right), closure (onSphere p.dom) :=
    Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨⟨hp, hs⟩, hz⟩⟩)
  intro z hz
  by_cases hzc : z ∈ c.trace
  · by_cases hs : z ∈ sideShore .right
    · exact Or.inl ⟨hzc, hs⟩
    obtain ⟨t, ht, rfl⟩ := hzc
    obtain ⟨p, hp, hside, hi⟩ := interval_exists hc ht
      (show t ∉ sideContacts .right c from fun h => hs h.2)
    exact hput hp hside ((run_mem hp hc.1 ht).2 (Ioo_subset_Icc_self hi))
  have hzP : z ≠ pole := by
    intro h
    apply hzc
    rw [h, ← hc.2.2.1]
    exact N9_8.run_mem_trace c 1
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hzP
  have hw : w ∈ range R := hyF ▸ (show w ∈ y.finiteTrace from hz)
  have hwl : w ∉ range L := fun h => hzc (show w ∈ c.finiteTrace from hcF.symm ▸ h)
  have hord := hOrd hw
  obtain ⟨t, rfl⟩ := hw
  by_cases hH : R t ∈ QuantumZipper.H
  · have hright : R t ∈ rightSide L := by
      rcases hord with h | h
      · exact h
      · rcases h with h | h
        · exact (hwl h).elim
        · rw [hL0] at h
          exact (not_lt_of_ge h.2 (show 0 < (R t).im from hH)).elim
    obtain ⟨hzH, x, hx, hxn, hxC⟩ := Theorem14.SB.rightSide_inter_H_subset_rightSideOf hL hL0 ⟨hright, hH⟩
    obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      (fun h => hxn (hcF ▸ (show (x : ℂ) ∈ c.finiteTrace from h)))
    have hside : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by simp [Side.sign]; linarith)
    rw [← hcF] at hxC hzH
    exact hput hp.1 hside (subset_closure ⟨R t, component_eq_incident hp hzH hxC, rfl⟩)
  · have him : (R t).im = 0 := le_antisymm (le_of_not_gt hH) (hR.2.2.1 t)
    have hre : ((R t).re : ℂ) = R t := by apply Complex.ext <;> simp [him]
    have hpos : 0 < (R t).re := by
      rcases lt_trichotomy (R t).re 0 with h | h | h
      · have hleft : R t ∈ leftSide L := by
          rw [← hre]
          exact Theorem14.SB.ofReal_mem_leftSide' hL hL0 h (by rwa [hre])
        exact (Theorem14.SB.notMem_closedRightSide_of_mem_leftSide hL hL0 hleft hord).elim
      · exact (hwl ⟨0, by rw [hL0, ← hre, h, Complex.ofReal_zero]⟩).elim
      · exact h
    have hx : realPt (R t).re ∉ c.trace := by
      change pt (((R t).re : ℝ) : ℂ) ∉ c.trace
      rwa [hre]
    obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hx
    have hside : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by simp [Side.sign]; linarith)
    apply hput hp.1 hside
    have h := base_closure hp.1 hp.2.1
    change pt (((R t).re : ℝ) : ℂ) ∈ closure (onSphere p.dom) at h
    rwa [hre] at h

theorem general_actual_left_pasted {L R : ℝ≥0 → ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hOrd : range L ⊆ closedLeftSide R ∧ range R ⊆ closedRightSide L)
    (hm : SideThin .left (completedTrace L ⊤)) :
    Pasted (completedTrace R ⊤) (completedTrace L ⊤) .left := by
  let c := completedTrace R ⊤
  let y := completedTrace L ⊤
  have hc : c.Simple ∧ halfChord c := by
    dsimp [c]; rw [completedTrace_eq_properChord hR]
    exact ⟨N15_1.chordOf_simple hR, N15_1.chordOf_halfChord hR hR0⟩
  have hy : y.Simple ∧ halfChord y := by
    dsimp [y]; rw [completedTrace_eq_properChord hL]
    exact ⟨N15_1.chordOf_simple hL, N15_1.chordOf_halfChord hL hL0⟩
  have hcF : c.finiteTrace = range R := by
    dsimp [c]; rw [completedTrace_eq_properChord hR, N15_1.chordOf_finiteTrace]
  have hyF : y.finiteTrace = range L := by
    dsimp [y]; rw [completedTrace_eq_properChord hL, N15_1.chordOf_finiteTrace]
  have hC : shoreContactTrace .left c ⊆ y.trace := by
    rintro z ⟨hz, hshore⟩
    rcases shore_cases hshore with rfl | ⟨x, hx, rfl⟩
    · rw [← hy.2.2.1]; exact N9_8.run_mem_trace y 1
    have hx' : x ≤ 0 := by simpa [Side.sign] using hx
    rcases hx'.eq_or_lt with rfl | hx'
    · change pt (0 : ℂ) ∈ y.trace; rw [← hy.2.1]; exact N9_8.run_mem_trace y 0
    have hxR : (x : ℂ) ∈ range R := hcF ▸ (show (x : ℂ) ∈ c.finiteTrace from hz)
    have hxL := left_contains_real_contacts hL hL0 hOrd.2 x (by simpa [Side.ray, Side.sign] using hx') hxR
    exact (show (x : ℂ) ∈ y.finiteTrace from hyF.symm ▸ hxL)
  exact pasted_of_side_cover hc hy hm hC (general_actual_left_pocket_cover hL hR hL0 hR0 hOrd.1)

theorem general_actual_right_pasted {L R : ℝ≥0 → ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hOrd : range L ⊆ closedLeftSide R ∧ range R ⊆ closedRightSide L)
    (hm : SideThin .right (completedTrace R ⊤)) :
    Pasted (completedTrace L ⊤) (completedTrace R ⊤) .right := by
  let c := completedTrace L ⊤
  let y := completedTrace R ⊤
  have hc : c.Simple ∧ halfChord c := by
    dsimp [c]; rw [completedTrace_eq_properChord hL]
    exact ⟨N15_1.chordOf_simple hL, N15_1.chordOf_halfChord hL hL0⟩
  have hy : y.Simple ∧ halfChord y := by
    dsimp [y]; rw [completedTrace_eq_properChord hR]
    exact ⟨N15_1.chordOf_simple hR, N15_1.chordOf_halfChord hR hR0⟩
  have hcF : c.finiteTrace = range L := by
    dsimp [c]; rw [completedTrace_eq_properChord hL, N15_1.chordOf_finiteTrace]
  have hyF : y.finiteTrace = range R := by
    dsimp [y]; rw [completedTrace_eq_properChord hR, N15_1.chordOf_finiteTrace]
  have hC : shoreContactTrace .right c ⊆ y.trace := by
    rintro z ⟨hz, hshore⟩
    rcases shore_cases hshore with rfl | ⟨x, hx, rfl⟩
    · rw [← hy.2.2.1]; exact N9_8.run_mem_trace y 1
    have hx' : 0 ≤ x := by simpa [Side.sign] using hx
    rcases hx'.eq_or_lt with rfl | hx'
    · change pt (0 : ℂ) ∈ y.trace; rw [← hy.2.1]; exact N9_8.run_mem_trace y 0
    have hxL : (x : ℂ) ∈ range L := hcF ▸ (show (x : ℂ) ∈ c.finiteTrace from hz)
    have hxR := right_contains_real_contacts hR hR0 hOrd.1 x (by simpa [Side.ray, Side.sign] using hx') hxL
    exact (show (x : ℂ) ∈ y.finiteTrace from hyF.symm ▸ hxR)
  exact pasted_of_side_cover hc hy hm hC (general_actual_right_pocket_cover hL hR hL0 hR0 hOrd.2)

/-! ### General two-parameter common-field pair, pastes, and strict `AdjPairRect` reduction -/

theorem general_adjacent_actual_both_pastes {k a c b : ℝ} (hk : flowing k)
    (ha : -2 < a) (hc : -2 < c) (hb : -2 < b) :
    let w := Word.adjacent a (c + b + 2)
    let v := Word.adjacent (a + b + 2) c
    let d := (b + 2) * lam k
    let P := w.field k
    ∃ L R : HField → Curve,
      PathOf k w P id L ∧ PathOf k v P (fun H => shift H (-d)) R ∧
      Conditional P L id (PocketFields k w) ∧
      Conditional P R (fun H => shift H (-d)) (PocketFields k v) ∧
      (∀ᵐ H ∂P, Pasted (L H) (R H) .right ∧ Pasted (R H) (L H) .left) := by
  intro w v d P
  let D := N5_2.wordSteps k w
  let θ := -d / chi k
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (w.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 (ordered_adj a (c + b + 2))
    rw [← N4_1.paired_snd' hk.1 (ordered_adj a (c + b + 2))]
    infer_instance
  have hw : w.legal := legal_adjacent ha (by linarith)
  have hv : v.legal := legal_adjacent (by linarith) hc
  have hLam := N5_3.lam_pos hk.1
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hd : 0 < d := mul_pos (by linarith) hLam
  have hθ : θ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hχ
  have hθd : θ * chi k = -d := div_mul_cancel₀ _ hχ.ne'
  have hD : D = ⟨Sec7.prop74Data (lam k * (1 + a)) (lam k * (1 + (c + b + 2))), {0}⟩ := by
    have hm : D.changes = {0} := by
      apply Finset.coe_injective
      rw [Finset.coe_singleton]
      exact (N5_2.wordSteps_marks k w).trans (N6_3Nest.adj_marks a (c + b + 2))
    have hval : D.value = Sec7.prop74Data (lam k * (1 + a)) (lam k * (1 + (c + b + 2))) := by
      funext x
      change w.heights k x = _
      rw [N6_3Nest.adj_heights]
      unfold Sec7.prop74Data
      split_ifs <;> simp [lam, sleLambda] <;> ring
    change (⟨D.value, D.changes⟩ : Steps) = _
    rw [hval, hm]
  have hwordL : D.word k 0 0 = w := by
    rw [hD, two_height_word]; congr 1 <;> field_simp [hLam.ne'] <;> ring
  have hwordR : D.word k 0 θ = v := by
    rw [hD, two_height_word, hθd]; congr 1 <;> dsimp [d] <;> field_simp [hLam.ne'] <;> ring
  have hDval : D.valid := N5_2.wordSteps_valid k w
  have hG : IsGFFWithBoundaryData P id D.value D.changes :=
    N5_2.gff_wordSteps hk.1 hw.1 measurable_id Measure.map_id
  obtain ⟨ηL, ζL, hFL⟩ := N7_1L.exists_isFlowLine_pos hk.1 hDval (x := 0) (θ := 0) hG
  obtain ⟨ηR, ζR, hFR⟩ := N7_1L.exists_isFlowLine_pos hk.1 hDval (x := 0) (θ := θ) hG
  have htopL := N5_2.ae_life_top hk.1 (hwordL ▸ hw) hFL
  have htopR := N5_2.ae_life_top hk.1 (hwordR ▸ hv) hFR
  have hord0 := (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hDval le_rfl hθ hG hFR hFL).1
  have hOrd : ∀ᵐ H ∂P, ∀ u t : ℝ≥0, HasOrderedProperCompletions (ηR H) u (ηL H) t := by
    filter_upwards [hord0, htopL, htopR] with H ho hLt hRt u t
    exact ho u t (by rw [hRt]; exact ENNReal.coe_lt_top) (by rw [hLt]; exact ENNReal.coe_lt_top)
  let L := fun H => completedTrace (ηL H) (ζL H)
  let R := fun H => completedTrace (ηR H) (ζR H)
  have hpath {η : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞} {α : ℝ}
      (hf : IsFlowLine k D.value D.changes 0 α P id η ζ) (hleg : (D.word k 0 α).legal) :
      PathOf k (D.word k 0 α) P (fun H => shift H (α * chi k)) (fun H => completedTrace (η H) (ζ H)) := by
    have hm := N7_1L.aemeasurable_ct hk.1 hleg hf
    simp only [N7_1L.map_translate_zero] at hm
    have hB : BoundaryLine k D 0 α P id (fun H => completedTrace (η H) (ζ H)) :=
      ⟨hm, η, ζ, hf, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨H', hH', hp⟩ := N5_2.pathOf_boundary' hk.1 hleg hB
    have he : H' = fun H => shift H (α * chi k) := funext fun H => translate_zero_height (hH' H)
    rw [he] at hp
    unfold PathOf at hp ⊢
    simpa only [N7_1L.map_translate_zero] using hp
  have hpL : PathOf k w P id L := by
    have h := hpath hFL (hwordL ▸ hw)
    rw [hwordL, zero_mul] at h
    simpa only [N25_2Pin.shift_zero] using h
  have hpR : PathOf k v P (fun H => shift H (-d)) R := by
    have h := hpath hFR (hwordR ▸ hv)
    rwa [hwordR, hθd] at h
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hCL : Conditional P L id (PocketFields k w) := by
    haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
    refine conditional_of_joint_eq (Q := paired k w) (C := Prod.fst) (D := Prod.snd)
      (A := L) (B := id) hpL.1.fst hpL.1.snd ?_ (N4_5ConditionalAll.C2 ho (N5_2.ready_of_legal hw))
    rw [show (fun z : Curve × HField => (z.1, z.2)) = id from rfl, Measure.map_id]
    exact hpL.2
  have hCR : Conditional P R (fun H => shift H (-d)) (PocketFields k v) := by
    haveI := N4_1.isProbabilityMeasure_paired hk.1 hv.1
    refine conditional_of_joint_eq (Q := paired k v) (C := Prod.fst) (D := Prod.snd)
      (A := R) (B := fun H => shift H (-d)) hpR.1.fst hpR.1.snd ?_
      (N4_5ConditionalAll.C2 ho (N5_2.ready_of_legal hv))
    rw [show (fun z : Curve × HField => (z.1, z.2)) = id from rfl, Measure.map_id]
    exact hpR.2
  have hpreL : ∀ᵐ H ∂P, ∀ t : ℝ≥0, ∃ γ, IsProperCompletion (ηL H) t γ := by
    filter_upwards [hOrd] with H h t; obtain ⟨_, L', _, hL', -⟩ := h 0 t; exact ⟨L', hL'⟩
  have hpreR : ∀ᵐ H ∂P, ∀ t : ℝ≥0, ∃ γ, IsProperCompletion (ηR H) t γ := by
    filter_upwards [hOrd] with H h t; obtain ⟨R', _, hR', _, -⟩ := h t 0; exact ⟨R', hR'⟩
  have hproperL := ae_proper_of_complete_prefixes hk (hwordL ▸ hw) hFL hpreL
  have hproperR := ae_proper_of_complete_prefixes hk (hwordR ▸ hv) hFR hpreR
  have hLawL : HasLawOn P L (adjLaw k a (c + b + 2)) := chordal_of_actual_path hk.1 hw.1 hpL
  have hLawR : HasLawOn P R (adjLaw k (a + b + 2) c) := chordal_of_actual_path hk.1 hv.1 hpR
  have hthinL := ae_ordinary_holder ho hw .left
  have hthinR := ae_ordinary_holder ho hv .right
  rw [← hLawL.2] at hthinL
  rw [← hLawR.2] at hthinR
  refine ⟨L, R, hpL, hpR, hCL, hCR, ?_⟩
  filter_upwards [htopL, htopR, hproperL, hproperR, hOrd,
    ae_of_ae_map hLawL.1 hthinL, ae_of_ae_map hLawR.1 hthinR] with
    H hLt hRt ⟨hpL', hL0⟩ ⟨hpR', hR0⟩ hO htL htR
  have hSide := complete_order_of_prefixes hpL' hpR' hL0 hR0 hO
  change Pasted (completedTrace (ηL H) (ζL H)) (completedTrace (ηR H) (ζR H)) .right ∧
    Pasted (completedTrace (ηR H) (ζR H)) (completedTrace (ηL H) (ζL H)) .left
  rw [hLt, hRt] at htL htR ⊢
  exact ⟨general_actual_right_pasted hpL' hpR' hL0 hR0 hSide htR.2,
    general_actual_left_pasted hpL' hpR' hL0 hR0 hSide htL.2⟩

/-- Exact strict reduction of `AdjPairRect k a c b` to the two conditional relative branch laws
(matching W3's `N3_2ActualClose.adjacent_rectangle_of_actual_branch_paths` for general `c > -2`). -/
theorem adjPairRect_of_actual_branch_paths {k a c b : ℝ} (hk : flowing k)
    (ha : -2 < a) (hc : -2 < c) (hb : -2 < b)
    (hread : let w := Word.adjacent a (c + b + 2)
      let v := Word.adjacent (a + b + 2) c
      let d := (b + 2) * lam k
      let P := w.field k
      ∀ (L R : HField → Curve) (K₁ K₂ : Curve → Measure HField),
        PathOf k w P id L → PathOf k v P (fun H => shift H (-d)) R →
        Given P L id K₁ → Given P R (fun H => shift H (-d)) K₂ →
        (∀ᵐ x ∂P.map L, PocketFields k w x (K₁ x)) →
        (∀ᵐ x ∂P.map R, PocketFields k v x (K₂ x)) →
        (∀ᵐ H ∂P, Pasted (L H) (R H) .right ∧ Pasted (R H) (L H) .left) →
        (∀ᵐ x ∂P.map L, ∀ i : SideDisks .right x,
          PathOf k (secondPocketWord k d b w (sideRepresentative i)) (K₁ x)
            (fun H => (sideRepresentative i).inPocket k (shift H (-d)))
            (fun H => (sideRepresentative i).branch (graphPath k v (shift H (-d))))) ∧
        (∀ᵐ x ∂P.map R, ∀ i : SideDisks .left x,
          PathOf k (secondPocketWord k (-d) b v (sideRepresentative i)) (K₂ x)
            (fun H => (sideRepresentative i).inPocket k (shift H d))
            (fun H => (sideRepresentative i).branch (graphPath k w (shift H d))))) :
    AdjPairRect k a c b := by
  let w := Word.adjacent a (c + b + 2)
  let v := Word.adjacent (a + b + 2) c
  let d := (b + 2) * lam k
  let P := w.field k
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (w.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 (ordered_adj a (c + b + 2))
    rw [← N4_1.paired_snd' hk.1 (ordered_adj a (c + b + 2))]
    infer_instance
  have hw : w.legal := legal_adjacent ha (by linarith)
  have hv : v.legal := legal_adjacent (by linarith) hc
  obtain ⟨L, R, hPL, hPR, ⟨K₁, hK₁, hP₁⟩, ⟨K₂, hK₂, hP₂⟩, hPaste⟩ :=
    general_adjacent_actual_both_pastes hk ha hc hb
  obtain ⟨hread₁, hread₂⟩ := hread L R K₁ K₂ hPL hPR hK₁ hK₂ hP₁ hP₂ hPaste
  have hd : DiffBy k d w v := by
    intro x _
    rw [N6_3Nest.adj_heights, N6_3Nest.adj_heights]
    split_ifs <;> simp [lam, sleLambda] <;> ring
  have hd' : DiffBy k (-d) v w := fun x hx => by
    have h := hd x (by rwa [union_comm]); linarith
  have hsep₁ : Side.right.sign * lam k - d = -Side.right.sign * lam k * (1 + b) := by
    simp [Side.sign, d]; ring
  have hsep₂ : Side.left.sign * lam k - (-d) = -Side.left.sign * lam k * (1 + b) := by
    simp [Side.sign, d]; ring
  have hcancel : (fun H : HField => shift (shift H (-d)) (-(-d))) = id := by
    funext H
    rw [N25_2Pin.shift_shift, neg_neg, neg_add_cancel, N25_2Pin.shift_zero]; rfl
  have hPL' : PathOf k w P (fun H => shift (shift H (-d)) (-(-d))) L := by rw [hcancel]; exact hPL
  have hL : HasLawOn P L (adjLaw k a (c + b + 2)) := chordal_of_actual_path hk.1 hw.1 hPL
  have hR : HasLawOn P R (adjLaw k (a + b + 2) c) := chordal_of_actual_path hk.1 hv.1 hPR
  have hRL := conditional_holder_of_actual_branch_paths ⟨hk.1, hk.2.le⟩ hw hv hd hb hsep₁
    hK₁ hPR hL hP₁ (hPaste.mono fun _ h => h.1) hread₁
  have hLR := conditional_holder_of_actual_branch_paths ⟨hk.1, hk.2.le⟩ hv hw hd' hb hsep₂
    hK₂ hPL' hR hP₂ (hPaste.mono fun _ h => h.2) (by simpa only [neg_neg] using hread₂)
  intro A B hA hB
  exact rectangle_of_holder_conditionals ⟨hk.1, hk.2.le⟩ hw hv hb hL hR hRL hLR hA hB

end IGBlueprint.Lib.N15_5
