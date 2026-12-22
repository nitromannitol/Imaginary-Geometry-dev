import IGBlueprint.Lib.N34_4TwoWalls
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N34_4RoomGap

/-! Every lens based on the two walls of a cell has a compact room and a chord chart. The room is
a Jordan cell between two contacts of the walls, and the contacts are cofinal at both ends. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- Cofinal contacts occur at arbitrarily small and large times of the second wall too. -/
lemma contacts_second {a c : Passage} (ha : a.line) (hc : c.line)
    (hcof : ∀ t : ℝ, (∃ u < t, a.pos u ∈ range c.pos) ∧ (∃ u > t, a.pos u ∈ range c.pos))
    (M : ℝ) : (∃ s < M, c.pos s ∈ range a.pos) ∧ (∃ s > M, c.pos s ∈ range a.pos) := by
  obtain ⟨-, hcc, -, hcb, hct⟩ := hc
  obtain ⟨-, -, -, hab, hat⟩ := ha
  have hre : Continuous (fun s => (c.pos s).re) := Complex.continuous_re.comp hcc
  constructor
  · have hbelow : BddBelow ((fun s => (c.pos s).re) '' Ici M) := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hct.eventually_ge_atTop 0)
      obtain ⟨B, hB⟩ := (isCompact_Icc.image hre : IsCompact
        ((fun s => (c.pos s).re) '' Icc M (max M N))).bddBelow
      refine ⟨min B 0, ?_⟩
      rintro y ⟨s, hs, rfl⟩
      by_cases h : s ≤ max M N
      · exact (min_le_left _ _).trans (hB ⟨s, ⟨hs, h⟩, rfl⟩)
      · exact (min_le_right _ _).trans (hN s ((le_max_right _ _).trans (not_le.1 h).le))
    obtain ⟨B, hB⟩ := hbelow
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hab.eventually_lt_atBot B)
    obtain ⟨u, hu, s, hs⟩ := (hcof T).1
    refine ⟨s, lt_of_not_ge fun h => ?_, ⟨u, hs.symm⟩⟩
    have h1 : B ≤ (c.pos s).re := hB ⟨s, h, rfl⟩
    have h2 : (a.pos u).re < B := hT u hu.le
    rw [hs] at h1
    exact not_lt.2 h1 h2
  · have habove : BddAbove ((fun s => (c.pos s).re) '' Iic M) := by
      obtain ⟨N, hN⟩ := eventually_atBot.1 (hcb.eventually_le_atBot 0)
      obtain ⟨B, hB⟩ := (isCompact_Icc.image hre : IsCompact
        ((fun s => (c.pos s).re) '' Icc (min M N) M)).bddAbove
      refine ⟨max B 0, ?_⟩
      rintro y ⟨s, hs, rfl⟩
      by_cases h : min M N ≤ s
      · exact (hB ⟨s, ⟨h, hs⟩, rfl⟩).trans (le_max_left _ _)
      · exact (hN s ((not_le.1 h).le.trans (min_le_right _ _))).trans (le_max_right _ _)
    obtain ⟨B, hB⟩ := habove
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hat.eventually_gt_atTop B)
    obtain ⟨u, hu, s, hs⟩ := (hcof T).2
    refine ⟨s, lt_of_not_ge fun h => ?_, ⟨u, hs.symm⟩⟩
    have h1 : (c.pos s).re ≤ B := hB ⟨s, h, rfl⟩
    have h2 : B < (a.pos u).re := hT u hu.le
    rw [hs] at h1
    exact not_lt.2 h1 h2

/-- A gap component between cofinally touching walls has compact closure. -/
lemma gap_comp_compact {a c : Passage} (hw : TwoWalls a c)
    (hcof : ∀ t : ℝ, (∃ u < t, a.pos u ∈ range c.pos) ∧ (∃ u > t, a.pos u ∈ range c.pos))
    {U : Set ℂ} (hU : IsComp (a.gapRegion c) U) : IsCompact (closure U) := by
  obtain ⟨u₁, u₂, v₁, v₂, e, rfl⟩ := exc_of_isComp2 hw hU
  have hcon := contacts_second hw.1 hw.2.1 hcof
  have touch : ∀ s : ℝ, c.pos s ∈ range a.pos →
      phi c.pos (logistic s) ∈ phi a.pos '' Icc 0 1 := by
    rintro s ⟨t, ht⟩
    refine ⟨logistic t, Ioo_subset_Icc_self (logistic_mem t), ?_⟩
    rw [phi_logistic, phi_logistic, ht]
  have hu1 : 0 < u₁ := by
    refine lt_of_le_of_ne e.u1.1 fun h0 => ?_
    have h2 : 0 < u₂ := h0 ▸ e.lt
    obtain ⟨M, hM⟩ : ∃ M, ∀ s < M, logistic s < u₂ := by
      by_cases h : u₂ < 1
      · refine ⟨logit u₂, fun s hs => ?_⟩
        have := strictMono_logistic hs
        rwa [logistic_logit ⟨h2, h⟩] at this
      · exact ⟨0, fun s _ => (logistic_mem s).2.trans_le (not_lt.1 h)⟩
    obtain ⟨s, hs, hmem⟩ := (hcon M).1
    exact e.miss (logistic s) ⟨h0 ▸ (logistic_mem s).1, hM s hs⟩ (touch s hmem)
  have hu2 : u₂ < 1 := by
    refine lt_of_le_of_ne e.u2.2 fun h1 => ?_
    have h2 : u₁ < 1 := h1 ▸ e.lt
    obtain ⟨s, hs, hmem⟩ := (hcon (logit u₁)).2
    have h3 := strictMono_logistic hs
    rw [logistic_logit ⟨hu1, h2⟩] at h3
    exact e.miss (logistic s) ⟨h3, h1.symm ▸ (logistic_mem s).2⟩ (touch s hmem)
  have hu1I : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu1, e.lt.trans hu2⟩
  have hu2I : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu1.trans e.lt, hu2⟩
  have hv1 : v₁ ∈ Ioo (0 : ℝ) 1 :=
    mem_Ioo_of_diamond a.pos e.v1 (e.e1 ▸ phi_diamond c.pos hu1I)
  have hv2 : v₂ ∈ Ioo (0 : ℝ) 1 :=
    mem_Ioo_of_diamond a.pos e.v2 (e.e2 ▸ phi_diamond c.pos hu2I)
  have hsub : closure (cell a c u₁ u₂ v₁ v₂) ⊆ diamond := by
    rw [cell_closure2 e hw]
    refine union_subset (cell_diamond e) ?_
    rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact phi_diamond a.pos ⟨hv1.1.trans_le hs.1, hs.2.trans_lt hv2.2⟩
    · exact phi_diamond c.pos ⟨hu1I.1.trans_le hs.1, hs.2.trans_lt hu2I.2⟩
  have hK : IsCompact (closure (cell a c u₁ u₂ v₁ v₂)) :=
    (cell_props2 e hw).2.2.1.isCompact_closure
  have hK' : IsCompact (diaInv '' closure (cell a c u₁ u₂ v₁ v₂)) :=
    hK.image_of_continuousOn (continuousOn_diaInv.mono hsub)
  refine hK'.of_isClosed_subset isClosed_closure (closure_minimal (fun w hw' => ?_) hK'.isClosed)
  exact ⟨dia w, subset_closure hw', diaInv_dia w⟩

theorem lens_facts (k : ℝ) (d : Walls) (e : Side) (z : ℂ) (hw : CellLines k d e)
    (hc : CofinalBanks k d e) (l : Lens) (hl : l.atWalls k d e) :
    IsCompact (closure (points l.dom)) ∧
      ChordChart (l.chartAt z) (onSphere (l.window z))
        (translate z (expPacked l.entry)) (translate z (expPacked l.exit)) := by
  have htw : TwoWalls (incidentPair k d e).1 (incidentPair k d e).2 := ⟨hw.1, hw.2.1, hw.2.2.1⟩
  obtain ⟨⟨hvalid, hcomp, -⟩, -⟩ := hl
  obtain ⟨hunif, hmaps, hcont, hbij, -⟩ := hvalid
  have hK : IsCompact (closure (points l.dom)) := gap_comp_compact htw hc hcomp
  refine ⟨hK, ⟨?_, ?_⟩, rfl, rfl⟩
  all_goals
    have hdom : points l.dom ⊆ (incidentPair k d e).1.gapRegion (incidentPair k d e).2 := by
      obtain ⟨p, -, hp⟩ := hcomp
      rw [hp]
      exact connectedComponentIn_subset _ _
    have hpacked : Continuous packed := by
      have h : packed = fun w => pt (dia w) := funext packed_eq
      rw [h]
      exact OnePoint.continuous_coe.comp continuous_dia
    have hroom : closure l.room ⊆ packed '' closure (points l.dom) :=
      closure_minimal (image_mono subset_closure) ((hK.image hpacked).isClosed)
    have hchart : ∀ x ∈ closure half, ∃ w ∈ closure (points l.dom), l.chart x = packed w := by
      intro x hx
      obtain ⟨w, hw', h⟩ := hroom (hbij.mapsTo hx)
      exact ⟨w, hw', h.symm⟩
    set L : Sph → ℂ := fun x => unpack (l.chart x) with hL
    have hform : ∀ x ∈ closure half, l.chartAt z x = pt (Complex.exp (L x) + z) := by
      intro x hx
      obtain ⟨w, -, h⟩ := hchart x hx
      have hLx : L x = w := by simp only [hL, h, unpack_packed]
      have h1 : packed w ≠ pt (-1) := by
        rw [packed_eq]
        intro h'
        exact neg_one_notMem_diamond (OnePoint.coe_injective h' ▸ dia_mem w)
      have h2 : packed w ≠ pt 1 := by
        rw [packed_eq]
        intro h'
        exact one_notMem_diamond (OnePoint.coe_injective h' ▸ dia_mem w)
      change translate z (expPacked (l.chart x)) = _
      rw [h, hLx]
      unfold expPacked
      rw [if_neg h1, if_neg h2, unpack_packed]
      rfl
    have hvc : ContinuousOn (fun x => value (l.chart x)) (closure half) := by
      intro x hx
      obtain ⟨w, -, h⟩ := hchart x hx
      have hv : ContinuousAt value (l.chart x) := by
        rw [h, packed_eq]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact hv.comp_continuousWithinAt (hcont x hx)
    have hLc : ContinuousOn L (closure half) := by
      have h1 : ContinuousOn (fun x => diaInv (value (l.chart x))) (closure half) := by
        refine continuousOn_diaInv.comp hvc fun x hx => ?_
        obtain ⟨w, -, h⟩ := hchart x hx
        change value (l.chart x) ∈ diamond
        rw [h, packed_eq]
        exact dia_mem w
      refine h1.congr fun x hx => ?_
      obtain ⟨w, -, h⟩ := hchart x hx
      change unpack (l.chart x) = diaInv (value (l.chart x))
      rw [h, unpack_packed, packed_eq]
      exact (diaInv_dia w).symm
    have hAc : ContinuousOn (l.chartAt z) (closure half) :=
      (OnePoint.continuous_coe.comp_continuousOn
        ((Complex.continuous_exp.comp_continuousOn hLc).add continuousOn_const)).congr hform
  · have hLdom : ∀ x ∈ half, L x ∈ points l.dom := by
      intro x hx
      obtain ⟨w, hw', h⟩ := hmaps hx
      have hLx : L x = w := by simp only [hL, ← h, unpack_packed]
      rw [hLx]
      exact hw'
    have hfo : IsOpenMap (fun u : ℂ => Complex.exp u + z) :=
      (Homeomorph.addRight z).isOpenMap.comp Complex.isOpenMap_exp
    have hV : onSphere (l.window z) = pt '' ((fun u => Complex.exp u + z) '' points l.dom) := by
      change pt '' interior ((fun x => x + z) '' (Complex.exp '' points l.dom)) = _
      rw [image_image,
      (show IsOpen ((fun x => Complex.exp x + z) '' points l.dom) from hfo _ l.dom.isOpen).interior_eq]
    have hbijA : BijOn (l.chartAt z) half (onSphere (l.window z)) := by
      rw [hV]
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
      · rw [hform x (subset_closure hx)]
        exact mem_image_of_mem _ (mem_image_of_mem _ (hLdom x hx))
      · rw [hform x (subset_closure hx), hform y (subset_closure hy)] at hxy
        have h1 : L x = L y := (gap_facts k d e hw).2 (hdom (hLdom x hx)) (hdom (hLdom y hy))
          (add_right_cancel (OnePoint.coe_injective hxy))
        obtain ⟨w, -, hx'⟩ := hchart x (subset_closure hx)
        obtain ⟨w', -, hy'⟩ := hchart y (subset_closure hy)
        have e1 : L x = w := by simp only [hL, hx', unpack_packed]
        have e2 : L y = w' := by simp only [hL, hy', unpack_packed]
        exact hbij.injOn (subset_closure hx) (subset_closure hy)
          (by rw [hx', hy', ← e1, ← e2, h1])
      · rintro p ⟨q, ⟨w, hw', rfl⟩, rfl⟩
        obtain ⟨x, hx, hxw⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from
          mem_image_of_mem _ hw')
        refine ⟨x, hx, ?_⟩
        have h1 : L x = w := OnePoint.coe_injective hxw
        rw [hform x (subset_closure hx), h1]
    have hreg : IsRegion (onSphere (l.window z)) := by
      refine ⟨?_, ?_⟩
      · change IsOpen (pt '' points (l.window z))
        exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (l.window z).isOpen
      · rw [← hbijA.image_eq]
        exact hunif.1.2.image _ (hAc.mono subset_closure)
    refine ⟨hunif.1, hreg, hbijA, hAc.mono subset_closure, fun u hu hne => ?_⟩
    have h1 : DifferentiableAt ℂ (fun y => L (pt y)) u := by
      refine hunif.2.2.2.2 u hu ?_
      change pt (L (pt u)) ≠ pole
      exact OnePoint.coe_ne_infty _
    have hev : ∀ᶠ y in 𝓝 u, localCoord (l.chartAt z) y = Complex.exp (L (pt y)) + z := by
      have hopen : IsOpen (pt ⁻¹' half) := hunif.1.1.preimage OnePoint.continuous_coe
      filter_upwards [hopen.mem_nhds hu] with y hy
      change value (l.chartAt z (pt y)) = _
      rw [hform (pt y) (subset_closure hy)]
      rfl
    exact (h1.cexp.add_const z).congr_of_eventuallyEq hev
  · exact hAc

end IGBlueprint.Lib.N34_4
