import IGBlueprint.Lib.N33_2_KeptPreimage
import IGBlueprint.Lib.N33_2_RawLag

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 20: a kept raw test on a lagged winner is known to the lagged past. -/

namespace IGBlueprint.Lib.N33_2

theorem KeepLag {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (hk : ∀ j, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, e.cursor j x ≤ (t:ℝ≥0∞) →
      g (t,e.record t x) = e.record (e.cursor j x).toNNReal x) (d : ℝ≥0) (hd : 0 < d) (L : MeasurableSpace Ω)
    (hL : ∀ D : Set Ω, MeasurableSet[L] D ↔ MeasurableSet[mΩ] D ∧
      ∀ t : ℝ≥0, MeasurableSet[F (t+d)] (D ∩ {x | S x ≤ (t : ℝ≥0∞)})) (N j : ℕ) (hj : j < N) (K : Set ℂ) (hK : IsCompact K)
    (D : Set Ω) (hD : letI := mΩ; MeasurableSet[readSigma (P.restrict {x | e.cursor j x < e.T x}) (e.raw (e.cursor j))] D) :
    letI := mΩ; Known P L (D ∩ {x | (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧ e.cursor j x < S x + (d : ℝ≥0∞) ∧
        K ⊆ points (e.atTime (e.cursor j) x)}) := by
  letI : MeasurableSpace Ω := mΩ
  have hraw : AEMeasurable (e.raw (e.cursor j)) P := he.1.2.2.2.1 j
  have hDm : MeasurableSet D :=
    (MeasurableSpace.generateFrom_le (fun _ hA => hA.1) :
      readSigma (P.restrict {x | e.cursor j x < e.T x}) (e.raw (e.cursor j)) ≤ mΩ) _ hD
  -- an ambient version of the lagged winner event
  obtain ⟨B, ⟨B₀, hB₀, hBB⟩, hae⟩ := RawLag U P e he F hf S hs hl d hd N j hj K hK
  have hMae : ∀ᵐ x ∂P, x ∈ B ↔ x ∈ hraw.mk _ ⁻¹' B₀ := by
    refine hraw.ae_eq_mk.mono fun x hx => ?_
    rw [← hBB, mem_preimage, mem_preimage, hx]
  set W : Set Ω := {x | (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧ e.cursor j x < S x + (d : ℝ≥0∞) ∧
        K ⊆ points (e.atTime (e.cursor j) x)} with hW
  set M : Set Ω := D ∩ hraw.mk _ ⁻¹' B₀ with hM
  have hMm : MeasurableSet M := hDm.inter (hB₀.preimage hraw.measurable_mk)
  have hDW : ∀ᵐ x ∂P, x ∈ D ∩ W ↔ x ∈ M := by
    filter_upwards [hae, hMae] with x h1 h2
    exact and_congr Iff.rfl (h1.trans h2)
  refine ⟨M, (hL M).2 ⟨hMm, fun t => ?_⟩, hDW⟩
  refine (hf (t+d) _).2 ⟨hMm.inter (F.le _ _ (hs t)), fun u hu => ?_⟩
  -- read everything from the record at the fixed time `u`
  have htu : t < u := lt_of_le_of_lt (le_self_add) hu
  have hSt : Known P (observed (e.record u)) {x | S x ≤ (t : ℝ≥0∞)} :=
    ((hf t _).1 (hs t)).2 u htu
  have h1 := KeptPreimage U P e he F hf S hs hl hk j u D hD
  obtain ⟨g, hgm, hg⟩ := hk j
  obtain ⟨-, -, -, -, -, f, hfm, hfa⟩ := he.1
  let ι := {q : ℚ // Real.toNNReal q < u}
  have hG : ∀ q : ι, ∃ G : Set Y, MeasurableSet G ∧ ∀ᵐ x ∂P,
      S x ≤ (Real.toNNReal q.1 : ℝ≥0∞) ↔ e.record u x ∈ G := by
    intro q
    obtain ⟨B, ⟨G, hGm, hGB⟩, hae⟩ := ((hf _ _).1 (hs (Real.toNNReal q.1))).2 u q.2
    refine ⟨G, hGm, hae.mono fun x hx => ?_⟩
    rw [← hGB] at hx
    exact hx
  choose G hGm hGae using hG
  obtain ⟨Sh, hSh⟩ : ∃ Sh : Y → ℝ≥0∞, Sh = fun y =>
      ⨅ q : ι, if y ∈ G q then (Real.toNNReal q.1 : ℝ≥0∞) else ⊤ := ⟨_, rfl⟩
  have hShm : Measurable Sh := by
    rw [hSh]
    exact Measurable.iInf fun q => Measurable.ite (hGm q) measurable_const measurable_const
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Y → ℝ≥0∞, c = fun i y => (f (u,y)).2.2.2 i := ⟨_, rfl⟩
  have hfu : Measurable fun y : Y => f (u,y) := hfm.comp measurable_prodMk_left
  have hcm : ∀ i, Measurable (c i) := by
    intro i
    rw [hc]
    exact (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hfu)))
  obtain ⟨H, hH⟩ : ∃ H : Set Y, H = {y | Sh y < c j y} ∩
      (⋂ i : ℕ, ⋂ (_ : i < N), ({y | Sh y < c i y} ∩ {y | c i y < c j y})ᶜ) ∩
      (⋂ i : ℕ, ⋂ (_ : i < j), {y | c i y = c j y}ᶜ) ∩
      {y | c j y < Sh y + (d : ℝ≥0∞)} ∩
      (fun y => (f ((c j y).toNNReal, g (u,y))).2.1) ⁻¹' {V : Window | K ⊆ points V} := ⟨_, rfl⟩
  have hHm : MeasurableSet H := by
    rw [hH]
    refine (((((measurableSet_lt hShm (hcm j)).inter ?_).inter ?_).inter
      (measurableSet_lt (hcm j) (hShm.add measurable_const))).inter ?_)
    · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        ((measurableSet_lt hShm (hcm i)).inter (measurableSet_lt (hcm i) (hcm j))).compl
    · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (hcm i) (hcm j)).compl
    · exact (CompactWindow K hK).preimage (measurable_fst.comp (measurable_snd.comp
        (hfm.comp ((ENNReal.measurable_toNNReal.comp (hcm j)).prodMk
          (hgm.comp measurable_prodMk_left)))))
  have h2 : Known P (observed (e.record u)) (e.record u ⁻¹' H) :=
    ⟨_, ⟨H, hHm, rfl⟩, .of_forall fun _ => Iff.rfl⟩
  refine known_ae (known_inter (known_inter h1 h2) hSt) ?_
  filter_upwards [hDW, hfa, hg, ae_all_iff.2 hGae] with x hx hfx hgx hGx
  have key : S x ≤ (t : ℝ≥0∞) → e.cursor j x ≤ (u : ℝ≥0∞) → e.cursor j x < e.T x →
      (e.record u x ∈ H ↔ x ∈ W) := by
    intro hSx hcu hcT
    have hSu : S x < (u : ℝ≥0∞) := lt_of_le_of_lt hSx (ENNReal.coe_lt_coe.2 htu)
    have hShx : Sh (e.record u x) = S x := by
      rw [hSh]
      refine le_antisymm (le_of_not_gt fun h => ?_) (le_iInf fun q => ?_)
      · obtain ⟨q, -, h1', h2'⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min h hSu)
        have hqu : Real.toNNReal q < u :=
          ENNReal.coe_lt_coe.1 (lt_of_lt_of_le h2' (min_le_right _ _))
        have hmem : e.record u x ∈ G ⟨q, hqu⟩ := (hGx ⟨q, hqu⟩).1 h1'.le
        have := iInf_le (fun q : ι => if e.record u x ∈ G q
          then (Real.toNNReal q.1 : ℝ≥0∞) else ⊤) ⟨q, hqu⟩
        rw [if_pos hmem] at this
        exact absurd (lt_of_le_of_lt this (lt_of_lt_of_le h2' (min_le_left _ _))) (lt_irrefl _)
      · split_ifs with h
        · exact (hGx q).2 h
        · exact le_top
    have hcv : ∀ i, c i (e.record u x) =
        if e.cursor i x ≤ (u : ℝ≥0∞) then e.cursor i x else ⊤ := by
      intro i
      rw [hc]
      change (f (u, e.record u x)).2.2.2 i = _
      rw [hfx u]
      rfl
    have hcj : c j (e.record u x) = e.cursor j x := by rw [hcv, if_pos hcu]
    have hcfin : e.cursor j x < ⊤ := lt_of_le_of_lt hcu ENNReal.coe_lt_top
    have hW' : (f ((e.cursor j x).toNNReal, g (u, e.record u x))).2.1 =
        e.atTime (e.cursor j) x := by
      rw [hgx u hcu, hfx]
      rfl
    have hmin : ∀ i, (¬(S x < c i (e.record u x) ∧ c i (e.record u x) < e.cursor j x)) ↔
        (S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) := by
      intro i
      rw [hcv]
      split_ifs with h
      · rw [not_and, not_lt]
      · exact ⟨fun _ _ => hcu.trans (not_le.1 h).le,
          fun _ h' => absurd h'.2 (not_lt.2 le_top)⟩
    have htie : ∀ i, c i (e.record u x) = e.cursor j x ↔ e.cursor i x = e.cursor j x := by
      intro i
      rw [hcv]
      split_ifs with h
      · exact Iff.rfl
      · exact ⟨fun h' => absurd h' hcfin.ne', fun h' => absurd (h'.le.trans hcu) h⟩
    rw [hH, hW]
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq, mem_preimage, hShx, hW',
      hcj]
    constructor
    · rintro ⟨⟨⟨⟨a, b⟩, c'⟩, d'⟩, e'⟩
      exact ⟨⟨a, hcT, fun i hi => (hmin i).1 (b i hi), fun i hi => (not_congr (htie i)).1 (c' i hi)⟩,
        d', e'⟩
    · rintro ⟨⟨a, -, b, c'⟩, d', e'⟩
      exact ⟨⟨⟨⟨a, fun i hi => (hmin i).2 (b i hi)⟩, fun i hi => (not_congr (htie i)).2 (c' i hi)⟩,
        d'⟩, e'⟩
  constructor
  · rintro ⟨hxM, hSx⟩
    obtain ⟨hxD, hxW⟩ := hx.2 hxM
    have hxW' := hxW
    rw [hW] at hxW'
    obtain ⟨⟨-, hcT, -, -⟩, hlag, -⟩ := hxW'
    have hcu : e.cursor j x ≤ (u : ℝ≥0∞) := by
      refine hlag.le.trans (le_trans (add_le_add hSx le_rfl) ?_)
      rw [← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.2 hu.le
    exact ⟨⟨⟨hcu, hcT, hxD⟩, (key hSx hcu hcT).2 hxW⟩, hSx⟩
  · rintro ⟨⟨⟨hcu, hcT, hxD⟩, hxH⟩, hSx⟩
    exact ⟨hx.1 ⟨hxD, (key hSx hcu hcT).1 hxH⟩, hSx⟩

end IGBlueprint.Lib.N33_2
