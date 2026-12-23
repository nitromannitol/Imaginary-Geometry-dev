import IGBlueprint.Lib.S2_N11_4Protected
import IGBlueprint.Lib.S2_N11_4Mono
import IGBlueprint.Lib.N11_3Wid

/-! # 11.4, crossing lift: the null sets of the crossing law of a departure

The law of the first crossing of a box, for a departure stroke, is absolutely continuous with
respect to the opening measure `F.base k`; the converse holds where the opening has an open route.
Both are read from 11.3 (`departures`). Only null sets are used, no constant. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Crl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected

/-- The law of the observed part of a chord up to the first hit of `w`. -/
def frontLaw (F : BoxData) (d : ChordData) (k : ℝ) : Measure Curve :=
  ((d.law k).restrict F.startEvent).map F.box.toW

/-- A stroke with a given departure and nothing after it. -/
def bareStroke (A : Comparison 1) : Stroke 1 where
  d := A.before.d
  dep := A
  cmp := fun _ => A
  far := fun _ _ => ⟨fun _ => ⟨A.before.d, id, fun _ => A.before.gate 0⟩, A.S, ∅⟩
  Dref := fun _ _ => A.before.d
  R := 0
  L₁ := 0
  L₂ := 0
  mrec := fun u _ => u
  rest := fun u _ => u
  keep := ∅
  E := fun _ => ∅
  finR := inferInstance
  fin₁ := inferInstance
  fin₂ := inferInstance

/-- For a positive tolerance the wider gates of 11.3 are those of the shared words. -/
theorem valid'_of {n : ℕ} {C : Comparison n} {N : ℕ} {B δ : ℝ} (hd : 0 < δ) (h : Comparison.validW C N B δ) :
    IGBlueprint.Lib.N11_1Wid.Comparison.valid' C N B δ := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, c, fun t => ?_, e⟩
  obtain ⟨p, q, g, rest⟩ := d t
  refine ⟨p, q, fun i => ?_, rest⟩
  obtain ⟨g1, g2, g3, g4, x, hx, g5⟩ := g i
  exact ⟨g1, g2, g3, g4, x, hx, (lt_min hd one_pos).trans_le hx.1, g5⟩

theorem departure'_of {F : BoxData} {A : Comparison 1} {r : Side → ℝ} {N : ℕ} {B δ H : ℝ} (hd : 0 < δ)
    (h : departureW F A r N B δ H) : N11_3Wid.departure' F A r N B δ H := by
  obtain ⟨a, b, c, d, e, f, E, g, rest⟩ := h
  exact ⟨valid'_of hd a, b, c, d, e, f, E, valid'_of hd g, rest⟩

theorem departuresW_of {F : BoxData} {k : ℝ} {r : Side → ℝ} {N : ℕ} {B δ H p M : ℝ} (hd : 0 < δ)
    (h : N11_3Wid.departures' F k r N B δ H p M) : departuresW F k r N B δ H p M := by
  obtain ⟨h0, E, g, ok, h1, h2⟩ := h
  refine ⟨h0, E, g, ok, fun A hA => h1 A (departure'_of hd hA), fun ε hε => ?_⟩
  obtain ⟨R, hR, h3⟩ := h2 ε hε
  exact ⟨R, hR, fun A D hA hD => h3 A D (departure'_of hd hA) (departure'_of hd hD)⟩

theorem bounds {k δ B H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H) {N : ℕ}
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) {F : BoxData} (hF : N11_4R.boxValid F N H)
    (hq : F.fixed.launch ∉ F.box.w) {A : Comparison 1} (hA : departureW F A r N B δ H) :
    ∃ p M : ℝ, 0 < p ∧
      (∀ f : Curve → ℝ≥0∞, Measurable f →
        ∫⁻ u, f (F.box.crossing u) ∂frontLaw F A.before.d k ≤
          ENNReal.ofReal (Real.exp M) * ∫⁻ s, f s ∂F.base k) ∧
      ∀ f : Curve → ℝ≥0∞, Measurable f → (∀ s, f s ≠ 0 → F.openRoute A r δ s) →
        ENNReal.ofReal (Real.exp (-M)) * (ENNReal.ofReal p * ∫⁻ s, f s ∂F.base k) ≤
          ∫⁻ u, f (F.box.crossing u) ∂frontLaw F A.before.d k := by
  obtain ⟨p, M, hp, -, -, hdep⟩ := N11_3Wid.n11_3_wide k δ B H hk hd hB hH N r hr F hF hq
  have := front_boundsW (bareStroke A) F k hF.1 (departuresW_of hd hdep) hA rfl
  exact ⟨p, M, hp, this.2⟩

/-- A crossing set which is null for the opening is null for every departure. -/
theorem upper_null {k δ B H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H) {N : ℕ}
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) {F : BoxData} (hF : N11_4R.boxValid F N H)
    (hq : F.fixed.launch ∉ F.box.w) {A : Comparison 1} (hA : departureW F A r N B δ H)
    {S : Set Curve} (hS : MeasurableSet S) (h0 : F.base k S = 0) :
    frontLaw F A.before.d k (F.box.crossing ⁻¹' S) = 0 := by
  obtain ⟨p, M, -, up, -⟩ := bounds hk hd hB hH hr hF hq hA
  have h := up (S.indicator 1) (measurable_one.indicator hS)
  have e : (fun u => S.indicator (1 : Curve → ℝ≥0∞) (F.box.crossing u)) =
      (F.box.crossing ⁻¹' S).indicator 1 := rfl
  rw [e, lintegral_indicator_one hS, h0, mul_zero,
    lintegral_indicator_one (hS.preimage (N11_3Fin.meas_crossing hF.1))] at h
  exact le_antisymm h bot_le

/-- A crossing set with open routes which is null for a departure is null for the opening. -/
theorem lower_null {k δ B H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H) {N : ℕ}
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) {F : BoxData} (hF : N11_4R.boxValid F N H)
    (hq : F.fixed.launch ∉ F.box.w) {A : Comparison 1} (hA : departureW F A r N B δ H)
    {S : Set Curve} (hS : MeasurableSet S) (hroute : ∀ c ∈ S, F.openRoute A r δ c)
    (h0 : frontLaw F A.before.d k (F.box.crossing ⁻¹' S) = 0) : F.base k S = 0 := by
  obtain ⟨p, M, hp, -, low⟩ := bounds hk hd hB hH hr hF hq hA
  have h := low (S.indicator 1) (measurable_one.indicator hS)
    fun s hs => hroute s (by by_contra hn; exact hs (indicator_of_notMem hn _))
  have e : (fun u => S.indicator (1 : Curve → ℝ≥0∞) (F.box.crossing u)) =
      (F.box.crossing ⁻¹' S).indicator 1 := rfl
  rw [e, lintegral_indicator_one hS,
    lintegral_indicator_one (hS.preimage (N11_3Fin.meas_crossing hF.1)), h0] at h
  have h1 := le_antisymm h bot_le
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (ENNReal.ofReal_eq_zero.1 h2) (not_le.2 (Real.exp_pos _))
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (ENNReal.ofReal_eq_zero.1 h3) (not_le.2 hp)
    · exact h3

/-- The opening measure is carried by the crossing family. -/
theorem base_compl {F : BoxData} {N : ℕ} {H : ℝ} (k : ℝ) (hF : N11_4R.boxValid F N H) :
    F.base k F.Kᶜ = 0 := by
  have hK : MeasurableSet F.K := hF.2.2.2.2.2.2.1.1
  have hw := N11_3Fin.w_closed hF.1
  have mseg : Measurable F.segment :=
    (N37_3.measurable_through hw).comp N11_3Fin.meas_rev
  unfold BoxData.base
  rw [Measure.map_apply mseg hK.compl, Measure.restrict_apply (hK.compl.preimage mseg)]
  have : F.segment ⁻¹' F.Kᶜ ∩ {c | F.rear c} = ∅ := by
    ext c
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]
    exact fun h1 h2 => h1 h2.2.2.1
  rw [this, measure_empty]

/-- The opening of a box read through a finer tube at the point is the same measure, and its front
law is smaller. -/
theorem frontLaw_narrow {F : BoxData} {X : Tube} {N : ℕ} {H : ℝ} (hF : N11_4R.boxValid F N H)
    (hX : Narrower F X N) (d : ChordData) (k : ℝ) :
    frontLaw (narrowBox F X) d k ≤ frontLaw F d k :=
  Measure.map_mono (Measure.restrict_mono (fun _ hc => front_narrow hX hc) le_rfl)
    (N11_3Fin.meas_toW hF.1)

/-- **The lift of null sets.** `A` is a departure whose finer tube `X` can be followed after every
crossing of the family, `A'` any departure through the same box. A crossing set which is null for
`A` is null for `A'`. -/
theorem crossing_null {k δ B H δ' B' H' : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (hd' : 0 < δ') (hB' : 0 < B') (hH' : 0 < H') {N N' : ℕ} {r r' : Side → ℝ} (hr : ∀ s, -2 < r s)
    (hr' : ∀ s, -2 < r' s) {F : BoxData} (hF : N11_4R.boxValid F N H) (hF' : N11_4R.boxValid F N' H')
    (hq : F.fixed.launch ∉ F.box.w) {X : Tube} (hX : Narrower F X N) {A A' : Comparison 1}
    (hA : departureW F A r N B δ H) (hA' : departureW F A' r' N' B' δ' H')
    (hroute : ∀ c ∈ F.K, (narrowBox F X).openRoute A r δ c) {S : Set Curve} (hS : MeasurableSet S)
    (h0 : frontLaw F A.before.d k (F.box.crossing ⁻¹' S) = 0) :
    frontLaw F A'.before.d k (F.box.crossing ⁻¹' S) = 0 := by
  have hK : MeasurableSet F.K := hF.2.2.2.2.2.2.1.1
  have h1 : (narrowBox F X).base k (S ∩ F.K) = 0 := by
    refine lower_null hk hd hB hH hr (valid_narrow hF hX) hq (departureW_narrow hX hA) (hS.inter hK)
      (fun c hc => hroute c hc.2) ?_
    refine le_antisymm (((frontLaw_narrow hF hX _ k) _).trans ?_) bot_le
    exact (measure_mono (preimage_mono inter_subset_left)).trans h0.le
  have h2 : F.base k S = 0 := by
    refine le_antisymm ((measure_mono (t := S ∩ F.K ∪ F.Kᶜ) fun c hc => ?_).trans
      ((measure_union_le _ _).trans ?_)) bot_le
    · by_cases h : c ∈ F.K
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr h
    · rw [show F.base k (S ∩ F.K) = 0 from h1, base_compl k hF, add_zero]
  exact upper_null hk hd' hB' hH' hr' hF' hq hA' hS h2

end IGBlueprint.R11w.Crl

#print axioms IGBlueprint.R11w.Crl.crossing_null
