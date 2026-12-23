import IGBlueprint.Lib.S2_N11_4MiddleTest
import IGBlueprint.Lib.N7_4TwoSideUp
import IGBlueprint.Lib.N7_3Base

/-!
# The middle comparison of 11.4 from a design of its alternative chord

The design is the geometry: the alternative chord as a function of the record, the chart and the
three gates, the stop, the test `keep`, the conversion `into` of the stopped arc into the gates'
coordinates and `out` back.  From it `MiddleStmt` follows: the reference law is a kernel in the
record, and the reading of a whole chord is the stopped arc (`midRead`), converted.
-/

noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib

/-- The comparison of a record `z` with the chord `d` of the path, whose own core and gates are
`core₀` and `gate₀`: the two charts agree only on the common region, in different coordinates. -/
def midCmp (alt : (ℝ × ℝ) × Key → ChordData) (core : (ℝ × ℝ) × Key → SphereMap)
    (gate : (ℝ × ℝ) × Key → Fin 3 → Gate) (S : (ℝ × ℝ) × Key → PrefixStop)
    (keep : (ℝ × ℝ) × Key → Set Curve) (z : (ℝ × ℝ) × Key) (d : ChordData)
    (core₀ : SphereMap) (gate₀ : Fin 3 → Gate) : Comparison 3 :=
  ⟨fun t => bif t then ⟨alt z, core z, gate z⟩ else ⟨d, core₀, gate₀⟩, S z, keep z⟩

/-- The chords kept: the stopped arc passes the test of the statement and the one of the design. -/
def midKept (J₀ J₁ : Junction) (κ : Shape) (E : Set (((ℝ × ℝ) × Key) × Curve)) :
    Set (((ℝ × ℝ) × Key) × Curve) :=
  midTest J₀ J₁ κ ∩ (fun p => (p.1, midRead J₁ κ p)) ⁻¹' E

/-- **The design of the middle comparison.** -/
def MiddleDesign : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → ∀ κ, J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      ∃ (N : ℕ) (B δ : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (alt : (ℝ × ℝ) × Key → ChordData) (core : (ℝ × ℝ) × Key → SphereMap)
          (gate : (ℝ × ℝ) × Key → Fin 3 → Gate) (S : (ℝ × ℝ) × Key → PrefixStop)
          (keep : (ℝ × ℝ) × Key → Set Curve) (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph)
          (core₀ : MidChord → SphereMap) (gate₀ : MidChord → Fin 3 → Gate)
          (into out g : ((ℝ × ℝ) × Key) × Curve → Curve)
          (E T : Set (((ℝ × ℝ) × Key) × Curve)),
          Measurable alt ∧ Measurable into ∧ Measurable out ∧ Measurable g ∧
          MeasurableSet E ∧ MeasurableSet T ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            let z := x.record J₀ κ
            let C := midCmp alt core gate S keep z x.d (core₀ x) (gate₀ x)
            (∀ c, g (z, c) = (C.A true).read C.S c ∧
              ((z, c) ∈ T ↔ (C.A true).confined C.S c ∧ (C.A true).read C.S c ∈ C.keep)) ∧
            Comparison.validW C N B δ ∧
            (∀ i, EqOn (C.before.place i) (place (x.key J₀ J₁ κ) i) withRails) ∧
            (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ E ∧ ∀ t,
              let P := C.A t
              let c := m.map (InverseOn P.d.f (closure half))
              P.confined C.S c ∧ P.read C.S c ∈ C.keep ∧ P.physical (P.read C.S c) = m) ∧
            (∀ a, (z, a) ∈ E → out (z, into (z, a)) = a) ∧
            Measurable ((C.A false).read C.S) ∧
            MeasurableSet {c | (C.A false).confined C.S c} ∧
            ∀ k, ordinary k → ∀ᵐ c ∂chordal k x.d.w,
              ((C.A false).confined C.S c ∧ (C.A false).read C.S c ∈ C.keep ↔
                (z, c.map x.d.f) ∈ midKept J₀ J₁ κ E) ∧
              ((C.A false).confined C.S c → (C.A false).read C.S c ∈ C.keep →
                (C.A false).read C.S c = into (z, midRead J₁ κ (z, c.map x.d.f)))) ∧
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
              (alt (x.record J₀ κ)).agrees (alt (y.record J₀ κ)) Z

theorem middleStmt_of_design (h : MiddleDesign) : MiddleStmt := by
  intro J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, δ, hB, hδ, alt, core, gate, S, keep, place, core₀, gate₀, into, out, g, E, T,
    halt, hinto, hout, hgm, hEm, hTm, hx, hloc⟩ := h J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have hJ₀ := hE.ok₀
  have hJ₁ := hE.ok₁
  have hF := (box_valid hJ₁ hκ₁).1
  refine ⟨N, B, δ, hB, hδ, fun x => midCmp alt core gate S keep (x.record J₀ κ) x.d (core₀ x) (gate₀ x), alt, place,
    halt, fun k hk => ?_, fun x ok => ?_, fun x y hx' hy' hk Z hZ => hloc x y hx' hy' hk Z hZ⟩
  · have hs := N7_3Base.sampler_sampleStage
    have hw : Measurable fun z => (alt z).w :=
      ((comap_measurable fun d : ChordData => (d.w, d.f)).comp halt).fst
    let K : Kernel ((ℝ × ℝ) × Key) Curve :=
      ⟨fun z => N7_4.chordalCode k hk.1 (alt z).w,
        (N7_4.measurable_chordalCode hk.1 hs).comp hw⟩
    have : IsMarkovKernel K := ⟨fun z => N7_4.isProbabilityMeasure_chordalCode hk.1 hs (alt z).w⟩
    have hrd : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => (p.1, midRead J₁ κ p) :=
      measurable_fst.prodMk (measurable_midRead J₁ κ hF)
    refine ⟨((Kernel.id ×ₖ K).restrict hTm).map g, fun p => into (p.1, midRead J₁ κ p), out,
      midKept J₀ J₁ κ E, inferInstance, hinto.comp hrd, hout,
      (measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁).inter (hrd hEm), fun x ok => ?_⟩
    intro z
    obtain ⟨hgT, hv, hplace, harc, hback, hRm, hcm, hae⟩ := hx x ok
    set C := midCmp alt core gate S keep z x.d (core₀ x) (gate₀ x) with hC
    have hgz : Measurable fun c => g (z, c) := hgm.comp measurable_prodMk_left
    have hBm : MeasurableSet {c | (z, c) ∈ T} := measurable_prodMk_left hTm
    have hready : (C.A true).d.w.ready := (hv.2.2.2.1 true).1.1
    have hkm : MeasurableSet C.keep := hv.2.1
    have law : C.law k true =
        ((chordal k (C.A true).d.w).restrict {c | (z, c) ∈ T}).map (fun c => g (z, c)) := by
      have e1 : (C.A true).read C.S = fun c => g (z, c) := funext fun c => (hgT c).1.symm
      have e2 : (fun c => g (z, c)) ⁻¹' C.keep ∩ {c | (C.A true).confined C.S c} =
          {c | (z, c) ∈ T} := by
        ext c
        show g (z, c) ∈ C.keep ∧ (C.A true).confined C.S c ↔ (z, c) ∈ T
        rw [(hgT c).1, (hgT c).2, and_comm]
      unfold Comparison.law Partition.records
      rw [e1, Measure.restrict_map hgz hkm, Measure.restrict_restrict (hgz hkm), e2]
    set R := (C.A false).read C.S with hR
    set B₀' : Set Curve := R ⁻¹' C.keep ∩ {c | (C.A false).confined C.S c} with hB₀
    have hB₀m : MeasurableSet B₀' := (hRm hkm).inter hcm
    have law₀ : C.law k false = ((chordal k x.d.w).restrict B₀').map R := by
      unfold Comparison.law Partition.records
      rw [Measure.restrict_map hRm hkm, Measure.restrict_restrict (hRm hkm)]
      rfl
    refine ⟨?_, ?_, fun m hm => ?_, fun m hm => ?_, ?_, fun m c hm hpre => ?_⟩
    · rw [law, Kernel.map_apply _ hgm, Kernel.restrict_apply, Kernel.prod_apply,
        Kernel.id_apply, Measure.dirac_prod, Measure.restrict_map measurable_prodMk_left hTm,
        Measure.map_map hgm measurable_prodMk_left]
      have e3 : K z = chordal k (C.A true).d.w :=
        N7_4.chordalCode_eq hk hs hready
      rw [e3]
      rfl
    · have hcont : ContinuousOn x.d.f (closure half) := ok.good.2.1.2
      have htr : ∀ᵐ c ∂chordal k x.d.w, c.trace ⊆ closure half :=
        (N7_4Fin.ae_start hk.1 ok.good.1.1).mono fun c hc => hc.1
      have hφ := N17_2Chart.aemeasurable_map N6_4Fin.cpt_half hcont htr
      have hψ : Measurable fun m => into (z, midRead J₁ κ (z, m)) :=
        (hinto.comp hrd).comp measurable_prodMk_left
      have hAm : MeasurableSet {m | (z, m) ∈ midKept J₀ J₁ κ E} :=
        measurable_prodMk_left ((measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁).inter (hrd hEm))
      have hlaw : x.d.law k = (chordal k x.d.w).map (hφ.mk _) :=
        Measure.map_congr hφ.ae_eq_mk
      have hset : B₀' =ᵐ[chordal k x.d.w]
          (hφ.mk _ ⁻¹' {m | (z, m) ∈ midKept J₀ J₁ κ E} : Set Curve) := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hae k hk, hφ.ae_eq_mk] with c hc he
        show R c ∈ C.keep ∧ (C.A false).confined C.S c ↔ (z, hφ.mk _ c) ∈ midKept J₀ J₁ κ E
        rw [← he, and_comm]
        exact hc.1
      rw [law₀, hlaw, Measure.restrict_map hφ.measurable_mk hAm,
        Measure.map_map hψ hφ.measurable_mk, ← Measure.restrict_congr_set hset]
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hB₀m, ae_restrict_of_ae (hae k hk),
        ae_restrict_of_ae hφ.ae_eq_mk] with c hc h1 h2
      show R c = into (z, midRead J₁ κ (z, hφ.mk _ c))
      rw [← h2]
      exact h1.2 hc.2 hc.1
    · have h1 : midRead J₁ κ (z, m) = m := midRead_arc hF hm
      have h2 : (z, m) ∈ E := (harc m hm).1
      refine ⟨⟨midTest_of_arc hF ok.region hm, ?_⟩, ?_⟩
      · show (z, midRead J₁ κ (z, m)) ∈ E
        rw [h1]
        exact h2
      · show out (z, into (z, midRead J₁ κ (z, m))) = m
        rw [h1]
        exact hback m h2
    · show (out (z, into (z, midRead J₁ κ (z, m)))).Prefix m
      rw [hback _ hm.2]
      exact midRead_initial J₁ κ z m
    · filter_upwards [midRead_ae_arc hJ₀ hJ₁ hκ₀ hκ₁ hk ok.good ok.goal ok.region ok.off_flanks]
        with m h1 hm
      show x.Arc J₀ J₁ κ (out (z, into (z, midRead J₁ κ (z, m))))
      rw [hback _ hm.2]
      exact h1 hm.1
    · have h1 : midRead J₁ κ (z, c) = m := midRead_of_prefix hF hm hpre
      have h2 : midRead J₁ κ (z, m) = m := midRead_arc hF hm
      have h3 : midGood J₀ J₁ κ z (midRead J₁ κ (z, m)) := midTest_of_arc hF ok.region hm
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show midGood J₀ J₁ κ z (midRead J₁ κ (z, c))
        rw [h1, ← h2]
        exact h3
      · show (z, midRead J₁ κ (z, c)) ∈ E
        rw [h1]
        exact (harc m hm).1
      · show into (z, midRead J₁ κ (z, c)) = into (z, midRead J₁ κ (z, m))
        rw [h1, h2]
  · obtain ⟨-, hv, hplace, harc, -, -, -, -⟩ := hx x ok
    exact ⟨hv, rfl, rfl, hplace, fun m hm t => (harc m hm).2 t⟩

end IGBlueprint.Lib.N11_4
