import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6PrefixStop

/-! Node 6.4, interior tips. The countable family of capped fresh-cut stopping
times of any countable family of valid prefix stops supports all countably many
past-readable receiving charts on the original coupled law. At each fresh cut
we keep the actual generating restarted stage and the measurable history that
determines the receiving geometry. This mirrors `N4_6BoundaryFamily` with the
landing-end stops replaced by `aliveHitN`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6ReceivingLaw
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active IGBlueprint.Lib.N4_6LandingStop
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6PrefixStop
open Sec2.Assembly Exist.Param12
open QuantumZipper (Hbar)

/-- **The exact receiving graph at every fresh cut**, with its actual
restarted stage and stopped chart. -/
theorem ae_interior_receiving_family {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {κ : Type} [Countable κ] (S : κ → PrefixStop) (hS : ∀ j, (S j).Valid) {ι : Type} [Countable ι]
    (N : ι → Nest) (hN : ∀ i, (N i).valid) (A : ι → Launch)
    (G : ∀ i, Fld (N i).middle.inside → Curve) (hGm : ∀ i, Measurable (G i))
    (hG : ∀ i (L : Launch), L.valid (N i) → (A i).matchesOn (N i) k L →
      ∀ᵐ z ∂paired k L.word, G i (L.localField (N i) k z.2) = L.segment (N i) z.1)
    (F : ι → DrivingHist w.left.length w.right.length → ℂ → ℂ)
    (arg : ι → DrivingHist w.left.length w.right.length → ℂ → ℝ)
    (hF : ∀ i, Measurable fun p : DrivingHist w.left.length w.right.length × ℂ => F i p.1 p.2)
    (harg : ∀ i, Measurable fun p : DrivingHist w.left.length w.right.length × ℂ => arg i p.1 p.2) :
    ∀ᵐ p ∂coupled k w, ∀ (j : κ) (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < p.1.life →
      p.1.path ∈ (S j).hits → p.1.segment t = (S j).cut p.1.path →
      ∃ K : DrivingHist w.left.length w.right.length, ∃ b : Stage,
        histPrefix K = p.1.segment t ∧ histChart K = N37_3.lchart p.1.toDrive.realDriver t ∧
        b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = p.1.life-t ∧
        (∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = p.1.W (t+u)-p.1.W t) ∧
        b.path = p.1.liftedFuture t ∧
        ∀ i (L : Launch), L.word = p.1.reword w t → L.valid (N i) → (A i).matchesOn (N i) k L →
          EqOn (F i K) (localCoord L.embed) (points (N i).middle.inside) →
          EqOn (arg i K) L.arg (points (N i).middle.inside) →
          (∀ z ∈ closure (onSphere (N i).outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F i K u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
          G i (L.localField (N i) k (p.1.active k p.2 t)) = L.segment (N i) b.path := by
  obtain ⟨ν,hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let Q := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T (i : κ × ℕ) (ω : Ω) := aliveHitN (S i.1) (i.2 : ℝ≥0) (Q ω)
  have hs (i : κ × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) :=
    isStoppingTime_aliveHitN hk hC hX (hS i.1) _
  choose K hKm R hR using fun i => restart_identified_with_history hk hw hC hX (T i) (hs i)
  let m (j : (κ × ℕ) × ι) := (hs j.1).measurableSpace
  have hGraph := ae_receiving_code_agreement (m := m) hk
    (fun j => R j.1) (fun j => K j.1) (fun j => hKm j.1)
    (fun j => N j.2) (fun j => hN j.2) (fun j => A j.2) (fun j => G j.2)
    (fun j => hGm j.2) (fun j => hG j.2) (fun j => F j.2) (fun j => arg j.2)
    (fun j => hF j.2) (fun j => harg j.2)
  have hA (ω : Ω) : Q ω = (canonPair w (ω.1.down,ω.2)).1 := by
    unfold Q canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk hw hC
  have hGood := ae_good_stageOfC hk hC
  have hlift : ∀ᵐ ω ∂P, ∀ (i₀ : κ) (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < (Q ω).life →
      (Q ω).path ∈ (S i₀).hits → (Q ω).segment t = (S i₀).cut (Q ω).path →
      ∃ K₀ : DrivingHist w.left.length w.right.length, ∃ b : Stage,
        histPrefix K₀ = (Q ω).segment t ∧ histChart K₀ = N37_3.lchart (Q ω).toDrive.realDriver t ∧
        b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = (Q ω).life-t ∧
        (∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = (Q ω).W (t+u)-(Q ω).W t) ∧
        b.path = (Q ω).liftedFuture t ∧
        ∀ i (L : Launch), L.word = (Q ω).reword w t → L.valid (N i) → (A i).matchesOn (N i) k L →
          EqOn (F i K₀) (localCoord L.embed) (points (N i).middle.inside) →
          EqOn (arg i K₀) L.arg (points (N i).middle.inside) →
          (∀ z ∈ closure (onSphere (N i).outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F i K₀ u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
          G i (L.localField (N i) k ((Q ω).active k (h ω) t)) = L.segment (N i) b.path := by
    filter_upwards [ae_all_iff.2 hR,hGraph,hGen,hGood,hC.1.2.2.2.2] with ω hRω hGω hg hgood hp i₀ t ht0 htalive hhit hcut
    have hgen := generated_of_mem hg
    let n := ⌈(t : ℝ)⌉₊
    have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    let j : κ × ℕ := (i₀,n)
    have hj : T j ω = t := aliveHitN_eq_of_cut (hS i₀) hgen hg.1.1.1 hg.1.2.1 htalive hhit hcut htn
    have htζ : (t : ℝ≥0∞) < ζ ω := htalive
    have hTe : T j ω = t := hj
    obtain ⟨hK,hb,hbW,hb0,hbl,hshift,hRF,hRu,hRY⟩ :=
      hRω j (hTe.symm ▸ ht0) (hTe.symm ▸ htζ)
    let b := pvStage w W VL VR ζ (T j) ω
    rw [hTe] at hbl hshift hRu hRY
    have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω) := hp
    have hprefix := histPrefix_eq (T := T j) hgen hp' hgood (hTe.symm ▸ ht0) (hTe.symm ▸ htζ)
    have hchart := histChart_eq_stage (T := T j) hp' hgood (hTe.symm ▸ htζ)
    rw [← hK,hTe] at hprefix hchart
    have hpath := (N4_6Lifted.liftedFuture_eq hgen hb hg.1.1.1 hbW hg.1.2.1 hb0 ht0 htalive hbl hshift).symm
    refine ⟨K j ω,b,hprefix,hchart,hb,hbW,hb0,hbl,hshift,hpath,?_⟩
    intro i L hword hvalid hmatch hF' ha' hlim
    have h := hGω (j,i) L hRF (hword.trans hRu.symm) hvalid hmatch hF' ha' hlim
    change G i (L.localField (N i) k ((R j).Y ω).2) = L.segment (N i) ((R j).Y ω).1 at h
    rw [hRY,← hpath] at h
    exact h
  refine ae_coupled_of_canon hk hw hπ ?_
  have hLift := hlift
  -- Change the lifted property into the corresponding canonical-pair event.
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ,Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

end IGBlueprint.Lib.N6_4
