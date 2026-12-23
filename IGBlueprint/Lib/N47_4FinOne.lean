import IGBlueprint.Lib.N47_4FinPrt
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N47_4FinLawAsm

/-!
# Node 47.4: the comparison of launches of node 4.1 for a cell and a nearby cell

`exists_gr`: a measurable map which reads the start of the graph from the field near the start. `Near.read`: the same map reads the start of the graph of the nearby
cell, seen in the first chart, from the field of the first cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (semiNest cdisk)
open IGBlueprint.Lib.N47_2FinLaw (meas_joint)

variable {K : ℝ} {w : Word} {u : ℂ} {y : BankPair} {t : Sph} {R Q : RoundCell} {T' : Chamber} {r m : ℝ}

/-- The geometry of a graph. -/
structure Gph (J : Curve) : Prop where
  start : J.start = pt 0
  half : J.trace ⊆ closure half
  one : J.run 1 = pole
  once : ∀ t ∈ Icc (0 : ℝ) 1, J.run t = pole → t = 1

theorem gph_ae (hK : 0 < K) {v : Word} (hv : v.legal) {ν : Measure HField} {h : HField → HField} (hh : HasLawOn ν h (v.field K)) :
    ∀ᵐ g ∂ν, Gph (jointGraph ((K, v), h g)) := by
  have h1 : ∀ᵐ x ∂paired K v, Gph x.1 := by
    have h2 : ∀ᵐ c ∂chordal K v, N36_2Fin.Ends c pole := N36_2Fin.chord_end hK hv
    rw [← N6_3.paired_fst hK hv.1] at h2
    filter_upwards [N37_3.ae_paired_geom hK hv.1, ae_of_ae_map measurable_fst.aemeasurable h2] with x a b
    exact ⟨a.1, a.2, b.1, b.2⟩
  rw [← map_joint hK hv] at h1
  have h3 := ae_of_ae_map ((meas_joint (K := K) v).prodMk measurable_id).aemeasurable h1
  rw [← hh.2] at h3
  exact ae_of_ae_map hh.1 h3

/-- The arc of the comparison. -/
def arcS (ρ : ℝ) : Set Sph := (semiNest ρ).inner.edge.trace

theorem exists_gr (hK : 0 < K) {v : Word} (hv : v.legal) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ G : Fld (semiNest ρ).middle.inside → Curve, Measurable G ∧ (N37_3.idLaunch v).agreement (semiNest ρ) K G := by
  have hN := N6_3Nest.semiNest_valid hρ
  have hA := N37_3.idLaunch_valid hN (N5_2.ready_of_legal hv)
  obtain ⟨-, G, h1, h2, -⟩ := (N4_1Final.n4_1 K hK).1 _ _ _ hN hA hA (N37_3.idLaunch_matches (semiNest ρ) K v)
  exact ⟨G, h1, h2⟩

/-- The reading under any law of the field. -/
theorem agree_ae (hK : 0 < K) {N : Nest} {A : Launch} (hv : A.word.legal) {G : Fld N.middle.inside → Curve} (hG : A.agreement N K G) {ν : Measure HField}
    {h : HField → HField} (hh : HasLawOn ν h (A.word.field K)) :
    ∀ᵐ g ∂ν, G (A.localField N K (h g)) = A.segment N (jointGraph ((K, A.word), h g)) := by
  have h1 := hG.1
  rw [← map_joint hK hv] at h1
  have h3 := ae_of_ae_map ((meas_joint (K := K) A.word).prodMk measurable_id).aemeasurable h1
  rw [← hh.2] at h3
  exact ae_of_ae_map hh.1 h3

variable (N : Near K w u y t R T' Q r m)
include N

/-- **The nearby cell**: the start of its graph is read by the same map from the field of the first cell. -/
theorem Near.read (hK : 0 < K) (hR : Crt R u) (hQ : Crt Q u) (hRu : Uni (localCoord (R.chart u))) (hQu : Uni (localCoord (Q.chart u)))
    (hi : R.inherits K w u) (hi' : Q.inherits K w u) {ρ : ℝ} (hρ : 0 < ρ) (h3 : 3 * ρ < m⁻¹) {G : Fld (semiNest ρ).middle.inside → Curve} (hGm : Measurable G)
    (hG : (N37_3.idLaunch (R.b.innerWord K)).agreement (semiNest ρ) K G) {ν : Measure HField} (hh : HasLawOn ν (Q.field K u) ((Q.b.innerWord K).field K)) :
    ∀ᵐ g ∂ν, Gph (jointGraph ((K, Q.b.innerWord K), Q.field K u g)) ∧
      G ((N37_3.idLaunch (R.b.innerWord K)).localField (semiNest ρ) K (R.field K u g)) = (mate K R Q).segment (semiNest ρ) (jointGraph ((K, Q.b.innerWord K), Q.field K u g)) := by
  have hN := N6_3Nest.semiNest_valid hρ
  have hA := N37_3.idLaunch_valid hN (N5_2.ready_of_legal hi.2.1)
  have hB : (mate K R Q).valid (semiNest ρ) := N.launch hR hQ (N5_2.ready_of_legal hi'.2.1) hρ h3
  have hE := ((N4_1Final.n4_1 K hK).1 _ _ _ hN hA hB (N.matches hK hR hQ hi hi' hρ h3)).1
  have hBG := N4_1.agreement_transfer hGm hE (N4_1.experiment_aemeasurable hN hA hK) (N4_1.experiment_aemeasurable hN hB hK) hG
  have hl : (mate K R Q).word.legal := hi'.2.1
  filter_upwards [gph_ae hK hi'.2.1 hh, agree_ae hK hl hBG hh] with g h1 h2
  refine ⟨h1, ?_⟩
  rw [N.loc_eq hK hR hQ hRu hQu hρ h3]
  exact h2

end IGBlueprint.Lib.N47_4Fin
