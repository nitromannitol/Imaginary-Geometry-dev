import IGBlueprint.Lib.N63_3FinFam
import IGBlueprint.Lib.N63_3FinCnd
import IGBlueprint.Lib.N63_3FinLnd

/-!
# Node 63.3: the copies in a clean host

`cop_fam`: the copy `j` and its chart are a family of curves of the lens field. `cop_host`: in a clean host each copy follows the rays of the list with its side.
`str_host`: each copy is the path of a good stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N63_6Fin (Facts)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N63_1Fin (Cvd)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {K : ℝ} {u : ℂ} {s : Side}

theorem neg_ae {P : HField → Prop} (h : ∀ᵐ g ∂Word.bare.field K, P g) : ∀ᵐ G ∂(plainHeights K).law, P (-G) := by
  rw [show Word.bare.field K = _ from (N36_2Fin.Fie.law_neg K).symm] at h
  exact ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable h

theorem neg_aem {X : Type} [MeasurableSpace X] {f : HField → X} (h : AEMeasurable f (Word.bare.field K)) :
    AEMeasurable (fun G => f (-G)) (plainHeights K).law := by
  rw [show Word.bare.field K = _ from (N36_2Fin.Fie.law_neg K).symm] at h
  exact h.comp_measurable N7_1F.measurable_neg_fld

/-- Every landing is regular. -/
theorem lw_eq (R25 : R25.Repaired25_6) (hK : narrow K) (hu : u ∈ H) (s : Side) : Lw K u s = Word.bare.field K :=
  Measure.restrict_eq_self_of_ae_mem (reg_bare R25 hK hu (s.θ + π))

/-- **The copies are a family of curves of the lens field.** -/
theorem cop_fam (R25 : R25.Repaired25_6) (hK : narrow K) (hu : u ∈ H) (s : Side) (j : ℕ) :
    Fam K s.opp.θ (fun G => yrun (Au K u s (-G)) j) (fun G => exchange ∘ nmap (Au K u s (-G)) j) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨S, hS, -, -⟩ := N62_8Fin.rigidStep hk
  have hreg := reg_bare R25 hK hu (s.θ + π)
  have h0 : ∀ᵐ g ∂Word.bare.field K, let a := Au K u s g; Facts a ∧ ∀ j ≤ a.turns, ∃ X, Str (dual K) S (nwrd a j) (nlyr a j) (nrun a j) X := by
    filter_upwards [hreg, str_ae hK hu hS s] with g h1 h2 using h2 h1
  have hSl : ∀ᵐ g ∂Word.bare.field K, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam := h0.mono fun g h => h.1.slit
  have hSl' : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam := by rw [lw_eq R25 hK hu s]; exact hSl
  have hY := yrun_aem hK hu s hSl' j
  have hrec := (lw_meas hK hu s).1
  rw [lw_eq R25 hK hu s] at hY hrec
  have hYt : ∀ᵐ g ∂Word.bare.field K, (yrun (Au K u s g) j).trace ⊆ closure half := h0.mono fun g h => yrun_sub h.2
  have hC : ∀ᵐ g ∂Word.bare.field K, ContinuousOn (exchange ∘ nmap (Au K u s g) j) (closure half) :=
    hSl.mono fun g hS => N17_2Rev.continuous_exchange.comp_continuousOn (nmap_cont hS j)
  have hP : ∀ p ∈ closure half, AEMeasurable (fun g => (exchange ∘ nmap (Au K u s g) j) p) (Word.bare.field K) := fun p hp =>
    N17_2Rev.continuous_exchange.measurable.comp_aemeasurable (nmap_meas (h := centeredOut (dual K)) hrec hSl j hp)
  refine ⟨neg_aem hY, fun p r h1 h2 h3 => ?_, ?_, fun {ι} _ {q} {w} hq hw => ?_⟩
  · have h4 : AEMeasurable (fun g => (yrun (Au K u s g) j).part (p : ℝ) (r : ℝ)) (Word.bare.field K) := (meas_cut p r).comp_aemeasurable hY
    exact neg_aem (N42_1Fin.aemeasurable_mapCurve hC hP h4 (hYt.mono fun g hg => (N30_1Subparts.trace_part_subset h1.le h2.le h3.le).trans hg))
  · refine neg_ae (P := fun g => Nic (yrun (Au K u s g) j) (exchange ∘ nmap (Au K u s g) j)) ?_
    filter_upwards [hYt, hC, hSl] with g h1 h2 h3
    exact ⟨h1, h2, fun x hx => N3_2.mapsTo_exchange (nmap_maps h3 j hx)⟩
  · have h1 : ∀ᵐ g ∂Word.bare.field K, Cvd (yrun (Au K u s g) j) (exchange ∘ nmap (Au K u s g) j) (cds (dual K) s.opp.θ q w (-g)) := by
      filter_upwards [hreg, cop_cvd hK hu s hq hw] with g h2 h3
      unfold yrun
      split_ifs with hj
      · exact h3 h2 j hj
      · exact N63_1Fin.cvd_const
    refine (neg_ae h1).mono fun G hG => ?_
    rwa [neg_neg] at hG

/-- What is known at the landing of `u` on the side `s`, for the field `g`. -/
structure Lnd (K : ℝ) (u : ℂ) (S : Set Sample) (s : Side) (g : HField) : Prop where
  reg : (Au K u s g).regularHit
  facts : Facts (Au K u s g)
  str : ∀ j ≤ (Au K u s g).turns, ∃ X, Str (dual K) S (nwrd (Au K u s g) j) (nlyr (Au K u s g) j) (nrun (Au K u s g) j) X

theorem lnd_ae (R25 : R25.Repaired25_6) (hK : narrow K) (hu : u ∈ H) {S : Set Sample} (hS : Carrier (dual K) S) :
    ∀ᵐ g ∂Word.bare.field K, ∀ s, Lnd K u S s g := ae_all_iff.2 fun s => by
  filter_upwards [reg_bare R25 hK hu (s.θ + π), str_ae hK hu hS s] with g h1 h2
  exact ⟨h1, (h2 h1).1, (h2 h1).2⟩

/-- **The stage of each copy in a clean host.** -/
theorem str_host (R25 : R25.Repaired25_6) (I : Inp) (hu : u ∈ H) {S : ℝ → Set Sample} (hS : ∀ K, narrow K → Carrier (dual K) (S K)) :
    Every fun d => ∀ s, Lnd d.K u (S d.K) s d.g := by
  intro K z L R hK hR
  exact N63_1Fin.up_ae I.h343 I.h344 hK (lnd_ae R25 hK hu (hS K hK)) hR

/-- **The copies in a clean host follow the rays of the list.** -/
theorem cop_host (R25 : R25.Repaired25_6) (I : Inp) (hu : u ∈ H) :
    Every fun d => ∀ s, let a := arr d u s; ∀ j ≤ a.turns, Cvd (nrun a j) (d.outC ∘ nmap a j) fun i => d.b.arm i s := by
  intro K z L R hK hR
  filter_upwards [ae_all_iff.2 fun s : Side => ae_all_iff.2 fun j : ℕ => fam_host I hK (cop_fam R25 hK hu s j) hR] with h H i j hc s a n hn
  have h1 := H s n i j hc
  rw [neg_neg] at h1
  have e : yrun a n = nrun a n := ite_eq_left hn
  rw [← e]
  exact h1

end IGBlueprint.Lib.N63_3Fin
