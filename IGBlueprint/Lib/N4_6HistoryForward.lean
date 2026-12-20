import IGBlueprint.Lib.N4_6HistoryInverse
import IGBlueprint.Lib.N4_6ChartInverse

/-! The forward Loewner chart and its continuous derivative lift can also
be read jointly from the same stopped history. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6HistoryForward

open IGBlueprint InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6HistoryInverse IGBlueprint.Lib.N4_6ChartInverse
open InteractingSLE.Theorem14.WalkInf

/-- Invert the Borel family of stopped inverse charts to obtain Borel
forward evaluation and the actual observed open-domain membership. -/
theorem exists_history_forward (nL nR : ℕ) :
    ∃ F : DrivingHist nL nR → ℂ → ℂ,
      Measurable (fun p : DrivingHist nL nR × ℂ => F p.1 p.2) ∧
      (∀ y z, z ∈ (histChart y).dom → F y z = (histChart y).1 z) ∧
      MeasurableSet {p : DrivingHist nL nR × ℂ | p.2 ∈ (histChart p.1).dom} := by
  let Ω := DrivingHist nL nR
  letI : StandardBorelSpace (WithTop ℝ≥0) := inferInstanceAs (StandardBorelSpace ℝ≥0∞)
  letI : StandardBorelSpace Ω := by dsimp [Ω,DrivingHist]; infer_instance
  have hd : MeasurableSet {p : Ω × ℂ | p.2 ∈ QuantumZipper.H} :=
    measurable_snd QuantumZipper.isOpen_H.measurableSet
  have hi (y : Ω) : InjOn (histInv y) QuantumZipper.H := by
    intro z hz w hw he
    exact (isConformal_histChart y).injOn hz hw (by simpa [histInv,hz,hw] using he)
  obtain ⟨F,hFm,hFi⟩ := exists_measurable_chart_inverse
    (U := fun _ : Ω => QuantumZipper.H) hd measurable_histInv hi
  have hF (y : Ω) (z : ℂ) (hz : z ∈ (histChart y).dom) : F y z = (histChart y).1 z := by
    have hc := isConformal_histChart y
    have h := hFi y ((histChart y).1 z) (hc.fwd_mem hz)
    rw [histInv,if_pos (hc.fwd_mem hz),hc.inv_fwd hz] at h
    exact h
  refine ⟨F,hFm,hF,?_⟩
  have he : {p : Ω × ℂ | p.2 ∈ (histChart p.1).dom} =
      {p | F p.1 p.2 ∈ QuantumZipper.H} ∩ {p | histInv p.1 (F p.1 p.2) = p.2} := by
    ext p
    constructor
    · intro hp
      have hc := isConformal_histChart p.1
      have hval := hF p.1 p.2 hp
      refine ⟨?_,?_⟩
      · change F p.1 p.2 ∈ QuantumZipper.H
        rw [hval]
        exact hc.fwd_mem hp
      · change histInv p.1 (F p.1 p.2) = p.2
        rw [histInv,hval,if_pos (hc.fwd_mem hp),hc.inv_fwd hp]
    · rintro ⟨hp,he⟩
      change F p.1 p.2 ∈ QuantumZipper.H at hp
      change histInv p.1 (F p.1 p.2) = p.2 at he
      rw [histInv,if_pos hp] at he
      change p.2 ∈ (histChart p.1).dom
      rw [← he]
      exact (isConformal_histChart p.1).inv_mem_dom hp
  rw [he]
  exact (hFm QuantumZipper.isOpen_H.measurableSet).inter
    (measurableSet_eq_fun (measurable_histInv.comp (measurable_fst.prodMk hFm)) measurable_snd)

/-- The history lift has a Borel total version on its actual open domain.
Joint domain observability and dyadic approximation suffice. -/
theorem exists_history_lift (nL nR : ℕ) :
    ∃ L : DrivingHist nL nR → ℂ → ℝ,
      Measurable (fun p : DrivingHist nL nR × ℂ => L p.1 p.2) ∧
      ∀ y z, z ∈ (histChart y).dom → L y z = (histChart y).2.2 z := by
  let Ω := DrivingHist nL nR
  obtain ⟨-, -, -, hD⟩ := exists_history_forward nL nR
  let D : Set (Ω × ℂ) := {p | p.2 ∈ (histChart p.1).dom}
  let L (y : Ω) (z : ℂ) : ℝ := if z ∈ (histChart y).dom then (histChart y).2.2 z else 0
  have hLm (z : ℂ) : Measurable fun y => L y z := measurable_indicator_lift_histChart z
  let f (n : ℕ) : Ω × ℂ → ℝ := D.indicator fun p => L p.1 (gridPt n (Restart.dyadicIndexOf n p.2))
  have hfm (n : ℕ) : Measurable (f n) := by
    have hA : Measurable fun p : Ω × (ℤ × ℤ) => L p.1 (gridPt n p.2) :=
      measurable_from_prod_countable_left fun k => hLm (gridPt n k)
    have hB : Measurable fun p : Ω × ℂ => (p.1,Restart.dyadicIndexOf n p.2) :=
      measurable_fst.prodMk ((measurable_dyadicIndexOf n).comp measurable_snd)
    exact (hA.comp hB).indicator hD
  have hL : Measurable fun p : Ω × ℂ => L p.1 p.2 := by
    refine measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.2 fun p => ?_)
    by_cases hp : p ∈ D
    · have hp' : p.2 ∈ (histChart p.1).dom := hp
      have hco : ContinuousOn (L p.1) (histChart p.1).dom :=
        (continuousOn_lift_histChart p.1).congr fun z hz => if_pos (show z ∈ (histChart p.1).dom from hz)
      have h := (hco.continuousAt ((histChart p.1).dom.isOpen.mem_nhds hp')).tendsto.comp (tendsto_gridPt p.2)
      exact h.congr' (Eventually.of_forall fun n => by simp [f,hp])
    · have hp' : p.2 ∉ (histChart p.1).dom := hp
      simp only [L,if_neg hp']
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by simp [f,hp])
  exact ⟨L,hL,fun y z hz => if_pos hz⟩

end IGBlueprint.Lib.N4_6HistoryForward
