import IGBlueprint.Lib.N42_2_Banks
import IGBlueprint.Lib.N42_2_TipSet
import IGBlueprint.Lib.N42_1Strict

/-! The stop with an interior tip is live, its chart is good, and its tip word is legal with
protected tails: the two extreme tests are appended to the plan, which does not change the run
before its stop. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

theorem atStage_both (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) :
    ∀ n, n ≤ Outward.count k b u h →
      Outward.atStage k b (both422 u) h n = Outward.atStage k b u h n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hne : ¬ (Outward.atStage k b u h n).ended u :=
      Nat.notMem_of_lt_sInf (s := {n | (Outward.atStage k b u h n).ended u}) hn
    have e : ∀ (v : BoundaryPlan), Outward.atStage k b v h (n+1)
        = Outward.step k v (Outward.atStage k b v h n) := fun v => by
      unfold Outward.atStage
      rw [Function.iterate_succ_apply']
    rw [e, e, ih (Nat.le_of_succ_le hn)]
    set c := Outward.atStage k b u h n with hc
    have hd : ¬ c.state.done = true := fun hd => hne (Or.inl hd)
    have hi : c.index < u.length := not_le.1 fun hi => hne (Or.inr hi)
    have hne' : ¬ c.ended (both422 u) := by
      rintro (h' | h')
      · exact hd h'
      · have : u.length ≤ (both422 u).length := by
          unfold both422
          rw [List.length_append]
          omega
        omega
    have hg : (both422 u)[c.index]? = u[c.index]? := by
      unfold both422
      exact List.getElem?_append_left hi
    unfold Outward.step
    rw [if_neg hne, if_neg hne', hg]

theorem active422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan)
    (hK : 4 < K) (hm : Fits422 K v b) (hu : u.strict) (hk : flowing (dual K))
    (hp : b.permits (dual K) u)
    (ha : (both422 u).valid) (hb : b.permits (dual K) (both422 u)) : Active422 K b u := by
  have hbv : b.valid := hm.2.1
  have hprob : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
      (ContinuousOn.locallyIntegrableOn (fun z hz =>
        ((N42_1WordField.steps_mean_spec hbv).1 z hz).1.continuousAt.continuousWithinAt)
        QuantumZipper.isOpen_H.measurableSet)
  have hl := (N42_1Strict.n42_1_strict (dual K) b u hk hbv hu.1 hp).2.2.1
  have hN : NullMeasurableSet (E422 K b u) b.law := by
    obtain ⟨hid, f, hf, he⟩ := hl.1
    let g : (WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)) →
        (WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)) × Word × ℝ :=
      fun z => (z, z.2.2.2.2.1, z.2.2.1)
    have hg : Measurable g :=
      measurable_id.prodMk ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have h1 : AEMeasurable (fun h => Outward.info (C422 K b u h)) b.law :=
      (hf.comp_aemeasurable hid).congr he
    have h2 := (hg.comp_aemeasurable h1).nullMeasurableSet_preimage
      (measurableSet_tipSet (α := SphereMap))
    have e : (g ∘ fun h => Outward.info (C422 K b u h)) ⁻¹' tipSet SphereMap = E422 K b u := by
      ext h
      exact (insideTip_iff_tipSet (C422 K b u h)).symm
    rwa [e] at h2
  refine ⟨hN, ?_⟩
  have hG : ∀ᵐ h ∂b.law, ∀ n, N42_1StateInvariant.GoodState (dual K) b (both422 u)
      (N42_1Iteration.atStage (dual K) b (both422 u) h n)
      (Outward.atStage (dual K) b (both422 u) h n) :=
    ae_all_iff.2 fun n => (N42_1Strict.all_stages hk hbv ha hb n).1
  filter_upwards [show ∀ᵐ h ∂P422 K b u, h ∈ E422 K b u from ae_restrict_mem₀ hN,
    show ∀ᵐ h ∂P422 K b u, _ from ae_restrict_of_ae hG] with h hE hG
  show (C422 K b u h).state.done = false ∧ (C422 K b u h).state.w.ordered ∧
    (C422 K b u h).state.past.trace ⊆ closure half ∧
    N42_1LiveChart.LiveChart (C422 K b u h).state.toCursor ∧ banks422 K (C422 K b u h)
  have hd : (C422 K b u h).state.done = false := done_false_of_insideTip _ _ _ h hE
  have hgeo := (hG (Outward.count (dual K) b u h)).geometry
  rw [atStage_both (dual K) b u h _ le_rfl] at hgeo
  change N42_1FlowAdvance.Geometry (dual K) b (both422 u) (C422 K b u h) at hgeo
  obtain ⟨hL, hP, -, ho, hh⟩ := hgeo.live hd
  exact ⟨hd, ho, hgeo.closed, hL, banks_of_geometry K hK b u hb _ hL hP ho hh hE.1⟩

end IGBlueprint.Lib.N42_2
