import IGBlueprint.Lib.N36_2FinTarMain
import IGBlueprint.Lib.N36_2FinOrd
import IGBlueprint.Lib.N36_2FinCmp

/-!
# Node 36.2, step `ChordStep`

`chordStep`: if the curve leaves no holes, the component of infinity is all that has not been visited, so it changes in each time interval, and
the clock of the projection to infinity is strictly increasing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem chordStep : ChordStep := by
  intro a b hS hSp hn hp
  have hv : pole ∈ closure half := N1_1.pole_mem_closure_half
  have hv0 : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Q, P⟩ := (projects_iff (by rw [hS.2.2.2.1]; exact hv) (by rw [hS.1]; exact hv0)).1 hp
  have h1 : a.firstTime {pole} = 1 := by
    have : a.firstTime {pole} ∈ a.times pole := ⟨⟨P.pos.le, P.le⟩, P.at_⟩
    rw [hS.2.2.1] at this; exact this
  rw [h1] at P
  have sv : ∀ t ∈ Ico (0:ℝ) 1, Sv (Past a t) pole = half \ Past a t := fun t ht => by
    have c := exists_cell (isClosed_past a t) hv (P.not_mem ht.2)
    obtain ⟨z, hz⟩ := c.nonempty
    have e1 : half \ (a.part 0 t).trace = half \ Past a t := by rw [N15_1.trace_part a le_rfl ht.1 ht.2.le]; rfl
    have h2 := (e1 ▸ hn t ht).isPreconnected
    rw [c.comp_eq hz]
    exact h2.connectedComponentIn (c.sub hz)
  have inj : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, t < u → Q t ≠ Q u := by
    intro t ht u hu htu e
    have e1 := (P.inj t ht u hu).1 e
    have ht1 : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, htu.trans_le hu.2⟩
    obtain ⟨r, hr, w, hw, hr'⟩ := mem_closure_iff.1 (hSp.2 (show (t+u)/2 ∈ I from ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩))
      (Ioo t u) isOpen_Ioo ⟨by linarith, by linarith⟩
    have hrw : r ∈ a.times (pt w) := by rw [hr']; rfl
    have h2 : pt w ∈ Sv (Past a t) pole := by
      rw [sv t ht1]
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rintro ⟨s, hs, e2⟩
      have : s ∈ a.times (pt w) := ⟨⟨hs.1, hs.2.trans ht.2⟩, e2⟩
      rw [hr'] at this
      exact absurd hs.2 (by rw [show s = r from this]; exact not_le.2 hr.1)
    have hin : pt w ∈ Past a u := ⟨r, ⟨ht.1.trans hr.1.le, hr.2.le⟩, hrw.2⟩
    rw [e1] at h2
    rcases hu.2.lt_or_eq with h3 | h3
    · rw [sv u ⟨hu.1, h3⟩] at h2; exact h2.2 hin
    · rw [h3, show Sv (Past a 1) pole = ∅ from ite_eq_left ⟨1, h1I, P.at_⟩] at h2; exact h2
  have hQm : StrictMonoOn Q (Icc 0 1) := fun t ht u hu htu => lt_of_le_of_ne (P.mono ht hu htu.le) (inj t ht u hu htu)
  have hmem : ∀ t : I, Q t ∈ I := fun t => P.mapsQ t.2
  have hsm : StrictMono fun t : I => (⟨Q t, hmem t⟩ : I) := fun t u htu => hQm t.2 u.2 htu
  have hsu : Function.Surjective fun t : I => (⟨Q t, hmem t⟩ : I) := fun x => by
    obtain ⟨t, ht, e⟩ := P.img.symm.subset x.2
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  set e : I ≃o I := hsm.orderIsoOfSurjective _ hsu with he
  have hrun : ∀ t : I, a.rep t = b.rep (e t) := fun t => by
    rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
    exact P.run t t.2 fun s hs u hu h2 h3 => inj s hs u hu (h2.trans h3)
  have h2 : a.rep = b.rep.comp ⟨e, e.continuous⟩ := ContinuousMap.ext hrun
  rw [← CurveMeas.ofRaw_rep a, ← CurveMeas.ofRaw_rep b, h2]
  exact Quot.sound (N5_2.matchCost_comp_zero _ e.continuous e.monotone (map_bot e) (map_top e))

end IGBlueprint.Lib.N36_2Fin
