import IGBlueprint.Lib.N49_2FinDefs
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N36_2FinOrd

/-!
# Node 49.2, step `UniqStep`: a curve has one projection to each target
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv Prj)

local notation "I" => unitInterval

variable {a b b' : Curve} {x : Sph} {τ : ℝ} {Q Q' : ℝ → ℝ}

/-- Each time of the projection is a time at which the curve is at the same point. -/
theorem prj_first (h : Prj a b x τ Q) {r : ℝ} (hr : r ∈ I) : ∃ m ∈ Icc 0 τ, Q m = r ∧ ∀ t ∈ Icc 0 τ, Q t = r → m ≤ t := by
  have hSc : IsCompact (Icc 0 τ ∩ Q ⁻¹' {r}) :=
    isCompact_Icc.of_isClosed_subset (h.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, hs, e⟩ := h.img.symm.subset hr
  obtain ⟨m, hm, hmin⟩ := hSc.exists_isLeast ⟨s, hs, e⟩
  exact ⟨m, hm.1, hm.2, fun t ht e => hmin ⟨ht, e⟩⟩

theorem prj_run (h : Prj a b x τ Q) {m : ℝ} (hm : m ∈ Icc 0 τ) (hmin : ∀ t ∈ Icc 0 τ, Q t = Q m → m ≤ t) : a.run m = b.run (Q m) :=
  h.run m hm fun s hs _ hu h1 h2 h3 =>
    absurd (hmin s hs (le_antisymm (h.mono hs hm h1.le) (h3 ▸ h.mono hm hu h2.le))) (not_le.2 h1)

theorem prj_unique (h : Prj a b x τ Q) (h' : Prj a b' x τ Q') : b = b' := by
  have hl : ∀ t ∈ Icc 0 τ, ∀ u ∈ Icc 0 τ, Q t = Q u ↔ Q' t = Q' u := fun t ht u hu => (h.inj t ht u hu).trans (h'.inj t ht u hu).symm
  choose m m1 m2 m3 using fun r : I => prj_first h r.2
  let e : I → I := fun r => ⟨Q' (m r), h'.mapsQ (m1 r)⟩
  have he : ∀ t ∈ Icc 0 τ, ∀ r : I, Q t = r → Q' t = e r := fun t ht r hr => (hl t ht _ (m1 r)).1 (hr.trans (m2 r).symm)
  have hm : StrictMono e := fun r r' hrr => by
    have h1 : m r < m r' := by
      by_contra hn
      have := h.mono (m1 r') (m1 r) (not_lt.1 hn)
      rw [m2, m2] at this
      exact absurd hrr (not_lt.2 this)
    refine lt_of_le_of_ne (h'.mono (m1 r) (m1 r') h1.le) fun h2 => ?_
    have h3 := (hl _ (m1 r) _ (m1 r')).2 (congrArg Subtype.val h2)
    rw [m2, m2] at h3
    exact hrr.ne (Subtype.ext h3)
  have hs : Function.Surjective e := fun r => by
    obtain ⟨t, ht, h1⟩ := h'.img.symm.subset r.2
    refine ⟨⟨Q t, h.mapsQ ht⟩, Subtype.ext ?_⟩
    rw [← he t ht ⟨Q t, h.mapsQ ht⟩ rfl]; exact h1
  let E : I ≃o I := hm.orderIsoOfSurjective _ hs
  have hr : ∀ r : I, b.run r = b'.run (E r) := fun r => by
    have h1 := prj_run h (m1 r) fun t ht h2 => m3 r t ht (h2.trans (m2 r))
    have h2 := prj_run h' (m1 r) fun t ht h2 => m3 r t ht (((hl t ht _ (m1 r)).2 h2).trans (m2 r))
    rw [m2] at h1
    exact h1.symm.trans h2
  have h2 : b.rep = b'.rep.comp ⟨E, E.continuous⟩ := ContinuousMap.ext fun r => by
    have := hr r
    rwa [N1_2.run_eq_rep, N1_2.run_eq_rep] at this
  rw [← CurveMeas.ofRaw_rep b, ← CurveMeas.ofRaw_rep b', h2]
  exact Quot.sound (N5_2.matchCost_comp_zero _ E.continuous E.monotone (map_bot E) (map_top E))

/-- **The step `UniqStep`.** -/
theorem uniqStep : UniqStep := fun G x b b' hG hx h h' => by
  by_cases h0 : x = G.start
  · have e := h.2
    have e' := h'.2
    rw [ite_eq_left h0] at e e'
    rw [e, e']
  · have hm : x ∈ G.trace := h.1
    obtain ⟨Q, hQ⟩ := (N36_2Fin.projects_iff hm h0).1 h
    obtain ⟨Q', hQ'⟩ := (N36_2Fin.projects_iff hm h0).1 h'
    exact prj_unique hQ hQ'

end IGBlueprint.Lib.N49_2Fin
