import IGBlueprint.Lib.N29_12FinLoc

/-!
# Node 40.3: the start of a plane ray is the start of a ray of a proper field

`start_rev`: the converse direction of `N29_12Fin.start_proper`. If the plane ray stays up to the time `s` in a window where the
two fields agree up to the period, then its start up to a time after `s` is the start of the ray of the proper field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {z : ℂ} {hk : flowing k} {hG : PlaneGraph (sd k)}

/-- The stopped ray of a proper field is a stopped trace. -/
theorem stop_all {p : Seed} {V : Window} {γ : Ray} (hrg : Rg p V γ) (hfi : Fine V γ)
    (hloc : ∀ s ∈ N25_6Fin.Alive V γ, LocArc (N25_6Fin.posAt V γ) s) {A : Window} (h0a : (0 : ℂ) ∈ points A)
    (haV : insideCompactly A V) :
    ∃ T ∈ N25_6Fin.Alive V γ, Stp (Ray.stop V A γ) T ((Ray.stop V A γ).exitPath A) ∧
      ∀ q ≤ T, (Ray.stop V A γ).η q = N25_6Fin.posAt V γ q := by
  obtain ⟨N', hN⟩ := exists_level hrg.ex haV
  have hadm := hrg.adm_stop h0a haV
  set e1 := Ray.stop V A γ with he1
  have hstop : e1 = (γ N').exitRay A := hrg.stop_eq h0a haV (subset_closure.trans hN)
  have hNl := (hrg.adm N').leaves
  have hNout : (γ N').η ((γ N').exitTime (exhauster V N')) ∉ points A :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : Leaves A (γ N') :=
    leaves_of h0a (hrg.adm N').tendsto (hrg.adm N').continuous_η ⟨_, hNout⟩
  set T := (γ N').exitTime A with hT
  have hTe : T ≤ Ray.endTime V γ N' := exitTime_le h0a (hrg.adm N').tendsto hNout
  have hT1 : e1.exitTime A = T := by
    rw [hstop]; exact exitTime_congr (SamePast.absolute (γ N') _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = N25_6Fin.posAt V γ q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (γ N').η (min T q) = _
    rw [min_eq_right hq]
  refine ⟨T, ⟨N', hTe⟩, ⟨?_, fun q hq => ?_, ?_⟩, heη⟩
  · have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  · refine LocArc.shiftBy (hloc q ⟨N', hq.le.trans hTe⟩) 0 ?_
    filter_upwards [Iio_mem_nhds hq] with q' hq'
    rw [heη q' (le_of_lt hq'), add_zero]
  · show e1.prefixTo T = e1.prefixTo (e1.exitTime A)
    rw [hT1]

/-- **The start of a plane ray agrees with a ray of a proper field.** -/
theorem start_rev {V : Window} {f : Fld V} {γ : Ray} {g : PlaneField} (h : Pd hk hG θ z f γ)
    (h' : Rd hk hG F θ z g) {N : Window} (hNV : N ≤ V)
    (hN : fieldCongr (sd k).r (restrictField N f) (restrictField N g)) (hz : z ∈ points N) {s : ℝ}
    (hpast : ∀ q ≤ s, ln F θ z g q ∈ points N) :
    ∃ T T' : ℝ, s < T ∧ T' ∈ N25_6Fin.Alive (around V z) γ ∧ ∃ e : Iic T ≃o Iic T',
      ∀ r : Iic T, N25_6Fin.posAt (around V z) γ (e r : ℝ) + z = ln F θ z g (r : ℝ) := by
  obtain ⟨a, b, hP, hb, hsT⟩ := windows h'.nice (N := {w | w + z ∈ points N})
    (N.isOpen.preimage (continuous_id.add continuous_const)) (by simpa using hz) hpast
  have hbN : ∀ w ∈ points (cw b), w + z ∈ points N := fun w hw => hb (subset_closure hw)
  have hbV : insideCompactly (cw b) (around V z) := ⟨compact_cw b, fun w hw => mem_around.2 (hNV (hb hw))⟩
  have haV : insideCompactly (cw a) (around V z) :=
    ⟨compact_cw a, hP.2.2.2.1.2.trans (subset_closure.trans hbV.2)⟩
  obtain ⟨T, hTa, hst, hη⟩ := stop_all h.rg h.fine h.arc hP.1 haV
  have h1 := h.read a b hP hbV
  rw [← move_restrict hNV (subset_closure.trans hbV.2) around_maps hbN, fc_move hbN hN,
    ← part_eq hk hbN, h'.read a b hP] at h1
  have hs' := stp_of_nice h'.nice (cw a)
  obtain ⟨e, he⟩ := iso_of_prefix hs'.geo hst.geo hs'.arc hst.arc (hs'.pre.trans (h1.trans hst.pre.symm))
  refine ⟨_, T, hsT, hTa, e, fun r => ?_⟩
  rw [← hη (e r) (e r).2, he r]; rfl

end IGBlueprint.Lib.N40_3Fin
