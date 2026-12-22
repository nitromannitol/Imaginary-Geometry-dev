import IGBlueprint.Lib.N36_2FinWidRgt
import IGBlueprint.Lib.N36_2FinAsmA
import IGBlueprint.Lib.N19_3Fin
import IGBlueprint.Lib.N14_4

/-!
# Node 36.2: `WideStep`

The two sides of a contour at `K ≥ 8`. The future is a chord in its disk, given the walls and the past (`rgt_block`). The change of the
colors exchanges the future and the reversed past, and the reversal of the chord (19.3) gives the adjacent chord with the critical
weights (`lft_block`). The two laws multiply because the law of the future does not depend on the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp ae_pull id_law)
open IGBlueprint.Lib.N34_5Fin (wls Open34_3 Open34_4)

variable {K : ℝ} {z : ℂ} {L R : PlaneField → Ray}

/-! ### The reversal of a chord -/

theorem bare_cum' (s : Side) (r : ℝ) : Word.bare.cum s r = 0 := by
  have h : ∀ s, IsEmpty (Fin (Word.bare.atSide s).length) := fun s => by cases s <;> exact inferInstanceAs (IsEmpty (Fin 0))
  have := h s
  exact Finset.sum_of_isEmpty _

theorem bare_compl (K : ℝ) : Word.bare.complement K = .adjacent (crit K) (crit K) := by
  have h : ∀ s, Word.bare.total s = 0 := fun s => by cases s <;> rfl
  have h' : ∀ s, Word.bare.complementSide K s = [(0, crit K)] := fun s => by
    unfold Word.complementSide
    rw [h, sub_zero]
    cases s <;> rfl
  unfold Word.complement
  rw [h', h']; rfl

theorem rev_chord (hK : 8 ≤ K) {f g : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U) (hf : StripChart f U x y)
    (hg : StripChart g U x y) :
    (chordIn f K .bare).map Curve.rev = chordIn (g ∘ exchange) K (.adjacent (crit K) (crit K)) := by
  have hK0 : 0 < K := by linarith
  have e : chordIn f K .bare = chordIn g K .bare :=
    N17_2Chart.inChart_eq_of_stripChart (fun a ha => N1_3.inChart_dil_bare hK0 ha) (N3_2.ae_trace hK0 N1_3.ordered_bare) hU hf hg
  have hw : Word.bare.filling K := ⟨⟨N1_3.ordered_bare, fun s r _ => by rw [bare_cum']; norm_num⟩, fun s r _ => by
    rw [bare_cum']; unfold crit; linarith⟩
  have h := N19_3Fin.n19_3 K hK .bare hw (fun s r _ => (bare_cum' s r).ge) U x y g hg
  rw [e, ← bare_compl]
  exact h

/-! ### The disk of the past -/

/-- Both fields at once. -/
theorem both_ae (h3 : Open34_3) (hK : 8 ≤ K) (hE : LensEq K (graphPath K .bare)) (hL : Smp (dual K) z (π / 2) L)
    (hR : Smp (dual K) z (-π / 2) R) : ∀ᵐ h ∂plaw (sd (dual K)), Rgt K z L R h ∧ Rgt K z L R (swp (dual K) h) ∧
      Duo (dual K) z (wls (L h) (R h)) (wls (L (swp (dual K) h)) (R (swp (dual K) h))) (ctr (dual K) h) (ctr (dual K) (swp (dual K) h)) := by
  obtain ⟨hk, hu⟩ := N43_3Fin.dual_flowing hK
  have h1 := rgt_ae h3 hK hE hL hR
  have h2 := h1
  rw [← law_swp hk] at h2
  filter_upwards [h1, ae_of_ae_map (measurable_swp hk).aemeasurable h2, duo_ae h3 hk hu hL hR] with h a b c using ⟨a, b, c⟩

/-- The chosen chart of the disk of the past. -/
theorem chosen_left {h : PlaneField} (r : Rgt K z L R (swp (dual K) h))
    (D : Duo (dual K) z (wls (L h) (R h)) (wls (L (swp (dual K) h)) (R (swp (dual K) h))) (ctr (dual K) h) (ctr (dual K) (swp (dual K) h))) :
    StripChart (cht (dual K) z (wls (L h) (R h)) .left) (onSphere ((ctr (dual K) h).openSide z .left)) (pt z) pole := by
  obtain ⟨h1, h2⟩ := D.left
  have h3 := Classical.epsilon_spec h1
  obtain ⟨l', a, b, c⟩ := h2 _ h3.1 h3.2
  have h4 := r.strip l' ⟨a, b⟩
  rw [c, D.opn] at h4
  exact h4

/-- **The disk of the past**, given the walls. -/
theorem lft_block (h3 : Open34_3) (hK : 8 ≤ K) (hE : LensEq K (graphPath K .bare)) (hL : Smp (dual K) z (π / 2) L)
    (hR : Smp (dual K) z (-π / 2) R)
    (h1 : Given (plaw (sd (dual K))) (fun h => wls (L h) (R h)) (fun h => (ctr (dual K) h).side z .right)
      fun w => chordIn (cht (dual K) z w .right) K .bare) :
    Given (plaw (sd (dual K))) (fun h => wls (L h) (R h)) (fun h => (ctr (dual K) h).side z .left)
      fun w => chordIn (cht (dual K) z w .left ∘ exchange) K (.adjacent (crit K) (crit K)) := by
  obtain ⟨hk, hu⟩ := N43_3Fin.dual_flowing hK
  have hP := isProb_plaw (good hk)
  have hb := both_ae h3 hK hE hL hR
  have hms := measurable_swp hk
  have h2 : Given ((plaw (sd (dual K))).map (swp (dual K))) (fun h => wls (L h) (R h)) (fun h => (ctr (dual K) h).side z .right)
      fun w => chordIn (cht (dual K) z w .right) K .bare := by rw [law_swp hk]; exact h1
  have h4 := N73_1Fin.given_map_right (N73_1Fin.given_pull hms.aemeasurable h2) N15_8Fin.measurable_rev
  have hstd := N32_3Fin.std_plaw (dual K)
  have hZ := h1.1
  have hZ' := h4.1
  have hcd : ∀ᵐ h ∂plaw (sd (dual K)), Codd (wls (L h) (R h)) := hb.mono fun _ h => h.1.codd
  have hrec : ∀ {A B : PlaneField → Walls}, AEMeasurable A (plaw (sd (dual K))) → AEMeasurable B (plaw (sd (dual K))) →
      (∀ᵐ h ∂plaw (sd (dual K)), Codd (A h) ∧ Codd (B h) ∧ B h = flp (A h)) → Recovers (plaw (sd (dual K))) A B := by
    intro A B hA hB h
    obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hstd (meas_enc.comp_aemeasurable hA) hB meas_enc meas_dcd
      (h.mono fun _ h => dcd_enc h.2.1) (E := {h | Codd (A h) ∧ Codd (B h) ∧ B h = flp (A h)}) h (fun x hx y hy he => by
        rw [hx.2.2, hy.2.2]
        have h5 : enc (A x) = enc (A y) := he
        rw [← dcd_enc hx.1, ← dcd_enc hy.1, h5])
    exact ⟨hA, g ∘ enc, hg.comp meas_enc, hge.mono fun _ h => h.symm⟩
  refine given_turn (RMk.given_congr h4 (Eventually.of_forall fun _ => rfl) ?_)
    (hrec hZ hZ' (hb.mono fun h H => ⟨H.1.codd, H.2.1.codd, H.2.2.flp.1⟩))
    (hrec hZ' hZ (hb.mono fun h H => ⟨H.2.1.codd, H.1.codd, H.2.2.flp.2⟩)) (fun p hp => wal_ae' hstd hZ hcd hp) ?_
  · filter_upwards [hb] with h H
    show Curve.rev ((ctr (dual K) (swp (dual K) h)).side z .right) = _
    rw [H.2.2.rev]
    exact N14_1.rev_rev_curve _
  · filter_upwards [hb] with h H
    have h5 := H.2.1.chosen
    rw [H.2.2.opn] at h5
    exact (rev_chord hK (pole_out _) h5 (chosen_left H.2.1 H.2.2)).symm

/-- **Both sides**, on the space of plane fields. -/
theorem both_block (h3 : Open34_3) (hK : 8 ≤ K) (hE : LensEq K (graphPath K .bare)) (hL : Smp (dual K) z (π / 2) L)
    (hR : Smp (dual K) z (-π / 2) R) :
    Given (plaw (sd (dual K))) (fun h => wls (L h) (R h)) (fun h => ((ctr (dual K) h).side z .right, (ctr (dual K) h).side z .left))
      fun w => (chordIn (cht (dual K) z w .right) K .bare).prod
        (chordIn (cht (dual K) z w .left ∘ exchange) K (.adjacent (crit K) (crit K))) := by
  obtain ⟨hk, hu⟩ := N43_3Fin.dual_flowing hK
  have hP := isProb_plaw (good hk)
  have h1 := rgt_block (q := id) h3 hK hE hL hR measurable_id
  have h2 := rgt_block (q := fun _ => ()) h3 hK hE hL hR measurable_const
  have h4 : Given (plaw (sd (dual K))) (fun h => wls (L h) (R h)) (fun h => (ctr (dual K) h).side z .right)
      fun w => chordIn (cht (dual K) z w .right) K .bare :=
    (N14_4.given_comp_iff (g := fun w : Walls => (w, ())) (h := Prod.fst) (measurable_id.prodMk measurable_const) measurable_fst
      (fun _ => rfl)).1 h2
  exact given_pair (lft_block h3 hK hE hL hR h4) h1 h4

/-! ### Other sample spaces -/

/-- A sample over a field with the law of the plane field is a function of the field. -/
theorem exists_pull {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ} {h : Ω → PlaneField} {A : Ω → Ray}
    (H : ordinarySample P (.plane (period k)) k z θ h A) :
    ∃ A₀, Smp k z θ A₀ ∧ HasLawOn P h (plaw (sd k)) ∧ ∀ᵐ x ∂P, A x = A₀ (h x) := by
  obtain ⟨-, h1, h2⟩ := H
  rw [per hk] at h1 h2
  obtain ⟨F, hF⟩ := exists_version hk
  obtain ⟨S, -, hS, hS'⟩ := exists_sample (good hk) hF z θ
  exact ⟨S, N34_5Fin.smp_of hk hS, h1, sample_eq hF hS' h1 h2⟩

/-- **The two sides of a wide contour.** -/
theorem wideStep : WideStep := by
  intro h3 _ K hK hE Ω _ P z h L R hP hL hR c Z
  obtain ⟨hk, -⟩ := N43_3Fin.dual_flowing hK
  obtain ⟨L₀, a1, hh, a2⟩ := exists_pull hk hL
  obtain ⟨R₀, b1, -, b2⟩ := exists_pull hk hR
  constructor
  · filter_upwards [ae_pull hh (both_ae h3 hK hE a1 b1), a2, b2] with x H e1 e2 e
    have e3 : Z x = wls (L₀ (h x)) (R₀ (h x)) := by rw [← e1, ← e2]; rfl
    rw [e3]
    cases e
    · exact chosen_left H.2.1 H.2.2
    · exact H.1.chosen
  · have h5 := both_block h3 hK hE a1 b1
    rw [← hh.2] at h5
    refine RMk.given_congr (N73_1Fin.given_pull hh.1 h5) ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [a2, b2] with x e1 e2
    show wls (L₀ (h x)) (R₀ (h x)) = Z x
    rw [← e1, ← e2]; rfl

end IGBlueprint.Lib.N36_2Fin
