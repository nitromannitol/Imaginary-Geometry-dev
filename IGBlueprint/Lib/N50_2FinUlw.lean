import IGBlueprint.Lib.N50_2FinUev

/-!
# Node 50.2, `LenStep`: the law of the field of a lens in the upper disk

`len_law`: on the event `EL`, the field of the lens at the mark `q a` is critical given each observation which is read from the four rays and the field
off the lens. The proof is the one of `N48_3Fin.cel_law` with the window `Dl`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr gfld Reads Ker)
open IGBlueprint.Lib.N34_5Fin (wls len sec act Geo Sites)
open IGBlueprint.Lib.N36_2Fin (swp prj arl)
open IGBlueprint.Lib.N48_2Fin (Env lE off4 rc Sx rec_ac reads_ac law_side prj_meas arl_meas c₁)
open IGBlueprint.Lib.N48_3Fin (lQ Zd zd_meas zd_q psq btq c1_meas lq_ok fq_eq bnd_plain plain_char mp_swp)
open IGBlueprint.Lib.N57_2Fin (Jc)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The law on the event. -/
abbrev PL (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) : Measure PlaneField := (plaw (sd (dual K))).restrict (EL K q L R i m a)

theorem pl_ac (i m a : ℕ) : PL K q L R i m a ≪ plaw (sd (dual K)) := Measure.restrict_le_self.absolutelyContinuous

/-- The signed plain field is the field of the critical pair. -/
theorem law_plain_in (hK : 0 < K) : (plainHeights K).law.map (signedIn (dual K)) = Jc K := by
  have e1 : signedIn (dual K) = reverseSigned K ∘ fun T : HField => -T := by
    funext T
    show _ = reverseSigned K (-T)
    rw [N48_1Fin.rev_exch, neg_neg, N48_1Fin.in_exch]
  have h1 := N36_2Fin.neg_plain hK
  rw [N18_1Fin.dual_dual hK] at h1
  rw [e1, ← Measure.map_map (N48_1Fin.meas_revSigned K) N34_5FinDsk.meas_neg, h1]
  exact N48_1Fin.law_rev hK

variable (E : Env K G F q L R) {i m a : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}
include E

/-- The code of the disk is measurable. -/
theorem lq_code' (i m a : ℕ) : AEMeasurable (fun h => (lQ K q L R m a h).chartCode) (PL K q L R i m a) := by
  have h1 : AEMeasurable (fun h => (lQ K q L R m a h).chartCode) ((plaw (sd (dual K))).restrict {h | swp (dual K) h ∈ act (dual K) (q a) q m}) :=
    (E.code_meas a m).comp_quasiMeasurePreserving ((mp_swp E).quasiMeasurePreserving.restrict fun h hh => hh)
  refine h1.mono_measure (Measure.restrict_mono_ae ?_)
  filter_upwards [ugm_ae E i m] with h g hE using (g.iff a).1 hE.2.1

/-- **The law of the field of a lens in the upper disk.** -/
theorem len_law {M : PlaneField → PlaneField} (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m))
    (hK : Ker (plaw (sd (dual K))) Q (gfld (dual K) (L i)) M (off4 F (q i) (q m)))
    (hharm : ∀ᵐ h ∂plaw (sd (dual K)), HarmonicDist (M h) (points (off4 F (q i) (q m) h)))
    {S : Type} [MeasurableSpace S] {s : PlaneField → S} (hs : Recovers (PL K q L R i m a) (Zd K L i Q (Dl K q L R i m a)) s) :
    Given (PL K q L R i m a) s (fun h => (lp K q L R m a h).lowerField (dual K) (q m) (sec (dual K) L m h)) fun _ => Jc K := by
  have := E.prob
  have hac := pl_ac (K := K) (q := q) (L := L) (R := R) i m a
  have hD := dl_rec E a hQ
  have hZ := zd_meas E (i := i) hD
  have hq' := zd_q E (i := i) hD
  have hE : Known (plaw (sd (dual K))) (readSigma (plaw (sd (dual K))) (Zd K L i Q (Dl K q L R i m a))) (EL K q L R i m a) :=
    (N32_3Fin.known_iff_recovers hZ).2 (N30_4Fin.Recovers.trans hq' (el_rec E a hQ))
  have hcode := lq_code' E i m a
  have hnull := el_null E i m a
  have hEL : ∀ᵐ h ∂PL K q L R i m a, h ∈ EL K q L R i m a := ae_restrict_mem₀ hnull
  have hact : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ EL K q L R i m a → swp (dual K) h ∈ act (dual K) (q a) q m := by
    filter_upwards [ugm_ae E i m] with h g hE using (g.iff a).1 hE.2.1
  have hval : ∀ᵐ h ∂PL K q L R i m a, (lQ K q L R m a h).valid := by
    filter_upwards [hEL, hac.ae_le (lq_ok E i m a), hac.ae_le hact] with h h1 h2 h3 using (h2 (h3 h1)).1
  have hstd : N22_1Fin.StdAe (PL K q L R i m a) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  obtain ⟨D₀, d1, d2⟩ := E.det_rec i i m
  have hl : ∀ x ∈ D₀, ∀ y ∈ D₀, rc K F q L R i m x = rc K F q L R i m y → lQ K q L R m a x = lQ K q L R m a y ∧ c₁ K L R i m x = c₁ K L R i m y :=
    fun x hx y hy hxy => by
      obtain ⟨h1, h2, -⟩ := d2 x hx y hy hxy
      refine ⟨?_, by unfold c₁; rw [h2.2]⟩
      show diskAt _ (N34_5Fin.wal L R m _) _ _ = diskAt _ (N34_5Fin.wal L R m _) _ _
      rw [h1.2.2]
  have deq : ∀ {h}, h ∈ EL K q L R i m a → Ugm K q L R i m h → Dl K q L R i m a h = (lQ K q L R m a h).window (q m) := fun {h} hE g =>
    (ite_eq_left hE).trans (g.win a hE.2.1)
  have key := law_side (P := plaw (sd (dual K))) (E.gf_meas i) hK hD (dl_side E i m a) hE hnull
    (ψ := psq K q L R m a) (β := btq K q L R i m a) ?_ (fun w hw => ?_) (fun w hw => ?_) hs (κ := fun _ => (plainHeights K).law) measurable_const
    (fun _ => N25_2.isProbabilityMeasure_gffLaw N7_1F.hWin_adm (N37_3Cy.locInt_harmH (N48_2Fin.plain_mean' K).1)) ?_
  · have h1 := N73_1Fin.given_map_right key (N48_1Fin.meas_in (dual K))
    rw [law_plain_in E.pos] at h1
    refine RMk.given_congr h1 (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [hEL, hac.ae_le (fq_eq E i m a), hac.ae_le (ugm_ae E i m)] with h h1 h2 g
    have h3 := h2 ((g.iff a).1 h1.2.1)
    rw [g.low a h1.2.1]
    exact congrArg (signedIn (dual K)) (neg_injective h3).symm
  · filter_upwards [lq_ok E i m a, ugm_ae E i m] with h h1 g hE
    obtain ⟨-, h2, h3, -⟩ := h1 ((g.iff a).1 hE.2.1)
    rw [deq hE g]; exact ⟨h2, h3⟩
  · exact (N30_4Fin.Recovers.trans (rec_ac hq' hac) (N32_3Fin.Reads.recovers measurable_id measurable_id (fun _ => rfl) hstd (reads_ac hQ hac)
      (prj_meas hcode hval (q m) hw) (hac.ae_le d1) fun x hx y hy hxy => by unfold psq; rw [(hl x hx y hy hxy).1]))
  · exact (N30_4Fin.Recovers.trans (rec_ac hq' hac) (N32_3Fin.Reads.recovers measurable_id measurable_id (fun _ => rfl) hstd (reads_ac hQ hac)
      (((arl_meas hcode hval hw).const_mul _).add ((c1_meas E i m).mono_ac hac)) (hac.ae_le d1) fun x hx y hy hxy => by
        unfold btq; rw [(hl x hx y hy hxy).1, (hl x hx y hy hxy).2]))
  · filter_upwards [lq_ok E i m a, E.bnd₁ hQ hK hharm, dl_side E i m a, ugm_ae E i m] with h h1 h2 h3 g hE φ
    have ha := (g.iff a).1 hE.2.1
    obtain ⟨hv, hf, -, h5⟩ := h1 ha
    have B := h2 a ha
    rw [h5] at B
    have hS : H \ Sx (lQ K q L R m a h) (q m) (points (off4 F (q i) (q m) h)) = H := by
      refine Subset.antisymm sdiff_subset fun w hw => ⟨hw, not_not.2 ?_⟩
      have h6 := h3.1
      rw [deq hE g] at h6
      exact h6 (hf.2.mapsTo hw)
    have hN := B.harm
    rw [hS] at hN
    exact plain_char hN (bnd_plain B hS) φ

end IGBlueprint.Lib.N50_2Fin
