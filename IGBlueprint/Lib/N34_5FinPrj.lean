import IGBlueprint.Lib.N34_5FinPrjRec
import IGBlueprint.Lib.N34_5FinPrjCnd

/-!
# Node 34.5: `projStep`

At a mark the record is a function of the walls and of the field off the disk (`left_patch`). The test for the walls, the remainder and
the field off the disk (`proj_seen`) passes to this smaller record and to the law on the event of the mark (`cond_transfer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5FinPrj

open IGBlueprint IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr Seen)
open N2_3

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

theorem points_winA (V : Window) : points (winA V) = (closure (points V))ᶜ := isClosed_closure.isOpen_compl.interior_eq

/-- The past side of a mark is off the disk. -/
theorem left_off (B : Base k u q L R) (hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) :
    ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j → (ctr k h).openSide (q j) .left ≤ winA (dsk k u q L R j h) := by
  filter_upwards [B.geo, hE] with h h2 ⟨e, h3⟩ h5
  obtain ⟨x, hx, he⟩ := h3.prj_comp h2 j h5
  have h6 : points (dsk k u q L R j h) ⊆ points ((ctr k h).openSide (q j) .right) := by
    rw [show points (dsk k u q L R j h) = _ from he]
    exact connectedComponentIn_subset _ _
  intro p hp
  show p ∈ points (winA (dsk k u q L R j h))
  rw [points_winA]
  intro hc
  exact ((h2.prj_disj B.sites j).closure_right ((ctr k h).openSide (q j) .left).isOpen).le_bot ⟨hp, closure_mono h6 hc⟩

/-- The observation of the past and the field off the disk. -/
def pf (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Curve × Patch :=
  (pst k q j h, off k u q L R j h)

/-- **The observation is a function of the walls and the field off the disk.** -/
theorem left_patch (B : Base k u q L R) (hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ)
    {α : Walls → Window} (hv : ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j → α (wal L R j h) = winA (dsk k u q L R j h)) :
    ∃ G : Walls × Patch → Curve × Patch, Measurable G ∧ ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j →
      pf k u q L R j h = G (Seen (wal L R j) (fun h => α (wal L R j h)) (sec k L j) h) := by
  obtain ⟨-, l, hl, hle⟩ := (B.walls j).1 .left
  obtain ⟨M, -, -, hr⟩ := (B.walls j).2
  obtain ⟨-, g, hg, hge⟩ := (hr .left).1
  refine ⟨fun s => (g (s.1, resP s.2 (l s.1)), s.2), ?_, ?_⟩
  · exact (hg.comp (measurable_fst.prodMk (measurable_resP.comp (measurable_snd.prodMk (hl.comp measurable_fst))))).prodMk
      measurable_snd
  filter_upwards [hv, hle, hge, left_off B hE j] with h h1 h2 h3 h4 h5
  have e1 : off k u q L R j h = ⟨α (wal L R j h), restrictField (α (wal L R j h)) (sec k L j h)⟩ := by
    rw [h1 h5]; rfl
  have h6 : (ctr k h).openSide (q j) .left ≤ α (wal L R j h) := (h1 h5) ▸ h4 h5
  have e2 : resP ⟨α (wal L R j h), restrictField (α (wal L R j h)) (sec k L j h)⟩ (l (wal L R j h)) =
      ⟨(ctr k h).openSide (q j) .left, restrictField ((ctr k h).openSide (q j) .left) (sec k L j h)⟩ := by
    rw [h2]
    show (⟨α (wal L R j h) ⊓ (ctr k h).openSide (q j) .left, restrictField (α (wal L R j h) ⊓ (ctr k h).openSide (q j) .left)
      (restrictField (α (wal L R j h)) (sec k L j h))⟩ : Patch) = _
    rw [inf_eq_right.2 h6, N28_2Fin.restrict_restrict h6 le_top]
  show (pst k q j h, off k u q L R j h) = (g (wal L R j h, resP _ (l (wal L R j h))), _)
  rw [e1]
  exact Prod.ext (h3.symm.trans (congrArg (fun p => g (wal L R j h, p)) e2.symm)) rfl

/-- **Step 7: the projection test.** -/
theorem _root_.IGBlueprint.Lib.N34_5Fin.projStep : ProjStep := by
  intro k u q L R e g S j
  have B := S.toBase
  have hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e := S.fine.mono fun h h1 => ⟨_, h1⟩
  have hP := prob B
  obtain ⟨α, β, M, O, hα, hβ, H, hv⟩ := prep B hE j
  obtain ⟨G, hG, hGe⟩ := left_patch B hE j (hv.mono fun _ h1 h2 => (h1 h2).2)
  let H' := H.meas.mk (sec k L j)
  have hH' : Measurable H' := H.meas.measurable_mk
  let X : PlaneField → PlaneField := fun h => moveField ⊤ u 0 (H' h)
  have hX : Measurable X := meas_move.comp hH'
  have hXe : ∀ᵐ h ∂plaw (sd k), X h = fld k u L j h := H.meas.ae_eq_mk.mono fun h h1 => by
    show moveField ⊤ u 0 (H' h) = moveField ⊤ u 0 (sec k L j h)
    rw [h1]
  refine ⟨X, hX, (law_ac j).ae_le hXe, fun n v hv' a => ?_⟩
  let v' : Fin n → PlaneTest := fun i => tr u (v i)
  let Q := lawAt k u q j
  let Z' := Zr v' (wal L R j) (sec k L j)
  let Sn := Seen Z' (fun h => α (wal L R j h)) (sec k L j)
  have hSn : AEMeasurable Sn (plaw (sd k)) := N32_3FinSp.seen_aem (Zr_rec H H.readA) H.meas
  have hS : Known (plaw (sd k)) (readSigma (plaw (sd k)) Sn) (act k u q j) := by
    obtain ⟨C, hC, h1⟩ := H.known
    refine ⟨C, ?_, h1⟩
    exact (N32_3FinSp.sig_mono (Zr_rec H (⟨H.readA.1, id, measurable_id, ae_of_all _ fun _ => rfl⟩ :
      Recovers _ (wal L R j) (wal L R j)))).trans (N32_3FinSp.sig_mono (N32_3FinSp.seen_fst (Zr_rec H H.readA) H.meas)) _ hC
  have hrm : Measurable (remainder v 0 ∘ X) := (N4_1.measurable_remainder v 0).comp hX
  have hJ : (readSigma Q (pf k u q L R j) ⊔ observed (remainder v 0 ∘ X)) ≤ (inferInstance : MeasurableSpace PlaneField) := sup_le (N32_3FinSp.sig_le _) hrm.comap_le
  have hnull := null_act B j
  -- the smaller record
  have hJK : (readSigma Q (pf k u q L R j) ⊔ observed (remainder v 0 ∘ X)) ≤ onEvent hS := by
    refine sup_le (fun D hD => ?_) ?_
    · obtain ⟨-, C, hC, h1⟩ := N22_1Fin.mem_readSigma.1 hD
      have h1' := (ae_act B j).1 h1
      let G' : (Walls × PlaneField) × Patch → Curve × Patch := fun s => G (s.1.1, s.2)
      have hG' : Measurable G' := hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      refine known_congr (known_inter hS (N30_4FinFld.known_of (S := Sn ⁻¹' (G' ⁻¹' C)) hSn (hG' hC) (ae_of_all _ fun _ => Iff.rfl))) ?_
      filter_upwards [h1', hGe] with h a1 a2
      show h ∈ D ∧ h ∈ act k u q j ↔ h ∈ act k u q j ∧ G (Seen (wal L R j) (fun h => α (wal L R j h)) (sec k L j) h) ∈ C
      refine ⟨fun ⟨b1, b2⟩ => ⟨b2, a2 b2 ▸ (a1 b2).1 b1⟩, fun ⟨b2, b1⟩ => ⟨(a1 b2).2 ?_, b2⟩⟩
      rw [← a2 b2] at b1; exact b1
    · rintro _ ⟨C, hC, rfl⟩
      let G' : (Walls × PlaneField) × Patch → PlaneField := fun s => moveField ⊤ u 0 s.1.2
      have hG' : Measurable G' := meas_move.comp (measurable_snd.comp measurable_fst)
      refine known_congr (known_inter (N30_4FinFld.known_of (S := Sn ⁻¹' (G' ⁻¹' C)) hSn (hG' hC) (ae_of_all _ fun _ => Iff.rfl)) hS) ?_
      filter_upwards [H.meas.ae_eq_mk] with h a1
      refine and_congr ?_ Iff.rfl
      show remainder v 0 (moveField ⊤ u 0 (H' h)) ∈ C ↔ moveField ⊤ u 0 (remainder v' 0 (sec k L j h)) ∈ C
      rw [rem_move, a1]
  -- the event of the tests
  have hT : Known Q (readSigma Q (pf k u q L R j) ⊔ observed (remainder v 0 ∘ X)) {h | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ (e h).survivor (tm k q j h)} := by
    obtain ⟨hp, w, hw, hwe⟩ := pst_win B hE j
    have hC : MeasurableSet (⋂ i, {V : Window | tsupport (v' i : ℂ → ℝ) ⊆ points V}) :=
      MeasurableSet.iInter fun i => measurableSet_subset_window (v' i).hasCompactSupport.isCompact
    have hF : AEMeasurable (pf k u q L R j) Q := by
      refine ((hG.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd))).comp_aemeasurable (hSn.mono_ac (law_ac j))).congr ?_
      exact (ae_act B j).2 (hGe.mono fun h a1 a2 => (a1 a2).symm)
    obtain ⟨D, hD, h1⟩ := N30_4FinFld.known_of (S := {h | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ (e h).survivor (tm k q j h)}) hF
      (C := Prod.fst ⁻¹' (w ⁻¹' ⋂ i, {V : Window | tsupport (v' i : ℂ → ℝ) ⊆ points V})) (measurable_fst (hw hC)) (by
        filter_upwards [hwe, mem_act_ae B j, (law_ac j).ae_le S.fine] with h a1 a2 a3
        rw [show ((pf k u q L R j h ∈ Prod.fst ⁻¹' (w ⁻¹' ⋂ i, {V : Window | tsupport (v' i : ℂ → ℝ) ⊆ points V})) = (w (pst k q j h) ∈ ⋂ i, {V : Window | tsupport (v' i : ℂ → ℝ) ⊆ points V})) from rfl,
          a1, mem_iInter]
        refine forall_congr' fun i => ?_
        rw [show (e h).survivor (tm k q j h) = _ from a3.prj_surv j a2]
        show _ ↔ tsupport (tr u (v i) : ℂ → ℝ) ⊆ points (dsk k u q L R j h)
        rw [tsupport_tr]
        refine ⟨fun b x hx => ?_, fun b x hx => ?_⟩
        · have := b hx
          show x ∈ points ((lns k (L j h) (R j h) (q j) u).window (q j))
          rw [← sub_add_cancel x u]; exact this
        · exact b (show x + u - u ∈ _ from (add_sub_cancel_right x u).symm ▸ hx))
    exact ⟨D, (le_sup_left : readSigma Q _ ≤ (readSigma Q (pf k u q L R j) ⊔ observed (remainder v 0 ∘ X))) D hD, h1⟩
  -- the test for the walls
  have key := proj_seen (v := v') H (orth_tr hv') a
  have fin : ∀ᵐ h ∂Q, h ∈ {h | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ (e h).survivor (tm k q j h)} →
      (Q[fun h => cis (∑ i, a i * coefficients v 0 (X h) i) |
        readSigma Q (pf k u q L R j) ⊔ observed (remainder v 0 ∘ X)]) h = charGaussian 0 (∑ i, a i ^ 2) := by
   refine cond_transfer (P := plaw (sd k)) (S := act k u q j) (N32_3FinSp.sig_le Sn) hJ hnull hJK
     (Y := fun h => cis (∑ i, a i * coefficients v' 0 (sec k L j h) i)) ?_ ?_ hT ?_
   · have h1 : (fun h => cis (∑ i, a i * coefficients v' 0 (sec k L j h) i)) = fun h => cis (sec k L j h (dirTest (cmb v' a))) :=
       funext fun h => by rw [T_cmb]
     rw [h1]
     exact (N32_3FinSp.wgt_field H.meas _).int
   · refine (law_ac j).ae_le (H.meas.ae_eq_mk.mono fun h h1 => ?_)
     show cis (∑ i, a i * coefficients v 0 (moveField ⊤ u 0 (H' h)) i) = _
     simp only [coeff_move]
     rw [h1]
   · filter_upwards [key, hv, S.fine] with h a1 a2 a3 a4 a5
     refine a1 a4 fun i => ?_
     rw [(a2 a4).1]
     show tsupport (tr u (v i) : ℂ → ℝ) ⊆ points (dsk k u q L R j h)
     rw [tsupport_tr]
     intro x hx
     have b1 : x - u ∈ (e h).survivor (tm k q j h) := a5 i hx
     rw [show (e h).survivor (tm k q j h) = _ from a3.prj_surv j a4] at b1
     have b2 : x - u + u ∈ points ((lns k (L j h) (R j h) (q j) u).window (q j)) := b1
     rw [sub_add_cancel] at b2
     exact b2
  exact fin

end IGBlueprint.Lib.N34_5FinPrj
