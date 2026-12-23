import IGBlueprint.Lib.N34_5FinEdgBase
import IGBlueprint.Lib.N30_4FinCodRay
import IGBlueprint.Lib.N29_11FinStop

/-!
# Node 34.5: the step `EdgeStep`

The field of a mark off a compact set in the disk is known up to a multiple of the period. It is known exactly off the closed disk, which
is not the whole plane, because the earlier marks are off the disk. So the multiple is known.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin.Edg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5FinPrj

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

theorem fld_eq (hk : flowing k) (j : ℕ) (h : PlaneField) :
    fld k u L j h = shift (moveField ⊤ u 0 h) ((L j h).groundIndex * (ordinaryInversion k).r) := by
  obtain ⟨h1, -, h3⟩ := Ok.period_eq hk
  show moveField ⊤ u 0 (shift h ((L j h).groundIndex * (Seed.flow k 0 0).r)) = _
  rw [h3, h1, N30_4FinCod.moveField_shift]

/-- The class of the field off a set. -/
theorem part_eq (hk : flowing k) (j : ℕ) (h : PlaneField) (B : Window) :
    (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)).part B =
      reduceField (ordinaryInversion k).r (restrictField B (fld k u L j h)) := by
  obtain ⟨h1, h2, -⟩ := Ok.period_eq hk
  have hr : 0 < (ordinaryInversion k).r := h1 ▸ h2
  obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 (N21_2.reduce_rep hr (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)))
  have h4 : ∀ (f : PlaneField) (m : ℤ), reduceField (ordinaryInversion k).r (restrictField B (shift f (m * (ordinaryInversion k).r))) =
      reduceField (ordinaryInversion k).r (restrictField B f) := fun f m => by
    rw [N29_12Fin.restrict_shift le_top]
    exact (Quot.sound ⟨m, rfl⟩).symm
  rw [fld_eq hk j h, h4]
  exact (h4 _ m).symm.trans (by rw [← hm])

/-- **The multiple of the period.** -/
theorem edge_inj (hk : flowing k) {j : ℕ} {h h' : PlaneField} {V : Window}
    (hp : ∃ p, p + u ∉ closure (points (dsk k u q L R j h)) ∧ p ∉ closure (points V)) (ho : off k u q L R j h = off k u q L R j h')
    (hc : (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)).part (win (closure (points V))ᶜ) =
      (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h')).part (win (closure (points V))ᶜ)) :
    restrictField (win (closure (points V))ᶜ) (fld k u L j h) = restrictField (win (closure (points V))ᶜ) (fld k u L j h') := by
  obtain ⟨p, hp1, hp2⟩ := hp
  set B : Window := win (closure (points V))ᶜ with hB
  have hBp : points B = (closure (points V))ᶜ := isClosed_closure.isOpen_compl.interior_eq
  rw [part_eq (L := L) hk j h, part_eq (L := L) hk j h'] at hc
  obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hc
  have ho1 : (⟨winA (dsk k u q L R j h), restrictField (winA (dsk k u q L R j h)) (sec k L j h)⟩ : Patch) =
      ⟨winA (dsk k u q L R j h'), restrictField (winA (dsk k u q L R j h')) (sec k L j h')⟩ := ho
  have hA : winA (dsk k u q L R j h) = winA (dsk k u q L R j h') := congrArg Patch.dom ho1
  let N : Window := ⟨(fun x => x + u) ⁻¹' points (winA (dsk k u q L R j h)) ∩ points B,
    ((winA (dsk k u q L R j h)).isOpen.preimage (by fun_prop)).inter B.isOpen⟩
  have hN : (points N).Nonempty := ⟨p, by
    show p + u ∈ points (winA (dsk k u q L R j h)); rw [points_winA]; exact hp1, by rw [hBp]; exact hp2⟩
  have hNB : N ≤ B := fun x hx => hx.2
  have e1 := congrArg (fun P : Patch => (moveField N u 0 P.h : Fld N)) ho1
  have n1 : ∀ w ∈ points N, w + u ∈ points (winA (dsk k u q L R j h)) := fun w hw => hw.1
  have n2 : ∀ w ∈ points N, w + u ∈ points (winA (dsk k u q L R j h')) := fun w hw => hA ▸ hw.1
  have n0 : ∀ w ∈ points (⊤ : Window), w + u ∈ points (⊤ : Window) := fun _ _ => trivial
  simp only at e1
  rw [N29_11Fin.move_restrict (V := ⊤) le_top le_top n0 n1, N29_11Fin.move_restrict (V := ⊤) le_top le_top n0 n2] at e1
  have e2 : restrictField N (fld k u L j h) = restrictField N (fld k u L j h') := e1
  have e3 : restrictField N (fld k u L j h') = shift (restrictField N (fld k u L j h)) (m * (ordinaryInversion k).r) := by
    rw [← N28_2Fin.restrict_restrict hNB le_top, hm, N29_12Fin.restrict_shift hNB, N28_2Fin.restrict_restrict hNB le_top]
  rw [← e2] at e3
  have e4 := congrArg (fun f : Fld N => f (unitTest N)) e3
  simp only [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hN, mul_one] at e4
  have e5 : (m : ℝ) * (ordinaryInversion k).r = 0 := by linarith
  rw [hm, e5, N25_2Pin.shift_zero]

end IGBlueprint.Lib.N34_5Fin.Edg

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N34_5FinPrj Edg
open IGBlueprint.Lib.N32_3Fin (ctr)

/-- **`EdgeStep`.** -/
theorem edgeStep : EdgeStep := by
  intro k u q L R e g S j V B
  have B0 := S.toBase
  have hk := B0.flow
  have hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e := S.fine.mono fun h h1 => ⟨_, h1⟩
  have hP := prob B0
  obtain ⟨h1, h2, -⟩ := Ok.period_eq hk
  have hr : 0 < (ordinaryInversion k).r := h1 ▸ h2
  set E : Set PlaneField := {h | insideCompactly V ((e h).U (lev k q e j h))} with hEd
  have hfin : IsFiniteMeasure (lawAt k u q j) := by unfold lawAt; infer_instance
  have hac : (lawAt k u q j).restrict E ≪ lawAt k u q j := Measure.restrict_le_self.absolutelyContinuous
  have hac' : (lawAt k u q j).restrict E ≪ plaw (sd k) := hac.trans (law_ac j)
  have hEn : NullMeasurableSet E (lawAt k u q j) := by
    have hm : AEMeasurable (fun h => (e h).U (lev k q e j h)) (plaw (sd k)) :=
      S.mble.U.comp_aemeasurable (aemeasurable_id.prodMk (lev_aem S j))
    by_cases hc : IsCompact (closure (points V))
    · refine NullMeasurableSet.mono_ac ?_ (law_ac j)
      have h3 := hm.nullMeasurableSet_preimage (N2_3.measurableSet_subset_window hc)
      convert h3 using 1
      ext h; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
    · have : E = ∅ := eq_empty_of_forall_notMem fun h h3 => hc h3.1
      rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  have hstd : N22_1Fin.StdAe ((lawAt k u q j).restrict E) := by
    obtain ⟨S, i1, i2, c, d, h1, h2, h3⟩ := std_at (k := k) (u := u) (q := q) j
    exact ⟨S, i1, i2, c, d, h1, h2, hac.ae_le h3⟩
  have hF : AEMeasurable (fun h => (off k u q L R j h, (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)).part B))
      ((lawAt k u q j).restrict E) := by
    refine ((measurable_snd.comp_aemeasurable (pf_aem B0 hE j)).mono_ac hac).prodMk (Measurable.aemeasurable ?_)
    have h3 : Measurable (fun x : WPField (ordinaryInversion k).r => reduceField (ordinaryInversion k).r (restrictField B x.rep)) :=
      (show Measurable (reduceField (U := B) (ordinaryInversion k).r) from fun _ hs => hs).comp
        ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))
    exact h3.comp ((N21_2.measurable_reduce _).comp meas_move)
  have hG : AEMeasurable (fun h => restrictField B (fld k u L j h)) ((lawAt k u q j).restrict E) :=
    ((N25_2.measurable_restrictField le_top).comp_aemeasurable (meas_move.comp_aemeasurable (sec_aem B0 hE j))).mono_ac hac'
  refine recovers_code (S' := Fld B) (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) (meas_cd hr) (cd_inj hr) hstd hF hG
    (D := {h | (h ∈ act k u q j ∧ Geo k q (L · h) (R · h) (ctr k h) ∧ Fine k u q (L · h) (R · h) (ctr k h) (e h)) ∧ h ∈ E})
    ?_ ?_
  · have h5 : ∀ᵐ h ∂lawAt k u q j, h ∈ act k u q j ∧ Geo k q (L · h) (R · h) (ctr k h) ∧ Fine k u q (L · h) (R · h) (ctr k h) (e h) :=
      (mem_act_ae B0 j).and ((law_ac j).ae_le (B0.geo.and S.fine))
    have h6 : ∀ᵐ h ∂(lawAt k u q j).restrict E, h ∈ act k u q j ∧ Geo k q (L · h) (R · h) (ctr k h) ∧
      Fine k u q (L · h) (R · h) (ctr k h) (e h) := hac.ae_le h5
    exact h6.and (ae_restrict_mem₀ hEn)
  rintro h ⟨⟨a1, a2, a3⟩, a4⟩ h' - he
  refine edge_inj hk ?_ (congrArg Prod.fst he) (congrArg Prod.snd he)
  obtain ⟨p, hp⟩ := off_ne B0.sites a2 a3 a1
  refine ⟨p, fun hc => hp ?_, fun hc => hp (subset_closure (a4.2 hc))⟩
  have h8 := mem_closure_image (f := fun x => x - u) (by fun_prop) hc
  rw [add_sub_cancel_right] at h8
  refine closure_mono ?_ h8
  rintro _ ⟨y, hy, rfl⟩
  rw [a3.prj_surv j a1]
  have h9 : y - u + u ∈ points (dsk k u q L R j h) := by rw [sub_add_cancel]; exact hy
  exact h9

end IGBlueprint.Lib.N34_5Fin
