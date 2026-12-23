import IGBlueprint.Lib.N34_5FinReaR
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N27_3K8Ref

/-!
# Node 34.5: the step `ReadStep`. Third part (the data of an earlier mark) and assembly

The past and the field off the disk at the mark `j` determine the same data of each earlier mark `i`, and the difference of the two
integers: the disk of `i` contains the disk of `j`, and the two sections differ by the multiple of the period with this integer.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin.Rea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5FinPrj

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

/-- **The disks decrease.** -/
theorem dsk_mono {i j : ℕ} {h : PlaneField} (H : Good k u q L R e g j h) (hi : tm k q i h ≤ tm k q j h) :
    points (dsk k u q L R j h) ⊆ points (dsk k u q L R i h) := by
  have hI : ∀ {t}, t < (ctr k h).through u → t ∈ (e h).I := fun ht => by rw [H.fine.contour.1]; exact ht
  have h1 := H.fine.prj_surv j H.act
  have h2 := H.fine.prj_surv i (H.early hi)
  have h3 : (e h).survivor ((ctr k h).through (q j)) = connectedComponentIn ((e h).η '' Iic ((ctr k h).through (q j)))ᶜ 0 :=
    (H.fine.contour.2.2.1.2.2.2.2.2.2.2 _ (hI H.act)).2
  have h4 : (e h).survivor ((ctr k h).through (q i)) = connectedComponentIn ((e h).η '' Iic ((ctr k h).through (q i)))ᶜ 0 :=
    (H.fine.contour.2.2.1.2.2.2.2.2.2.2 _ (hI (H.early hi))).2
  intro y hy
  have h5 : y - u ∈ (e h).survivor ((ctr k h).through (q j)) := by
    rw [h1]
    have : y - u + u ∈ points (dsk k u q L R j h) := by rw [sub_add_cancel]; exact hy
    exact this
  rw [h3] at h5
  have h6 : y - u ∈ (e h).survivor ((ctr k h).through (q i)) := by
    rw [h4]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 hi))) h5
  rw [h2] at h6
  have h7 : y - u + u ∈ points (dsk k u q L R i h) := h6
  rwa [sub_add_cancel] at h7

/-- The sections of two marks. -/
theorem sec_diff (i j : ℕ) (h : PlaneField) : sec k L i h =
    shift (sec k L j h) ((((L i h).groundIndex - (L j h).groundIndex : ℤ) : ℝ) * (Seed.flow k 0 0).r) := by
  show shift h _ = shift (shift h _) _
  rw [N27_3K8.shift_shift]
  congr 1
  push_cast; ring

theorem off_same {i j : ℕ} {h h' : PlaneField} (hA : winA (dsk k u q L R i h) ≤ winA (dsk k u q L R j h))
    (hd : len k u q L R i h' = len k u q L R i h)
    (hg : (L i h').groundIndex - (L j h').groundIndex = (L i h).groundIndex - (L j h).groundIndex)
    (ho : off k u q L R j h = off k u q L R j h') : off k u q L R i h = off k u q L R i h' := by
  have ho1 : (⟨winA (dsk k u q L R j h), restrictField (winA (dsk k u q L R j h)) (sec k L j h)⟩ : Patch) =
      ⟨winA (dsk k u q L R j h'), restrictField (winA (dsk k u q L R j h')) (sec k L j h')⟩ := ho
  have h1 : dsk k u q L R i h' = dsk k u q L R i h := by unfold dsk; rw [hd]
  have h2 : winA (dsk k u q L R j h) = winA (dsk k u q L R j h') := congrArg Patch.dom ho1
  have h3 := congrArg (fun P : Patch => restrictField (winA (dsk k u q L R i h)) P.h) ho1
  simp only at h3
  rw [N28_2Fin.restrict_restrict hA le_top, N28_2Fin.restrict_restrict (hA.trans (le_of_eq h2)) le_top] at h3
  have h4 : restrictField (winA (dsk k u q L R i h)) (sec k L i h) = restrictField (winA (dsk k u q L R i h)) (sec k L i h') := by
    rw [sec_diff i j h, sec_diff i j h', N29_12Fin.restrict_shift le_top, N29_12Fin.restrict_shift le_top, h3, hg]
  show (⟨winA (dsk k u q L R i h), restrictField (winA (dsk k u q L R i h)) (sec k L i h)⟩ : Patch) =
      ⟨winA (dsk k u q L R i h'), restrictField (winA (dsk k u q L R i h')) (sec k L i h')⟩
  rw [h1, h4]

/-- The data of the mark `i`, with an indicator. -/
def dat (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (g : ℕ → PlaneField → ℤ) (i j : ℕ) (h : PlaneField) :
    Bool × ((Curve × Patch) × ℤ) :=
  if tm k q i h ≤ tm k q j h then (true, ((pst k q i h, off k u q L R i h), g i h - g j h)) else (false, Classical.arbitrary _)

theorem dat_aem (S : Setup k u q L R e g) (i j : ℕ) : AEMeasurable (dat k u q L R g i j) (lawAt k u q j) := by
  have hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e := S.fine.mono fun h h1 => ⟨_, h1⟩
  have hi : AEMeasurable (tm k q i) (lawAt k u q j) := (aem_through S.toBase (q i)).mono_ac (law_ac j)
  have hj : AEMeasurable (tm k q j) (lawAt k u q j) := (aem_through S.toBase (q j)).mono_ac (law_ac j)
  have hp := Edg.pf_aem S.toBase hE i
  have hp' := (law_ac (k := k) (u := u) (q := q) j).ae_le ((ae_act S.toBase i).1 hp.ae_eq_mk)
  refine ⟨fun h => if hi.mk _ h ≤ hj.mk _ h then (true, (hp.mk _ h, g i h - g j h)) else (false, Classical.arbitrary _),
    Measurable.ite (measurableSet_le hi.measurable_mk hj.measurable_mk)
      (measurable_const.prodMk (hp.measurable_mk.prodMk ((S.turns i).sub (S.turns j)))) measurable_const, ?_⟩
  filter_upwards [hi.ae_eq_mk, hj.ae_eq_mk, hp', mem_act_ae S.toBase j] with h h1 h2 h3 h4
  unfold dat
  rw [← h1, ← h2]
  by_cases h5 : tm k q i h ≤ tm k q j h
  · have h6 := h3 (lt_of_le_of_lt h5 h4)
    rw [ite_eq_left h5, ite_eq_left h5, ← h6]
    rfl
  · rw [ite_eq_right h5, ite_eq_right h5]

/-- **The third part.** -/
theorem read_three (hs : SameStep) (S : Setup k u q L R e g)
    (hP : ∀ i j, ∀ᵐ h ∂plaw (sd k), h ∈ act k u q i → h ∈ act k u q j →
      (L i h).groundIndex - (L j h).groundIndex = g i h - g j h) (i j : ℕ) :
    Recovers (lawAt k u q j) (fun h => (pst k q j h, off k u q L R j h))
      (fun h => if tm k q i h ≤ tm k q j h then some ((pst k q i h, off k u q L R i h), g i h - g j h) else none) := by
  have := fin_at S j
  have hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e := S.fine.mono fun h h1 => ⟨_, h1⟩
  have := N2_3.standardBorelSpace_pcode
  let a : Bool × ((Curve × Patch) × ℤ) → Bool × ((Curve × N2_3.PCode) × ℤ) := fun y => (y.1, ((y.2.1.1, N2_3.pcode y.2.1.2), y.2.2))
  let b : Bool × ((Curve × N2_3.PCode) × ℤ) → Bool × ((Curve × Patch) × ℤ) := fun y => (y.1, ((y.2.1.1, N2_3.pdec y.2.1.2), y.2.2))
  have ha : Measurable a := measurable_fst.prodMk (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
    (N2_3.measurable_pcode.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).prodMk (measurable_snd.comp measurable_snd))
  have hb : Measurable b := measurable_fst.prodMk (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
    (N2_3.measurable_pdec.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).prodMk (measurable_snd.comp measurable_snd))
  have hba : ∀ y, b (a y) = y := fun y => by
    show (y.1, ((y.2.1.1, N2_3.pdec (N2_3.pcode y.2.1.2)), y.2.2)) = y
    rw [N2_3.pdec_pcode]
  let c : Curve × Patch → Curve × N2_3.PCode := fun x => (x.1, N2_3.pcode x.2)
  have hc : Measurable c := measurable_fst.prodMk (N2_3.measurable_pcode.comp measurable_snd)
  have hci : Function.Injective c := fun x y h => by
    have h1 : N2_3.pcode x.2 = N2_3.pcode y.2 := congrArg Prod.snd h
    have h2 : (c x).1 = (c y).1 := congrArg Prod.fst h
    exact Prod.ext h2 (by rw [← N2_3.pdec_pcode x.2, h1, N2_3.pdec_pcode])
  have h0 : Recovers (lawAt k u q j) (fun h => (pst k q j h, off k u q L R j h)) (dat k u q L R g i j) := by
    refine Edg.recovers_code ha hb hba hc hci (std_at j) (Edg.pf_aem S.toBase hE j) (dat_aem S i j)
      (D := {h | Good k u q L R e g j h ∧ (h ∈ act k u q i → h ∈ act k u q j →
        (L i h).groundIndex - (L j h).groundIndex = g i h - g j h)}) ((good_ae S j).and ((law_ac j).ae_le (hP i j))) ?_
    rintro h ⟨H, p⟩ h' ⟨H', p'⟩ he
    have he1 : pst k q j h = pst k q j h' := congrArg Prod.fst he
    have he2 : off k u q L R j h = off k u q L R j h' := congrArg Prod.snd he
    obtain ⟨r, m, T⟩ := same_at hs S H H' he1
    obtain ⟨r', m', T'⟩ := same_at hs S H' H he1.symm
    unfold dat
    by_cases h5 : tm k q i h ≤ tm k q j h
    · obtain ⟨k1, k2, k3, k4⟩ := T.marks i h5
      have k5 := (T.marks j le_rfl).2.2.2
      have h6 : tm k q i h' ≤ tm k q j h' := by rw [k1, T.time]; exact add_le_add_left (a := r) h5
      have hd : len k u q L R i h' = len k u q L R i h := by unfold len; rw [k2]
      have hA : winA (dsk k u q L R i h) ≤ winA (dsk k u q L R j h) := by
        show points (winA _) ⊆ points (winA _)
        rw [points_winA, points_winA]
        exact compl_subset_compl.2 (closure_mono (dsk_mono H h5))
      have hg : g i h' - g j h' = g i h - g j h := by rw [k4, k5]; ring
      have ho := off_same hA hd (by rw [p' (H'.early h6) H'.act, p (H.early h5) H.act, hg]) he2
      rw [ite_eq_left h5, ite_eq_left h6, k3, ho, hg]
    · have h6 : ¬ tm k q i h' ≤ tm k q j h' := fun h6 => h5 (by
        rw [(T'.marks i h6).1, T'.time]; exact add_le_add_left (a := r') h6)
      rw [ite_eq_right h5, ite_eq_right h6]
  have hφ : Measurable fun y : Bool × ((Curve × Patch) × ℤ) => if y.1 = true then some y.2 else none :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) (meas_some.comp measurable_snd) measurable_const
  refine rec_congr (rec_comp h0 hφ) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun h => ?_)
  unfold dat
  by_cases h5 : tm k q i h ≤ tm k q j h
  · simp [h5]
  · simp [h5]

end IGBlueprint.Lib.N34_5Fin.Rea

namespace IGBlueprint.Lib.N34_5Fin

open Rea

/-- **`ReadStep`.** -/
theorem readStep : ReadStep := fun hs _ _ _ _ _ _ _ S hP j =>
  ⟨read_one hs S j, read_two hs S j, fun i => read_three hs S hP i j⟩

end IGBlueprint.Lib.N34_5Fin
