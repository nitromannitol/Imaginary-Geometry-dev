import IGBlueprint.Lib.N62_7FinMea
import IGBlueprint.Lib.N62_7FinAsm

/-!
# Node 62.7: the chords of a random slit are measurable

`Vers`: measurable versions of the landing record, of the corners and of the field on a good event. `Vers.word`, `Vers.layer`,
`Vers.near`: the words, the layers and the lengths of the near banks. `meaStep : MeaStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical Real

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

/-- The side and the number of turns of a landing index. -/
def side (m : ℤ) : Side := if m ≤ 0 then .right else .left
def trn (m : ℤ) : ℕ := if m ≤ 0 then (-m).toNat else (m-1).toNat

/-- Measurable versions on the event `G`. -/
structure Vers (k : ℝ) (A : HField → Arrival) (G : Set HField) (n : HField → ℤ) (p : HField → ℝ) (u : Side → HField → ℝ)
    (U : HField → HField) : Prop where
  ev : MeasurableSet G
  mn : Measurable n
  mp : Measurable p
  mu : ∀ s, Measurable (u s)
  mU : Measurable U
  hk : ∀ g, (A g).k = k
  index : ∀ g ∈ G, (A g).index = n g
  seam : ∀ g ∈ G, (A g).seam = p g
  port : ∀ g ∈ G, ∀ s, (A g).port s = u s g
  field : ∀ g ∈ G, (A g).unzipped = U g
  pos : ∀ g ∈ G, 0 < (A g).width

section

variable {k : ℝ} {A : HField → Arrival} {G : Set HField} {n : HField → ℤ} {p : HField → ℝ} {u : Side → HField → ℝ}
  {U : HField → HField} (H : Vers k A G n p u U)
include H

theorem Vers.width {g : HField} (hg : g ∈ G) : (A g).width = u .right g - u .left g := by
  rw [← H.port g hg, ← H.port g hg]; rfl

theorem Vers.mw : Measurable fun g => u .right g - u .left g := (H.mu _).sub (H.mu _)

theorem Vers.chosen {g : HField} (hg : g ∈ G) : (A g).chosen = side (n g) := by
  unfold Arrival.chosen side; rw [H.index g hg]

theorem Vers.turns {g : HField} (hg : g ∈ G) : (A g).turns = trn (n g) := by
  unfold Arrival.turns trn; rw [H.index g hg]

theorem Vers.tilt {g : HField} (hg : g ∈ G) (j : ℕ) : (A g).tilt j = (trn (n g) - j : ℕ) * period k := by
  unfold Arrival.tilt; rw [H.turns hg, H.hk]

/-- **The words.** -/
theorem Vers.word (hR : ∀ m : ℤ, Rnd (G ∩ n ⁻¹' {m}) fun g => (A g).slitData) (j : ℕ) (m : ℤ) :
    ∃ W : HField → Word, Measurable W ∧ ∀ g ∈ G ∩ n ⁻¹' {m}, (A g).word j = W g := by
  set T : ℝ := (trn m - j : ℕ) * period k with hT
  have h1 := ((hR m).seen (side m) (H.mu (side m))).height T
  have h2 : Rnd (G ∩ n ⁻¹' {m}) fun g => if j < trn m then
      Arrival.intermediate k (u .right g - u .left g) ((seen (side m) (u (side m) g) (A g).slitData).withHeight T) else
      (seen (side m) (u (side m) g) (A g).slitData).withHeight T := by
    split_ifs
    · exact h1.inter k H.mw fun g hg => by rw [← H.width hg.1]; exact H.pos g hg.1
    · exact h1
  have h3 : Rnd (G ∩ n ⁻¹' {m}) fun g => (A g).data j := by
    refine h2.congr fun g hg => ?_
    have hm : n g = m := hg.2
    have e1 : (A g).viewedData (A g).chosen = seen (A g).chosen ((A g).port (A g).chosen) (A g).slitData := rfl
    unfold Arrival.data
    rw [e1, H.turns hg.1, H.width hg.1, H.tilt hg.1, H.port g hg.1, H.chosen hg.1, H.hk, hm]
  obtain ⟨W, hW, hWe⟩ := h3.word (H.ev.inter (H.mn (measurableSet_singleton m))) k
  refine ⟨W, hW, fun g hg => ?_⟩
  unfold Arrival.word
  rw [H.hk]; exact hWe g hg

/-- **The layers.** -/
theorem Vers.layer (j : ℕ) (m : ℤ) :
    ∃ V : HField → HField, Measurable V ∧ ∀ g ∈ G ∩ n ⁻¹' {m}, layer N43_3Fin.flip (A g) j = V g := by
  obtain ⟨Tf, hTf, hTfe⟩ := meas_targetF k
  set T : ℝ := (trn m - j : ℕ) * period k with hT
  have hf : Measurable fun g => moveField hWin (u (side m) g : ℂ) 0 (U g) := meas_moveF.comp (H.mU.prodMk (H.mu (side m)))
  have hv : Measurable fun g => (side m).select (N43_3Fin.flip (moveField hWin (u (side m) g : ℂ) 0 (U g)))
      (moveField hWin (u (side m) g : ℂ) 0 (U g)) := by
    unfold Side.select
    split_ifs
    · exact N43_3Fin.meas_flip.comp hf
    · exact hf
  have hsh := (ExtMillerWu.meas_shift T).comp hv
  have e1 : ∀ g ∈ G ∩ n ⁻¹' {m}, shift (viewed N43_3Fin.flip (A g) (A g).chosen) ((A g).tilt j) =
      shift ((side m).select (N43_3Fin.flip (moveField hWin (u (side m) g : ℂ) 0 (U g)))
        (moveField hWin (u (side m) g : ℂ) 0 (U g))) T := fun g hg => by
    have hm : n g = m := hg.2
    unfold viewed
    rw [H.tilt hg.1, H.port g hg.1, H.chosen hg.1, H.field g hg.1, hm]
  by_cases hj : j < trn m
  · refine ⟨_, hTf.comp (hsh.prodMk H.mw), fun g hg => ?_⟩
    have hm : n g = m := hg.2
    unfold N62_7Fin.layer
    rw [e1 g hg, H.turns hg.1, H.hk, hm, ite_eq_left hj, H.width hg.1]
    exact (hTfe _ _ (by rw [← H.width hg.1]; exact H.pos g hg.1)).symm
  · refine ⟨_, hsh, fun g hg => ?_⟩
    have hm : n g = m := hg.2
    unfold N62_7Fin.layer
    rw [e1 g hg, H.turns hg.1, hm, ite_eq_right hj]; rfl

/-- **The lengths of the near banks.** -/
theorem Vers.near (j : ℕ) (m : ℤ) : ∃ L : HField → ℝ, Measurable L ∧ ∀ g ∈ G ∩ n ⁻¹' {m}, nearLen (A g) j = L g := by
  have hN : Measurable fun g => (side m).sign * (p g - u (side m) g) := (H.mp.sub (H.mu (side m))).const_mul _
  have e1 : ∀ g ∈ G ∩ n ⁻¹' {m}, nearEnd (A g) = (side m).sign * (p g - u (side m) g) := fun g hg => by
    have hm : n g = m := hg.2
    unfold nearEnd; rw [H.chosen hg.1, H.port g hg.1, H.seam g hg.1, hm]
  by_cases hj : j < trn m
  · refine ⟨_, (H.mw.mul hN.neg).div (hN.add H.mw), fun g hg => ?_⟩
    have hm : n g = m := hg.2
    unfold nearLen
    rw [e1 g hg, H.turns hg.1, hm, ite_eq_left hj, H.width hg.1]; rfl
  · refine ⟨_, hN.neg, fun g hg => ?_⟩
    have hm : n g = m := hg.2
    unfold nearLen
    rw [e1 g hg, H.turns hg.1, hm, ite_eq_right hj]; rfl

end

/-- **The words, the layers and the chords are measurable.** -/
theorem meaStep : MeaStep := by
  intro k θ b z P h hP hk hb A hrec hunz hS j
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  -- measurable versions of the record and of the field, on a good event
  obtain ⟨G, hG, hGm, hGs⟩ := ((hS.and hrec.ae_eq_mk).and hunz.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hS' : ∀ g ∈ G, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).stem = (hrec.mk _ g).1 ∧
      (A g).index = (hrec.mk _ g).2.1 ∧ (A g).seam = (hrec.mk _ g).2.2 := fun g hg => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hGs g hg
    have h2 : (A g).record = hrec.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hp := (measurable_snd.comp measurable_snd).comp hrcm
  have hn := (measurable_fst.comp measurable_snd).comp hrcm
  obtain ⟨l, r, hl, hr, hlr, hR⟩ := rnd_slit (h := h) hb hGm (measurable_fst.comp hrcm) hp hS'
  have H : Vers k A G (fun g => (hrec.mk _ g).2.1) (fun g => (hrec.mk _ g).2.2) (fun s => s.select l r) (hunz.mk _) := by
    refine ⟨hGm, hn, hp, fun s => ?_, hunz.measurable_mk, fun g => rfl, fun g hg => (hS' g hg).2.2.1,
      fun g hg => (hS' g hg).2.2.2, fun g hg s => ?_, fun g hg => (hGs g hg).2, fun g hg => width_pos (hS' g hg).1⟩
    · cases s
      · exact hl
      · exact hr
    · cases s
      · exact (hlr g hg).1
      · exact (hlr g hg).2
  choose W hWm hWe using H.word hR j
  choose V hVm hVe using H.layer j
  choose L hLm hLe using H.near j
  constructor
  · refine ⟨fun g => L (hrec.mk _ g).2.1 g, glue hn hLm, ?_⟩
    filter_upwards [hG] with g hg using hLe _ g ⟨hg, rfl⟩
  · refine ⟨fun g => N47_2Fin.jointGraph ((k, W (hrec.mk _ g).2.1 g), V (hrec.mk _ g).2.1 g), ?_, ?_⟩
    · exact N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk (glue hn hWm)).prodMk (glue hn hVm))
    · filter_upwards [hG] with g hg
      show N47_2Fin.jointGraph ((k, (A g).word j), layer N43_3Fin.flip (A g) j) = _
      rw [hWe _ g ⟨hg, rfl⟩, hVe _ g ⟨hg, rfl⟩]

end IGBlueprint.Lib.N62_7Fin
