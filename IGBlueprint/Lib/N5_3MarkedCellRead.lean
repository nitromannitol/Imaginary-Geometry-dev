import IGBlueprint.Lib.N5_3MarkedCellIndex
import IGBlueprint.Lib.N5_3MarkedWordKernel

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2

def markedFieldCode (k : ℝ) (s : Side) : BankMap × HField → HField :=
  (exists_pocket_field_code k s).choose

theorem measurable_markedFieldCode (k : ℝ) (s : Side) : Measurable (markedFieldCode k s) :=
  (exists_pocket_field_code k s).choose_spec.1

private theorem markedFieldCode_spec (k : ℝ) {c : Curve} (hc : c.Simple ∧ halfChord c)
    {n : ℕ} (hn : markValid c n) (H : HField) :
    markedFieldCode k (markedSide n) (markChart n c,H) = (incident c (rationalMark n)).inPocket k H :=
  (exists_pocket_field_code k (markedSide n)).choose_spec.2 _ _ _
    (marked_incident_spec hc hn).1 (marked_incident_side hc hn) (markChart_spec hc hn) H

def markedRead (k d : ℝ) (side : Side) (l : MarkLabel) (z : (Curve × Curve) × HField) : HField :=
  if markedSide l.1 = side then
    match l.2 with
    | none => 0
    | some m => markedFieldCode k (markedSide m)
      (markChart m (markedBranch l.1 z.1),markedFieldCode k (markedSide l.1) (markChart l.1 z.1.1,shift z.2 (-d)))
  else markedFieldCode k (markedSide l.1) (markChart l.1 z.1.1,z.2)

def markedWord (k d b : ℝ) (w : Word) (side : Side) (l : MarkLabel) (z : Curve × Curve) : Word :=
  if markedSide l.1 = side then
    match l.2 with
    | none => Word.adjacent 0 0
    | some m => bankWord (markedSide m) (bankWord (markedSide l.1) (w.more (d/lam k) (-(d/lam k))) b
      (markChart l.1 z.1)) (-2) (markChart m (markedBranch l.1 z))
  else bankWord (markedSide l.1) w (-2) (markChart l.1 z.1)

theorem measurable_markedRead (k d : ℝ) (side : Side) (l : MarkLabel) : Measurable (markedRead k d side l) := by
  let A := (Curve × Curve) × HField
  let M : A → BankMap := fun z => markChart l.1 z.1.1
  have hM : Measurable M := (measurable_markChart l.1).comp measurable_fst.fst
  unfold markedRead
  by_cases hs : markedSide l.1 = side
  · simp only [if_pos hs]
    cases hL : l.2 with
    | none => exact measurable_const
    | some m =>
      have hB : Measurable (markedBranch l.1 ∘ (Prod.fst : A → Curve × Curve)) :=
        (measurable_markedBranch l.1).comp measurable_fst
      have hC : Measurable (markChart m ∘ markedBranch l.1 ∘ (Prod.fst : A → Curve × Curve)) :=
        (measurable_markChart m).comp hB
      have hsh : Measurable (fun H : HField => shift H (-d)) := N25_2.measurable_add_fld _
      have hF : Measurable (markedFieldCode k (markedSide l.1) ∘ (fun z : A => (M z,shift z.2 (-d)))) :=
        (measurable_markedFieldCode _ _).comp (hM.prodMk (hsh.comp measurable_snd))
      change Measurable (markedFieldCode k (markedSide m) ∘ (fun z : A =>
        ((markChart m ∘ markedBranch l.1 ∘ Prod.fst) z,
          (markedFieldCode k (markedSide l.1) ∘ (fun z : A => (M z,shift z.2 (-d)))) z)))
      exact (measurable_markedFieldCode _ _).comp (hC.prodMk hF)
  · simp only [if_neg hs]
    exact (measurable_markedFieldCode _ _).comp (hM.prodMk measurable_snd)

theorem measurable_markedWord (k d b : ℝ) (w : Word) (side : Side) (l : MarkLabel) :
    Measurable (markedWord k d b w side l) := by
  let M : Curve × Curve → BankMap := fun z => markChart l.1 z.1
  have hM : Measurable M := (measurable_markChart l.1).comp measurable_fst
  unfold markedWord
  by_cases hs : markedSide l.1 = side
  · simp only [if_pos hs]
    cases hL : l.2 with
    | none => exact measurable_const
    | some m =>
      have hC : Measurable (markChart m ∘ markedBranch l.1) :=
        (measurable_markChart m).comp (measurable_markedBranch l.1)
      have hW : Measurable (bankWord (markedSide l.1) (w.more (d/lam k) (-(d/lam k))) b ∘ M) :=
        (measurable_bankWord _ _ _).comp hM
      change Measurable ((fun z : BankMap × Word => bankWord (markedSide m) z.2 (-2) z.1) ∘
        (fun z => ((markChart m ∘ markedBranch l.1) z,(bankWord (markedSide l.1) (w.more (d/lam k) (-(d/lam k))) b ∘ M) z)))
      exact (measurable_bankWord_joint _ _).comp (hC.prodMk hW)
  · simp only [if_neg hs]
    exact (measurable_bankWord _ _ _).comp hM

theorem markedRead_spec {k d : ℝ} {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : Pasted c y side)
    {l : MarkLabel} {a : CellLabels c y side} (h : markCorresponds l a) (H : HField) :
    markedRead k d side l ((c,y),H) = cellRead k d a H := by
  obtain ⟨hn,hp,ha⟩ := h
  let p := allRepresentative a.1
  change p = _ at hp
  have hps : p.side = markedSide l.1 := by rw [hp]; exact marked_incident_side hc hn.1
  by_cases hs : p.side = side
  · have hs' := hps.symm.trans hs
    rw [dif_pos hs] at ha
    obtain ⟨m,hm,hM,hq⟩ := ha
    let q := allRepresentative (cellInner a.1 hs a.2)
    change q = _ at hq
    obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry (all_rep_info a.1).1 hy.2.1
      (hy.2.2.2.1 _ (all_rep_info a.1).1 hs)
    have hcB : (p.branch y).Simple ∧ halfChord (p.branch y) := ⟨hB,h₀,h₁,hT⟩
    have hbranch : markedBranch l.1 (c,y) = p.branch y := (markedBranch_spec hc hy hn.1 hs').trans (congrArg (fun p : Pocket => p.branch y) hp.symm)
    unfold markedRead
    rw [if_pos hs',hm]
    change markedFieldCode k (markedSide m) (markChart m (markedBranch l.1 (c,y)),
      markedFieldCode k (markedSide l.1) (markChart l.1 c,shift H (-d))) = _
    rw [hbranch,markedFieldCode_spec k hc hn.1,←hp,markedFieldCode_spec k hcB hM.1,←hq]
    simp [cellRead,firstCellRead,innerCellRead,hs,p,q]
  · have hs' : markedSide l.1 ≠ side := fun hh => hs (hps.trans hh)
    unfold markedRead
    rw [if_neg hs']
    change markedFieldCode k (markedSide l.1) (markChart l.1 c,H) = _
    rw [markedFieldCode_spec k hc hn.1,←hp]
    simp [cellRead,firstCellRead,innerCellRead,hs,p]

theorem markedWord_spec {k d b : ℝ} {w v : Word} (hk : 0 < k) (hw : w.legal) (hv : v.legal)
    (hd : DiffBy k d w v) (hb : -2 < b)
    {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hy : Pasted c y side)
    {l : MarkLabel} {a : CellLabels c y side} (h : markCorresponds l a) :
    markedWord k d b w side l (c,y) = cellWord k d b w a := by
  obtain ⟨hn,hp,ha⟩ := h
  let p := allRepresentative a.1
  change p = _ at hp
  have hps : p.side = markedSide l.1 := by rw [hp]; exact marked_incident_side hc hn.1
  have hchart : EqOn (fillChart (markChart l.1 c)) p.chart (closure half) := by rw [hp]; exact markChart_spec hc hn.1
  by_cases hs : p.side = side
  · have hs' := hps.symm.trans hs
    rw [dif_pos hs] at ha
    obtain ⟨m,hm,hM,hq⟩ := ha
    let q := allRepresentative (cellInner a.1 hs a.2)
    change q = _ at hq
    obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry (all_rep_info a.1).1 hy.2.1
      (hy.2.2.2.1 _ (all_rep_info a.1).1 hs)
    have hcB : (p.branch y).Simple ∧ halfChord (p.branch y) := ⟨hB,h₀,h₁,hT⟩
    have hbranch : markedBranch l.1 (c,y) = p.branch y := (markedBranch_spec hc hy hn.1 hs').trans (congrArg (fun p : Pocket => p.branch y) hp.symm)
    have hqs : q.side = markedSide m := by rw [hq]; exact marked_incident_side hcB hM.1
    have hchartQ : EqOn (fillChart (markChart m (p.branch y))) q.chart (closure half) := by rw [hq]; exact markChart_spec hcB hM.1
    obtain ⟨hu,_,_,_⟩ := shifted_word_cum hk hw.1 hv hd
    have hU := (pocketWord_legal_reads (all_rep_info a.1).1 (pocket_atReal_strictMono (all_rep_info a.1).1) hu hb).1
    unfold markedWord
    rw [if_pos hs',hm]
    change bankWord (markedSide m) (bankWord (markedSide l.1) (w.more (d/lam k) (-(d/lam k))) b (markChart l.1 c))
      (-2) (markChart m (markedBranch l.1 (c,y))) = _
    rw [hbranch,bankWord_eq (all_rep_info a.1).1 hps hchart hu.1,bankWord_eq (all_rep_info (cellInner a.1 hs a.2)).1 hqs hchartQ hU.1]
    rw [cellWord,dif_pos hs]
    rfl
  · have hs' : markedSide l.1 ≠ side := fun hh => hs (hps.trans hh)
    unfold markedWord
    rw [if_neg hs']
    change bankWord (markedSide l.1) w (-2) (markChart l.1 c) = _
    rw [bankWord_eq (all_rep_info a.1).1 hps hchart hw.1,cellWord,dif_neg hs]

end IGBlueprint.Lib.N5_3
