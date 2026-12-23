import IGBlueprint.Lib.N37_4FinGrpClk
import IGBlueprint.Lib.N27_6FinGeo

/-!
# Node 37.4: the visits of a face

`inFace_open`, `Vis`: the times of the visits of the second ray in a face and the cuts `entry`, `upto`. `clk_leaves`, `clk_stays`: if two
rays have the same part in a face, an increasing change of clock maps the visits of the one ray onto the visits of the other one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)

variable {U C : Window} {q q' : Ray} {n : ℕ}

theorem mem_inFace {t : ℝ} : t ∈ Ray.inFace U q C ↔ t ∈ Alive U q ∧ posAt U q t ∈ points C := by
  show Ray.live U q t ∧ Ray.atPoint U 0 q t ∈ points C ↔ _
  rw [N27_6Fin.atPoint_zero]; rfl

theorem inFace_open (h : Fine U q) : IsOpen (Ray.inFace U q C) := by
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  obtain ⟨h1, h2⟩ := mem_inFace.1 ht
  filter_upwards [(isOpen_alive h.walks).mem_nhds h1, (h.walks.continuousAt_pos h1).preimage_mem_nhds (C.isOpen.mem_nhds h2)] with s h3 h4
  exact mem_inFace.2 ⟨h3, h4⟩

theorem inFace_visit : Ray.inFace U q C ⊆ Ray.visitTimes U q C := fun _ ht => ⟨subset_closure ht, ht.1⟩

theorem visit_alive {t : ℝ} (ht : t ∈ Ray.visitTimes U q C) : t ∈ Alive U q := ht.2

/-- A lower bound of the visits of the open face is a lower bound of the visits. -/
theorem lower_visit {b : ℝ} (hb : ∀ t ∈ Ray.inFace U q C, b ≤ t) : ∀ t ∈ Ray.visitTimes U q C, b ≤ t := fun _ ht =>
  closure_minimal (s := Ray.inFace U q C) (t := Ici b) hb isClosed_Ici ht.1

theorem entry_none (h : ¬ BddBelow (Ray.visitTimes U q C)) : entry U q C = none := ite_eq_right h

theorem entry_some (h : BddBelow (Ray.visitTimes U q C)) : entry U q C = some (sInf (Ray.visitTimes U q C)) := ite_eq_left h

theorem of_entry {s : ℝ} (h : entry U q C = some s) : BddBelow (Ray.visitTimes U q C) ∧ s = sInf (Ray.visitTimes U q C) := by
  by_cases hb : BddBelow (Ray.visitTimes U q C)
  · rw [entry_some hb] at h; exact ⟨hb, (Option.some.inj h).symm⟩
  · rw [entry_none hb] at h; exact absurd h (by simp)

theorem inf_alive (he : Enters U q C) (hb : BddBelow (Ray.visitTimes U q C)) : sInf (Ray.visitTimes U q C) ∈ Alive U q := by
  obtain ⟨t, ht⟩ := he
  exact low_alive ht.1 (csInf_le hb (inFace_visit ht))

/-- The visits up to a time lie between the cuts. -/
theorem visit_Tm {t v : ℝ} (ht : t ∈ Ray.inFace U q C) (hv : t ≤ v) : t ∈ Tm (entry U q C) v := by
  by_cases hb : BddBelow (Ray.visitTimes U q C)
  · rw [entry_some hb]; exact mem_Icc.2 ⟨csInf_le hb (inFace_visit ht), hv⟩
  · rw [entry_none hb]; exact mem_Iic.2 hv

/-- An open visit begins strictly after the opening. -/
theorem inf_lt (h : Fine U q) {t : ℝ} (ht : t ∈ Ray.inFace U q C) (hb : BddBelow (Ray.visitTimes U q C)) :
    sInf (Ray.visitTimes U q C) < t := by
  obtain ⟨s, hs, hst⟩ := exists_below (inFace_open h) ht
  exact (csInf_le hb (inFace_visit hs)).trans_lt hst

/-- The windows of the exhaustion are nested. -/
theorem exh_mono (h : Fine U q) {i j : ℕ} (hij : i ≤ j) : points (exhauster U i) ⊆ points (exhauster U j) := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact ih.trans (subset_closure.trans (h.walks.nestedCl j))

theorem before_exit (h : Fine U q) {t : ℝ} (ht : t < Ray.endTime U q n) : posAt U q t ∈ points (exhauster U n) := by
  rw [(h.walks.read ht.le).2]
  exact (h.walks.cons n).1.2.1 t ht

theorem at_exit (h : Fine U q) : posAt U q (Ray.endTime U q n) ∉ points (exhauster U n) := by
  rw [(h.walks.read (le_refl (Ray.endTime U q n))).2]
  exact (h.walks.cons n).1.1

/-- **The cut of an unfinished visit.** -/
theorem upto_stays (h : Fine U q) (he : Enters U q C) (hl : ¬ Leaves U q C) :
    upto U q C n ∈ Alive U q ∧ Ray.endTime U q n ≤ upto U q C n ∧ ∀ s, entry U q C = some s → s ≤ upto U q C n := by
  by_cases hb : BddBelow (Ray.visitTimes U q C)
  · set s := sInf (Ray.visitTimes U q C) with hs
    set S : Set ℝ := {t | s ≤ t ∧ Ray.live U q t ∧ Ray.atPoint U 0 q t ∉ points (exhauster U n)} with hS
    have hu : upto U q C n = sInf S := by
      unfold upto; rw [ite_eq_right hl, ite_eq_left hb]
    have hsa : s ∈ Alive U q := inf_alive he hb
    obtain ⟨j, hj⟩ := h.walks.level hsa
    have hne : S.Nonempty := by
      refine ⟨Ray.endTime U q (max n j), ⟨(hj.trans_le (h.walks.past (le_max_right n j)).1).le, endTime_alive _, ?_⟩⟩
      rw [N27_6Fin.atPoint_zero]
      exact fun h1 => at_exit h (exh_mono h (le_max_left n j) h1)
    have hbS : BddBelow S := ⟨s, fun t ht => ht.1⟩
    obtain ⟨t, ht⟩ := hne
    rw [hu]
    refine ⟨low_alive ht.2.1 (csInf_le hbS ht), le_csInf ⟨t, ht⟩ fun r hr => ?_, fun r hr => ?_⟩
    · by_contra h1
      refine hr.2.2 ?_
      rw [N27_6Fin.atPoint_zero]
      exact before_exit h (not_le.1 h1)
    · rw [(of_entry hr).2]; exact le_csInf ⟨t, ht⟩ fun r hr => hr.1
  · have hu : upto U q C n = Ray.endTime U q n := by
      unfold upto; rw [ite_eq_right hl, ite_eq_right hb]
    rw [hu]
    exact ⟨endTime_alive n, le_rfl, fun s hs => absurd (of_entry hs).1 hb⟩

/-- **The cut of a finished visit.** -/
theorem upto_leaves (h : Fine U q) (he : Enters U q C) (hl : Leaves U q C) :
    upto U q C n ∈ Alive U q ∧ (∀ t ∈ Ray.inFace U q C, t ≤ upto U q C n) ∧ ∀ s, entry U q C = some s → s < upto U q C n := by
  have hu : upto U q C n = sSup (Ray.visitTimes U q C) := ite_eq_left hl
  obtain ⟨m, hm⟩ := hl
  rw [hu, hm.csSup_eq]
  refine ⟨hm.1.2, fun t ht => hm.2 (inFace_visit ht), fun s hs => ?_⟩
  obtain ⟨t, ht⟩ := he
  obtain ⟨hb, rfl⟩ := of_entry hs
  exact (inf_lt h ht hb).trans_le (hm.2 (inFace_visit ht))

theorem leaves_iff (hr : resp U q C = resp U q' C) : Leaves U q C ↔ Leaves U q' C := by
  have h1 : decide (Leaves U q C) = decide (Leaves U q' C) := congrArg Response.closed hr
  constructor
  · intro h; exact of_decide_eq_true (h1 ▸ decide_eq_true h)
  · intro h; exact of_decide_eq_true (h1.symm ▸ decide_eq_true h)

theorem pieces_eq (hr : resp U q C = resp U q' C) (n : ℕ) :
    Ray.betweenCuts U q (entry U q C) (upto U q C n) = Ray.betweenCuts U q' (entry U q' C) (upto U q' C n) :=
  congrFun (congrArg Response.pieces hr) n

/-- Restriction of a change of clock to the visits before the cuts. -/
theorem clk_visits {S S' : Set ℝ} {φ : ℝ → ℝ} {v v' : ℝ} (hv : v ∈ Alive U q) (hv' : v' ∈ Alive U q')
    (hm : StrictMonoOn φ (Tm (entry U q C) v)) (hi : φ '' Tm (entry U q C) v = Tm (entry U q' C) v')
    (he : ∀ t ∈ Tm (entry U q C) v, posAt U q' (φ t) = posAt U q t)
    (hS : ∀ t ∈ Ray.inFace U q C ∩ S, t ≤ v) (hS' : ∀ t ∈ Ray.inFace U q' C ∩ S', t ≤ v')
    (hSS : ∀ t ∈ Tm (entry U q C) v, t ∈ S ↔ φ t ∈ S') :
    StrictMonoOn φ (Ray.inFace U q C ∩ S) ∧ φ '' (Ray.inFace U q C ∩ S) = Ray.inFace U q' C ∩ S' ∧
      ∀ t ∈ Ray.inFace U q C ∩ S, posAt U q' (φ t) = posAt U q t := by
  have hsub : ∀ t ∈ Ray.inFace U q C ∩ S, t ∈ Tm (entry U q C) v := fun t ht => visit_Tm ht.1 (hS t ht)
  refine ⟨hm.mono hsub, Subset.antisymm ?_ fun w hw => ?_, fun t ht => he t (hsub t ht)⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : φ t ∈ Tm (entry U q' C) v' := hi ▸ mem_image_of_mem φ (hsub t ht)
    refine ⟨mem_inFace.2 ⟨low_alive hv' (Tm_le h1), ?_⟩, (hSS t (hsub t ht)).1 ht.2⟩
    rw [he t (hsub t ht)]; exact (mem_inFace.1 ht.1).2
  · have h1 : w ∈ φ '' Tm (entry U q C) v := by rw [hi]; exact visit_Tm hw.1 (hS' w hw)
    obtain ⟨t, ht, rfl⟩ := h1
    refine ⟨t, ⟨mem_inFace.2 ⟨low_alive hv (Tm_le ht), ?_⟩, (hSS t ht).2 hw.2⟩, rfl⟩
    rw [← he t ht]; exact (mem_inFace.1 hw.1).2

/-- **A finished visit.** -/
theorem clk_leaves (h : Fine U q) (h' : Fine U q') (he : Enters U q C) (he' : Enters U q' C) (hl : Leaves U q C)
    (hr : resp U q C = resp U q' C) : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Ray.inFace U q C) ∧ φ '' Ray.inFace U q C = Ray.inFace U q' C ∧
      ∀ t ∈ Ray.inFace U q C, posAt U q' (φ t) = posAt U q t := by
  obtain ⟨h1, h2, h3⟩ := upto_leaves (n := 0) h he hl
  obtain ⟨h1', h2', h3'⟩ := upto_leaves (n := 0) h' he' ((leaves_iff hr).1 hl)
  obtain ⟨φ, k1, k2, k3⟩ := clk_of_cuts h h' h1 h1' h3 h3' (pieces_eq hr 0)
  have := clk_visits (S := univ) (S' := univ) h1 h1' k1 k2 k3 (fun t ht => h2 t ht.1) (fun t ht => h2' t ht.1) fun _ _ => by simp
  rw [inter_univ, inter_univ] at this
  exact ⟨φ, this⟩

/-- A part which does not move is not the moving part of another ray. -/
theorem cuts_triv (h : Fine U q) (h' : Fine U q') {u v' : ℝ} {o' : Option ℝ} (hu : u ∈ Alive U q) (hv' : v' ∈ Alive U q')
    (he : Ray.betweenCuts U q (some u) u = Ray.betweenCuts U q' o' v') : ∃ s', o' = some s' ∧ ¬ s' < v' := by
  by_contra! hc
  rw [cut_some h hu le_rfl] at he
  obtain ⟨φ, h1⟩ := exists_clocked (mid_cont h hu le_rfl)
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (Curve.ofFun (midF U q u u)).run r = pt (posAt U q u) := fun r hr => by
    obtain ⟨w, hw, rfl⟩ := h1.surj hr
    rw [h1.run w hw]; unfold midF; congr 2; ring
  have key : ∀ G : ℝ → Sph, ContinuousOn G (Icc 0 1) → Moves G → Curve.ofFun (midF U q u u) = Curve.ofFun G → False := by
    intro G hG hmG heG
    obtain ⟨ψ, h2⟩ := exists_clocked hG
    have h3 : ∀ r ∈ Icc (0 : ℝ) 1, G r = pt (posAt U q u) := fun r hr => by
      rw [← h2.run r hr, ← heG]; exact hrun _ (h2.maps hr)
    obtain ⟨c, hc, hne⟩ := hmG 0 1 le_rfl one_pos le_rfl
    exact hne ((h3 c hc).trans (h3 0 ⟨le_rfl, zero_le_one⟩).symm)
  cases o' with
  | none => exact key _ (head_cont h' hv') (head_moves h' hv') (by rw [he, cut_none h' hv' (head_cont h' hv')])
  | some s' =>
    have hs' := hc s' rfl
    exact key _ (mid_cont h' hv' hs'.le) (mid_moves h' hv' hs') (by rw [he, cut_some h' hv' hs'.le])

/-- **An unfinished visit, up to its cut.** -/
theorem clk_stays (h : Fine U q) (h' : Fine U q') (he : Enters U q C) (he' : Enters U q' C) (hl : ¬ Leaves U q C)
    (hr : resp U q C = resp U q' C) (n : ℕ) : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Ray.inFace U q C ∩ Iio (upto U q C n)) ∧
      φ '' (Ray.inFace U q C ∩ Iio (upto U q C n)) = Ray.inFace U q' C ∩ Iio (upto U q' C n) ∧
      ∀ t ∈ Ray.inFace U q C ∩ Iio (upto U q C n), posAt U q' (φ t) = posAt U q t := by
  obtain ⟨h1, -, h3⟩ := upto_stays (n := n) h he hl
  obtain ⟨h1', -, h3'⟩ := upto_stays (n := n) h' he' fun hx => hl ((leaves_iff hr).2 hx)
  have hp := pieces_eq hr n
  have empty : ∀ {r : Ray} {s v : ℝ}, entry U r C = some s → ¬ s < v → Ray.inFace U r C ∩ Iio v = ∅ := by
    intro r s v hs hsv
    refine eq_empty_iff_forall_notMem.2 fun t ht => hsv ?_
    obtain ⟨hb, rfl⟩ := of_entry hs
    exact (csInf_le hb (inFace_visit ht.1)).trans_lt ht.2
  by_cases hd : ∀ s, entry U q C = some s → s < upto U q C n
  · by_cases hd' : ∀ s, entry U q' C = some s → s < upto U q' C n
    · obtain ⟨φ, k1, k2, k3⟩ := clk_of_cuts h h' h1 h1' hd hd' hp
      have hend : upto U q C n ∈ Tm (entry U q C) (upto U q C n) := mem_Tm_end h3
      have hφ : φ (upto U q C n) = upto U q' C n := by
        refine le_antisymm (Tm_le (o := entry U q' C) (k2 ▸ mem_image_of_mem φ hend)) ?_
        have h4 : upto U q' C n ∈ φ '' Tm (entry U q C) (upto U q C n) := by rw [k2]; exact mem_Tm_end h3'
        obtain ⟨t, ht, h5⟩ := h4
        rw [← h5]; exact k1.monotoneOn ht hend (Tm_le ht)
      refine ⟨φ, clk_visits h1 h1' k1 k2 k3 (fun t ht => ht.2.le) (fun t ht => ht.2.le) fun t ht => ?_⟩
      rw [mem_Iio, mem_Iio, ← hφ]
      exact (k1.lt_iff_lt ht hend).symm
    · exfalso
      push Not at hd'
      obtain ⟨s', hs', hle⟩ := hd'
      have heq : s' = upto U q' C n := le_antisymm (h3' s' hs') hle
      rw [hs', heq] at hp
      obtain ⟨s, hs, hns⟩ := cuts_triv h' h h1' h1 hp.symm
      exact hns (hd s hs)
  · push Not at hd
    obtain ⟨s, hs, hle⟩ := hd
    have heq : s = upto U q C n := le_antisymm (h3 s hs) hle
    have hp' := hp
    rw [hs, heq] at hp'
    obtain ⟨s', hs', hns⟩ := cuts_triv h h' h1 h1' hp'
    rw [empty hs (not_lt.2 hle), empty hs' hns]
    exact ⟨id, fun x hx => absurd hx (notMem_empty x), image_empty _, fun x hx => absurd hx (notMem_empty x)⟩

end IGBlueprint.Lib.N37_4Fin
