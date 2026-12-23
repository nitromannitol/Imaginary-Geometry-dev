import IGBlueprint.Lib.N42_4FinIns
import IGBlueprint.Lib.N42_4FinNxt

/-!
# Node 42.4: a line in a gap is a program on an arc

`flw_of`: if the line of a plan has no change before the entry of a gap, then in the gap it is a program which runs along the arc
of the line, with its cuts at the changes of the plan.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk lineArc lineArc_mid between_eq precedes_iff packed_eq)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.StrictPlan (line follows)

variable {p : Seed} {u : StrictPlan} {l : Lens} {h : PlaneField} {S S' : ℝ} {T : ℕ → OwnTest}

/-- The arc time of a time. -/
def ck (x : ℝ) : ℝ := (N29_5Fin.exists_lt x).choose

theorem ck_mem (x : ℝ) : ck x ∈ Ioo (0 : ℝ) 1 := (N29_5Fin.exists_lt x).choose_spec.1

theorem lt_ck (x : ℝ) : N29_5Fin.lt (ck x) = x := (N29_5Fin.exists_lt x).choose_spec.2

theorem ck_lt : N29_5Fin.lt '' Ioo 0 1 = univ ∧ StrictMono ck := by
  refine ⟨eq_univ_of_forall fun x => ⟨ck x, ck_mem x, lt_ck x⟩, fun x y hxy => ?_⟩
  by_contra h
  have h1 := N29_5Fin.lt_strictMono.monotoneOn (ck_mem y) (ck_mem x) (not_lt.1 h)
  rw [lt_ck, lt_ck] at h1
  exact absurd hxy (not_lt.2 h1)

theorem ck_arc (f : ℝ → ℂ) (x : ℝ) : lineArc f (ck x) = pk (f x) := by rw [lineArc_mid (ck_mem x), lt_ck]

theorem ck_of {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ck (N29_5Fin.lt t) = t :=
  N29_5Fin.lt_strictMono.injOn (ck_mem _) ht (lt_ck _)

/-- The parameters of the changes before the end of the gap. -/
def cuts (stages : Instructions) (S' : ℝ) : List ℝ := (stages.map fun x => ck x.2).filter fun t => decide (t < S')

theorem gam_start (hv : l.valid) {f : ℝ → ℂ} (C : Crs l f S S') : Gam l f S = pt 0 := by
  have h1 : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  exact ((C.eq_gam hv C.hS h1 C.entry).2).symm

theorem flw_of (hv : l.valid) (hL : ProperLine (line u p h).pos) (C : Crs l (line u p h).pos S S') (hf : follows u p l h T)
    (hst : ∀ x ∈ (run u p h).stages, S < ck x.2) :
    Flw p.q (ins u T 0) (l.field p 0 h) (Gam l (line u p h).pos) S S' (cuts (run u p h).stages S') := by
  set L := (line u p h).pos with hLd
  have hpk : ∀ x, packed (L x) = pt (lineArc L (ck x)) := fun x => by rw [ck_arc]; rfl
  have hent : ∀ x, S < ck x → ¬ (line u p h).packedLine.precedes (packed (L x)) l.entry := fun x hx hpr => by
    rw [hpk, C.entry] at hpr
    exact absurd ((precedes_iff hL (Ioo_subset_Icc_self (ck_mem x)) C.hS).1 hpr) (not_le.2 hx)
  have hmem : ∀ x, S < ck x → (packed (L x) ∈ ((line u p h).packedLine.between l.entry l.exit).openTrace ↔ ck x < S') := fun x hx => by
    rw [hpk, C.entry, C.exit, (between_eq hL C.hS C.hS' C.lt).2]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
      rw [← N29_5Fin.lineArc_injOn hL (C.sub (Ioo_subset_Icc_self hy)) (Ioo_subset_Icc_self (ck_mem x)) (OnePoint.coe_injective he)]
      exact hy.2
    · exact fun h => ⟨_, ⟨ck x, ⟨hx, h⟩, rfl⟩, rfl⟩
  have hn : (((run u p h).stages.map fun x => packed (L x.2)).filter fun z =>
      decide ((line u p h).packedLine.precedes z l.entry)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact fun hd => hent _ (hst x hx) (of_decide_eq_true hd)
  have hmk : (((run u p h).stages.map fun x => packed (L x.2)).filter fun z =>
      decide (z ∈ ((line u p h).packedLine.between l.entry l.exit).openTrace)) =
        (cuts (run u p h).stages S').map fun U => pt (lineArc L U) := by
    unfold cuts
    rw [List.filter_map, List.filter_map, List.map_map]
    have e : (fun x : ℝ × ℝ => packed (L x.2)) = (fun U => pt (lineArc L U)) ∘ fun x => ck x.2 := funext fun x => hpk x.2
    rw [← e]
    congr 1
    refine List.filter_congr fun x hx => ?_
    exact decide_eq_decide.2 (hmem _ (hst x hx))
  unfold follows at hf
  dsimp only at hf
  rw [hn, hmk] at hf
  obtain ⟨h1, h2, h3⟩ := hf
  have hU : ∀ x ∈ cuts (run u p h).stages S', x ∈ Ioo S S' := fun x hx => by
    obtain ⟨h4, h5⟩ := List.mem_filter.1 hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h4
    exact ⟨hst y hy, of_decide_eq_true h5⟩
  refine ⟨C.cont hv hL, C.inj hv hL, ?_, ?_, ?_, ?_⟩
  · rintro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨le_rfl, C.lt⟩
    · exact ⟨(hU x hx).1.le, (hU x hx).2⟩
  · intro i hi
    rcases i with - | i
    · refine ⟨rfl, ?_⟩
      rw [List.getElem_cons_zero, Icc_self, image_singleton, gam_start hv C]
      show (Curve.const (realPt 0)).trace = _
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact N5_2Fin.run_const (q := realPt 0) (F := fun _ => realPt 0) (fun _ => rfl) t ht
      · rintro _ rfl
        exact ⟨0, unitInterval.zero_mem, N5_2Fin.run_const (q := realPt 0) (F := fun _ => realPt 0) (fun _ => rfl) 0 unitInterval.zero_mem⟩
    · have hi' : i < (cuts (run u p h).stages S').length := by simpa using hi
      obtain ⟨a1, a2⟩ := h1 ⟨i, by rw [List.length_map]; exact hi'⟩
      refine ⟨a1, ?_⟩
      rw [List.getElem_cons_succ]
      have h6 := hU _ (List.getElem_mem hi')
      have h7 := C.part hv hL ⟨h6.1, h6.2.le⟩
      rw [← h7]
      refine (congrArg Curve.trace a2).trans ?_
      simp only [List.get_eq_getElem, List.getElem_map]
      rfl
  · rw [List.length_map] at h2
    exact h2
  · rw [List.length_map] at h3
    rw [← C.whole hv hL]
    exact congrArg Curve.trace h3

end IGBlueprint.Lib.N42_4Fin
