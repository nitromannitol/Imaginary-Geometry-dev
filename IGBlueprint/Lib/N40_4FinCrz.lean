import IGBlueprint.Lib.N40_4FinChn
import IGBlueprint.Lib.N40_4FinGcr

/-!
# Node 40.4: the arc of the line and the crossing of the ray

`cr_times`: the times at which the ray is in the gap are the arc times between entry and exit, and the points of the crossing are the
points `Gam` of the arc. `pcs_of`: a switched path which has reached all changes up to the `i`-th is cut at the times of these changes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Fin (Run)
open IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N29_5Fin (lineArc pk)
open IGBlueprint.Lib.N42_4Fin (Crs Gam ck_arc gam_start gam_eq ins Fair stg)

variable {p : Seed} {u v : StrictPlan} {l : Lens} {h : PlaneField} {d : Walls} {S S' R R' : ℝ} {i : ℕ} {T : ℕ → OwnTest}

/-- The arc time of a ray time. -/
abbrev at' (t : ℝ) : ℝ := N42_4Fin.ck t

theorem lens_ok (B : Btw v p d h) (hl : l.occupied p d) : N29_7Fin.LiftOK l :=
  (N29_7Fin.exists_walls B.ha B.hc hl.1.1 hl.1.2.2).1

theorem gam_end (hv : l.valid) {f : ℝ → ℂ} (C : Crs l f S S') : Gam l f S' = pole :=
  ((C.eq_gam hv C.hS' N4_5.pole_mem_closure_half C.exit).2).symm

theorem cr_times (B : Btw v p d h) (hl : l.occupied p d) (C : Crs l (line v p h).pos S S') (t : ℝ) :
    (t ∈ timesIn l (run v p h).e ↔ at' t ∈ Ioo S S') ∧
      (t ∈ timesIn l (run v p h).e → pt (posIn l (run v p h).e t) = Gam l (line v p h).pos (at' t)) := by
  have O := lens_ok B hl
  have hv := hl.1.1
  have ha : at' t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (N42_4Fin.ck_mem t)
  have harc : pt (lineArc (line v p h).pos (at' t)) = pt (pk ((run v p h).e.tipLog t)) := by rw [ck_arc, B.pos]
  have key : ∀ z ∈ closure H \ {0}, l.liftMap z = (run v p h).e.tipLog t → at' t ∈ Ioo S S' ∧ pt z = Gam l (line v p h).pos (at' t) := by
    intro z hz e
    have h1 : l.chart (pt z) = pt (lineArc (line v p h).pos (at' t)) := by rw [harc, O.chart z hz, e]
    obtain ⟨h2, h3⟩ := C.eq_gam hv ha (N4_5.pt_mem_closure_half (im_nonneg_cl hz.1)) h1
    refine ⟨⟨lt_of_le_of_ne h2.1 fun h => ?_, lt_of_le_of_ne h2.2 fun h => ?_⟩, h3⟩
    · rw [← h, gam_start hv C] at h3; exact hz.2 (OnePoint.coe_injective h3)
    · rw [h, gam_end hv C] at h3; exact absurd h3 (OnePoint.coe_ne_infty _)
  have h2 : t ∈ timesIn l (run v p h).e → posIn l (run v p h).e t ∈ closure H \ {0} ∧ l.liftMap (posIn l (run v p h).e t) = (run v p h).e.tipLog t :=
    fun ht => ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩
  refine ⟨⟨fun ht => (key _ (h2 ht).1 (h2 ht).2).1, fun ht => ?_⟩, fun ht => (key _ (h2 ht).1 (h2 ht).2).2⟩
  have h3 := C.spec hv (Ioo_subset_Icc_self ht)
  have h4 : Gam l (line v p h).pos (at' t) ≠ pole := fun h => by
    rw [← gam_end hv C] at h
    exact ht.2.ne (C.inj hv B.hb (Ioo_subset_Icc_self ht) ⟨C.lt.le, le_rfl⟩ h)
  have h5 : Gam l (line v p h).pos (at' t) ≠ pt 0 := fun h => by
    rw [← gam_start hv C] at h
    exact ht.1.ne' (C.inj hv B.hb (Ioo_subset_Icc_self ht) ⟨le_rfl, C.lt.le⟩ h)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h4
  have hz : pt z = Gam l (line v p h).pos (at' t) := hz
  rw [← hz] at h3 h5
  have hz' : z ∈ closure H \ {0} := ⟨N29_7Fin.mem_clH.2 (N9_3Fin.im_nonneg_of_mem h3.1), fun h => h5 (by rw [h])⟩
  refine ⟨z, hz', ?_⟩
  have h6 := h3.2
  rw [harc, O.chart z hz'] at h6
  exact N29_5Fin.pk_injective (OnePoint.coe_injective h6)

/-- A first part of the arc. -/
theorem cr_part (B : Btw v p d h) (hl : l.occupied p d) (C : Crs l (line v p h).pos S S') {t : ℝ} (ht : t ∈ timesIn l (run v p h).e) :
    Gam l (line v p h).pos '' Icc S (at' t) =
      insert (pt 0) ((fun r => pt (posIn l (run v p h).e r)) '' (timesIn l (run v p h).e ∩ Iic t)) := by
  have hv := hl.1.1
  have h1 := (cr_times B hl C t).1.1 ht
  apply subset_antisymm
  · rintro _ ⟨V, hV, rfl⟩
    rcases eq_or_lt_of_le hV.1 with h | h
    · rw [← h, gam_start hv C]; exact Or.inl rfl
    · have h2 : V ∈ Ioo (0 : ℝ) 1 := ⟨C.hS.1.trans_lt h, (hV.2.trans_lt (N42_4Fin.ck_mem t).2)⟩
      obtain ⟨r, hr⟩ : ∃ r, at' r = V := ⟨_, N42_4Fin.ck_of h2⟩
      subst hr
      have h3 := (cr_times B hl C r).1.2 ⟨h, hV.2.trans_lt h1.2⟩
      refine Or.inr ⟨r, ⟨h3, ?_⟩, (cr_times B hl C r).2 h3⟩
      exact N42_4Fin.ck_lt.2.le_iff_le.1 hV.2
  · rintro _ (rfl | ⟨r, ⟨h2, h3⟩, rfl⟩)
    · exact ⟨S, ⟨le_rfl, h1.1.le⟩, gam_start hv C⟩
    · have h4 := (cr_times B hl C r).1.1 h2
      exact ⟨at' r, ⟨h4.1.le, N42_4Fin.ck_lt.2.monotone h3⟩, ((cr_times B hl C r).2 h2).symm⟩

/-- The time of the `j`-th change. -/
def chT (u : StrictPlan) (p : Seed) (h : PlaneField) (j : ℕ) : ℝ := ((run u p h).stages[j]?.map Prod.snd).getD 0

theorem chT_eq {j : ℕ} (hj : j < (run u p h).stages.length) : chT u p h j = ((run u p h).stages[j]).2 := by
  unfold chT; rw [List.getElem?_eq_getElem hj]; rfl

/-- The changes before the `i`-th are in the gap, before the place of the next one. -/
theorem Loc.times (hu : u.valid) (Bu : Btw u p d h) (L : Loc u p l h i S S' R R') (hi : i ≤ (marks u p l h).length) {j : ℕ} (hj : j < i) :
    before u p l h + j < (run u p h).stages.length ∧ at' (chT u p h (before u p l h + j)) ∈ Ioo S R ∧
      (marks u p l h).getD j (pt 0) = pt (lineArc (line u p h).pos (at' (chT u p h (before u p l h + j)))) := by
  obtain ⟨-, a2, -⟩ := chg hu Bu.hb L.C
  obtain ⟨hj', b1, b2⟩ := a2 j (hj.trans_le hi)
  obtain ⟨V, hV, e⟩ := L.old j hj
  have h1 : V = N42_4Fin.ck ((run u p h).stages[before u p l h + j]).2 := by
    rw [b1] at e
    exact (N29_5Fin.lineArc_injOn Bu.hb (L.C.sub (Ioo_subset_Icc_self b2)) (L.C.sub ⟨hV.1.le, (hV.2.trans_le L.le).le⟩) (OnePoint.coe_injective e)).symm
  rw [chT_eq hj']
  exact ⟨hj', by show N42_4Fin.ck _ ∈ _; rw [← h1]; exact hV, b1⟩

/-- **The switched path is cut at the changes.** -/
theorem pcs_of (hu : u.valid) (hl : l.occupied p d) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h))
    (hf : N29_7Fin.Fine (run (cut u (before u p l h + i)) p h).e) (hw : LineP (wallLines p d).1)
    (hi : i ≤ (marks u p l h).length) (hr : ∀ j ≤ i, Reached u p l h T j) :
    Pcs p.q (ins u T (before u p l h)) (l.field p 0 h) i (timesIn l (run (cut u (before u p l h + i)) p h).e)
      (posIn l (run (cut u (before u p l h + i)) p h).e) fun j => chT u p h (before u p l h + j) := by
  have hv := hl.1.1
  have Bu : Btw u p d h := by have := N.btw u.changes.length; rwa [cut_full u le_rfl] at this
  obtain ⟨S, S', R, R', L⟩ := loc_of hu hv N.btw N.crs hi
  have Bv := N.btw (before u p l h + i)
  have hm : ∀ j < i, chT u p h (before u p l h + j) ∈ timesIn l (run (cut u (before u p l h + i)) p h).e := fun j hj => by
    have := (L.times hu Bu hi hj).2.1
    exact (cr_times Bv hl L.C' _).1.2 ⟨this.1, this.2.trans_le L.le'⟩
  refine ⟨hF, ?_, (Bv.runs hf hw hl).run, hm, fun j hj r hrj => ?_, fun j hj => ?_⟩
  · rcases hr i le_rfl with rfl | h1
    · rfl
    · exact h1.1
  · have h1 := (L.times hu Bu hi hj).1
    rw [chT_eq h1, chT_eq (by omega)]
    exact List.pairwise_iff_getElem.1 (stg (p := p) (h := h) u hu).sorted _ _ (by omega) h1 (by omega)
  · rw [← cr_part Bv hl L.C' (hm j hj)]
    have h1 := ((hr (j + 1) hj).resolve_left (Nat.succ_ne_zero j)).2
    obtain ⟨-, h2, h3⟩ := L.times hu Bu hi hj
    show (own u p l h T (j + 1)).past.trace = _
    rw [h1, Nat.add_sub_cancel, h3]
    refine (L.C.part hv Bu.hb ⟨h2.1, (h2.2.trans_le L.le).le⟩).trans ?_
    exact (gam_eq (b := R) L.C.hS.1 L.same).mono (Icc_subset_Icc_right h2.2.le) |>.image_eq

end IGBlueprint.Lib.N40_4Fin
