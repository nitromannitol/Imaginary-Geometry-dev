import IGBlueprint.Lib.N40_4FinQPln
import IGBlueprint.Lib.N40_4FinQSrt
import IGBlueprint.Lib.N40_4FinQHit
import IGBlueprint.Lib.N40_4FinQCrv
import IGBlueprint.Lib.N42_4FinIns

/-!
# Node 40.4: the place of the next change in a gap

`Loc u p l h i S S' R R'`: the line of the switched ray enters and leaves the gap at the arc times `S` and `S'`, the line without the
changes after the `i`-th one in the gap leaves it at `R'`, and both agree up to `R`, the next change or the end of the gap.
`Loc.hld`: the held strand runs through this arc. `Loc.next`, `Loc.last`: the step with a test which stops at the next change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N42_4Fin (Crs Gam gam_start gam_eq crs_of ck ck_mem ck_lt Fair sta sta_succ ins pnt cta live_step step_eq step_live strand_core)

variable {p : Seed} {u : StrictPlan} {l : Lens} {h : PlaneField} {d : Walls} {S S' R R' : ℝ} {i : ℕ}

/-- The place of the next change. -/
structure Loc (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (i : ℕ) (S S' R R' : ℝ) : Prop where
  C : Crs l (line u p h).pos S S'
  C' : Crs l (line (cut u (before u p l h + i)) p h).pos S R'
  lt : S < R
  le : R ≤ S'
  le' : R ≤ R'
  same : ∀ V ∈ Icc (0 : ℝ) R, lineArc (line (cut u (before u p l h + i)) p h).pos V = lineArc (line u p h).pos V
  cts : Cts u p h (before u p l h + i)
  mid : i < (marks u p l h).length → R < S' ∧ R < R' ∧ ∃ hj : before u p l h + i < (run u p h).stages.length,
    R = ck ((run u p h).stages[before u p l h + i]).2 ∧ (marks u p l h).getD i (pt 0) = pt (lineArc (line u p h).pos R)
  fin : i = (marks u p l h).length → R = S' ∧ R' = S'
  far : i = (marks u p l h).length → ∀ hj : before u p l h + i < (run u p h).stages.length, S' ≤ ck ((run u p h).stages[before u p l h + i]).2
  old : ∀ j < i, ∃ V ∈ Ioo S R, (marks u p l h).getD j (pt 0) = pt (lineArc (line u p h).pos V)

theorem loc_of (hu : u.valid) (hv : l.valid) (B : ∀ n, Btw (cut u n) p d h) (X : ∀ n, l.crosses (line (cut u n) p h).packedLine)
    (hi : i ≤ (marks u p l h).length) : ∃ S S' R R', Loc u p l h i S S' R R' := by
  have Bu : Btw u p d h := by have := B u.changes.length; rwa [cut_full u le_rfl] at this
  have Xu : l.crosses (line u p h).packedLine := by have := X u.changes.length; rwa [cut_full u le_rfl] at this
  obtain ⟨S, S', C⟩ := crs_of hv Bu.hb Xu
  obtain ⟨S₁, R', C'⟩ := crs_of hv (B (before u p l h + i)).hb (X (before u p l h + i))
  obtain ⟨a1, a2, a3⟩ := chg hu Bu.hb C
  have hc := cts_of u hu B (before u p l h + i) (by omega)
  have hB' := (B (before u p l h + i)).hb
  -- the entry
  have hentry : ∀ {R : ℝ}, S ≤ R → (∀ V ∈ Icc (0 : ℝ) R, lineArc (line (cut u (before u p l h + i)) p h).pos V = lineArc (line u p h).pos V) →
      S₁ = S := fun {R} hR hs => (C'.entry_eq hB' C.hS (by rw [hs S ⟨C.hS.1, hR⟩]; exact C.entry)).symm
  have hs := (N42_4Fin.stg (p := p) (h := h) u hu).sorted
  rcases Nat.lt_or_ge i (marks u p l h).length with hlt | hge
  · obtain ⟨hj, b1, b2⟩ := a2 i hlt
    obtain ⟨T, θ, -, -, c3⟩ := hc.next hj
    obtain rfl := hentry b2.1.le c3
    have hR : ck ((run u p h).stages[before u p l h + i]).2 < R' := by
      by_contra hn
      have h1 := C.exit_eq Bu.hb C'.hS' (by rw [← c3 R' ⟨C'.hS'.1, not_lt.1 hn⟩]; exact C'.exit)
      rw [h1] at hn; exact hn b2.2
    refine ⟨S₁, S', _, R', C, C', b2.1, b2.2.le, hR.le, c3, hc, fun _ => ⟨b2.2, hR, hj, rfl, b1⟩, fun h => absurd h hlt.ne, fun h => absurd h hlt.ne, fun j hji => ?_⟩
    obtain ⟨hj', e1, e2⟩ := a2 j (hji.trans hlt)
    exact ⟨_, ⟨e2.1, ck_lt.2 (List.pairwise_iff_getElem.1 hs _ _ hj' hj (by omega))⟩, e1⟩
  · have him : i = (marks u p l h).length := hi.antisymm hge
    have hsame : ∀ V ∈ Icc (0 : ℝ) S', lineArc (line (cut u (before u p l h + i)) p h).pos V = lineArc (line u p h).pos V := by
      rcases Nat.lt_or_ge (before u p l h + i) (run u p h).stages.length with hj | hj
      · obtain ⟨T, θ, -, -, c3⟩ := hc.next hj
        have h1 : S' ≤ ck ((run u p h).stages[before u p l h + i]).2 := by
          simp only [him] at hj ⊢; exact a3 hj
        exact fun V hV => c3 V ⟨hV.1, hV.2.trans h1⟩
      · have h1 := hc.whole (le_antisymm (by omega) hj)
        exact fun V _ => by rw [h1]
    obtain rfl := hentry C.lt.le hsame
    have hR : R' = S' := (C'.exit_eq hB' C.hS' (by rw [hsame S' ⟨C.hS'.1, le_rfl⟩]; exact C.exit)).symm
    refine ⟨S₁, S', S', R', C, C', C.lt, le_rfl, hR.ge, hsame, hc, fun h => absurd h (not_lt.2 hge), fun _ => ⟨rfl, hR⟩, fun _ hj => by simp only [him] at hj ⊢; exact a3 hj, fun j hji => ?_⟩
    obtain ⟨hj', e1, e2⟩ := a2 j (him ▸ hji)
    exact ⟨_, e2, e1⟩

theorem const_trace (z : Sph) : (Curve.const z).trace = {z} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact N5_2Fin.run_const (q := z) (F := fun _ => z) (fun _ => rfl) t ht
  · rintro _ rfl
    exact ⟨0, unitInterval.zero_mem, N5_2Fin.run_const (F := fun _ => _) (fun _ => rfl) 0 unitInterval.zero_mem⟩

variable {T : ℕ → OwnTest}

/-- The own state in the words of node 42.4. -/
theorem own_sta (i : ℕ) : own u p l h T i = sta p.q (ins u T (before u p l h)) (l.field p 0 h) i := rfl

/-- **The held strand runs through the arc.** -/
theorem Loc.hld (hv : l.valid) (L : Loc u p l h i S S' R R') (B : ∀ n, Btw (cut u n) p d h)
    (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h)) (h1 : Reached u p l h T i) (h2 : Held u p l h T i) :
    ∃ s₀ ∈ Ico S R, Hld p.q (own u p l h T i) (u.angle (before u p l h + i)) (Gam l (line (cut u (before u p l h + i)) p h).pos) S R' s₀ := by
  have Bu : Btw u p d h := by have := B u.changes.length; rwa [cut_full u le_rfl] at this
  have hB' := (B (before u p l h + i)).hb
  have hheld : ((own u p l h T i).step p.q (hold (u.angle (before u p l h + i)))).past.trace =
      Gam l (line (cut u (before u p l h + i)) p h).pos '' Icc S R' := by
    rw [h2.2]; exact L.C'.whole hv hB'
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨S, ⟨le_rfl, L.lt⟩, L.C'.cont hv hB', L.C'.inj hv hB', ⟨le_rfl, L.C'.lt⟩, rfl, hF.sound (m := 0) rfl, ?_, hheld⟩
    rw [Icc_self, image_singleton, gam_start hv L.C']
    exact const_trace _
  · obtain ⟨a1, a2⟩ := h1.resolve_left hi.ne'
    obtain ⟨V, hV, e1⟩ := L.old (i - 1) (by omega)
    have hd : (sta p.q (ins u T (before u p l h)) (l.field p 0 h) i).done = false := a1
    refine ⟨V, ⟨hV.1.le, hV.2⟩, L.C'.cont hv hB', L.C'.inj hv hB', ⟨hV.1.le, hV.2.trans_le L.le'⟩, a1, hF.sound hd, ?_, hheld⟩
    rw [a2, e1]
    refine (L.C.part hv Bu.hb ⟨hV.1, (hV.2.trans_le L.le).le⟩).trans ?_
    exact (gam_eq (b := R) L.C.hS.1 L.same).mono (Icc_subset_Icc_right hV.2.le) |>.image_eq

theorem seg_finish {w : Word} {a : Stage} (hr : N42_1Fin.Reg w a) (t : ℝ≥0) : (a.segment t).finish = pt (a.η t) := by
  obtain ⟨R, hR, hRu⟩ := hr.segment_eq t
  rw [hR, N4_3Rep.finish_ofRaw, hRu]
  simp

/-- **The step which stops at the next change.** -/
theorem Loc.next (hv : l.valid) (L : Loc u p l h i S S' R R') (B : ∀ n, Btw (cut u n) p d h) {s₀ : ℝ}
    (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h)) (hs : s₀ ∈ Ico S R) (hi : i < (marks u p l h).length)
    (H : Hld p.q (own u p l h T i) (u.angle (before u p l h + i)) (Gam l (line (cut u (before u p l h + i)) p h).pos) S R' s₀) {t : ℝ≥0}
    (h0 : 0 < t) (ht : (t : ℝ≥0∞) < ((own u p l h T i).strand p.q (u.angle (before u p l h + i))).life)
    (hp : pnt p.q (own u p l h T i) (u.angle (before u p l h + i)) t = Gam l (line (cut u (before u p l h + i)) p h).pos R)
    (hT : T i (own u p l h T i).record ((own u p l h T i).strand p.q (u.angle (before u p l h + i))) = t) : Reached u p l h T (i + 1) := by
  have Bu : Btw u p d h := by have := B u.changes.length; rwa [cut_full u le_rfl] at this
  obtain ⟨b1, b2, -, -, b3⟩ := L.mid hi
  have hE : EqOn (Gam l (line u p h).pos) (Gam l (line (cut u (before u p l h + i)) p h).pos) (Icc S R) := gam_eq L.C.hS.1 L.same
  obtain ⟨V, c1, c2, c3⟩ := H.strand_at h0 ht
  obtain rfl : V = R := H.inj ⟨hs.1.trans c1.1.le, c1.2.le⟩ ⟨L.lt.le, b2.le⟩ (c2.symm.trans hp)
  set c := own u p l h T i with hc
  set θ := u.angle (before u p l h + i) with hθ
  have hreg := H.good.ok.reg
  have hstep : own u p l h T (i + 1) = N40_1Fin.cut c p.q (θ, T i) :=
    (sta_succ _ _ _ _).trans (step_eq (i := (θ, T i)) H.runs (lt_of_eq_of_lt hT ht))
  have htm : N40_1Fin.tm c p.q (θ, T i) = t := (congrArg ENNReal.toNNReal hT).trans rfl
  have hpast : (own u p l h T (i + 1)).past = c.past.join (((c.strand p.q θ).segment t).map c.chart) := by
    rw [hstep]; show Curve.join _ _ = _; rw [htm]
  have hd : (own u p l h T (i + 1)).done = false := by rw [hstep]; rfl
  refine Or.inr ⟨hd, ?_⟩
  rw [Nat.add_sub_cancel, b3]
  have hinc := N42_4Fin.Geo.inc H.sound.1
  have hpc := N40_1Fin.Pc.seg hreg H.good.ok.pos ht.le
  have htr : (own u p l h T (i + 1)).past.trace = Gam l (line (cut u (before u p l h + i)) p h).pos '' Icc S V := by
    rw [hpast, N42_4Fin.cut_past hinc hreg H.good.ok.pos ht.le]; exact c3
  have hgeo := (hF.sound (m := i + 1) hd).1
  have hfin : (own u p l h T (i + 1)).past.finish = Gam l (line (cut u (before u p l h + i)) p h).pos V := by
    rw [hpast, (N40_1Fin.inc_join hinc hpc).2, seg_finish hreg]; exact hp
  have hne : (own u p l h T (i + 1)).past.Nontrivial := by
    show (own u p l h T (i + 1)).past.trace.Nontrivial
    rw [htr]
    exact ⟨_, ⟨S, ⟨le_rfl, L.lt.le⟩, rfl⟩, _, ⟨V, ⟨L.lt.le, le_rfl⟩, rfl⟩, fun he =>
      L.lt.ne (H.inj ⟨le_rfl, L.C'.lt.le⟩ ⟨L.lt.le, b2.le⟩ he)⟩
  have P : Pie (own u p l h T (i + 1)).past (Gam l (line (cut u (before u p l h + i)) p h).pos) S V :=
    ⟨hgeo.simple hne, hgeo.start.trans (gam_start hv L.C').symm, hfin, htr⟩
  exact P.eq (piece hv Bu.hb L.C ⟨L.lt, L.le⟩) L.lt.le hE.symm

/-- **The step without a stop.** -/
theorem Loc.last (hv : l.valid) (L : Loc u p l h i S S' R R') (B : ∀ n, Btw (cut u n) p d h) (hi : i = (marks u p l h).length)
    (h2 : Held u p l h T i) (hT : T i (own u p l h T i).record ((own u p l h T i).strand p.q (u.angle (before u p l h + i))) = ⊤) :
    (own u p l h T (i + 1)).done = true ∧ (own u p l h T (i + 1)).past = l.traversal (line u p h).packedLine := by
  have Bu : Btw u p d h := by have := B u.changes.length; rwa [cut_full u le_rfl] at this
  have hstep : own u p l h T (i + 1) = (own u p l h T i).step p.q (hold (u.angle (before u p l h + i))) := by
    refine (sta_succ _ _ _ _).trans ?_
    show SwitchState.step p.q (own u p l h T i) (u.angle (before u p l h + i), T i) = _
    unfold SwitchState.step SwitchState.advance hold
    simp only [hT]
  obtain ⟨h3, h4⟩ := h2
  rw [hstep]
  refine ⟨h3, h4.trans ?_⟩
  obtain ⟨rfl, rfl⟩ := L.fin hi
  exact traversal_eq hv Bu.hb (B _).hb L.C L.C' L.same

end IGBlueprint.Lib.N40_4Fin
