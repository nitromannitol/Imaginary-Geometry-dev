import IGBlueprint.Lib.N40_4FinQLoc
import IGBlueprint.Lib.N40_4FinQEnt
import IGBlueprint.Lib.N40_4FinQArc
import IGBlueprint.Lib.N40_4FinQCod

/-!
# Node 40.4: the stopped strand determines the next change

`Nic`: what holds for almost every field. `Stp`: the time of the next change on the held strand. `gap_det`: if two fields have the same
entry data, the same record and the same strand up to the next change of the first one, then the second one has its next change at the
same time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N42_4Fin (Crs Gam ck ck_mem lt_ck Fair ins pnt)

variable {p : Seed} {u : StrictPlan} {l : Lens} {h h' : PlaneField} {d : Walls} {i : ℕ} {T : ℕ → OwnTest}

/-- The good fields. -/
structure Nic (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (h : PlaneField) : Prop where
  btw : ∀ n, Btw (cut u n) p d h
  crs : ∀ n, l.crosses (line (cut u n) p h).packedLine
  good : ∀ n, (run (cut u n) p h).e ∈ Good
  pas : ∀ n T, (run (cut u n) p h).e.passiveTo T

/-- The strand of the next piece. -/
abbrev nxt (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (T : ℕ → OwnTest) (i : ℕ) : Stage :=
  (own u p l h T i).strand p.q (u.angle (before u p l h + i))

/-- The strand is at the next change at the time `t`. -/
def Stp (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (T : ℕ → OwnTest) (i : ℕ) (t : ℝ≥0) : Prop :=
  0 < t ∧ (t : ℝ≥0∞) < (nxt u p l h T i).life ∧ pnt p.q (own u p l h T i) (u.angle (before u p l h + i)) t =
    InverseOn l.chart (closure half) ((marks u p l h).getD i (pt 0))

theorem cut_cut (u : StrictPlan) (n m : ℕ) : cut (cut u n) m = cut u (min m n) := by
  unfold cut; simp only [List.take_take]

theorem Loc.mark {S S' R R' : ℝ} (L : Loc u p l h i S S' R R') (hi : i < (marks u p l h).length) :
    InverseOn l.chart (closure half) ((marks u p l h).getD i (pt 0)) = Gam l (line (cut u (before u p l h + i)) p h).pos R := by
  obtain ⟨-, -, -, -, h1⟩ := L.mid hi
  rw [h1]; unfold Gam
  rw [L.same R ⟨L.C.hS.1.trans L.lt.le, le_rfl⟩]

/-- The images of the line from the images in the chart. -/
theorem Crs.lift (hv : l.valid) {f f' : ℝ → ℂ} {S S' S₁' V V' : ℝ} (C : Crs l f S S') (C' : Crs l f' S S₁') (hV : V ∈ Icc S S')
    (hV' : V' ∈ Icc S S₁') (h0 : ∀ x ∈ Icc (0 : ℝ) S, lineArc f' x = lineArc f x) (h : Gam l f '' Icc S V = Gam l f' '' Icc S V') :
    lineArc f '' Icc 0 V = lineArc f' '' Icc 0 V' := by
  have key : ∀ {f f' : ℝ → ℂ} {S' S₁' V V' : ℝ}, Crs l f S S' → Crs l f' S S₁' → V ∈ Icc S S' → V' ∈ Icc S S₁' →
      (∀ x ∈ Icc (0 : ℝ) S, lineArc f' x = lineArc f x) → Gam l f '' Icc S V ⊆ Gam l f' '' Icc S V' →
        lineArc f '' Icc 0 V ⊆ lineArc f' '' Icc 0 V' := by
    rintro f f' S' S₁' V V' C C' hV hV' h0 h _ ⟨x, hx, rfl⟩
    rcases le_total x S with hxS | hxS
    · exact ⟨x, ⟨hx.1, hxS.trans hV'.1⟩, h0 x ⟨hx.1, hxS⟩⟩
    · obtain ⟨y, hy, he⟩ := h ⟨x, ⟨hxS, hx.2⟩, rfl⟩
      refine ⟨y, ⟨C.hS.1.trans hy.1, hy.2⟩, OnePoint.coe_injective ?_⟩
      exact (C'.spec hv ⟨hy.1, hy.2.trans hV'.2⟩).2.symm.trans ((congrArg l.chart he).trans (C.spec hv ⟨hxS, hx.2.trans hV.2⟩).2)
  exact (key C C' hV hV' h0 h.subset).antisymm (key C' C hV' hV (fun x hx => (h0 x hx).symm) h.symm.subset)

/-- **The next change is determined.** -/
theorem gap_det (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (N' : Nic u p d l h') (hb : beforeGap u p l h = beforeGap u p l h')
    (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h)) (hF' : Fair p.q (ins u T (before u p l h')) (l.field p 0 h'))
    (hi : i < (marks u p l h).length) (h1 : Reached u p l h T i) (h2 : Held u p l h T i)
    (hi' : i ≤ (marks u p l h').length) (h1' : Reached u p l h' T i) (h2' : Held u p l h' T i) {t : ℝ≥0} (ht : Stp u p l h T i t)
    (htr : tr t (kc ((own u p l h T i).record, nxt u p l h T i)) = tr t (kc ((own u p l h' T i).record, nxt u p l h' T i))) :
    i < (marks u p l h').length ∧ ∀ t', Stp u p l h' T i t' → t = t' := by
  obtain ⟨S, S', R, R', L⟩ := loc_of hu hv N.btw N.crs hi.le
  obtain ⟨S₁, S₁', R₁, R₁', L'⟩ := loc_of hu hv N'.btw N'.crs hi'
  obtain ⟨s₀, hs, H⟩ := L.hld hv N.btw hF h1 h2
  obtain ⟨s₁, hs', H'⟩ := L'.hld hv N'.btw hF' h1' h2'
  have Bu : Btw u p d h := by have := N.btw u.changes.length; rwa [cut_full u le_rfl] at this
  have Bu' : Btw u p d h' := by have := N'.btw u.changes.length; rwa [cut_full u le_rfl] at this
  obtain ⟨rfl, hn, hent⟩ := entry_same Bu Bu' L.C L'.C hb
  obtain ⟨t0, tl, tp⟩ := ht
  rw [L.mark hi] at tp
  obtain ⟨-, b2, hj, hR, -⟩ := L.mid hi
  -- the second strand agrees with the first one
  obtain ⟨c1, c2, c3⟩ := of_tr t0 H.good.ok.reg.cont H'.good.ok.reg.cont htr
  obtain ⟨e1, e2⟩ := state_rec hF hF' i H.live H'.live c1
  have tl' : (t : ℝ≥0∞) < (nxt u p l h' T i).life := not_le.1 fun h => not_le.2 tl (c3.2 h)
  have hpt : ∀ r ≤ t, pnt p.q (own u p l h' T i) (u.angle (before u p l h' + i)) r =
      pnt p.q (own u p l h T i) (u.angle (before u p l h + i)) r := fun r hr => by
    show (own u p l h' T i).chart (pt ((nxt u p l h' T i).η r)) = (own u p l h T i).chart (pt ((nxt u p l h T i).η r))
    rw [c2 r hr]; exact congrFun e1.symm _
  obtain ⟨V, v1, v2, v3⟩ := H.strand_at t0 tl
  obtain rfl : V = R := H.inj ⟨hs.1.trans v1.1.le, v1.2.le⟩ ⟨L.lt.le, b2.le⟩ (v2.symm.trans tp)
  obtain ⟨V', w1, w2, w3⟩ := H'.strand_at t0 tl'
  have himg : Gam l (line (cut u (before u p l h + i)) p h).pos '' Icc S₁ V = Gam l (line (cut u (before u p l h' + i)) p h').pos '' Icc S₁ V' := by
    rw [← v3, ← w3]
    have : (own u p l h T i).past = (own u p l h' T i).past := e2
    rw [this]
    exact congrArg _ (image_congr fun r hr => (hpt r hr).symm)
  have hSV' : S₁ < V' := hs'.1.trans_lt w1.1
  have hlin := Crs.lift hv L.C' L'.C' ⟨L.lt.le, b2.le⟩ ⟨hSV'.le, w1.2.le⟩ (fun x hx => by
    rw [L.same x ⟨hx.1, hx.2.trans L.lt.le⟩, L'.same x ⟨hx.1, hx.2.trans L'.lt.le⟩]; exact hent x hx) himg
  -- the rays agree up to the change
  have hV0 : V ∈ Ioo (0 : ℝ) 1 := hR ▸ ck_mem _
  have hV'0 : V' ∈ Ioo (0 : ℝ) 1 := ⟨L.C.hS.1.trans_lt hSV', w1.2.trans_le L'.C'.hS'.2⟩
  have A := N.btw (before u p l h + i)
  have A' := N'.btw (before u p l h' + i)
  obtain ⟨hVV, hη⟩ := arc_det A.hb A'.hb A.ex A'.ex A.gen A'.gen hV0 hV'0 hlin
  obtain ⟨P, θ, p1, p2, -⟩ := L.cts.next hj
  have hr : N29_5Fin.lt V = ((run u p h).stages[before u p l h + i]).2 := by rw [hR, lt_ck]
  rw [hr] at hη
  have hP : P.valid := (hu.2 _ (List.mem_of_getElem? p1)).1
  have hcts' := L'.cts
  rw [hn] at hcts' A' hη
  have hG : ∀ n, (run (cut (cut u (before u p l h + i)) n) p h).e ∈ Good := fun n => by rw [cut_cut]; exact N.good _
  have hG' : ∀ n, (run (cut (cut u (before u p l h + i)) n) p h').e ∈ Good := fun n => by rw [cut_cut]; exact N'.good _
  have hnext := next_det (cut_valid hu _) hP hG hG' L.cts.live hcts'.live p2 fun t ht =>
    past_det (N.good _) (N'.good _) A.gen A'.gen (N.pas _ _) (N'.pas _ _) hη ht
  have hj' : before u p l h + i < (run u p h').stages.length := by
    refine lt_of_le_of_ne ?_ fun he => ?_
    · have := (chg hu Bu'.hb L'.C).1; rw [hn] at this; omega
    · have := hcts'.stop he P θ p1
      rw [hnext] at this; exact absurd this (by simp)
  obtain ⟨P', θ', q1, q2, -⟩ := hcts'.next hj'
  have hPP : P' = P := congrArg Prod.fst (Option.some.inj (q1.symm.trans p1))
  rw [hPP, hnext] at q2
  have hrr := Option.some.inj q2
  have hV' : V' = ck ((run u p h').stages[before u p l h + i]).2 := by rw [← hVV, hR, hrr]
  have hlt : i < (marks u p l h').length := by
    refine lt_of_le_of_ne hi' fun he => ?_
    have k1 := L'.far he (by rw [hn]; exact hj')
    simp only [hn] at k1
    rw [← hV', ← (L'.fin he).2] at k1
    exact absurd w1.2 (not_lt.2 k1)
  refine ⟨hlt, fun t' ⟨t0', tl'', tp'⟩ => ?_⟩
  obtain ⟨-, -, hj2, hR', -⟩ := L'.mid hlt
  simp only [hn] at hR'
  rw [L'.mark hlt, hR', ← hV'] at tp'
  exact H'.time_eq t0 tl' t0' tl'' (w2.trans tp'.symm)

/-- **The next change is on the held strand.** -/
theorem gap_ex (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h))
    (hi : i < (marks u p l h).length) (h1 : Reached u p l h T i) (h2 : Held u p l h T i) : ∃ t, Stp u p l h T i t := by
  obtain ⟨S, S', R, R', L⟩ := loc_of hu hv N.btw N.crs hi.le
  obtain ⟨s₀, hs, H⟩ := L.hld hv N.btw hF h1 h2
  obtain ⟨-, b2, -⟩ := L.mid hi
  obtain ⟨t, a1, a2, a3, -⟩ := H.strand_hit (V := R) ⟨hs.2, b2⟩
  exact ⟨t, a1, a2, a3.trans (L.mark hi).symm⟩

/-- **The step of the tests.** -/
theorem gap_step (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h))
    (hi : i ≤ (marks u p l h).length) (h1 : Reached u p l h T i) (h2 : Held u p l h T i)
    (hT : i < (marks u p l h).length → ∃ t, Stp u p l h T i t ∧ T i (own u p l h T i).record (nxt u p l h T i) = t)
    (hT' : i = (marks u p l h).length → T i (own u p l h T i).record (nxt u p l h T i) = ⊤) :
    (i < (marks u p l h).length → Reached u p l h T (i+1)) ∧
      (i = (marks u p l h).length → (own u p l h T (i+1)).done = true ∧
        (own u p l h T (i+1)).past = l.traversal (line u p h).packedLine) := by
  obtain ⟨S, S', R, R', L⟩ := loc_of hu hv N.btw N.crs hi
  refine ⟨fun hlt => ?_, fun he => L.last hv N.btw he h2 (hT' he)⟩
  obtain ⟨s₀, hs, H⟩ := L.hld hv N.btw hF h1 h2
  obtain ⟨t, ⟨a1, a2, a3⟩, a4⟩ := hT hlt
  exact L.next hv N.btw hF hs hlt H a1 a2 (a3.trans (L.mark hlt)) a4

end IGBlueprint.Lib.N40_4Fin
