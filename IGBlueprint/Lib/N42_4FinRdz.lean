import IGBlueprint.Lib.N42_4FinRdy

/-!
# Node 42.4: one field, one more change

`Rdy.hit`: the next changes of the dictionary cut the strand in every interval of times. `Rdy.step`: a cut by the test of the next
plan is a prefix of the next plan. `Rdy.on_line`: the tip of an available prefix is on the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk lineArc)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.StrictPlan (line follows)
open IGBlueprint.Lib.N40_4Fin (Btw)
open IGBlueprint.Lib.N40_1Fin (Al al_append tip run_append)

variable {D : PlaneDictionary} {p : Seed} {d : Walls} {l : Lens} {h : PlaneField} {T : StrictPlan → ℕ → OwnTest} {u : StrictPlan}
  {θ' : ℝ} {S S₀ : ℝ}

theorem prg_fst (i : ℕ) : (prg T u i).1 = u.angle i := by
  show u.angle (0 + i) = _; rw [Nat.zero_add]

theorem prg_eq (i : ℕ) : prg T u i = (u.angle i, T u i) := by
  show (u.angle (0 + i), T u i) = _; rw [Nat.zero_add]

theorem cuts_sorted {L : Instructions} (hs : L.Pairwise fun x y => x.2 < y.2) (h : ∀ x ∈ L, S < ck x.2) (S' : ℝ) :
    (S :: cuts L S').Pairwise (· < ·) := by
  have h1 : (L.map fun x => ck x.2).Pairwise (· < ·) := List.pairwise_map.2 (hs.imp fun h => ck_lt.2 h)
  refine List.pairwise_cons.2 ⟨fun y hy => ?_, h1.filter _⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hy).1
  exact h x hx

theorem le_last {U : List ℝ} (h : (S :: U).Pairwise (· < ·)) {x : ℝ} (hx : x ∈ S :: U) : x ≤ (S :: U)[U.length] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i ≤ U.length := by simpa using Nat.lt_succ_iff.1 (by simpa using hi)
  rcases hi'.lt_or_eq with h1 | h1
  · exact (List.pairwise_iff_getElem.1 h i U.length hi (by simp) h1).le
  · subst h1; exact le_rfl

namespace Rdy

/-- **The next changes are dense on the strand.** -/
theorem hit (R : Rdy D p d l T h) (C : Crs l (line ⟨3, []⟩ p h).pos S S₀) (hu : u ∈ C3 D) (hθ : θ' ∈ rationalAngles)
    (hA : Al p.q (gst p.q (l.field p 0 h)) (seg (prg T u) u.changes.length))
    (hr : (sta p.q (prg T u) (l.field p 0 h) u.changes.length).runs p.q (u.angle u.changes.length)) {q : ℝ≥0} {v : ℝ≥0∞}
    (hq : (q : ℝ≥0∞) < v)
    (hv : v ≤ ((sta p.q (prg T u) (l.field p 0 h) u.changes.length).strand p.q (u.angle u.changes.length)).life) :
    ∃ n, T (nxt D u θ' n) u.changes.length (sta p.q (prg T u) (l.field p 0 h) u.changes.length).record
      ((sta p.q (prg T u) (l.field p 0 h) u.changes.length).strand p.q (u.angle u.changes.length)) ∈ Ioo (q : ℝ≥0∞) v := by
  obtain ⟨S', hE, C', F, hN, hdn, han, hst⟩ := R.full C hu hA
  have hs := stg (p := p) (h := h) u (R.vld u hu)
  have B := R.pk.btw u hu
  have hsrt := cuts_sorted hs.sorted (fun x hx => (hst x hx).1) S'
  obtain ⟨a, b, h1, h2, h3, h4⟩ := F.next (R.fair u hu) (by rw [hN, prg_fst]; exact hr) hq (by rw [hN, prg_fst]; exact hv)
  have hS0 : S ≤ a := (le_last hsrt (List.mem_cons_self ..)).trans h1
  have hst' : ∀ x ∈ (run u p h).stages, ck x.2 ≤ a := fun x hx => by
    refine (le_last hsrt (List.mem_cons_of_mem _ ?_)).trans h1
    exact List.mem_filter.2 ⟨List.mem_map.2 ⟨x, hx, rfl⟩, decide_eq_true (hst x hx).2⟩
  -- the times of a smaller interval
  obtain ⟨a', ha1, ha2⟩ := exists_between h2
  obtain ⟨b', hb1, hb2⟩ := exists_between ha2
  have ha0 : a' ∈ Ioo (0 : ℝ) 1 := ⟨(C.hS.1.trans hS0).trans_lt ha1, ha2.trans_le (h3.trans C'.hS'.2)⟩
  have hb0 : b' ∈ Ioo (0 : ℝ) 1 := ⟨ha0.1.trans hb1, hb2.trans_le (h3.trans C'.hS'.2)⟩
  obtain ⟨n, t, ht, hD⟩ := R.pk.dns u hu hdn (N29_5Fin.lt a') (N29_5Fin.lt b') (N29_5Fin.lt_strictMono ha0 hb0 hb1) fun x hx => by
    refine (ck_lt.2.le_iff_le).1 ?_
    rw [ck_of ha0]; exact (hst' x hx).trans ha1.le
  have hct : ck t ∈ Ioo a b := by
    have k1 := ck_lt.2 ht.1
    have k2 := ck_lt.2 ht.2
    rw [ck_of ha0] at k1
    rw [ck_of hb0] at k2
    exact ⟨ha1.trans k1, k2.trans hb2⟩
  refine ⟨n, ?_⟩
  have hu' := nxt_mem hu hθ n
  have B' := R.pk.btw _ hu'
  have hv' := R.vld _ hu'
  have hT : (D (u.angle u.changes.length) n).valid := (snc_valid.1 hv').2.1
  rw [han] at hD
  rcases snc_line (θ := θ') hT B B' with ⟨-, -, -, h5⟩ | ⟨t', -, h5, h6, h7, h8⟩
  · rw [h5 hdn] at hD; exact absurd hD (by simp)
  rw [hD] at h5
  obtain rfl : t = t' := Option.some.inj h5
  have hE' : NoEarly (nxt D u θ' n) p l h := by
    obtain ⟨e, he⟩ := bas_mem hu'
    refine (early_iff (R.pk.btw _ he).hb (e ▸ C)).2 fun x hx => ?_
    change x ∈ (run (snc u _ θ') p h).stages at hx
    rw [h6] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hst x hx).1
    · rw [List.mem_singleton.1 hx]; exact hS0.trans_lt hct.1
  obtain ⟨S₁', C₁, F₁, -⟩ := R.flw C hu' hE'
  have h9 := (snc_cuts B C' C₁ h6 h7 (fun x hx => (hst x hx).2) h8).2 (hct.2.trans_le h3)
  change cuts (run (nxt D u θ' n) p h).stages S₁' = _ at h9
  rw [h9] at F₁
  have hΓ : EqOn (Gam l (line u p h).pos) (Gam l (line (nxt D u θ' n) p h).pos) (Icc S (ck t)) := gam_eq C.hS.1 h8
  have hG : ∀ V ≤ ck t, Gam l (line u p h).pos '' Icc S V = Gam l (line (nxt D u θ' n) p h).pos '' Icc S V := fun V hV =>
    image_congr fun x hx => hΓ ⟨hx.1, hx.2.trans hV⟩
  have h10 := h4 (ck t) hct F₁ (R.fair _ hu') (fun i hi => by
    rw [prg_fst, prg_fst]; exact (angle_snc (hN ▸ hi)).symm)
    (fun i _ hi => hG _ (((le_last hsrt (List.getElem_mem _)).trans h1).trans hct.1.le)) (hG _ le_rfl)
  rw [hN, prg_fst] at h10
  exact h10

/-- **A cut by the test of the next plan is a prefix of the next plan.** -/
theorem step (R : Rdy D p d l T h) (C : Crs l (line ⟨3, []⟩ p h).pos S S₀) (hu : u ∈ C3 D) (hθ : θ' ∈ rationalAngles) {n : ℕ}
    {m : List Switch} (hA : Al p.q (gst p.q (l.field p 0 h)) (seg (prg T u) u.changes.length ++
      (u.angle u.changes.length, T (nxt D u θ' n) u.changes.length) :: m)) :
    Al p.q (gst p.q (l.field p 0 h)) (seg (prg T (nxt D u θ' n)) (nxt D u θ' n).changes.length ++ m) ∧
      (gst p.q (l.field p 0 h)).run p.q (seg (prg T u) u.changes.length ++
        (u.angle u.changes.length, T (nxt D u θ' n) u.changes.length) :: m) =
      (gst p.q (l.field p 0 h)).run p.q (seg (prg T (nxt D u θ' n)) (nxt D u θ' n).changes.length ++ m) := by
  obtain ⟨hA1, hA2, -⟩ := al_append.1 hA
  obtain ⟨S', hE, C', F, hN, hdn, han, hst⟩ := R.full C hu hA1
  have hs := stg (p := p) (h := h) u (R.vld u hu)
  have B := R.pk.btw u hu
  have hsrt := cuts_sorted hs.sorted (fun x hx => (hst x hx).1) S'
  have hu' := nxt_mem hu hθ n
  have B' := R.pk.btw _ hu'
  have hv' := R.vld _ hu'
  have hT : (D (u.angle u.changes.length) n).valid := (snc_valid.1 hv').2.1
  have hE' : NoEarly (nxt D u θ' n) p l h := by
    rcases R.alt _ hu' with ⟨hE', -⟩ | ⟨-, ht⟩
    · exact hE'
    · rw [ht] at hA2; exact absurd hA2 top_not
  obtain ⟨S₁', C₁, F₁, -⟩ := R.flw C hu' hE'
  have hlen : (nxt D u θ' n).changes.length = u.changes.length + 1 := by
    show (u.changes ++ [_]).length = _; rw [List.length_append]; rfl
  have key : (cuts (run (nxt D u θ' n) p h).stages S₁' = cuts (run u p h).stages S' ∨
      ∃ t, cuts (run (nxt D u θ' n) p h).stages S₁' = cuts (run u p h).stages S' ++ [t]) ∧
      ∀ i (_ : i ≤ (cuts (run u p h).stages S').length) (hi : i < (S :: cuts (run u p h).stages S').length),
        Gam l (line u p h).pos '' Icc S (S :: cuts (run u p h).stages S')[i] =
          Gam l (line (nxt D u θ' n) p h).pos '' Icc S (S :: cuts (run u p h).stages S')[i] := by
    rcases snc_line (θ := θ') hT B B' with ⟨-, h5, h6, -⟩ | ⟨t, -, -, h6, h7, h8⟩
    · have h7 : S₁' = S' := by
        have := C₁.exit
        change l.exit = pt (lineArc (line (snc u _ θ') p h).pos S₁') at this
        rw [h6] at this
        exact C'.exit_eq B.hb C₁.hS' this
      refine ⟨Or.inl ?_, fun i _ hi => ?_⟩
      · rw [h7]; exact congrArg (fun L => cuts L S') h5
      · show _ = Gam l (line (snc u _ θ') p h).pos '' _
        rw [h6]
    · obtain ⟨h9, -⟩ := snc_cuts B C' C₁ h6 h7 (fun x hx => (hst x hx).2) h8
      refine ⟨h9.imp_right fun h => ⟨_, h⟩, fun i _ hi => image_congr fun x hx => gam_eq C.hS.1 h8 ⟨hx.1, hx.2.trans ?_⟩⟩
      rcases List.mem_cons.1 (List.getElem_mem hi) with h10 | h10
      · by_contra h11
        rw [h10] at h11
        -- the entry is before every change
        obtain ⟨e, he⟩ := bas_mem hu'
        have := (early_iff (R.pk.btw _ he).hb (e ▸ C)).1 hE' ((run u p h).angle, t) (by
          change _ ∈ (run (snc u _ θ') p h).stages; rw [h6]; simp)
        exact h11 this.le
      · obtain ⟨x, hx, hx'⟩ := List.mem_map.1 (List.mem_filter.1 h10).1
        rw [← hx']; exact (ck_lt.2 (h7 x hx)).le
  have e1 : ((prg T u (cuts (run u p h).stages S').length).1, (prg T (nxt D u θ' n) (cuts (run u p h).stages S').length).2) =
      (u.angle u.changes.length, T (nxt D u θ' n) u.changes.length) := by rw [hN, prg_fst]; rfl
  have h11 := F.step F₁ (R.fair u hu) (R.fair _ hu') key.1 (fun i hi => by
    rw [prg_fst, prg_fst]; exact (angle_snc (hN ▸ hi)).symm) key.2 (l := m) (by rw [e1, hN]; exact hA)
  rw [e1, hN] at h11
  rw [hlen]
  exact h11.2

/-- The points of the lines in the chart. -/
def onLines (D : PlaneDictionary) (p : Seed) (l : Lens) (h : PlaneField) : Set Sph :=
  {z | z ∈ closure half ∧ ∃ u ∈ C3 D, ∃ V ∈ Icc (0 : ℝ) 1, l.chart z = pt (lineArc (line u p h).pos V)}

/-- **The tip of an available prefix is on the line.** -/
theorem on_line (R : Rdy D p d l T h) (C : Crs l (line ⟨3, []⟩ p h).pos S S₀) (hu : u ∈ C3 D)
    (hA : Al p.q (gst p.q (l.field p 0 h)) (seg (prg T u) u.changes.length)) :
    tip ((gst p.q (l.field p 0 h)).run p.q (seg (prg T u) u.changes.length)) ∈ onLines D p l h := by
  obtain ⟨S', hE, C', F, hN, -, -, -⟩ := R.full C hu hA
  obtain ⟨h1, h2⟩ := F.st u.changes.length (by simp [hN])
  have h3 := ((R.fair u hu).sound h1).1
  have h4 : tip (sta p.q (prg T u) (l.field p 0 h) u.changes.length) ∈
      (sta p.q (prg T u) (l.field p 0 h) u.changes.length).past.trace := by
    show (sta p.q (prg T u) (l.field p 0 h) u.changes.length).chart (pt 0) ∈ _
    rw [h3.tip]; exact ⟨1, unitInterval.one_mem, rfl⟩
  rw [h2] at h4
  obtain ⟨V, hV, h5⟩ := h4
  have h6 := F.mem _ (List.getElem_mem (l := S :: cuts (run u p h).stages S') (n := u.changes.length) (by simp [hN]))
  have h7 := C'.spec R.val ⟨hV.1, hV.2.trans h6.2.le⟩
  change tip (sta p.q (prg T u) (l.field p 0 h) u.changes.length) ∈ _
  rw [← h5]
  exact ⟨h7.1, u, hu, V, C'.sub ⟨hV.1, hV.2.trans h6.2.le⟩, h7.2⟩

end Rdy

end IGBlueprint.Lib.N42_4Fin
