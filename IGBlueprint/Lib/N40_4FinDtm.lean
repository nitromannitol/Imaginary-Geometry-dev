import IGBlueprint.Lib.N40_4FinCrz
import IGBlueprint.Lib.N40_4FinPkn

/-!
# Node 40.4: the pieces of the own state and the pieces of the ray

`Arv`: the first `i` pieces of the own state are the pieces of the ray in the gap. `rch_img`, `stp_img`: the past of the own state as a
part of the ray. `stp_val`: the own test stops at the time of the next change. `det_rec`: this is a property of the own record.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_mid)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N42_4Fin (Crs Gam Fair ins pnt cta time_inj live_step stg crs_of ck_mem ck_lt lt_ck)

variable {p : Seed} {u : StrictPlan} {l : Lens} {h h' : PlaneField} {d : Walls} {i j : ℕ} {T : ℕ → OwnTest} {S S' : ℝ}

/-- The good fields. -/
structure Gd (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (T : ℕ → OwnTest) (h : PlaneField) : Prop where
  nic : Nic u p d l h
  fair : Fair p.q (ins u T (before u p l h)) (l.field p 0 h)
  fine : ∀ n, Fine (run (cut u n) p h).e

/-- The first `i` pieces of the own state are pieces of the ray. -/
structure Arv (u : StrictPlan) (p : Seed) (l : Lens) (T : ℕ → OwnTest) (i : ℕ) (h : PlaneField) : Prop where
  le : i ≤ (marks u p l h).length
  rc : ∀ j ≤ i, Reached u p l h T j
  hd : ∀ j < i, Held u p l h T j

theorem Arv.mono (A : Arv u p l T i h) (hj : j ≤ i) : Arv u p l T j h :=
  ⟨hj.trans A.le, fun r hr => A.rc r (hr.trans hj), fun r hr => A.hd r (hr.trans_le hj)⟩

theorem arv_zero : Arv u p l T 0 h := ⟨Nat.zero_le _, fun j hj => Or.inl (Nat.le_zero.1 hj), fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem Nic.full (N : Nic u p d l h) : Btw u p d h ∧ l.crosses (line u p h).packedLine := by
  have h1 := N.btw u.changes.length
  have h2 := N.crs u.changes.length
  rw [cut_full u le_rfl] at h1 h2
  exact ⟨h1, h2⟩

theorem mark_at (hu : u.valid) (B : Btw u p d h) (C : Crs l (line u p h).pos S S') (hj : j < (marks u p l h).length) :
    before u p l h + j < (run u p h).stages.length ∧ at' (chT u p h (before u p l h + j)) ∈ Ioo S S' ∧
      (marks u p l h).getD j (pt 0) = pt (lineArc (line u p h).pos (at' (chT u p h (before u p l h + j)))) := by
  obtain ⟨hj', b1, b2⟩ := (chg hu B.hb C).2.1 j hj
  rw [chT_eq hj']
  exact ⟨hj', b2, b1⟩

/-- **The past after `j + 1` pieces.** -/
theorem rch_img (hu : u.valid) (hv : l.valid) (B : Btw u p d h) (C : Crs l (line u p h).pos S S') (hj : j < (marks u p l h).length)
    (h1 : Reached u p l h T (j + 1)) :
    (own u p l h T (j + 1)).past.trace = Gam l (line u p h).pos '' Icc S (at' (chT u p h (before u p l h + j))) := by
  obtain ⟨-, h2, h3⟩ := mark_at hu B C hj
  rw [(h1.resolve_left (Nat.succ_ne_zero j)).2, Nat.add_sub_cancel, h3]
  exact C.part hv B.hb ⟨h2.1, h2.2.le⟩

/-- **The strand up to the next change.** -/
theorem stp_img (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h))
    (C : Crs l (line u p h).pos S S') (hj : j < (marks u p l h).length) (h1 : Reached u p l h T j) (h2 : Held u p l h T j) {t : ℝ≥0}
    (ht : Stp u p l h T j t) : (own u p l h T j).past.trace ∪ pnt p.q (own u p l h T j) (u.angle (before u p l h + j)) '' Iic t =
      Gam l (line u p h).pos '' Icc S (at' (chT u p h (before u p l h + j))) ∧
      N42_4Fin.Sound p.q (own u p l h T j) (u.angle (before u p l h + j)) ∧ (own u p l h T j).runs p.q (u.angle (before u p l h + j)) := by
  obtain ⟨S₁, S₁', R, R', L⟩ := loc_of hu hv N.btw N.crs hj.le
  obtain rfl : S = S₁ := C.entry_eq N.full.1.hb L.C.hS (by rw [← L.C.entry]) |> fun e => e.symm
  obtain ⟨s₀, hs, H⟩ := L.hld hv N.btw hF h1 h2
  obtain ⟨t0, tl, tp⟩ := ht
  rw [L.mark hj] at tp
  obtain ⟨-, b2, hj', hR, -⟩ := L.mid hj
  obtain ⟨V, v1, v2, v3⟩ := H.strand_at t0 tl
  obtain rfl : V = R := H.inj ⟨hs.1.trans v1.1.le, v1.2.le⟩ ⟨L.lt.le, b2.le⟩ (v2.symm.trans tp)
  refine ⟨v3.trans ?_, H.sound, H.runs⟩
  rw [chT_eq hj']
  show _ = Gam l (line u p h).pos '' Icc S (N42_4Fin.ck _)
  rw [← hR]
  exact ((N42_4Fin.gam_eq (b := V) L.C.hS.1 L.same).image_eq).symm

/-- **The own test stops at the next change.** -/
theorem stp_val (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h))
    (A : Arv u p l T (j + 1) h) {t : ℝ≥0} (ht : Stp u p l h T j t) :
    T j (own u p l h T j).record (nxt u p l h T j) = t := by
  have hj : j < (marks u p l h).length := A.le
  obtain ⟨S, S', C⟩ := crs_of hv N.full.1.hb N.full.2
  obtain ⟨e1, hs, hr⟩ := stp_img hu hv N hF C hj (A.rc j (Nat.le_succ j)) (A.hd j (Nat.lt_succ_self j)) ht
  have e2 := rch_img hu hv N.full.1 C hj (A.rc (j + 1) le_rfl)
  have hd : (own u p l h T (j + 1)).done = false := ((A.rc (j + 1) le_rfl).resolve_left (Nat.succ_ne_zero j)).1
  have hst : own u p l h T (j + 1) = (own u p l h T j).step p.q (ins u T (before u p l h) j) := N42_4Fin.sta_succ _ _ _ _
  rw [hst] at hd e2
  obtain ⟨-, a2, -, a4⟩ := live_step (i := ins u T (before u p l h) j) hs hd
  have hn : cta p.q (own u p l h T j) (ins u T (before u p l h) j) ≠ ⊤ := (a2.trans_le le_top).ne
  have h5 := time_inj hs hr (t := (cta p.q (own u p l h T j) (ins u T (before u p l h) j)).toNNReal) (t' := t)
    (by rw [ENNReal.coe_toNNReal hn]; exact a2.le) ht.2.1.le (a4.symm.trans (e2.trans e1.symm))
  show cta p.q (own u p l h T j) (ins u T (before u p l h) j) = t
  rw [← h5, ENNReal.coe_toNNReal hn]

/-- **The pieces are read from the record.** -/
theorem det_rec (hu : u.valid) (hv : l.valid) (G : Gd u p d l T h) (G' : Gd u p d l T h') (hb : beforeGap u p l h = beforeGap u p l h')
    (hQ : ∀ j < i, Arv u p l T j h' → Held u p l h' T j) (A : Arv u p l T i h) (hd' : (own u p l h' T i).done = false)
    (hr : (own u p l h T i).record = (own u p l h' T i).record) : Arv u p l T i h' := by
  obtain ⟨S, S', C⟩ := crs_of hv G.nic.full.1.hb G.nic.full.2
  obtain ⟨S₁, S₁', C'⟩ := crs_of hv G'.nic.full.1.hb G'.nic.full.2
  obtain ⟨-, hn, -⟩ := entry_same G.nic.full.1 G'.nic.full.1 C C' hb
  have hd : (own u p l h T i).done = false := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rfl
    · exact ((A.rc i le_rfl).resolve_left hi.ne').1
  have hF' := G'.fair
  have own' : ∀ j, own u p l h' T j = N42_4Fin.sta p.q (ins u T (before u p l h)) (l.field p 0 h') j := fun j => by rw [own_sta, hn]
  rw [hn] at hF'
  have E := eqs_rec G.fair hF' hd (by rw [own'] at hd'; exact hd') (by rw [own' i] at hr; exact hr)
  have key : ∀ j ≤ i, Arv u p l T j h' := by
    intro j
    induction j with
    | zero => exact fun _ => arv_zero
    | succ j ih =>
      intro hj
      have A' := ih (by omega)
      have H' := hQ j (by omega) A'
      have Aj := A.mono hj
      have hj1 : j < (marks u p l h).length := Aj.le
      obtain ⟨t, ht⟩ := gap_ex hu hv G.nic G.fair hj1 (Aj.rc j (Nat.le_succ j)) (Aj.hd j (Nat.lt_succ_self j))
      have hv1 := stp_val hu hv G.nic G.fair Aj ht
      obtain ⟨E1, E2⟩ := E j (by omega)
      obtain ⟨E2, E3⟩ := E2 (by omega)
      have hc : cta p.q (own u p l h T j) (ins u T (before u p l h) j) = t := hv1
      have nx : nxt u p l h' T j = (own u p l h' T j).strand p.q (u.angle (before u p l h + j)) := by unfold nxt; rw [hn]
      have hrd : (nxt u p l h T j).readAt t = (nxt u p l h' T j).readAt t := by
        rw [nx, own']
        have := E3
        rw [show cta p.q (N42_4Fin.sta p.q (ins u T (before u p l h)) (l.field p 0 h) j) (ins u T (before u p l h) j) = t from hc, ENNReal.toNNReal_coe] at this
        exact this
      have hrec : (own u p l h T j).record = (own u p l h' T j).record := by rw [own']; exact E1.record
      obtain ⟨c1, c2⟩ := gap_det hu hv G.nic G'.nic hb G.fair G'.fair hj1 (Aj.rc j (Nat.le_succ j)) (Aj.hd j (Nat.lt_succ_self j)) A'.le
        (A'.rc j le_rfl) H' ht (by rw [← hrec]; exact tr_read hrd)
      obtain ⟨t', ht'⟩ := gap_ex hu hv G'.nic G'.fair c1 (A'.rc j le_rfl) H'
      have e := c2 t' ht'
      have hv2 : T j (own u p l h' T j).record (nxt u p l h' T j) = t := by
        have h6 : cta p.q (own u p l h' T j) (ins u T (before u p l h) j) = t := by rw [own']; exact E2.symm.trans hc
        rw [nx]; exact h6
      have hR := (gap_step hu hv G'.nic G'.fair A'.le (A'.rc j le_rfl) H' (fun _ => ⟨t, e ▸ ht', hv2⟩)
        fun h => absurd c1 (by omega)).1 c1
      refine ⟨c1, fun r hr => ?_, fun r hr => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hr) with h1 | rfl
        · exact A'.rc r (Nat.lt_succ_iff.1 h1)
        · exact hR
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | rfl
        · exact A'.hd r h1
        · exact H'
  exact key i le_rfl

end IGBlueprint.Lib.N40_4Fin
