import IGBlueprint.Lib.N72_8FinDckFot
import IGBlueprint.Lib.N72_8FinDckWal
import IGBlueprint.Lib.N72_8FinInnDefs

/-!
# Node 72.8: `CopyVisit` and `CopyRun`

`foot_up`: the passage of the right bank through the foot, one turn up, is a passage of the left bank through the copy of the foot. `copyVisit_of`, `copyRun_of`: from the open inputs
of the foot (`FlankA`, `FlankB`, `SideP`) and the ground inputs. On the copy of the lap after the copy of the foot only `copy_clear` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl markedLaw markedWord banks shape)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (Cur TipIn emb_em Visit)
open IGBlueprint.Lib.N72_7Fin.Fkr (Copied SideP)
open IGBlueprint.Lib.N72_7Fin.Kfl (FlankA FlankB)

variable {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {c : ℝ}

/-- The record of the collision for other tests. -/
theorem cur_of (f : N72_5Fin.Facts p S' x) (hd : Cur p S x d) : Cur p S' x d :=
  ⟨hd.rcd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep f hd.rcd, hd.glu, hd.root⟩

theorem ins_up (hg : Good p x.1) (hd : d.record p x) : ∀ y, up y ∈ d.embed '' half → y ∈ d.embed '' half := by
  rintro y ⟨z, ⟨w, hw, rfl⟩, h⟩
  have h1 : (pt (w - 1) : Sph) ∈ half := ⟨w - 1, by
    have h2 : 0 < w.im := hw
    show 0 < (w - 1).im
    rw [Complex.sub_im, Complex.one_im, sub_zero]; exact h2, rfl⟩
  refine ⟨_, h1, up_inj ?_⟩
  rw [← h, ← emb_up_cl hg hd (subset_closure h1), N59_2Fin.translate_pt, sub_add_cancel]

/-- **The passage through the copy of the foot** (not random). -/
theorem foot_up (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S' x d) (hc : p.c = crit p.K) (hT : TipIn p x.1) (hC : Copied d) (hcI : c ∈ Ioo (0 : ℝ) 1)
    (e : (banks p x .left).run c = d.lap.start)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → VisitN p (dS S (dual p.K) π) x d .right (banks p x .right) t)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (et : (banks p x .left).run t = d.embed (realPt (1 + d.foot))) :
    ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, PasE (d.embed '' half) (fun _ _ => True) p S x (Side.left.θ+π) (banks p x .left) l r := by
  obtain ⟨hLs, -⟩ := bank_half hs .left
  obtain ⟨hRs, -⟩ := bank_half hs .right
  have hinj : ∀ {y y' : ℝ}, d.embed (realPt y) = d.embed (realPt y') → y = y' := fun h => N72_3Fin.real_inj ((emb_em hg hd.rcd).1 (real_cl _) (real_cl _) h)
  obtain ⟨v, hv, ev, μ, h, h1, h2, h3, hsur⟩ := full_clock hg hp hs hd hc hT hC hcI e
  obtain rfl : t = v := hLs (Ioo_subset_Icc_self ht) ⟨hv.1.le, (hv.2.trans hcI.2).le⟩ (et.trans ev.symm)
  have hR := h (t / 2) ⟨half_pos hv.1, (half_lt_self hv.1).trans hv.2⟩
  have hvI : t ∈ Icc (t / 2) c := ⟨(half_lt_self hv.1).le, hv.2.le⟩
  obtain ⟨l, hl, r, hr, ⟨y, hy, ey⟩, hP⟩ := hV (μ t) (hR.maps hvI) h1
  obtain ⟨l', hl', rfl⟩ := h3 l hl
  -- the end of the piece
  obtain ⟨r', hr', er⟩ := hsur (y + 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hrI : r' ∈ Icc (t / 2) c := ⟨hvI.1.trans hr'.1, hr'.2⟩
  have e1 : (banks p x .right).run (μ r') = d.embed (realPt y) := by
    refine up_inj ?_
    rw [← hR.run r' hrI, er, ← emb_up hg hd.rcd (y + 1), add_sub_cancel_right]
  obtain rfl : μ r' = r := hRs (Ioo_subset_Icc_self (hR.maps hrI)) ⟨((hR.maps hvI).1.trans hr.1).le, hr.2.le⟩ (e1.trans ey.symm)
  have hrc : r' < c := hr'.2.lt_of_ne fun h4 => by
    rw [h4, h2] at ey
    exact hy.1.ne (hinj ey)
  have htr : t < r' := (hR.mono.lt_iff_lt hvI hrI).1 hr.1
  have hR' := h (l' / 2) ⟨half_pos hl'.1, (half_lt_self hl'.1).trans (hl'.2.trans hv.2)⟩
  exact ⟨l', hl', r', ⟨htr, hrc.trans hcI.2⟩, deck_bank (fun _ _ h => h) (ins_up hg hd.rcd) hg hp hs hd hc hT e hR' h2 (half_lt_self hl'.1) (hl'.2.trans htr) hrc hP⟩

theorem visit_of_seen {s : Side} {B : Curve} {t : ℝ} (h : Seen p S x s B t) : Visit p S x s B t := by
  obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h⟩ := h
  exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩

/-- All that is used of one sample at the critical weight. -/
theorem copy_ae (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (sA : FlankA) (sB : FlankB) (s5 : SideP) (hp : Fit p) (hc : p.c = crit p.K) (hS : Full (dual p.K) S) :
    AtCur p S fun x d => (Good p x.1 ∧ TipIn p x.1 ∧ LateN p (dS S (dual p.K) π) x) ∧ ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x .left).run c = d.lap.start →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.embed (realPt (1 + d.foot)) →
        ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, PasE (d.embed '' half) (fun _ _ => True) p S x (Side.left.θ+π) (banks p x .left) l r := by
  have hS' := full_dS (N47_2Fin.dual_flowing hp.1.1) hS π
  filter_upwards [lateN h42 hp hS', N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), N72_3Fin.pairStep p hp _ (N72_7Fin.tipSide p hp hc),
    footN h42 hL sA sB s5 hp hc hS', N72_5Fin.facts_ae N72_5Fin.tipStep (N72_5Fin.nullStep h42) (N72_5Fin.walkStep h42) hp hS', N72_7Fin.Kwc.wallCopy_of hL p hp hc]
    with x h1 h2 h3 h4 h5 h6 hf hs d hd
  exact ⟨⟨h2 hf, h3 hf, h1⟩, fun c hcI e t ht et => foot_up (h2 hf) hp hs hd hc (h3 hf) (h6 hf d (N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl)) hcI e
    (h4 hf hs d (cur_of (h5 hf) hd)) ht et⟩

/-- **`CopyVisit`** from the open inputs of the foot. -/
theorem copyVisit_of (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (sA : FlankA) (sB : FlankB) (s5 : SideP) : Inn.CopyVisit := by
  intro p hp hc S hS
  filter_upwards [copy_ae h42 hL sA sB s5 hp hc hS] with x hx hf hs d hd c hcI e t ht y hy ey
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx hf hs d hd
  rcases hy.2.eq_or_lt with h5 | h5
  · obtain ⟨l, hl, r, hr, h6⟩ := h4 c hcI e t ⟨ht.1, ht.2.trans hcI.2⟩ (by rw [ey, h5])
    exact ⟨l, hl, r, hr, passes_of h6.pas⟩
  · exact visit_of_seen (copy_clear h1 hp hs hd h3 hc h2 hcI e ht ⟨hy.1, h5⟩ ey)

/-- **`CopyRun`** from the open inputs of the foot. -/
theorem copyRun_of (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (sA : FlankA) (sB : FlankB) (s5 : SideP) : Inn.CopyRun := by
  intro p hp hc S hS
  filter_upwards [copy_ae h42 hL sA sB s5 hp hc hS] with x hx hf hs d hd t ht et
  obtain ⟨⟨h1, -, -⟩, h4⟩ := hx hf hs d hd
  obtain ⟨c, hcI, e, -⟩ := N72_7Fin.start_time h1 hp hs hd
  obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, k1, k2, k3, k4, k5, k6, k7, -, -, -, k8, k9, k10, k11, k⟩ := h4 c hcI e t ht et
  exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, k1, k2, k3, subset_univ _, k4, k5, k6, k7, k8, subset_univ _, k9, k10, by rw [N25_2Pin.shift_zero]; exact k11, k⟩

end IGBlueprint.Lib.N72_8Fin.Dck
