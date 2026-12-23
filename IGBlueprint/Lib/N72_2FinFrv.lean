import IGBlueprint.Lib.N72_2FinFrd
import IGBlueprint.Lib.N47_4FinMov

/-!
# Node 72.2, `FreshStep`: valid disk data on a common tail

`valid_tail`: if the walks of two bands have the same tails from the exit of a disk `C` on, a valid cell of `C` for one band is valid for the other.
The normalised secants are fixed at the end of the walks (`esc_exists`, `esc_clk` of 47.4).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N60_4Fin
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen run_mem mem0 mem1 first_run part_of contact_on edge_times)
open IGBlueprint.Lib.N47_4Fin (esc_exists esc_clk out_cont' out_inj' out_cl out_opening)

local notation "I" => unitInterval

variable {a b T : Curve} {x y : Sph} {ψ φ : ℝ → ℝ} {V A : BankPair} {X Y : Curve} {K : ℝ} {C : Chamber}

/-- A part of the common piece. -/
theorem rides_sub (h : Rides T a ψ) {t v : ℝ} (ht : 0 ≤ t) (htv : t ≤ v) (hv : v ≤ 1) : a.part (ψ t) (ψ v) = T.part t v :=
  part_of htv (h.cont.mono (Icc_subset_Icc ht hv)) (h.mono.monotoneOn.mono (Icc_subset_Icc ht hv)) fun r hr =>
    h.run r ⟨ht.trans hr.1, hr.2.trans hv⟩

theorem TailAt.symm (h : TailAt a b x) : TailAt b a x := by
  obtain ⟨T, ψ, φ, h1, h2, h3⟩ := h
  exact ⟨T, φ, ψ, h2, h1, h3⟩

/-- The parts from `x` on agree. -/
theorem TailAt.between (h : TailAt a b x) (ha : a.Simple) (hb : b.Simple) (hp : a.precedes x y) : a.between x y = b.between x y := by
  obtain ⟨T, ψ, φ, h1, h2, h3⟩ := h
  have hx : a.run (ψ 0) = x := (h1.run 0 mem0).trans h3
  have ex : a.firstTime {x} = ψ 0 := by rw [← hx]; exact first_of ha (h1.maps mem0)
  have ey := first_run hp.2.1
  have hle := hp.2.2
  rw [ex] at hle
  obtain ⟨r, hr, er⟩ := h1.surj ⟨hle, (N4_1.firstTime_mem a {y}).2⟩
  have hy : b.run (φ r) = y := by rw [h2.run r hr, ← h1.run r hr, er, ey]
  have hx' : b.run (φ 0) = x := (h2.run 0 mem0).trans h3
  show a.part _ _ = b.part _ _
  rw [ex, ← er, rides_sub h1 le_rfl hr.1 hr.2, ← hx', first_of hb (h2.maps mem0), ← hy, first_of hb (h2.maps hr), rides_sub h2 le_rfl hr.1 hr.2]

/-- What is used of the walks of a band in the closed disc which ends at `-1`. -/
structure Wlk (Z : BankPair) : Prop where
  simple : ∀ s, (Z s).Simple
  sub : ∀ s, (Z s).trace ⊆ closure disc
  finish : ∀ s, (Z s).finish = pt (-1)

theorem wlk_of (h : A.bandLaw K Y) (h0 : Y.start = pt (-1)) : Wlk A :=
  ⟨fun s => (h.1.1 s).1, fun s => (N47_2Fin.walk_closed s).trans h.2.2.1, fun s => (h.1.1 s).2.2.trans h0⟩

theorem opening_I : pt (cis (2*Complex.I.arg)) = pt (-1) := by
  rw [← N47_2Fin.roundIn_zero I_mem, ← round_eq (N47_2Fin.mem_chalf.2 (by simp)), round_zero]

theorem Wlk.esc (h : Wlk A) (s : Side) : ((A s).map (toOut Complex.I)).Simple ∧ ((A s).map (toOut Complex.I)).trace ⊆ closure half ∧
    ((A s).map (toOut Complex.I)).run 1 = pole := by
  obtain ⟨σ, hσ⟩ := exists_seen ((out_cont' I_mem).mono (h.sub s)) ((out_inj' I_mem).mono (h.sub s))
  refine ⟨hσ.simple.2 (h.simple s), ?_, ?_⟩
  · rw [hσ.trace]; rintro _ ⟨x, hx, rfl⟩; exact out_cl I_mem (h.sub s hx)
  · have h1 := hσ.finish
    rw [h.finish, ← opening_I, out_opening I_mem] at h1; exact h1

/-- **The data of a disk go over to a band with the same tails.** -/
theorem valid_tail {w : Word} (hV : Wlk V) (hA : Wlk A) (hCV : C ∈ V.disks) (hT : ∀ s, TailAt (A s) (V s) C.leave) {d : RoundCell}
    (hd : d.valid K w Complex.I V C) : d.valid K w Complex.I A C := by
  obtain ⟨⟨hf1, hf2⟩, hn, ⟨hp1, hp2, s, t, ht, v, hv, x, hx, y, hy, htr, e1, e2, q, hq, hqe⟩, hi⟩ := hd
  have hac : ∀ s, A.across C s = V.across C s := fun s => ((hT s).symm.between (hV.simple s) (hA.simple s) (hCV.2.2.1 s)).symm
  refine ⟨⟨hf1, fun s => by rw [hac s]; exact hf2 s⟩, hn, ⟨hp1, hp2, s, ?_⟩, hi⟩
  have cV := (out_cont' I_mem).mono (hV.sub s)
  have iV := (out_inj' I_mem).mono (hV.sub s)
  obtain ⟨T, ψ, φ, h1, h2, h3⟩ := (hT s).map (hA.simple s) (hV.simple s) ((out_cont' I_mem).mono (hA.sub s)) ((out_inj' I_mem).mono (hA.sub s)) cV iV
  obtain ⟨sV, tV, oV⟩ := hV.esc s
  obtain ⟨sA, tA, oA⟩ := hA.esc s
  -- the pins are in the tail
  have htI : t ∈ I := ⟨ht.1, ht.2.le⟩
  have hφt : φ 0 ≤ t := by
    obtain ⟨σ, hσ⟩ := exists_seen cV iV
    obtain ⟨l, hl', m, hm, hlm, k1, k2, k3⟩ := edge_times (hV.simple s) hCV
    have h4 : d.f (realPt x) ∈ bank d.f s := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hf2 s, k3] at h4
    obtain ⟨r, hr, k4⟩ := h4
    have hrI : r ∈ I := ⟨hl'.1.trans hr.1.le, hr.2.le.trans hm.2⟩
    have k5 : t = σ r := sV htI (hσ.mem hrI) (by rw [hσ.run r hrI, k4]; exact e1)
    have k6 : φ 0 = σ l := sV (h2.maps mem0) (hσ.mem hl') (by rw [h2.run 0 mem0, hσ.run l hl', k1]; exact h3)
    rw [k5, k6]; exact (hσ.mono hl' hrI hr.1).le
  have hvI : v ∈ I := ⟨ht.1.trans hv.1.le, hv.2.le⟩
  obtain ⟨t₀, ht₀, et⟩ := h2.surj ⟨hφt, ht.2.le⟩
  obtain ⟨v₀, hv₀, ev⟩ := h2.surj ⟨hφt.trans hv.1.le, hv.2.le⟩
  have htv₀ : t₀ < v₀ := (h2.mono.lt_iff_lt ht₀ hv₀).1 (by rw [et, ev]; exact hv.1)
  have hv1 : v₀ < 1 := hv₀.2.lt_of_ne fun e => by rw [e, h2.one] at ev; exact hv.2.ne ev.symm
  have hψ1 : ψ v₀ < 1 := by have := h1.mono hv₀ mem1 hv1; rwa [h1.one] at this
  have hψt : ψ t₀ < ψ v₀ := h1.mono ht₀ hv₀ htv₀
  obtain ⟨q', hq'⟩ := esc_exists sA tA oA
  obtain ⟨p, hp⟩ := esc_exists (h2.simple sV) (h2.sub.trans tV) (by have := h2.finish; exact this.trans oV)
  have m1 := esc_clk hp hq le_rfl le_rfl h2.cont h2.mono h2.maps h2.one (fun r hr => h2.run r hr) ht₀.1 htv₀ hv1
  have m2 := esc_clk hp hq' le_rfl le_rfl h1.cont h1.mono h1.maps h1.one (fun r hr => h1.run r hr) ht₀.1 htv₀ hv1
  refine ⟨ψ t₀, ⟨(h1.maps ht₀).1, hψt.trans hψ1⟩, ψ v₀, ⟨hψt, hψ1⟩, x, hx, y, hy, ?_, ?_, ?_, q', hq', ?_⟩
  · rw [rides_sub h1 ht₀.1 htv₀.le hv₀.2, ← rides_sub h2 ht₀.1 htv₀.le hv₀.2, et, ev]; exact htr
  · rw [h1.run _ ht₀, ← h2.run _ ht₀, et]; exact e1
  · rw [h1.run _ hv₀, ← h2.run _ hv₀, ev]; exact e2
  · rw [← m2, m1, et, ev]; exact hqe

end IGBlueprint.Lib.N72_2Fin
