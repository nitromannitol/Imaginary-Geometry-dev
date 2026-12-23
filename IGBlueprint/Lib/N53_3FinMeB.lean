import IGBlueprint.Lib.N53_1FinCCor
import IGBlueprint.Lib.N53_2FinStr

/-!
# Node 53.3, `MeasStep`: the lifted past of the filling and the raw past of the chords

`run_le`: the raw past is a part of the lifted past. `wall_le`: on the two walls the lifted past has no other points. `raw_lift`: so the lifted past
has the same two feet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N53_1Fin (Era Two ck Phy Zc real_same closure_half_cases)
open IGBlueprint.Lib.N53_2Fin (Pas Raw pas_closed pas_gap)
open IGBlueprint.Lib.N29_5Fin (lt pk pk_injective pk_mem)

variable {p : Seed} {d : Walls} {T : Set Lens} {B B' : Lens → Curve} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {l : Lens} {x : ℝ}

/-- The past up to a real time. -/
theorem pas_iff (S : ℝ → ℂ) (x : ℝ) : Pas S (Real.sigmoid x) = S '' Iic x := by
  ext z
  constructor
  · rintro ⟨u, hu, e⟩
    rcases N29_5Fin.Icc_cases ⟨hu.1, hu.2.trans (sig_mem x).2.le⟩ with rfl | rfl | h
    · rw [stp_zero] at e; exact absurd (e ▸ pk_mem z) N29_5Fin.one_notMem_Diam
    · exact absurd hu.2 (not_le.2 (sig_mem x).2)
    · rw [stp_mid S h] at e
      exact ⟨lt u, Real.sigmoid_le_iff.1 (by rw [sig_lt h]; exact hu.2), pk_injective e⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Real.sigmoid s, ⟨(sig_mem s).1.le, Real.sigmoid_le_iff.2 hs⟩, stp_sig S s⟩

variable (H : Era p d T B B' φ ψ S S' q)
include H

theorem zc_inj {x y : ℝ} (e : Zc (Phy S' x) = Zc (Phy S' y)) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (H.zc_strict h)
  · exact h
  · exact absurd e.symm (H.zc_strict h)

/-- **The raw past is a part of the lifted past.** -/
theorem run_le {y : ℝ} (h : y ≤ ck T φ ψ q x) : ∃ s ≤ x, S s = S' y := by
  have hc := H.toTwo.ck_cont
  have hm := H.toTwo.ck_mono
  set K : Set ℝ := ck T φ ψ q ⁻¹' {y} with hK
  have hKc : IsClosed K := isClosed_singleton.preimage hc
  have hKn : K.Nonempty := H.toTwo.ck_surj y
  have hKb : BddBelow K := by
    obtain ⟨b, hb⟩ := (H.toTwo.ck_bot.eventually (eventually_lt_atBot y)).exists
    exact ⟨b, fun s hs => le_of_lt (hm.reflect_lt (hb.trans_eq (show ck T φ ψ q s = y from hs).symm))⟩
  have h1 : ck T φ ψ q (sInf K) = y := hKc.csInf_mem hKn hKb
  have h2 : ∀ s, s < sInf K → ck T φ ψ q s < y := fun s hs => lt_of_le_of_ne (h1 ▸ hm hs.le) fun e => absurd (csInf_le hKb e) (not_le.2 hs)
  refine ⟨sInf K, not_lt.1 fun h3 => absurd (h2 x h3) (not_lt.2 h), ?_⟩
  have h3 := H.toTwo.ck_run (fun l hl r hr h => (H.prj l hl).run r hr h) (x := sInf K) fun s u hs hu e => by
    have h4 := h2 s hs
    have h5 := hm hu.le
    rw [h1, ← e] at h5
    exact absurd h4 (not_lt.2 h5)
  rw [h1] at h3; exact h3.symm

/-- **On the walls the lifted past has no other points.** -/
theorem wall_le {y : ℝ} (hy : y ≤ x) (hz : S y ∈ range (wallLines p d).1.pos ∨ S y ∈ range (wallLines p d).2.pos) :
    ∃ y' ≤ ck T φ ψ q x, S' y' = S y := by
  have hm := H.toTwo.ck_mono
  rcases H.one.cov y with ⟨l, hl, r, hr, rfl⟩ | h
  · have hrI := Ioo_subset_Icc_self hr
    have hqI := H.toTwo.maps hl hrI
    have hp := H.one.path l hl r hrI
    have hcl : (B l).run r ∈ closure half := (H.one.ch l hl).sub ⟨r, hrI, rfl⟩
    have key : (B l).run r ∈ N36_2Fin.Past (B' l) (q l r) := by
      rcases closure_half_cases hcl with h1 | h1 | ⟨t, h1⟩
      · exfalso
        have hv := (H.one.inc l hl).1
        have h2 : S (φ l r) ∈ points l.dom := by
          rw [hp]
          obtain ⟨w, hw, e⟩ := hv.2.1 (N17_2Raw.mapsTo_exchange_half h1)
          show unpack (l.chart (exchange ((B l).run r))) ∈ _
          rw [← e, N29_5Fin.packed_eq, N29_5Fin.unpack_pk]; exact hw
        have h3 := N53_1Fin.Run.dom_gap H.one hl h2
        rcases hz with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact (N29_5Fin.range_notMem_sides H.one.str.la t).1 (ht ▸ h3.1)
        · exact (N29_5Fin.range_notMem_sides H.one.str.lc t).2 (ht ▸ h3.2)
      · exact absurd h1 ((H.one.ch l hl).fn' r ⟨hrI.1, hr.2⟩)
      · rw [h1]
        exact real_same (H.two.ch l hl) (H.prj l hl) (H.hits l hl) (H.one.ch l hl).st hrI (h1 ▸ ⟨r, ⟨hrI.1, le_rfl⟩, rfl⟩)
    obtain ⟨r', hr', e⟩ := key
    have hrI' : r' ∈ Icc (0:ℝ) 1 := ⟨hr'.1, hr'.2.trans hqI.2⟩
    refine ⟨ψ l r', ?_, ?_⟩
    · refine ((H.two.mono l hl).monotoneOn hrI' hqI hr'.2).trans ?_
      rw [← H.toTwo.ck_cell hl hrI]; exact hm hy
    · rw [H.two.path l hl r' hrI', hp]
      show unpack (l.chart (exchange ((B' l).run r'))) = unpack (l.chart (exchange ((B l).run r)))
      rw [e]
  · exact ⟨_, hm hy, H.toTwo.ck_contact h⟩

theorem pas_sub : Pas S' (Real.sigmoid (ck T φ ψ q x)) ⊆ Pas S (Real.sigmoid x) := by
  rw [pas_iff, pas_iff]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs, e⟩ := run_le H hy
  exact ⟨s, hs, e⟩

theorem pas_wall {z : ℂ} (h : z ∈ Pas S (Real.sigmoid x)) (hz : z ∈ range (wallLines p d).1.pos ∨ z ∈ range (wallLines p d).2.pos) :
    z ∈ Pas S' (Real.sigmoid (ck T φ ψ q x)) := by
  rw [pas_iff] at h ⊢
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', h1, h2⟩ := wall_le H hy hz
  exact ⟨y', h1, h2⟩

/-- **The lifted past has the same two feet.** -/
theorem raw_lift {l₀ h₀ : ℝ} (R : Raw (wallLines p d).1.pos (wallLines p d).2.pos (Pas S' (Real.sigmoid (ck T φ ψ q x))) l₀ h₀) :
    Raw (wallLines p d).1.pos (wallLines p d).2.pos (Pas S (Real.sigmoid x)) l₀ h₀ :=
  { hA := R.hA, hP := R.hP, AP := R.AP, PB := R.PB
    closed := pas_closed H.one (sig_mem x).2.le
    down := fun z hz => (pas_gap H.one (sig_mem x).2.le hz).1
    up := fun z hz => (pas_gap H.one (sig_mem x).2.le hz).2
    memA := fun u => by
      rw [← R.memA]; exact ⟨fun h => pas_wall H h (.inl ⟨u, rfl⟩), fun h => pas_sub H h⟩
    memP := fun u => by
      rw [← R.memP]; exact ⟨fun h => pas_wall H h (.inr ⟨u, rfl⟩), fun h => pas_sub H h⟩
    footA := R.footA, footP := R.footP }

end IGBlueprint.Lib.N53_3Fin.Me
