import IGBlueprint.Lib.N72_7FinClr
import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_6FinSea
import IGBlueprint.Lib.N72_5FinTas
import IGBlueprint.Lib.N4_5B

/-!
# Node 72.7: the old sides and the banks beyond the collision follow clear walks

`clear_tail`: `N72_5Fin.passes_tail` with the clause of `Clear` (same proof). `old_clear`: `N72_5Fin.tailStep` with clear walks. `bank_clear`: the right bank after the foot and the
left bank after the start of the lap. `bank_clear_at`: the same in the form of `N72_6Fin.ClearAt`, off countably many times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good real_cl)
open IGBlueprint.Lib.N72_5Fin (SecantLift exists_sm sec_same pole_sec chord_sec DenseB late_tail rec_old)
open IGBlueprint.Lib.N72_6Fin (Clear)

/-- **Clear walks pass to a curve with the same tail.** -/
theorem clear_tail {p : ConeProfile} {S : WalkTests} {x : DiskPair} {θ : ℝ} {A B : Curve} (hAs : A.Simple) (hBs : B.Simple) (hAs' : ∃ α, SecantLift A α)
    (hA1 : A.finish = pole) (hB1 : B.finish = pole) {c a : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (e : A.part c 1 = B.part a 1)
    {t : ℝ} (ht : t ∈ Ioo c 1) (H : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo r 1, Clear p S x θ B r b) : ∃ v ∈ Ioo t 1, Clear p S x θ A t v := by
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, ha.2.lt_of_ne fun h1 => by
    rw [h1] at e
    have h2 : A.run c = B.run 1 := by rw [← N60_4Fin.part_start A c 1, e, N60_4Fin.part_start]
    exact hc.2.ne (hAs ⟨hc.1, hc.2.le⟩ i1 (h2.trans (hB1.trans hA1.symm)))⟩
  obtain ⟨κ, h⟩ := exists_sm hc ha1 (fun h1 => one_ne_zero (hAs i1 i0 h1)) (fun h1 => one_ne_zero (hBs i1 i0 h1)) e
  have hcI : c ∈ Icc c 1 := ⟨le_rfl, hc.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc c 1 := ⟨hc.2.le, le_rfl⟩
  have htI : t ∈ Icc c 1 := ⟨ht.1.le, ht.2.le⟩
  have hkt : κ t ∈ Ioo a 1 := ⟨by rw [← h.zero]; exact h.mono hcI htI ht.1, by rw [← h.one]; exact h.mono htI h1I ht.2⟩
  obtain ⟨b, hb, hP⟩ := H (κ t) ⟨ha1.1.trans_lt hkt.1, hkt.2⟩
  obtain ⟨v, hv, rfl⟩ := h.surj (show b ∈ Icc a 1 from ⟨(hkt.1.trans hb.1).le, hb.2.le⟩)
  have htv : t < v := (h.mono.lt_iff_lt htI hv).1 hb.1
  have hv1 : v < 1 := (h.mono.lt_iff_lt hv h1I).1 (by rw [h.one]; exact hb.2)
  refine ⟨v, ⟨htv, hv1⟩, ?_⟩
  obtain ⟨U, f, a', b', u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p0, p10, p11, p12, p13, n, p14, p15, q₀, p16, q, p17, w, p18, p19, p20, p21, α, β, s1, s2, z, hz, o₀, ho₀, s3, s4⟩ := hP
  refine ⟨U, f, a', b', u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p0, p10, p11, p12, p13, n, p14, p15, q₀, p16, q, p17, w, p18, p19, p20,
    p21.trans (h.part t htI v ⟨htv.le, hv1.le⟩), ?_⟩
  obtain ⟨α', s1'⟩ := hAs'
  have hsame := sec_same hc ha1 h hA1 hB1 s1' s1
  obtain ⟨z', hz', rfl⟩ := h.surj (show z ∈ Icc a 1 from ⟨(hkt.1.trans hz.1).le, (hz.2.trans hb.2).le⟩)
  have m1 : t < z' := (h.mono.lt_iff_lt htI hz').1 hz.1
  have m2 : z' < v := (h.mono.lt_iff_lt hz' hv).1 hz.2
  refine ⟨α', β, s1', s2, z', ⟨m1, m2⟩, o₀, ho₀, s3.trans (h.run z' hz'), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, s5⟩ := s4 ε hε
  have hkc : ContinuousAt κ z' := h.cont.continuousAt (Icc_mem_nhds (ht.1.trans m1) (m2.trans hv1))
  obtain ⟨δ₁, hδ₁, s6⟩ := Metric.continuousAt_iff.1 hkc δ hδ
  obtain ⟨δ₂, hδ₂, s7⟩ := Metric.isOpen_iff.1 isOpen_Ioo z' (show z' ∈ Ioo c 1 from ⟨ht.1.trans m1, m2.trans hv1⟩)
  refine ⟨min δ (min δ₁ δ₂), by positivity, fun s hs s' hs' o ho o' ho' e1 e2 y hy hyd => ?_⟩
  have k0 := min_le_left δ (min δ₁ δ₂)
  have k1 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_left _ _)
  have k2 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_right _ _)
  set η := min δ (min δ₁ δ₂)
  have hs2 : s' ∈ Ioo (z' - η) (z' + η) := ⟨hs.1.trans hs'.1, hs'.2⟩
  have near : ∀ {r}, r ∈ Ioo (z' - η) (z' + η) → r ∈ Ioo c 1 ∧ κ r ∈ Ioo (κ z' - δ) (κ z' + δ) := fun {r} hr => by
    have h1 : dist r z' < η := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    refine ⟨s7 (h1.trans_le k2), ?_⟩
    have h2 := s6 (h1.trans_le k1)
    rw [Real.dist_eq, abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]
  obtain ⟨n1, n2⟩ := near hs
  obtain ⟨n3, n4⟩ := near hs2
  have i3 : s ∈ Icc c 1 := ⟨n1.1.le, n1.2.le⟩
  have i4 : s' ∈ Icc c 1 := ⟨n3.1.le, n3.2.le⟩
  rw [hsame s s' n1.1.le hs'.1 n3.2]
  exact s5 _ n2 _ ⟨h.mono i3 i4 hs'.1, n4.2⟩ o ⟨by linarith [ho.1], by linarith [ho.2]⟩ o' ⟨ho'.1, by linarith [ho'.2]⟩ (e1.trans (h.run s i3).symm) (e2.trans (h.run s' i4).symm) y hy (hyd.trans_le k0)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

/-- **The old sides follow clear walks** (not random). -/
theorem old_clear (h : Good p x.1) (hd : d.record p x) (hL : LateC p S x) (s : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ v ∈ Ioo t 1, Clear p S x (s.θ+π) (d.old s) t v := by
  obtain ⟨hZ, hZf⟩ := rec_old h hd
  have hl := h.old_lift
  have hB : DenseB p x.1 := fun a b hab hb => by
    obtain ⟨v, hv, X, W, h1, h2, -⟩ := hL a b hab hb
    exact ⟨v, hv, X, W, h1, h2⟩
  have hθ : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  obtain ⟨t₀, ht₀, h1⟩ := late_tail h hB hZ s hθ
  obtain ⟨v, hv, X, W, hX, hW, hC⟩ := hL t₀ _ ht₀ le_rfl
  obtain ⟨a, ha, e⟩ := h1 v hv X W hX hW
  have hc : (d.old s).trace ⊆ closure half := fun y hy => hZ.2.2.1 (Or.inr (N57_2Fin.rim_of hy))
  have h0 : (d.old s).start ≠ pt 0 := by
    rw [(hZ.1.1 s).2.1]
    exact fun e1 => hl.zero (e1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hf := (hZ.1.1 s).2.2.trans hl.start
  exact clear_tail (hZ.1.1 s).1 (hW.1.1 s).1 (pole_sec (hZ.1.1 s).1 hc hf h0) hf ((hW.1.1 s).2.2.trans hX.start) ⟨hθ.1.le, hθ.2⟩ ha e.symm
    ⟨by linarith [ht.1], ht.2⟩ (hC s)

/-- The point where the bank of a side joins the old side: the foot, or the start of the lap. -/
def seam (d : ConeCollision) (s : Side) : Sph := s.select d.lap.start (d.embed (realPt d.foot))

/-- **The bank has the tail of the old side.** -/
theorem bank_tail (hg : Good p x.1) (hp : N72_3Fin.Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (s : Side) :
    ∃ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s ∧ ∃ a ∈ Icc (0 : ℝ) 1, (banks p x s).part c 1 = (d.old s).part a 1 := by
  obtain ⟨-, -, g1, g2, g3, g4, g5, g6, -⟩ := hd.glu
  have hb := (hs.2.2.1.1.1 s).1
  cases s with
  | left =>
    obtain ⟨t, ht, e1, -⟩ := start_time hg hp hs hd
    obtain ⟨θ, hθ, k1, k2⟩ := N60_4Fin.join_split g3
    rw [← g5] at k1 k2
    have e : t = θ := hb ⟨ht.1.le, ht.2.le⟩ hθ (by rw [e1, ← N60_4Fin.part_finish _ 0 θ, k1, g2])
    exact ⟨t, ht, e1, 0, ⟨le_rfl, zero_le_one⟩, by rw [e, k2, N60_4Fin.part_all]⟩
  | right =>
    obtain ⟨t, ht, e1⟩ := foot_time hg hs hd
    have hrem : d.remainder.start = d.lap.finish := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
    have hM0 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).start = d.embed (realPt d.foot) :=
      (N60_4Fin.part_start _ _ _).trans (N47_2Fin.first_run g6.1)
    have hM1 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).finish = d.lap.finish :=
      (N60_4Fin.part_finish _ _ _).trans (N47_2Fin.first_run ⟨1, N47_2Fin.mem1, rfl⟩)
    obtain ⟨θ, hθ, k1, k2⟩ := N60_4Fin.join_split (g1.trans (by rw [start_join (hM1.trans hrem.symm), hM0]) :
      ((d.walls .right).map d.embed).finish = ((d.lap.between (d.embed (realPt d.foot)) d.lap.finish).join d.remainder).start)
    rw [← g4] at k1 k2
    have e : t = θ := hb ⟨ht.1.le, ht.2.le⟩ hθ (by rw [e1, ← N60_4Fin.part_finish _ 0 θ, k1, g1])
    have hO : (d.lap.join d.remainder).Simple := by rw [← hd.lap.1]; exact hd.lap.2.1
    obtain ⟨n, hn, e2⟩ : d.embed (realPt d.foot) ∈ (d.lap.join d.remainder).trace := by rw [← hd.lap.1]; exact lap_old hd.lap hrem g6.1
    obtain ⟨φ, hφ, m1, -⟩ := N60_4Fin.join_split hrem.symm
    have hlap : d.lap.Simple := by
      have hφ0 : 0 < φ := hφ.1.lt_of_ne fun h0 => by
        have hne : d.lap.start ≠ d.lap.finish := by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
        apply hne
        rw [← m1, ← h0, N60_4Fin.part_start, N60_4Fin.part_finish]
      rw [← m1]; exact N4_5B.simple_part hO le_rfl hφ0 hφ.2
    exact ⟨t, ht, e1, n, hn, by rw [e, k2, hd.lap.1, N72_6Fin.tail_split hrem.symm hO hlap hn e2 g6.1]⟩

/-- **The banks beyond the seam follow clear walks** (not random). -/
theorem bank_clear (hg : Good p x.1) (hp : N72_3Fin.Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hL : LateC p S x) (s : Side) :
    ∃ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s ∧ ∀ t ∈ Ioo c 1, ∃ v ∈ Ioo t 1, Clear p S x (s.θ+π) (banks p x s) t v := by
  obtain ⟨c, hc, e, a, ha, h1⟩ := bank_tail hg hp hs hd s
  obtain ⟨hZ, -⟩ := rec_old hg hd.rcd
  obtain ⟨b1, b2⟩ := bank_ends hs s
  have hb := (hs.2.2.1.1.1 s).1
  have hh : halfChord (banks p x s) := ⟨b1, b2, fun y hy => hs.2.2.1.2.2.1 (Or.inr (N57_2Fin.rim_of hy))⟩
  obtain ⟨β, hβ, -⟩ := chord_sec hb hh
  exact ⟨c, hc, e, fun t ht => clear_tail hb (hZ.1.1 s).1 ⟨β, hβ⟩ b2 ((hZ.1.1 s).2.2.trans hg.old_lift.start) ⟨hc.1.le, hc.2⟩ ha h1 ht
    fun r hr => old_clear hg hd.rcd hL s hr⟩

/-- From right neighbourhoods to all but countably many times. -/
theorem off_countable {P : ℝ → ℝ → Prop} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t ∈ Ioo c 1, ∃ v ∈ Ioo t 1, P t v) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo c 1, t ∉ E → ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, P l r := by
  set E := {t ∈ Ioo c 1 | ¬∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, P l r} with hE
  refine ⟨E, ?_, fun t ht hn => by_contra fun h' => hn ⟨ht, h'⟩⟩
  have hsub : E ⊆ {t ∈ E | 𝓝[E ∩ Ioi t] t = ⊥} := by
    intro t ht
    refine ⟨ht, ?_⟩
    obtain ⟨v, hv, h1⟩ := h t ht.1
    refine empty_mem_iff_bot.1 (mem_nhdsWithin.2 ⟨Iio v, isOpen_Iio, hv.1, ?_⟩)
    rintro u ⟨h2, h3, h4⟩
    exact h3.2 ⟨t, ⟨hc.trans_lt ht.1.1, h4⟩, v, ⟨h2, hv.2⟩, h1⟩
  exact countable_setOfPred_isolated_right_within.mono hsub

/-- **The banks beyond the seam**, in the form of `N72_6Fin.ClearAt`. -/
theorem bank_clear_at (hg : Good p x.1) (hp : N72_3Fin.Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hL : LateC p S x) (s : Side) :
    ∃ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s ∧ ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo c 1, t ∉ E →
      ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Clear p S x (s.θ+π) (banks p x s) l r := by
  obtain ⟨c, hc, e, h⟩ := bank_clear hg hp hs hd hL s
  exact ⟨c, hc, e, off_countable hc.1.le h⟩

end IGBlueprint.Lib.N72_7Fin
