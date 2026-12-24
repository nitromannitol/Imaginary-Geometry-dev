import IGBlueprint.Lib.N79_1DlmPln
import IGBlueprint.Lib.N79_1PosInsLoc
import IGBlueprint.Lib.N79_1FedConCrv
import IGBlueprint.Lib.N79_1GwgCrv

/-!
# Node 79.1, a contact with line 1: the times of a line on the passage of a ray

`line_time`: a piece of a simple curve which is a piece of the curve `L`, where `L` runs along the passage `P`, runs along `P` in one strict clock.
`line_time_map`: the same for the image under a homeomorphism of the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib

theorem line_time {A L : Curve} {P : Passage} (hA : A.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h : (A.part a b).subarc L)
    (hP : Along L P) : ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioc a b) ∧ StrictMonoOn σ (Ioc a b) ∧ ∀ x ∈ Ioc a b, σ x ∈ P.I ∧ A.run x = pt (P.pos (σ x)) := by
  obtain ⟨p, q, hp, hpq, hq, e⟩ := N79_1Pos.subarc_eq hA ha hab hb h
  obtain ⟨τ, τc, τm, hτ⟩ := hP p q hp hpq hq
  obtain ⟨k, k0, k1, kc, km, hk, -⟩ := N79_1Pos.part_time hA ha hab hb
  have kI : MapsTo k (Ioc a b) (Ioc 0 1) := fun x hx => by
    have ia : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have ib : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    exact ⟨k0 ▸ km ia (Ioc_subset_Icc_self hx) hx.1, k1 ▸ km.monotoneOn (Ioc_subset_Icc_self hx) ib hx.2⟩
  refine ⟨fun x => τ (k x), τc.comp (kc.mono Ioc_subset_Icc_self) kI,
    fun x hx y hy hxy => τm (kI hx) (kI hy) (km (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy), fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hτ (k x) (kI hx)
  refine ⟨h1, ?_⟩
  rw [← h2, e, hk x (Ioc_subset_Icc_self hx)]

theorem line_time_map {A L : Curve} {P : Passage} {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F) (hA : A.Simple) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (h : (A.part a b).subarc L) (hP : Along (L.map F) P) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioc a b) ∧ StrictMonoOn σ (Ioc a b) ∧ ∀ x ∈ Ioc a b, σ x ∈ P.I ∧ F (A.run x) = pt (P.pos (σ x)) := by
  obtain ⟨φ, φ0, φ1, φm, φI, φs, φr, φp⟩ := N79_1FedCon.map_part hA hF.continuousOn hi.injOn
  obtain ⟨κ, κ0, κ1, κm, κI, κr, κp⟩ := N79_1Gwg.map_parts (A := L) hF.continuousOn
  have ia : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have ib : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  have hS : (A.map F).Simple := by
    intro x hx y hy e
    obtain ⟨x', hx', rfl⟩ := φs x hx
    obtain ⟨y', hy', rfl⟩ := φs y hy
    rw [φr x' hx', φr y' hy'] at e
    rw [hA hx' hy' (hi e)]
  have φc : ContinuousOn φ (Icc 0 1) := (N62_7Fin.Clk.mk φm.monotoneOn φI φs).cont
  obtain ⟨p, q, hp, hpq, hq, e⟩ := N79_1Pos.subarc_eq hA ha hab hb h
  have ip : p ∈ Icc (0 : ℝ) 1 := ⟨hp, hpq.le.trans hq⟩
  have iq : q ∈ Icc (0 : ℝ) 1 := ⟨hp.trans hpq.le, hq⟩
  have sub : ((A.map F).part (φ a) (φ b)).subarc (L.map F) :=
    ⟨κ p, κI ip, κ q, ⟨κm ip iq hpq.le, (κI iq).2⟩, by rw [κp p q hp hpq.le hq, e, φp a b ha hab hb]⟩
  obtain ⟨σ, σc, σm, hσ⟩ := line_time hS (φI ia).1 (φm ia ib hab) (φI ib).2 sub hP
  have s1 : Ioc a b ⊆ Icc 0 1 := fun x hx => ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have φJ : MapsTo φ (Ioc a b) (Ioc (φ a) (φ b)) := fun x hx => ⟨φm ia (s1 hx) hx.1, φm.monotoneOn (s1 hx) ib hx.2⟩
  refine ⟨fun x => σ (φ x), σc.comp (φc.mono s1) φJ, fun x hx y hy hxy => σm (φJ hx) (φJ hy) (φm (s1 hx) (s1 hy) hxy), fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hσ (φ x) (φJ hx)
  exact ⟨h1, by rw [← h2, φr x (s1 hx)]⟩

end IGBlueprint.Lib.N79_1Dlm
