import IGBlueprint.Lib.N4_6CommonClock
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N4_1Meas

/-! Equality of two oriented physical receiving arcs propagates to their
suffixes after any common proper interior point. The canonical curve clock
removes the two different affine capacity parametrizations. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N4_6SharedTail

open IGBlueprint IGBlueprint.Lib.N4_6CommonClock IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_5B IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.StrongMarkov

/-- The physical suffix of a bank piece is the canonical suffix of its raw
physical parametrization at the corresponding affine parameter. -/
theorem bank_piece_tail {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {c : Curve} {u t b : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htb : t < b) (hb : b ≤ 1)
    (hinside : c.run '' Icc u b ⊆ A.neighborhood C) (hinj : InjOn c.run (Icc u b))
    {p : RawCurve} (hp : Function.Injective p)
    (hraw : ∀ θ : unitInterval, p θ = InverseOn A.f (closure (onSphere C.inside)) (c.run (u+(b-u)*θ))) :
    ∃ α : unitInterval, u+(b-u)*(α : ℝ) = t ∧
      A.piece C c t b = (Curve.ofRaw p).part (Phi p α : ℝ) 1 ∧ (A.piece C c t b).Nontrivial := by
  have hub : u < b := hut.trans_lt htb
  let α : unitInterval := ⟨(t-u)/(b-u),div_nonneg (sub_nonneg.2 hut) (sub_nonneg.2 hub.le),
    (div_le_one (sub_pos.2 hub)).2 (by linarith)⟩
  have hα : u+(b-u)*(α : ℝ) = t := by
    change u+(b-u)*((t-u)/(b-u)) = t
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hub.ne')]
    ring
  obtain ⟨q,hq,hqi,hqr⟩ := bank_piece_raw_of_interval hA (hu.trans hut) htb hb
    ((image_mono (Icc_subset_Icc_left hut)).trans hinside) (hinj.mono (Icc_subset_Icc_left hut))
  have hL := clock_pos hp
  have hpart := part_ofRaw hL α.2 (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one,le_rfl⟩) α.2.2
  rw [phr_one hL] at hpart
  have hphi : phr p (α : ℝ) = (Phi p α : ℝ) := by unfold phr; rw [projIcc_of_mem zero_le_one α.2]
  rw [hphi] at hpart
  refine ⟨α,hα,?_,?_⟩
  · rw [hpart,hq]
    symm
    apply N1_2.ofFun_eq_ofRaw
    intro θ
    have hθ : (α : ℝ)+(1-(α : ℝ))*(θ : ℝ) ∈ unitInterval := by constructor <;> nlinarith [α.2.1,α.2.2,θ.2.1,θ.2.2]
    rw [projIcc_of_mem zero_le_one hθ,hraw,hqr]
    have ha := hα
    congr 2
    change t+(b-t)*(θ : ℝ) = u+(b-u)*((α : ℝ)+(1-(α : ℝ))*(θ : ℝ))
    rw [← ha]
    ring
  · rw [hq,Curve.Nontrivial,IGBlueprint.Lib.N4_1.trace_ofRaw]
    exact ⟨q 0,mem_range_self 0,q 1,mem_range_self 1,fun he => zero_ne_one (hqi he)⟩

/-- Two identical oriented physical pieces have identical nontrivial physical
suffixes after the same genuine bank point visited before their terminal
clock times. -/
theorem equal_tail_after_contact {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {c d : Curve} {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {u t b r q e : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htb : t < b) (hb : b ≤ 1)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hqe : q < e) (he : e ≤ 1)
    (hCinside : c.run '' Icc u b ⊆ A.neighborhood C) (hDinside : d.run '' Icc r e ⊆ B.neighborhood C)
    (hic : InjOn c.run (Icc u b)) (hid : InjOn d.run (Icc r e))
    (hct : c.run t = A.f (realPt x)) (hdq : d.run q = B.f (realPt x))
    (hpiece : A.piece C c u b = B.piece C d r e) :
    A.piece C c t b = B.piece C d q e ∧ (A.piece C c t b).Nontrivial := by
  obtain ⟨p,hpc,hpi,hpr⟩ := bank_piece_raw_of_interval hA hu (hut.trans_lt htb) hb hCinside hic
  obtain ⟨p',hpd,hpi',hpr'⟩ := bank_piece_raw_of_interval hB hr (hrq.trans_lt hqe) he hDinside hid
  obtain ⟨α,hα,hAt,hnon⟩ := bank_piece_tail hA hu hut htb hb hCinside hic hpi hpr
  obtain ⟨β,hβ,hBt,-⟩ := bank_piece_tail hB hr hrq hqe he hDinside hid hpi' hpr'
  have hxK := IGBlueprint.Lib.N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self hx)
  have hpa : p α = realPt x := by rw [hpr,hα,hct,inverse_left hA hxK]
  have hpb : p' β = realPt x := by rw [hpr',hβ,hdq,inverse_left hB hxK]
  have heq : Curve.ofRaw p = Curve.ofRaw p' := hpc.symm.trans (hpiece.trans hpd)
  have heqclock : (Phi p α : ℝ) = (Phi p' β : ℝ) := by
    apply (simple_ofRaw hpi) (Phi p α).2 (Phi p' β).2
    rw [run_Phi hpi,heq,run_Phi hpi',hpa,hpb]
  exact ⟨by rw [hAt,hBt,heq,heqclock],hnon⟩

end IGBlueprint.Lib.N4_6SharedTail
