import IGBlueprint.Lib.N4_6ProperTail

/-! Node 6.4, interior tips. Equal tails after a common contact point of the
closed cap: if two bank pieces agree and both pass, at given times, through
the images of one point of the closed cap, their pieces after these times
agree and are nontrivial. This is the proper-contact tail lemma of 4.6 with
the real bank point replaced by any point of the closed cap. -/

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_5B
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N4_6ProperTail

/-- **Equal tails after a common contact.** -/
theorem equal_tail_after_contact {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {c d : Curve} {z : Sph}
    (hz : z ∈ closure (onSphere C.inside))
    {u t b r q e : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htb : t < b) (hb : b ≤ 1)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hqe : q < e) (he : e ≤ 1)
    (hCinside : c.run '' Icc u b ⊆ A.neighborhood C) (hDinside : d.run '' Icc r e ⊆ B.neighborhood C)
    (hic : InjOn c.run (Ico u b)) (hid : InjOn d.run (Ico r e))
    (hct : c.run t = A.f z) (hdq : d.run q = B.f z)
    (hpiece : A.piece C c u b = B.piece C d r e) :
    A.piece C c t b = B.piece C d q e ∧ (A.piece C c t b).Nontrivial := by
  obtain ⟨p,hpc,hpr⟩ := bank_piece_raw_cont hA (hut.trans htb.le) hCinside
  obtain ⟨p',hpd,hpr'⟩ := bank_piece_raw_cont hB (hrq.trans hqe.le) hDinside
  have hpi := raw_bank_proper_inj hA (hut.trans_lt htb) hCinside hic hpr
  have hpi' := raw_bank_proper_inj hB (hrq.trans_lt hqe) hDinside hid hpr'
  obtain ⟨α,hα1,hα,hAt,hnon⟩ := proper_bank_piece_tail hA hu hut htb hb hCinside hic hpr
  obtain ⟨β,hβ1,hβ,hBt,-⟩ := proper_bank_piece_tail hB hr hrq hqe he hDinside hid hpr'
  have hpa : p α = z := by rw [hpr,hα,hct,inverse_left hA hz]
  have hpb : p' β = z := by rw [hpr',hβ,hdq,inverse_left hB hz]
  have heq : Curve.ofRaw p = Curve.ofRaw p' := hpc.symm.trans (hpiece.trans hpd)
  have hαclock : (Phi p α : ℝ) ∈ Ico 0 1 := ⟨(Phi p α).2.1,Phi_lt_one_of_proper_inj hpi hα1⟩
  have hβclock : (Phi p' β : ℝ) ∈ Ico 0 1 := ⟨(Phi p' β).2.1,Phi_lt_one_of_proper_inj hpi' hβ1⟩
  have hrun (p : RawCurve) (hp : 0 < Curve.clock p 1) (θ : unitInterval) :
      (Curve.ofRaw p).run (Phi p θ) = p θ := by
    rw [N1_2.run_eq_rep]
    exact rep_ofRaw_Phi hp θ
  have heqclock : (Phi p α : ℝ) = (Phi p' β : ℝ) := by
    apply proper_simple_ofRaw hpi hαclock hβclock
    rw [hrun p (clock_pos_of_proper_inj hpi),heq,hrun p' (clock_pos_of_proper_inj hpi'),hpa,hpb]
  exact ⟨by rw [hAt,hBt,heq,heqclock],hnon⟩

end IGBlueprint.Lib.N6_4
