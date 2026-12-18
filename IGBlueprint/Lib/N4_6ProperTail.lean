import IGBlueprint.Lib.N4_6SharedTail

/-! Equal oriented receiving pieces can be cut after a common proper point,
even if a terminal endpoint is not known to be distinct from all earlier
points. The canonical clock is strictly increasing before the endpoint. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N4_6ProperTail

open IGBlueprint IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_5B
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N17_2Chart

/-- The raw bank piece is the inverse chart of the affine original interval,
without any injectivity condition at its endpoint. -/
theorem bank_piece_raw_cont {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {c : Curve} {u b : ℝ} (hub : u ≤ b)
    (hinside : c.run '' Icc u b ⊆ A.neighborhood C) :
    ∃ p : RawCurve, A.piece C c u b = Curve.ofRaw p ∧
      ∀ θ : unitInterval, p θ = InverseOn A.f (closure (onSphere C.inside)) (c.run (u+(b-u)*θ)) := by
  let P := partP c u b
  have hP (θ : unitInterval) : P θ ∈ A.neighborhood C := by
    apply hinside
    refine ⟨_,?_,rfl⟩
    constructor <;> nlinarith [θ.2.1,θ.2.2]
  let p := comp (InverseOn A.f (closure (onSphere C.inside))) P (continuousOn_inverse hA) hP
  have hK : IsCompact (A.neighborhood C) := isClosed_closure.isCompact.image_of_continuousOn hA.2.1
  refine ⟨p,?_,fun θ => rfl⟩
  unfold BankView.piece
  rw [part_eq,map_ofRaw hK hP (continuousOn_inverse hA)]

/-- A proper original interval induces a raw inverse curve which is
injective on all strictly preterminal parameters. -/
theorem raw_bank_proper_inj {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {c : Curve} {u b : ℝ} (hub : u < b)
    (hinside : c.run '' Icc u b ⊆ A.neighborhood C) (hinj : InjOn c.run (Ico u b))
    {p : RawCurve} (hp : ∀ θ : unitInterval, p θ = InverseOn A.f (closure (onSphere C.inside)) (c.run (u+(b-u)*θ))) :
    InjOn p {θ : unitInterval | θ < 1} := by
  intro α hα β hβ he
  have hm (θ : unitInterval) (ht : θ < 1) : u+(b-u)*(θ : ℝ) ∈ Ico u b := by
    constructor
    · nlinarith [θ.2.1]
    · nlinarith [show (θ : ℝ) < 1 from ht]
  have hz (θ : unitInterval) (ht : θ < 1) : c.run (u+(b-u)*(θ : ℝ)) ∈ A.neighborhood C :=
    hinside ⟨_,⟨(hm θ ht).1,(hm θ ht).2.le⟩,rfl⟩
  have hf := congrArg A.f he
  rw [hp,hp,(inverse_spec hA (hz α hα)).2,(inverse_spec hA (hz β hβ)).2] at hf
  have hh := hinj (hm α hα) (hm β hβ) hf
  apply Subtype.ext
  exact mul_left_cancel₀ (sub_ne_zero.2 hub.ne') (add_left_cancel hh)

/-- A raw curve injective at preterminal parameters is nonconstant and has
positive clock. -/
theorem clock_pos_of_proper_inj {p : RawCurve} (hp : InjOn p {θ : unitInterval | θ < 1}) :
    0 < Curve.clock p 1 := by
  let β : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have he : p 0 ≠ p β := by
    intro h
    have hh := hp (by change (0 : unitInterval) < 1; norm_num) (by change (β : ℝ) < 1; norm_num [β]) h
    have := congrArg Subtype.val hh
    norm_num [β] at this
  exact N6_3.clock_pos_of_ne (u := β) he.symm

/-- Its canonical curve is injective at strictly preterminal parameters. -/
theorem proper_simple_ofRaw {p : RawCurve} (hp : InjOn p {θ : unitInterval | θ < 1}) :
    InjOn (Curve.ofRaw p).run (Ico 0 1) := by
  have hL := clock_pos_of_proper_inj hp
  intro x hx y hy he
  obtain ⟨α,hα⟩ := Phi_surj p hL ⟨x,⟨hx.1,hx.2.le⟩⟩
  obtain ⟨β,hβ⟩ := Phi_surj p hL ⟨y,⟨hy.1,hy.2.le⟩⟩
  have hα1 : α < 1 := lt_of_le_of_ne (show α ≤ 1 from α.2.2) (by
    intro h
    rw [h,Phi_one p hL] at hα
    have := congrArg Subtype.val hα
    change (1 : ℝ) = x at this
    linarith [hx.2])
  have hβ1 : β < 1 := lt_of_le_of_ne (show β ≤ 1 from β.2.2) (by
    intro h
    rw [h,Phi_one p hL] at hβ
    have := congrArg Subtype.val hβ
    change (1 : ℝ) = y at this
    linarith [hy.2])
  have hrun (θ : unitInterval) : (Curve.ofRaw p).run (Phi p θ) = p θ := by
    rw [N1_2.run_eq_rep]
    exact rep_ofRaw_Phi hL θ
  have hx' : (Phi p α : ℝ) = x := congrArg Subtype.val hα
  have hy' : (Phi p β : ℝ) = y := congrArg Subtype.val hβ
  rw [← hx',← hy',hrun,hrun] at he
  exact hx'.symm.trans ((congrArg (fun θ : unitInterval => (Phi p θ : ℝ)) (hp hα1 hβ1 he)).trans hy')

/-- A proper raw parameter has proper canonical clock time. -/
theorem Phi_lt_one_of_proper_inj {p : RawCurve} (hp : InjOn p {θ : unitInterval | θ < 1})
    {α : unitInterval} (hα : α < 1) : (Phi p α : ℝ) < 1 := by
  let β : unitInterval := ⟨((α : ℝ)+1)/2,by linarith [α.2.1],by nlinarith [α.2.2]⟩
  have hαβ : α < β := by change (α : ℝ) < ((α : ℝ)+1)/2; linarith [show (α : ℝ) < 1 from hα]
  have hβ : β < 1 := by change ((α : ℝ)+1)/2 < 1; linarith [show (α : ℝ) < 1 from hα]
  have hL := clock_pos_of_proper_inj hp
  have he : Phi p α ≠ Phi p β := fun he => hαβ.ne (hp hα hβ (eq_of_Phi_eq p hL he))
  have hh : Phi p α < Phi p β := lt_of_le_of_ne (Phi_mono p hαβ.le) he
  exact (show (Phi p α : ℝ) < (Phi p β : ℝ) from hh).trans_le (Phi p β).2.2


/-- The inverse bank suffix of a proper interval is its canonical suffix,
with the raw affine contact as the cut parameter. -/
theorem proper_bank_piece_tail {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {c : Curve} {u t b : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htb : t < b) (hb : b ≤ 1)
    (hinside : c.run '' Icc u b ⊆ A.neighborhood C) (hinj : InjOn c.run (Ico u b))
    {p : RawCurve}
    (hraw : ∀ θ : unitInterval, p θ = InverseOn A.f (closure (onSphere C.inside)) (c.run (u+(b-u)*θ))) :
    ∃ α : unitInterval, α < 1 ∧ u+(b-u)*(α : ℝ) = t ∧
      A.piece C c t b = (Curve.ofRaw p).part (Phi p α : ℝ) 1 ∧ (A.piece C c t b).Nontrivial := by
  have hub : u < b := hut.trans_lt htb
  let α : unitInterval := ⟨(t-u)/(b-u),div_nonneg (sub_nonneg.2 hut) (sub_nonneg.2 hub.le),
    (div_le_one (sub_pos.2 hub)).2 (by linarith)⟩
  have hα1 : α < 1 := (div_lt_one (sub_pos.2 hub)).2 (by linarith)
  have hα : u+(b-u)*(α : ℝ) = t := by
    change u+(b-u)*((t-u)/(b-u)) = t
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hub.ne')]
    ring
  have hsub : c.run '' Icc t b ⊆ A.neighborhood C := (image_mono (Icc_subset_Icc_left hut)).trans hinside
  obtain ⟨q,hq,hqr⟩ := bank_piece_raw_cont hA htb.le hsub
  have hqi := raw_bank_proper_inj hA htb hsub (hinj.mono (show Ico t b ⊆ Ico u b from fun z hz => ⟨hut.trans hz.1,hz.2⟩)) hqr
  have hp := raw_bank_proper_inj hA hub hinside hinj hraw
  have hL := clock_pos_of_proper_inj hp
  have hpart := part_ofRaw hL α.2 (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one,le_rfl⟩) α.2.2
  rw [phr_one hL] at hpart
  have hphi : phr p (α : ℝ) = (Phi p α : ℝ) := by unfold phr; rw [projIcc_of_mem zero_le_one α.2]
  rw [hphi] at hpart
  refine ⟨α,hα1,hα,?_,?_⟩
  · rw [hpart,hq]
    symm
    apply N1_2.ofFun_eq_ofRaw
    intro θ
    have hθ : (α : ℝ)+(1-(α : ℝ))*(θ : ℝ) ∈ unitInterval := by
      constructor <;> nlinarith [α.2.1,α.2.2,θ.2.1,θ.2.2]
    rw [projIcc_of_mem zero_le_one hθ,hraw,hqr]
    congr 2
    change t+(b-t)*(θ : ℝ) = u+(b-u)*((α : ℝ)+(1-(α : ℝ))*(θ : ℝ))
    rw [← hα]
    ring
  · rw [hq,Curve.Nontrivial,IGBlueprint.Lib.N4_1.trace_ofRaw]
    let β : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
    refine ⟨q 0,mem_range_self 0,q β,mem_range_self β,?_⟩
    intro he
    have hh := hqi (show (0 : unitInterval) < 1 by norm_num) (show β < 1 by change (β : ℝ) < 1; norm_num [β]) he
    have := congrArg Subtype.val hh
    norm_num [β] at this

/-- Identical oriented physical receiving pieces have identical nontrivial
suffixes after the same proper bank contact, regardless of terminal
injectivity. -/
theorem equal_tail_after_proper_contact {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {c d : Curve} {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {u t b r q e : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htb : t < b) (hb : b ≤ 1)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hqe : q < e) (he : e ≤ 1)
    (hCinside : c.run '' Icc u b ⊆ A.neighborhood C) (hDinside : d.run '' Icc r e ⊆ B.neighborhood C)
    (hic : InjOn c.run (Ico u b)) (hid : InjOn d.run (Ico r e))
    (hct : c.run t = A.f (realPt x)) (hdq : d.run q = B.f (realPt x))
    (hpiece : A.piece C c u b = B.piece C d r e) :
    A.piece C c t b = B.piece C d q e ∧ (A.piece C c t b).Nontrivial := by
  obtain ⟨p,hpc,hpr⟩ := bank_piece_raw_cont hA (hut.trans htb.le) hCinside
  obtain ⟨p',hpd,hpr'⟩ := bank_piece_raw_cont hB (hrq.trans hqe.le) hDinside
  have hpi := raw_bank_proper_inj hA (hut.trans_lt htb) hCinside hic hpr
  have hpi' := raw_bank_proper_inj hB (hrq.trans_lt hqe) hDinside hid hpr'
  obtain ⟨α,hα1,hα,hAt,hnon⟩ := proper_bank_piece_tail hA hu hut htb hb hCinside hic hpr
  obtain ⟨β,hβ1,hβ,hBt,-⟩ := proper_bank_piece_tail hB hr hrq hqe he hDinside hid hpr'
  have hxK := IGBlueprint.Lib.N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self hx)
  have hpa : p α = realPt x := by rw [hpr,hα,hct,inverse_left hA hxK]
  have hpb : p' β = realPt x := by rw [hpr',hβ,hdq,inverse_left hB hxK]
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

end IGBlueprint.Lib.N4_6ProperTail
