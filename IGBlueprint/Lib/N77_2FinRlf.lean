import IGBlueprint.Lib.N77_2FinCor
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N42_4FinCpt
import IGBlueprint.Lib.N36_2FinWidDck

/-!
# Node 77.2: the lifts of one curve

`lift_unique`: two lifts of one curve differ by a sheet and a change of time. Hence the chosen lifts `relativeLift` and `heldLift'`
are known up to these two operations (`rel_spec`, `held_spec`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

local notation "I" => unitInterval

theorem arc_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (fun t => pt (lineArc f t)) I :=
  OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf)

theorem exp_arc_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (fun t => expPacked (pt (lineArc f t))) I :=
  N42_4Fin.expPacked_cont.comp (lineArc_continuousOn hf) fun t ht => by
    rcases Icc_cases ht with rfl | rfl | h
    · exact Or.inr (Or.inr lineArc_zero)
    · exact Or.inr (Or.inl lineArc_one)
    · exact Or.inl (lineArc_mem h)

theorem packed_fun (a : Passage) : a.packedLine = Curve.ofFun fun t => pt (lineArc a.pos t) :=
  N1_2.ofFun_congr fun u _ => by
    unfold lineArc
    split_ifs <;> rfl

theorem exp_fun {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.map expPacked = Curve.ofFun fun t => expPacked (pt (lineArc a.pos t)) := by
  rw [packed_fun,N62_7Fin.map_ofFun (arc_cont ha) (exp_arc_cont ha)]

/-- The packed line does not see a change of time. -/
theorem packed_time {a b : Passage} (ha : ProperLine a.pos) (o : ℝ ≃o ℝ) (h : b.pos = a.pos ∘ o) : b.packedLine = a.packedLine := by
  obtain ⟨E,E0,E1,Es⟩ := exists_iso (g := fun t => N74_1Ray.sig (o t)) (fun s t hst => N74_1Ray.sig_strictMono (o.strictMono hst))
    (fun t => ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩) fun x hx => by
      obtain ⟨t,rfl⟩ := sig_onto hx
      exact ⟨o.symm t,by simp⟩
  have hb : ProperLine b.pos := h ▸ proper_time ha o
  let p : RawCurve := ⟨fun u => pt (lineArc a.pos u),(arc_cont ha).domRestrict⟩
  let q : RawCurve := ⟨fun u => pt (lineArc b.pos u),(arc_cont hb).domRestrict⟩
  rw [packed_fun a,packed_fun b,N1_2.ofFun_eq_ofRaw (q := q) fun _ => rfl,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  refine Quot.sound (N1_2.matchCost_eq_zero_of E fun u => ?_)
  show pt (lineArc b.pos u) = pt (lineArc a.pos (E u))
  rcases Icc_cases u.2 with h0 | h0 | h0
  · have : u = 0 := Subtype.ext h0
    rw [this,E0]; exact congrArg pt (lineArc_zero.trans lineArc_zero.symm)
  · have : u = 1 := Subtype.ext h0
    rw [this,E1]; exact congrArg pt (lineArc_one.trans lineArc_one.symm)
  · obtain ⟨t,ht⟩ := sig_onto h0
    obtain rfl : u = ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ := Subtype.ext ht.symm
    rw [Es]
    have hl (s : ℝ) : N29_5Fin.lt (N74_1Ray.sig s) = s := N74_1Ray.log_sig s
    rw [lineArc_mid h0,lineArc_mid ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,hl,hl,h]
    rfl

/-- The clock of a curve along a lift. -/
theorem line_clock {a : Passage} (ha : ProperLine a.pos) : ∃ E : I ≃ₜ I, StrictMono E ∧ StrictMono E.symm ∧ E 0 = 0 ∧ E 1 = 1 ∧
    ∀ t, (a.packedLine.map expPacked).run (E t) = expPacked (pt (lineArc a.pos t)) := by
  let p : RawCurve := ⟨fun u => expPacked (pt (lineArc a.pos u)),(exp_arc_cont ha).domRestrict⟩
  have e : a.packedLine.map expPacked = Curve.ofRaw p := by
    rw [exp_fun ha,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  rw [e]
  refine N30_1RawClock.exists_raw_clock fun x y hxy => ?_
  by_contra! hn
  have hxy' : (x : ℝ) < y := hxy
  obtain ⟨x',h1,h2⟩ := exists_between hxy'
  obtain ⟨y',h3,h4⟩ := exists_between h2
  have mx : x' ∈ Ioo (0 : ℝ) 1 := ⟨x.2.1.trans_lt h1,h2.trans_le y.2.2⟩
  have my : y' ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans h3,h4.trans_le y.2.2⟩
  have hl : N29_5Fin.lt x' < N29_5Fin.lt y' := lt_strictMono mx my h3
  have key (s : ℝ) (hs : s ∈ Icc (N29_5Fin.lt x') (N29_5Fin.lt y')) : Complex.exp (a.pos s) = Complex.exp (a.pos (N29_5Fin.lt x')) := by
    have h5 (u : ℝ) (hu : u ∈ Icc x' y') : pt (Complex.exp (a.pos (N29_5Fin.lt u))) = p x := by
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans_le hu.1,hu.2.trans_lt my.2⟩
      rw [←N37_4Fin.exp_arc hu']
      exact hn ⟨u,Ioo_subset_Icc_self hu'⟩ ⟨(h1.trans_le hu.1).le,(hu.2.trans_lt h4).le⟩
    rw [←lt_image_Icc mx my h3.le] at hs
    obtain ⟨u,hu,rfl⟩ := hs
    exact OnePoint.coe_injective ((h5 u hu).trans (h5 x' ⟨le_rfl,h3.le⟩).symm)
  have hc := const_of_exp_one (S := Icc (N29_5Fin.lt x') (N29_5Fin.lt y')) (d := fun s => a.pos s - a.pos (N29_5Fin.lt x'))
    isPreconnected_Icc (ha.cont.sub continuous_const).continuousOn
    (fun s hs => by rw [Complex.exp_sub,key s hs,div_self (Complex.exp_ne_zero _)]) ⟨le_rfl,hl.le⟩ ⟨hl.le,le_rfl⟩
  exact hl.ne (ha.inj (sub_left_injective hc))

/-- **Two lifts of one curve** differ by a sheet and a change of time. -/
theorem lift_unique {a b : Passage} {A : Curve} (ha : a.lifts A) (hb : b.lifts A) :
    ∃ (n : ℤ) (o : ℝ ≃o ℝ), b.pos = deck n ∘ a.pos ∘ o := by
  have pa := (proper_of_line ha.1).1
  have pb := (proper_of_line hb.1).1
  obtain ⟨E,h1,h2,h3,h4,h5⟩ := line_clock pa
  obtain ⟨F,g1,g2,g3,g4,g5⟩ := line_clock pb
  rw [ha.2] at h5
  rw [hb.2] at g5
  let G : I ≃o I := (StrictMono.orderIsoOfSurjective (fun u => E.symm (F u)) (h2.comp g1) (E.symm.surjective.comp F.surjective))
  have hG (u : I) : G u = E.symm (F u) := rfl
  have G0 : G 0 = 0 := by rw [hG,g3]; exact E.toEquiv.symm_apply_eq.2 h3.symm
  have G1 : G 1 = 1 := by rw [hG,g4]; exact E.toEquiv.symm_apply_eq.2 h4.symm
  have key (u : I) : expPacked (pt (lineArc b.pos u)) = expPacked (pt (lineArc a.pos (G u))) := by
    rw [←g5,←h5,hG,E.apply_symm_apply]
  have mid (t : ℝ) : (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have := G.strictMono (show (0 : I) < ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ from N74_1Ray.sig_pos t)
      rwa [G0] at this
    · have := G.strictMono (show (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : I) < 1 from N74_1Ray.sig_lt_one t)
      rwa [G1] at this
  let o' : ℝ → ℝ := fun t => N29_5Fin.lt (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩)
  have hm : StrictMono o' := fun s t hst => lt_strictMono (mid s) (mid t) (G.strictMono (N74_1Ray.sig_strictMono hst))
  have hs : Surjective o' := fun y => by
    obtain ⟨u,hu,rfl⟩ := N29_5Fin.exists_lt y
    let v : I := G.symm ⟨u,Ioo_subset_Icc_self hu⟩
    have hv : G v = ⟨u,Ioo_subset_Icc_self hu⟩ := G.apply_symm_apply _
    have hv' : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne v.2.1 fun h => ?_
        have : v = 0 := Subtype.ext h.symm
        rw [this,G0] at hv
        exact hu.1.ne (congrArg Subtype.val hv)
      · refine lt_of_le_of_ne v.2.2 fun h => ?_
        have : v = 1 := Subtype.ext h
        rw [this,G1] at hv
        exact hu.2.ne' (congrArg Subtype.val hv)
    obtain ⟨t,ht⟩ := sig_onto hv'
    refine ⟨t,?_⟩
    have : (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : I) = v := Subtype.ext ht
    simp only [o',this,hv]
  let o : ℝ ≃o ℝ := hm.orderIsoOfSurjective o' hs
  have hexp (t : ℝ) : Complex.exp (b.pos t) = Complex.exp (a.pos (o t)) := by
    have h6 := key ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩
    rw [N37_4Fin.exp_arc ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,N37_4Fin.exp_arc (mid t),
      show N29_5Fin.lt (N74_1Ray.sig t) = t from N74_1Ray.log_sig t] at h6
    exact OnePoint.coe_injective h6
  obtain ⟨n,hn⟩ := exp_eq_deck (hexp 0)
  refine ⟨n,o,funext fun t => ?_⟩
  have hc := const_of_exp_one (S := univ) (d := fun s => b.pos s - a.pos (o s)) isPreconnected_univ
    (pb.cont.sub (pa.cont.comp o.continuous)).continuousOn
    (fun s _ => by rw [Complex.exp_sub,hexp,div_self (Complex.exp_ne_zero _)]) (mem_univ t) (mem_univ 0)
  rw [hn,sub_eq_iff_eq_add] at hc
  rw [hc]
  simp only [comp_apply,deck]; ring

/-- **The relative lift** has the packed line of any lift in the same position. -/
theorem rel_spec {a b : Passage} {A B : Curve} (h : orderedLifts a b (A,B)) :
    orderedLifts a (relativeLift a B) (A,B) ∧ (relativeLift a B).packedLine = b.packedLine := by
  have hA : a.packedLine.map expPacked = A := h.1.2
  have h1 : (relativeLift a B).lifts B ∧ orderedLifts a (relativeLift a B) (a.packedLine.map expPacked,B) :=
    Classical.epsilon_spec (p := fun b : Passage => b.lifts B ∧ orderedLifts a b (a.packedLine.map expPacked,B))
      ⟨b,h.2.1,by rw [hA]; exact h⟩
  rw [hA] at h1
  refine ⟨h1.2,?_⟩
  obtain ⟨n,o,ho⟩ := lift_unique h.2.1 h1.1
  have c := core_of_ordered h
  have c' := core_of_ordered h1.2
  have c2 := c'.time (OrderIso.refl ℝ) o.symm
  have e : (relativeLift a B).pos ∘ o.symm = deck n ∘ b.pos := by
    rw [ho]; funext t; simp
  rw [e] at c2
  have hn := c.sheet (n := n) (by simpa using c2)
  rw [hn,deck_zero_comp] at ho
  exact packed_time c.lg o ho

/-- **The held lift** is a lift, and it is known up to a sheet and a change of time. -/
theorem held_spec {a : Passage} {A : Curve} (ha : a.lifts A) :
    (heldLift' A).lifts A ∧ ∃ (n : ℤ) (o : ℝ ≃o ℝ), (heldLift' A).pos = deck n ∘ a.pos ∘ o := by
  have pa := (proper_of_line ha.1).1
  have h1 : (heldLift' A).lifts A ∧ ((heldLift' A).pos (sInf {s | 0 ≤ ((heldLift' A).pos s).re})).im ∈ Ico 0 fullTurn := by
    refine Classical.epsilon_spec (p := fun a : Passage => a.lifts A ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn) ?_
    have hT : 0 < fullTurn := by unfold fullTurn; positivity
    obtain ⟨n,hn,-⟩ := existsUnique_add_zsmul_mem_Ico hT (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im 0
    refine ⟨a.translate n,⟨⟨ha.1.1,?_⟩,?_⟩,?_⟩
    · have := proper_deck pa n
      exact ⟨this.cont,this.inj,this.lo,this.hi⟩
    · rw [exp_fun (a := a.translate n) (proper_deck pa n),←ha.2,exp_fun pa]
      refine N1_2.ofFun_congr fun t _ => ?_
      rw [N36_2Fin.arc_deck (j := n) (f := a.pos) (g := (a.translate n).pos) rfl,N36_2Fin.expPacked_dk]
    · have e (s : ℝ) : ((a.translate n).pos s).re = (a.pos s).re := by
        show (deck n (a.pos s)).re = _; simp [deck]
      simp only [e]
      have e2 (s : ℝ) : ((a.translate n).pos s).im = (a.pos s).im + n • fullTurn := by
        show (deck n (a.pos s)).im = _; simp [deck]; ring
      rw [e2]
      simpa using hn
  exact ⟨h1.1,lift_unique ha h1.1⟩

end IGBlueprint.Lib.N77_2Fin
