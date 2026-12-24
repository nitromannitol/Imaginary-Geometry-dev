import IGBlueprint.Lib.N77_5FinFstRerStp
import IGBlueprint.Lib.N77_5FinFstCut
import IGBlueprint.Lib.N4_6ClosedHit

/-!
# Node 77.5, `RerouteStep`: heads and tails of chords, cuts at rational disks

`acc_head`, `acc_tail`: accessibility behind a head and in front of a tail of a chord. `exists_disc`: rational disks around interior points.
`share_first`, `share_last`: a common head (tail) which meets the disk has the same first (last) cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (run_part_zero run_part_one trace_part cut_common)

section Small
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem exists_small (p : Sph) {ε : ℝ} (hε : 0 < ε) : ∃ O : Set Sph, IsOpen O ∧ p ∈ O ∧ ∀ x ∈ O, ∀ y ∈ O, sdist x y ≤ ε := by
  obtain ⟨h1,-,h3⟩ := N13_2Fin.small_nbhd (Q := univ) isOpen_univ hε p
  exact ⟨_,h1,⟨mem_univ _,Metric.mem_ball_self (by positivity)⟩,h3⟩

end Small

variable {X Z C : Curve}

theorem fin_run (hZ : Chord Z) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : Z.run t ≠ pole := fun e =>
  h1.ne (hZ.1 ⟨h0,h1.le⟩ ⟨zero_le_one,le_rfl⟩ (e.trans hZ.2.2.1.symm))

/-- A piece of a chord off infinity, as an arc of the plane. -/
theorem planar (hZ : Chord Z) {c d : ℝ} (hcd : c ≠ d) (hc : c ∈ Ico (0 : ℝ) 1) (hd : d ∈ Ico (0 : ℝ) 1) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, pt (γ x) = Z.run (c+(d-c)*x) := by
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, c+(d-c)*x ∈ Ico (0 : ℝ) 1 := fun x hx => by
    have h1 : 0 ≤ 1-x := by linarith [hx.2]
    have e : c+(d-c)*x = (1-x)*c+x*d := by ring
    rw [e]
    constructor
    · have := mul_nonneg h1 hc.1; have := mul_nonneg hx.1 hd.1; linarith
    · rcases hx.1.eq_or_lt with h | h
      · rw [←h]; linarith [hc.2]
      · have := mul_le_mul_of_nonneg_left hc.2.le h1; have := mul_lt_mul_of_pos_left hd.2 h; linarith
  have hv : ∀ x ∈ Icc (0 : ℝ) 1, pt (value (Z.run (c+(d-c)*x))) = Z.run (c+(d-c)*x) := fun x hx =>
    N17_2Chart.pt_value (fin_run hZ (hm x hx).1 (hm x hx).2)
  refine ⟨fun x => value (Z.run (c+(d-c)*x)),fun x hx => ?_,fun x hx y hy e => ?_,hv⟩
  · have h1 : ContinuousAt (fun x : ℝ => Z.run (c+(d-c)*x)) x := ((run_cont Z).comp (by fun_prop)).continuousAt
    exact ((N4_5.continuousAt_value (fin_run hZ (hm x hx).1 (hm x hx).2)).comp (f := fun x : ℝ => Z.run (c+(d-c)*x)) h1).continuousWithinAt
  · have h1 : Z.run (c+(d-c)*x) = Z.run (c+(d-c)*y) := by rw [←hv x hx,←hv y hy]; exact congrArg pt e
    have h2 := hZ.1 ⟨(hm x hx).1,(hm x hx).2.le⟩ ⟨(hm y hy).1,(hm y hy).2.le⟩ h1
    exact mul_left_cancel₀ (sub_ne_zero.2 hcd.symm) (add_left_cancel h2)

theorem acc_head (hZ : Chord Z) {u : ℝ} (h : u = 0 ∨ u ∈ Ioo (0 : ℝ) 1 ∧ Z.run u ∈ half) : Acc (Z.run '' Icc 0 u) (Z.run u) := by
  rcases h with rfl | ⟨hu,hh⟩
  · rw [Icc_self,image_singleton,show Z.run 0 = pt 0 from hZ.2.1]; exact acc_zero
  obtain ⟨γ,g1,g2,g3⟩ := planar hZ (c := 0) (d := u) hu.1.ne ⟨le_rfl,one_pos⟩ ⟨hu.1.le,hu.2⟩
  have e1 : pt (γ 1) = Z.run u := by rw [g3 1 ⟨zero_le_one,le_rfl⟩]; congr 1; ring
  rw [←e1] at hh ⊢
  refine acc_tip g1 g2 isClosed_empty ?_ (fun h => h) hh
  rw [empty_union]
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hx : t/u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hu.1.le,(div_le_one hu.1).2 ht.2⟩
    refine ⟨_,⟨t/u,hx,rfl⟩,?_⟩
    rw [g3 _ hx]; congr 1; have := hu.1.ne'; field_simp; ring
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨_,⟨?_,?_⟩,(g3 x hx).symm⟩
    · have := mul_nonneg hu.1.le hx.1; linarith
    · have := mul_le_mul_of_nonneg_left hx.2 hu.1.le; linarith

theorem acc_tail (hZ : Chord Z) {v : ℝ} (h : v = 1 ∨ v ∈ Ioo (0 : ℝ) 1 ∧ Z.run v ∈ half) : Acc (Z.run '' Icc v 1) (Z.run v) := by
  rcases h with rfl | ⟨hv,hh⟩
  · rw [Icc_self,image_singleton,show Z.run 1 = pole from hZ.2.2.1]; exact acc_pole
  set m := (v+1)/2 with hm
  have hvm : v < m := by rw [hm]; linarith [hv.2]
  have hm1 : m < 1 := by rw [hm]; linarith [hv.2]
  obtain ⟨γ,g1,g2,g3⟩ := planar hZ (c := m) (d := v) hvm.ne' ⟨(hv.1.trans hvm).le,hm1⟩ ⟨hv.1.le,hv.2⟩
  have e1 : pt (γ 1) = Z.run v := by rw [g3 1 ⟨zero_le_one,le_rfl⟩]; congr 1; ring
  rw [←e1] at hh ⊢
  have hp : 0 < m-v := sub_pos.2 hvm
  refine acc_tip g1 g2 (closed_image Z m 1) ?_ ?_ hh
  · ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      rcases le_total m t with h | h
      · exact .inl ⟨t,⟨h,ht.2⟩,rfl⟩
      have hx : (m-t)/(m-v) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hp.le,(div_le_one hp).2 (by linarith [ht.1])⟩
      refine .inr ⟨_,⟨_,hx,rfl⟩,?_⟩
      rw [g3 _ hx]; congr 1; have := hp.ne'; field_simp; ring
    · rintro (⟨t,ht,rfl⟩ | ⟨_,⟨x,hx,rfl⟩,rfl⟩)
      · exact ⟨t,⟨hvm.le.trans ht.1,ht.2⟩,rfl⟩
      refine ⟨_,⟨?_,?_⟩,(g3 x hx).symm⟩
      · have := mul_le_mul_of_nonneg_left hx.2 hp.le; nlinarith
      · have := mul_nonneg hp.le hx.1; nlinarith
  · rw [e1]
    rintro ⟨t,ht,e⟩
    exact run_ne hZ.1 hv.1.le (hvm.trans_le ht.1) ht.2 e.symm

/-- **Rational disks around interior points.** -/
theorem exists_disc {p : Sph} (hp : p ∈ half) {K : Set Sph} (hK : IsClosed K) (h : p ∉ K) : ∃ d : Disc, p ∈ d.set ∧ Disjoint d.set K := by
  obtain ⟨z,hz,rfl⟩ := hp
  have ho : IsOpen (pt ⁻¹' Kᶜ ∩ QuantumZipper.H) := (hK.isOpen_compl.preimage OnePoint.continuous_coe).inter QuantumZipper.isOpen_H
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 ho z ⟨h,hz⟩
  obtain ⟨r,hr0,hr1⟩ := exists_rat_btwn (half_pos hδ)
  have hr2 : (0 : ℝ) < r/2 := half_pos hr0
  obtain ⟨x,hx1,hx2⟩ := exists_rat_btwn (show z.re-(r : ℝ)/2 < z.re by linarith)
  obtain ⟨y,hy1,hy2⟩ := exists_rat_btwn (show z.im-(r : ℝ)/2 < z.im by linarith)
  have hd : ‖(⟨x,y⟩ : ℂ)-z‖ < r := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re,Complex.sub_im]
    rw [abs_of_neg (by linarith),abs_of_neg (by linarith)]
    linarith
  have hs : Metric.closedBall (⟨x,y⟩ : ℂ) r ⊆ Metric.ball z δ := fun w hw => by
    have h1 := mem_closedBall_iff_norm.1 hw
    refine mem_ball_iff_norm.2 ?_
    have h2 := norm_add_le (w-⟨x,y⟩) ((⟨x,y⟩ : ℂ)-z)
    rw [sub_add_sub_cancel] at h2
    linarith
  have hy : (r : ℝ) < y := by
    have h1 : (⟨x,y-r⟩ : ℂ) ∈ Metric.closedBall (⟨x,y⟩ : ℂ) r := by
      refine mem_closedBall_iff_norm.2 ?_
      have e : (⟨x,y-r⟩ : ℂ)-⟨x,y⟩ = (-(r : ℝ) : ℝ)*Complex.I := by apply Complex.ext <;> simp
      rw [e,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hr0]
    have h2 : (0 : ℝ) < y-r := (hb (hs h1)).2
    linarith
  refine ⟨⟨(x,y,r),by exact_mod_cast hr0,by exact_mod_cast hy⟩,⟨z,?_,rfl⟩,disjoint_left.2 ?_⟩
  · refine mem_closedBall_iff_norm.2 ?_
    rw [norm_sub_rev]; exact hd.le
  · rintro _ ⟨w,hw,rfl⟩ h1
    exact (hb (hs hw)).1 h1

/-- A common head may be cut. -/
theorem head_cut (hX : X.Simple) {a θ u : ℝ} (h : C.part 0 θ = X.part 0 a) (h0 : 0 < a) (h1 : a ≤ 1) (hθ : 0 ≤ θ) (hu : u ∈ Icc 0 a) :
    ∃ r ∈ Icc 0 θ, C.part 0 r = X.part 0 u ∧ C.part r θ = X.part u a ∧ C.run r = X.run u :=
  cut_common h0.le hθ h (nontrivial_part hX le_rfl h0 h1) hu

theorem tail_cut (hX : X.Simple) {b θ v : ℝ} (h : C.part θ 1 = X.part b 1) (h0 : 0 ≤ b) (h1 : b < 1) (hθ : θ ≤ 1) (hv : v ∈ Icc b 1) :
    ∃ r ∈ Icc θ 1, C.part θ r = X.part b v ∧ C.part r 1 = X.part v 1 ∧ C.run r = X.run v :=
  cut_common h1.le hθ h (nontrivial_part hX h0 h1 le_rfl) hv

theorem share_first (hX : X.Simple) (hC : C.Simple) {K : Set Sph} (hK : IsClosed K) {a θ t : ℝ} (h : C.part 0 θ = X.part 0 a) (h0 : 0 < a)
    (h1 : a ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : t ∈ Icc 0 a) (hh : X.run t ∈ K) :
    C.part 0 (C.firstTime K) = X.part 0 (X.firstTime K) ∧ C.firstTime K ≤ θ ∧ X.firstTime K ≤ t ∧ (C.trace ∩ K).Nonempty := by
  have htI : t ∈ unitInterval := ⟨ht.1,ht.2.trans h1⟩
  have f1 : X.firstTime K ≤ t := N4_1.firstTime_le htI hh
  have f2 := N4_1.firstTime_mem X K
  have f3 : X.run (X.firstTime K) ∈ K := N4_6ClosedHit.first_hits hK (not_disjoint_iff.2 ⟨_,⟨t,htI,rfl⟩,hh⟩)
  obtain ⟨r,hr,r1,-,r2⟩ := head_cut hX h h0 h1 hθ (u := X.firstTime K) ⟨f2.1,f1.trans ht.2⟩
  have hrI : r ∈ unitInterval := ⟨hr.1,hr.2.trans hθ1⟩
  have hrK : C.run r ∈ K := r2 ▸ f3
  have g1 : C.firstTime K ≤ r := N4_1.firstTime_le hrI hrK
  have g2 := N4_1.firstTime_mem C K
  have g3 : C.run (C.firstTime K) ∈ K := N4_6ClosedHit.first_hits hK (not_disjoint_iff.2 ⟨_,⟨r,hrI,rfl⟩,hrK⟩)
  have e : C.firstTime K = r := by
    have h2 : C.run (C.firstTime K) ∈ (C.part 0 r).trace := by
      rw [trace_part C le_rfl hrI.1 hrI.2]; exact ⟨_,⟨g2.1,g1⟩,rfl⟩
    rw [r1,trace_part X le_rfl f2.1 f2.2] at h2
    obtain ⟨σ,hσ,e⟩ := h2
    have h3 : X.firstTime K ≤ σ := N4_1.firstTime_le ⟨hσ.1,hσ.2.trans f2.2⟩ (e ▸ g3)
    refine hC g2 hrI ?_
    rw [r2,←e,le_antisymm hσ.2 h3]
  rw [e]
  exact ⟨r1,hr.2,f1,_,⟨r,hrI,rfl⟩,hrK⟩

theorem share_last (hX : X.Simple) (hC : C.Simple) {K : Set Sph} (hK : IsClosed K) {b θ t : ℝ} (h : C.part θ 1 = X.part b 1) (h0 : 0 ≤ b)
    (h1 : b < 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : t ∈ Icc b 1) (hh : X.run t ∈ K) :
    C.part (lastT C K) 1 = X.part (lastT X K) 1 ∧ θ ≤ lastT C K ∧ t ≤ lastT X K ∧ (C.trace ∩ K).Nonempty := by
  have htI : t ∈ unitInterval := ⟨h0.trans ht.1,ht.2⟩
  have f1 : t ≤ lastT X K := le_lastT htI hh
  have f2 : lastT X K ∈ unitInterval := ⟨lastT_nonneg X K,lastT_le X K⟩
  have f3 : X.run (lastT X K) ∈ K := lastT_mem hK ⟨_,⟨t,htI,rfl⟩,hh⟩
  obtain ⟨r,hr,-,r1,r2⟩ := tail_cut hX h h0 h1 hθ1 (v := lastT X K) ⟨ht.1.trans f1,f2.2⟩
  have hrI : r ∈ unitInterval := ⟨hθ.trans hr.1,hr.2⟩
  have hrK : C.run r ∈ K := r2 ▸ f3
  have g1 : r ≤ lastT C K := le_lastT hrI hrK
  have g2 : lastT C K ∈ unitInterval := ⟨lastT_nonneg C K,lastT_le C K⟩
  have g3 : C.run (lastT C K) ∈ K := lastT_mem hK ⟨_,⟨r,hrI,rfl⟩,hrK⟩
  have e : lastT C K = r := by
    have h2 : C.run (lastT C K) ∈ (C.part r 1).trace := by
      rw [trace_part C hrI.1 hrI.2 le_rfl]; exact ⟨_,⟨g1,g2.2⟩,rfl⟩
    rw [r1,trace_part X f2.1 f2.2 le_rfl] at h2
    obtain ⟨σ,hσ,e⟩ := h2
    have h3 : σ ≤ lastT X K := le_lastT ⟨f2.1.trans hσ.1,hσ.2⟩ (e ▸ g3)
    refine hC g2 hrI ?_
    rw [r2,←e,le_antisymm h3 hσ.1]
  rw [e]
  exact ⟨r1,hr.1,f1,_,⟨r,hrI,rfl⟩,hrK⟩

end IGBlueprint.Lib.N77_5FinFst
