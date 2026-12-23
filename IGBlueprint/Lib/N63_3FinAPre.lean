import IGBlueprint.Lib.N63_3FinAWal
import IGBlueprint.Lib.N64_4FinLog

/-!
# Node 63.3: the bank just before the switch

`old_par`: in the lower disk the old shore goes along the wall from the entry to the switch, in increasing order. `join_inc`: the end of a join is its
second part. `sw_inc`: just before the switch the bank follows the ray of the second label, which is at the switch at the time of the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N63_1Fin (Phi olS ft pos olS_ok old_real phi_old)

variable {d : Host} {s : Side}

theorem val_cont {f : ℝ → Sph} {q : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S) (h : ∀ r ∈ S, f r = realPt (q r)) : ContinuousOn q S := by
  intro r hr
  have h1 : ContinuousWithinAt (fun r => (value (f r)).re) S r := by
    have h2 : f r ≠ pole := by rw [h r hr]; exact OnePoint.coe_ne_infty _
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt ((WindSwap.continuousAt_value h2).comp_continuousWithinAt (hf r hr))
  refine h1.congr (fun x hx => ?_) ?_
  · rw [h x hx]; rfl
  · rw [h r hr]; rfl

/-- **The old shore on the wall of the lower disk.** -/
theorem old_par (C : Ctx d) (hEd : Edg d) (s : Side) : ∃ q : ℝ → ℝ, ContinuousOn q (Icc 0 1) ∧ StrictMonoOn (fun r => s.sign * q r) (Icc 0 1) ∧
    q 0 = 0 ∧ ∀ r ∈ Icc (0 : ℝ) 1, Phi d ((olS (depth d) s).run r) = realPt (q r) := by
  have he := C.dep
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨o1, o2, o3, o4⟩ := olS_ok he s
  have hI := N63_1Fin.phi_inc C.S C.R
  set c := olS (depth d) s with hc
  have hcm : ∀ r ∈ Icc (0 : ℝ) 1, c.run r ∈ closure half := fun r hr => o4 ⟨r, hr, rfl⟩
  have hfc : ContinuousOn (fun r => Phi d (c.run r)) (Icc 0 1) := hI.cont.comp (N17_2Window.continuous_run c).continuousOn hcm
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ x p : ℝ, realPt x = c.run r ∧ (∀ᶠ x' in 𝓝 x, Phi d (realPt x') ∈ range realPt) ∧
      Phi d (c.run r) = realPt p ∧ p ∈ s.ray := fun r hr => by
    obtain ⟨x, h1, h2, h3⟩ := old_real he (show c.run r ∈ (olS (depth d) s).openTrace from ⟨r, hr, rfl⟩)
    obtain ⟨p, h4, h5⟩ := phi_old C.S he h2 h3
    refine ⟨x, p, h1, ?_, by rw [← h1]; exact h4, h5⟩
    have c1 : Continuous fun x' : ℝ => s.sign * x' := continuous_const.mul continuous_id
    by_cases hf : ft (depth d) s = pole
    · filter_upwards [(isOpen_lt continuous_const c1).mem_nhds h2] with x' hx'
      obtain ⟨p', h6, -⟩ := phi_old C.S he hx' (fun h => absurd hf h)
      exact ⟨p', h6.symm⟩
    · filter_upwards [(isOpen_lt continuous_const c1).mem_nhds h2, (isOpen_lt c1 continuous_const).mem_nhds (h3 hf)] with x' hx' hx''
      obtain ⟨p', h6, -⟩ := phi_old C.S he hx' (fun _ => hx'')
      exact ⟨p', h6.symm⟩
  obtain ⟨φ, hφ, hφ'⟩ := phi_foot C hEd s
  have e0 : Phi d (c.run 0) = realPt 0 := by
    show Phi d c.start = _
    rw [o2, N63_1Fin.phi_zero C.R]; exact N7_3Fin.realPt_zero.symm
  have e1 : Phi d (c.run 1) = realPt φ := by
    show Phi d c.finish = _
    rw [o3]; exact hφ'
  set q : ℝ → ℝ := fun r => (value (Phi d (c.run r))).re with hq
  have hqe : ∀ {r p}, Phi d (c.run r) = realPt p → q r = p := fun {r p} h => by
    show (value (Phi d (c.run r))).re = p; rw [h]; rfl
  have hq1 : ∀ r ∈ Icc (0 : ℝ) 1, Phi d (c.run r) = realPt (q r) := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | h0
    · rw [e0, hqe e0]
    · rcases hr.2.eq_or_lt with rfl | h1
      · rw [e1, hqe e1]
      · obtain ⟨x, p, -, -, h3, -⟩ := hin r ⟨h0, h1⟩
        rw [h3, hqe h3]
  have hqc : ContinuousOn q (Icc 0 1) := val_cont hfc hq1
  have hq0 : q 0 = 0 := hqe e0
  have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < s.sign * q r := fun r hr => by
    obtain ⟨x, p, -, -, h3, h4⟩ := hin r hr
    rw [hqe h3]; exact h4
  have inj : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ r' ∈ Ioo (0 : ℝ) 1, q r = q r' → r = r' := fun r hr r' hr' e => by
    obtain ⟨x, p, a1, a2, a3, a4⟩ := hin r hr
    have h3 : c.run r' = c.run r := by
      by_contra hne
      refine hI.sep a2 (hcm r' ⟨hr'.1.le, hr'.2.le⟩) (by rw [a1]; exact hne) ?_
      rw [a1, hq1 r' ⟨hr'.1.le, hr'.2.le⟩, hq1 r ⟨hr.1.le, hr.2.le⟩, e]
    exact (o1 ⟨hr'.1.le, hr'.2.le⟩ ⟨hr.1.le, hr.2.le⟩ h3).symm
  set f : ℝ → ℝ := fun r => s.sign * q r with hf
  have hfc' : ContinuousOn f (Icc 0 1) := continuousOn_const.mul hqc
  have f0 : f 0 = 0 := by show s.sign * q 0 = 0; rw [hq0, mul_zero]
  have hsi : ∀ {x y : ℝ}, s.sign * x = s.sign * y → x = y := fun {x y} h => by cases s <;> simp only [Side.sign] at h <;> linarith
  have str : ∀ a b, 0 ≤ a → a < b → b < 1 → f a < f b := fun a b ha hab hb => by
    have hb0 : 0 < b := ha.trans_lt hab
    have h1 : InjOn f (Icc 0 b) := fun x hx y hy e => by
      rcases hx.1.eq_or_lt with rfl | hx0 <;> rcases hy.1.eq_or_lt with h5 | h5
      · exact h5
      · rw [f0] at e; exact absurd e (hpos y ⟨h5, hy.2.trans_lt hb⟩).ne
      · subst h5; rw [f0] at e; exact absurd e (hpos x ⟨hx0, hx.2.trans_lt hb⟩).ne'
      · exact inj x ⟨hx0, hx.2.trans_lt hb⟩ y ⟨h5, hy.2.trans_lt hb⟩ (hsi e)
    rcases (hfc'.mono (Icc_subset_Icc_right hb.le)).strictMonoOn_of_injOn_Icc' hb0.le h1 with h | h
    · exact h ⟨ha, hab.le⟩ ⟨hb0.le, le_rfl⟩ hab
    · have h2 := h ⟨le_rfl, hb0.le⟩ ⟨hb0.le, le_rfl⟩ hb0
      rw [f0] at h2
      exact absurd h2 (not_lt.2 (hpos b ⟨hb0, hb⟩).le)
  refine ⟨q, hqc, fun a ha b hb hab => ?_, hq0, hq1⟩
  rcases hb.2.eq_or_lt with rfl | hb1
  · obtain ⟨m, m1, m2⟩ := exists_between hab
    refine (str a m ha.1 m1 m2).trans_le ?_
    have h2 : Tendsto f (𝓝[Ioo m 1] 1) (𝓝 (f 1)) := (hfc' 1 z1).mono fun x hx => ⟨(ha.1.trans m1.le).trans hx.1.le, hx.2.le⟩
    have : (𝓝[Ioo m 1] (1 : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot m2
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (str m x (ha.1.trans m1.le) hx.1 hx.2).le
  · exact str a b ha.1 hab hb1

/-- **The end of a join is the second part.** -/
theorem join_inc {A c : Curve} {F : SphereMap} (hF : ContinuousOn (fun r => F (c.run r)) (Icc 0 1)) (hj : A.finish = F c.start)
    (hm : ∀ a b, 0 < a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, F (c.run x) ≠ F (c.run a)) :
    ∃ T₀ ∈ Ico (0 : ℝ) 1, ∃ φ, Agr (A.join (c.map F)).run (fun r => F (c.run r)) T₀ 1 (1/2) 1 φ := by
  have e1 : A.join (c.map F) = Curve.ofFun (N60_3Fin.cat A.run fun r => F (c.run r)) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run A]
    exact N60_3Fin.join_fun (N17_2Window.continuous_run A).continuousOn hF hj
  have hc : ContinuousOn (N60_3Fin.cat A.run fun r => F (c.run r)) unitInterval := by
    have hA : ContinuousOn A.run (Icc 0 1) := (N17_2Window.continuous_run A).continuousOn
    exact N64_4Fin.cat_cont hA hF hj
  obtain ⟨Θ, h⟩ := clocked_fun hc
  rw [← e1] at h
  have hs : StrictMonoOn Θ (Icc (3/4) 1) := fun a ha b hb hab => by
    have haI : a ∈ unitInterval := ⟨by linarith [ha.1], ha.2⟩
    have hbI : b ∈ unitInterval := ⟨by linarith [hb.1], hb.2⟩
    refine lt_of_le_of_ne (h.mono haI hbI hab.le) fun e => ?_
    obtain ⟨x, hx, hne⟩ := hm (2*a-1) (2*b-1) (by linarith [ha.1]) (by linarith) (by linarith [hb.2])
    have hy : (x+1)/2 ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hyI : (x+1)/2 ∈ unitInterval := ⟨haI.1.trans hy.1, hy.2.trans hbI.2⟩
    have h1 : Θ ((x+1)/2) = Θ a := le_antisymm ((h.mono hyI hbI hy.2).trans e.ge) (h.mono haI hyI hy.1)
    have h2 := h.run _ hyI
    rw [h1, h.run a haI, N60_3Fin.cat_r _ _ (by linarith [ha.1]), N60_3Fin.cat_r _ _ (by linarith [ha.1, hy.1])] at h2
    exact hne (by rw [h2]; congr 2; ring)
  have h1 : Θ 1 = 1 := by
    obtain ⟨u, hu, e⟩ := h.surj (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
    have h2 := h.mono hu ⟨zero_le_one, le_rfl⟩ hu.2
    rw [e] at h2
    exact le_antisymm (h.maps ⟨zero_le_one, le_rfl⟩).2 h2
  have ha : ContinuousOn (fun r : ℝ => (r+1)/2) (Icc (1/2) 1) := by fun_prop
  have hma : MapsTo (fun r : ℝ => (r+1)/2) (Icc (1/2) 1) (Icc (3/4) 1) := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have H : Agr (fun r => F (c.run r)) (A.join (c.map F)).run (1/2) 1 (Θ (3/4)) 1 fun r => Θ ((r+1)/2) := by
   refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_⟩
   · exact ((N63_1Fin.clk_cont h).mono fun x hx => ⟨by linarith [hx.1], hx.2⟩).comp ha hma
   · exact hs.comp (fun a _ b _ hab => by linarith) hma
   · norm_num
   · norm_num [h1]
   · have h3 := hma hr
     rw [h.run _ ⟨by linarith [h3.1], h3.2⟩, N60_3Fin.cat_r _ _ (by linarith [h3.1])]
     congr 2; ring
  obtain ⟨φ, hφ, -⟩ := H.symm (by norm_num)
  refine ⟨Θ (3/4), ⟨(h.maps ⟨by norm_num, by norm_num⟩).1, ?_⟩, φ, hφ⟩
  have := hs ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (show (3/4 : ℝ) < 1 by norm_num)
  rwa [h1] at this

/-! ### The switch -/

theorem Ctx.out_inv {p : Sph} (hp : p ∈ d.outC '' closure half) : d.invC p ∈ closure half ∧ d.outC (d.invC p) = p :=
  (Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ d.outC x = p) (by obtain ⟨x, h1, h2⟩ := hp; exact ⟨x, h1, h2⟩) :)

/-- The wall of the side `s` of the lower disk. -/
structure Wv (d : Host) (s : Side) (y : ℝ → ℂ) (T : ℝ → ℝ) : Prop where
  cont : ContinuousOn T s.ray
  mono : StrictMonoOn (fun x => s.sign * T x) s.ray
  eq : ∀ x ∈ s.ray, d.V.chartAt d.u (realPt x) = pt (y (T x))

/-- **The time of the ray along the old shore.** -/
structure Old (d : Host) (s : Side) (y : ℝ → ℂ) (k : ℝ → ℝ) : Prop where
  cont : ContinuousOn k (Ioc 0 1)
  mono : StrictMonoOn k (Ioc 0 1)
  eq : ∀ r ∈ Ioc (0 : ℝ) 1, outD d ((olS (depth d) s).run r) = pt (y (k r))

theorem sgn_T {T : ℝ → ℝ} (hT : StrictMonoOn (fun x => s.sign * T x) s.ray) {x x' : ℝ} (hx : x ∈ s.ray) (hx' : x' ∈ s.ray)
    (h : s.sign * x < s.sign * x') : T x < T x' := by
  cases s with
  | left =>
    have h1 := hT hx' hx (by simp only [Side.sign] at h; linarith)
    simp only [Side.sign] at h1; linarith
  | right =>
    have h1 := hT hx hx' (by simp only [Side.sign] at h; linarith)
    simp only [Side.sign] at h1; linarith

theorem old_of (C : Ctx d) (hEd : Edg d) {y : ℝ → ℂ} {T : ℝ → ℝ} (hT : Wv d s y T) {φ : ℝ} (hφ : Phi d (foot d s) = realPt φ) :
    ∃ k, Old d s y k ∧ k 1 = T φ := by
  obtain ⟨q, q1, q2, q3, q4⟩ := old_par C hEd s
  have hq : ∀ r ∈ Ioc (0 : ℝ) 1, q r ∈ s.ray := fun r hr => by
    have h1 := q2 ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2⟩ hr.1
    simp only [q3, mul_zero] at h1
    exact h1
  have hs : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  refine ⟨T ∘ q, ⟨hT.cont.comp (q1.mono hs) hq, fun a ha b hb hab => sgn_T hT.mono (hq a ha) (hq b hb) (q2 (hs ha) (hs hb) hab), fun r hr => ?_⟩, ?_⟩
  · show d.V.chartAt d.u (Phi d _) = _
    rw [q4 r (hs hr), hT.eq _ (hq r hr)]; rfl
  · show T (q 1) = _
    congr 1
    have h1 := q4 1 ⟨zero_le_one, le_rfl⟩
    rw [show (olS (depth d) s).run 1 = foot d s from (olS_ok C.dep s).2.2.1, hφ] at h1
    exact (N7_3Fin.realPt_inj h1).symm

/-- **Before the switch the bank follows the old shore**, and so the ray. -/
theorem sw_inc (C : Ctx d) {y : ℝ → ℂ} (hy : ∀ t, N28_2Fin.LocArc y t) {k : ℝ → ℝ} (hk : Old d s y k) : Inc (d.outC ∘ qr d s) (fun t => pt (y t)) 1 (k 1) := by
  obtain ⟨o1, o2, o3, o4⟩ := olS_ok C.dep s
  set c := olS (depth d) s with hc
  have hF : ContinuousOn (fun r => outD d (c.run r)) (Icc 0 1) :=
    (N63_1Fin.outD_cont C.R).comp (N17_2Window.continuous_run c).continuousOn fun r hr => o4 ⟨r, hr, rfl⟩
  have hf := C.fol s
  have hj : (Classical.epsilon (follows d s)).finish = outD d c.start := by
    rw [hf.2.1, o2]
    show d.V.chartAt d.u (exchange pole) = d.V.chartAt d.u (Phi d (pt 0))
    rw [N63_1Fin.phi_zero C.R, N17_2Ends.exchange_pole]
  obtain ⟨T₀, hT₀, φ, H⟩ : ∃ T₀ ∈ Ico (0 : ℝ) 1, ∃ φ, Agr (pre d s).run (fun r => outD d (c.run r)) T₀ 1 (1/2) 1 φ := join_inc hF hj fun a b ha hab hb => by
    have hkc : ContinuousOn k (Icc a b) := hk.cont.mono fun x hx => ⟨ha.trans_le hx.1, hx.2.trans hb⟩
    have hka : k a < k b := hk.mono ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
    obtain ⟨δ, hδ, -, hi⟩ := hy (k a)
    obtain ⟨t, t1, t2⟩ := exists_between (lt_min hka (show k a < k a + δ by linarith))
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le hkc ⟨t1.le, t2.le.trans (min_le_left _ _)⟩
    refine ⟨x, hx, fun e => ?_⟩
    have e : outD d ((olS (depth d) s).run x) = outD d ((olS (depth d) s).run a) := e
    rw [hk.eq x ⟨ha.trans_le hx.1, hx.2.trans hb⟩, hk.eq a ⟨ha, hab.le.trans hb⟩] at e
    have := hi ⟨by linarith, by linarith [min_le_right (k b) (k a + δ)]⟩ ⟨by linarith, by linarith⟩ (OnePoint.coe_injective e)
    exact t1.ne' this
  have h2 : Inc (fun r => outD d (c.run r)) (fun t => pt (y t)) 1 (k 1) :=
    ⟨1/2, by norm_num, k (1/2), k, hk.cont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩, hk.mono.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩, rfl, rfl,
      fun r hr => hk.eq r ⟨by linarith [hr.1], hr.2⟩⟩
  have h3 : Inc (d.outC ∘ qr d s) (pre d s).run 1 1 := by
    refine ⟨T₀, hT₀.2, T₀, id, continuousOn_id, strictMonoOn_id, rfl, rfl, fun r hr => ?_⟩
    show d.outC (qr d s r) = (pre d s).run r
    unfold qr
    rw [ite_eq_left hr.2]
    refine (Ctx.out_inv ?_).2
    have hφ := H.maps hT₀.2.le hr
    rw [H.eq r hr]
    exact N63_1Fin.cl_sub C.X (N63_1Fin.outD_cl C.R (o4 ⟨_, ⟨by linarith [hφ.1], hφ.2⟩, rfl⟩))
  exact h3.trans (Inc.trans ⟨T₀, hT₀.2, _, φ, H⟩ h2)

end IGBlueprint.Lib.N63_3Fin
