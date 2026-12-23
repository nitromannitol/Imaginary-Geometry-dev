import IGBlueprint.Lib.N63_5FinLft
import IGBlueprint.Lib.N49_5FinLog
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N63_1FinUms

/-!
# Node 63.5: a bank of the marked point in the logarithmic coordinate

`Par`: the bank of a side in the logarithmic coordinate `ζ`. Up to the time `T` it runs through the ray from the second label (with the increasing
clock `ρ`), and it is at the lift of the switch at the time `T`; before `T` there are times at which it is at the lift of a point of the old shore.
`exists_par` reads this from the clause `follows` of 63.1.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj up_half exchange_up Clocked exists_clocked)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N59_2Fin (wc wc_pole continuousAt_wc)
open IGBlueprint.Lib.N63_1Fin (depths exch_exch exch_cl)
open IGBlueprint.Lib.N49_5Fin (Fol fol_part inv_clock run_moves log_uniq)
open IGBlueprint.Lib.N60_4Fin (run_cont join_split join_adj map_comp map_congr)

variable {d : Host} {s : Side} {F : Sph → ℂ}

/-- The logarithmic coordinate of a point of the cover. -/
def lg (x : Sph) : ℂ := Complex.I * wc x

theorem up_lg {x : Sph} (hx : x ≠ pt 0) : up (lg x) = x := N60_2Fin.up_wc hx
theorem lg_up (τ : ℂ) : lg (up τ) = τ := up_inj (up_lg (up_ne τ))
theorem lg_pole : lg pole = 0 := by unfold lg; rw [wc_pole, mul_zero]

theorem lg_re {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) : (lg x).re ≤ 0 := by
  have h1 := exch_cl hx
  rw [← up_lg h0, exchange_up] at h1
  have h2 := N9_4Fin.mem_shut.1 h1
  simp at h2; linarith

/-- The chart of the upper disk over the cover of the marked point. -/
def Ch (d : Host) : SphereMap := d.inC ∘ coverIn d.q

theorem cov_cl (h : Hs d) {x : Sph} (hx : x ∈ closure half) : coverIn d.q x ∈ closure half := by
  by_cases h0 : x = pt 0
  · rw [h0, N56_9Fin.coverIn_zero]; exact subset_closure ⟨_, h.S.q_mem, rfl⟩
  · rw [← up_lg h0, N50_2Fin.coverIn_up]
    exact N50_2Fin.toHalf_cl h.S.q_mem (N50_2Fin.exp_cball (lg_re hx h0))

theorem cov_exp (h : Hs d) {τ τ' : ℂ} (h1 : τ.re ≤ 0) (h2 : τ'.re ≤ 0) (e : Ch d (up τ) = Ch d (up τ')) : Complex.exp τ = Complex.exp τ' := by
  have e' : d.inC (coverIn d.q (up τ)) = d.inC (coverIn d.q (up τ')) := e
  rw [N50_2Fin.coverIn_up, N50_2Fin.coverIn_up, N50_2Fin.Mh_eq h.hc h.S (N50_2Fin.exp_cball h1),
    N50_2Fin.Mh_eq h.hc h.S (N50_2Fin.exp_cball h2)] at e'
  exact N50_2Fin.Mh_inj h.hc h.S (N50_2Fin.exp_cball h1) (N50_2Fin.exp_cball h2) (add_right_cancel (OnePoint.coe_injective e'))

theorem Lif.ovr' (hF : Lif d F) (h : Hs d) {p : Sph} (hp : p ∈ closure half) : Ch d (up (F p)) = outD d p := by
  show d.inC (coverIn d.q (up (F p))) = _
  rw [hF.ovr p hp]; exact (N63_1Fin.com_spec h.X h.R hp).2

/-- A path of logarithms over one point is constant. -/
theorem const_of {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (he : ∀ r ∈ Icc a b, Complex.exp (g r) = Complex.exp (g a)) :
    ∀ r ∈ Icc a b, g r = g a := fun r hr => by
  have hm : MapsTo (fun s => a + s) (Icc 0 (b - a)) (Icc a b) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := N49_3Fin.lift_const (θ := fun _ => g a) (θ' := fun s => g (a + s)) (sub_nonneg.2 hab) continuousOn_const (hg.comp (by fun_prop) hm)
    (fun s hs => (he _ (hm hs)).symm) (t := r - a) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  simp only [add_sub_cancel, add_zero, sub_self] at this
  exact sub_eq_zero.1 this

/-- A curve with an increasing clock on an interval which is not constant on its parts. -/
theorem fol_map {c : Curve} {Φ : SphereMap} (hc : ContinuousOn Φ c.trace)
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ Icc a b, Φ (c.run r) ≠ Φ (c.run a)) :
    ∃ κ, Fol Φ c (c.map Φ) κ 0 1 ∧ κ 0 = 0 ∧ κ 1 = 1 := by
  have hF : ContinuousOn (Φ ∘ c.run) (Icc 0 1) := hc.comp (run_cont c).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  exact ⟨φ, ⟨Subset.rfl, hφ.strict hn, hφ.toClk.cont, fun t ht => hφ.maps ht, hφ.run⟩, hφ.toClk.zero, hφ.toClk.one⟩

theorem mstart {c : Curve} {Φ : SphereMap} (hc : ContinuousOn Φ c.trace) : (c.map Φ).start = Φ c.start := by
  have hF : ContinuousOn (Φ ∘ c.run) (Icc 0 1) := hc.comp (run_cont c).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  exact hφ.start

theorem mfinish {c : Curve} {Φ : SphereMap} (hc : ContinuousOn Φ c.trace) : (c.map Φ).finish = Φ c.finish := by
  have hF : ContinuousOn (Φ ∘ c.run) (Icc 0 1) := hc.comp (run_cont c).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  exact hφ.finish

/-- The old shore as a curve. -/
theorem old_cl (h : Hs d) (s : Side) : (oldSide d s).start = pt 0 ∧ (oldSide d s).trace ⊆ closure half := by
  by_cases hs : foot d s = pole
  · have h1 : oldSide d s = alongRay s := by
      show (alongRay s).through {foot d s} = _
      rw [hs]; exact N63_1Fin.through_pole s
    rw [h1]
    refine ⟨N14_1.alongRay_start s, fun x hx => ?_⟩
    rw [N7_3Fin.alongRay_trace] at hx
    rcases hx with rfl | ⟨y, -, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact realPt_mem y
  · have h1 : oldSide d s = (alongRay s).through {realPt (N63_1Fin.pos (depth d) s)} := by
      show (alongRay s).through {foot d s} = _
      rw [show foot d s = _ from N63_1Fin.ft_eq hs]
    obtain ⟨-, o2, -, o4⟩ := N63_1Fin.old_facts (N63_1Fin.pos_ray (depths h.R) hs)
    rw [h1]
    refine ⟨o2, ?_⟩
    rw [o4]
    rintro _ ⟨y, -, rfl⟩; exact realPt_mem y

/-- **A bank in the logarithmic coordinate.** -/
structure Par (d : Host) (s : Side) (F : Sph → ℂ) (Z : Curve) (ρ : ℝ → ℝ) (T e : ℝ) : Prop where
  T0 : 0 < T
  T1 : T ≤ 1
  simple : Z.Simple
  start : Z.start = pt 0
  finish : Z.finish = pole
  cl : ∀ t ∈ Icc (0 : ℝ) 1, Z.run t ∈ closure half
  cts : ContinuousOn (coverIn d.q) Z.trace
  top : lg (Z.run T) = F (foot d s)
  cont : ContinuousOn ρ (Icc 0 T)
  mono : StrictMonoOn ρ (Icc 0 T)
  zero : ρ 0 = 0
  last : ρ T = e
  e1 : e < 1
  ray : ∀ t ∈ Icc 0 T, (d.b.arm d.j s).run (ρ t) = Ch d (Z.run t)
  old : ∀ t < T, ∃ r ∈ Ioo t T, ∃ x : ℝ, lg (Z.run r) = F (realPt x)
  img : (Z.part 0 T).map (Ch d) = (d.b.arm d.j s).part 0 e
  fin : ((Z.part 0 T).map (Ch d)).finish = attachment d s
  pre : ((Z.part 0 T).map (Ch d)).Prefix (Z.map (Ch d))
  aft : ∀ t ∈ Icc T 1, ∃ p ∈ closure half, lg (Z.run t) = F p

namespace Par
variable {Z : Curve} {ρ : ℝ → ℝ} {T e : ℝ} (P : Par d s F Z ρ T e)
include P

theorem ne0 {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : Z.run t ≠ pt 0 := fun h => by
  have := P.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans P.start.symm)
  exact ht.1.ne' this

theorem lg_cont : ContinuousOn (fun t => lg (Z.run t)) (Ioc 0 1) := fun t ht =>
  (continuousAt_const.mul (ContinuousAt.comp (g := wc) (continuousAt_wc (P.ne0 ht)) (run_cont Z).continuousAt)).continuousWithinAt

theorem lg_run {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : up (lg (Z.run t)) = Z.run t := up_lg (P.ne0 ht)

theorem lg_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : (lg (Z.run t)).re ≤ 0 := lg_re (P.cl t ⟨ht.1.le, ht.2⟩) (P.ne0 ht)

theorem lg_inj {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1) (h : lg (Z.run t) = lg (Z.run t')) : t = t' :=
  P.simple ⟨ht.1.le, ht.2⟩ ⟨ht'.1.le, ht'.2⟩ (by rw [← P.lg_run ht, ← P.lg_run ht', h])

end Par

/-- **The bank follows the ray up to the switch.** -/
theorem exists_par (h : Hs d) (hF : Lif d F) {Z : Curve} (z1 : Z.Simple) (z2 : Z.start = pt 0) (z3 : Z.finish = pole) (z4 : Z.trace ⊆ closure half)
    (z5 : ContinuousOn (coverIn d.q) Z.trace) (hf : (finalArc d s).start = foot d s) (hf' : (finalArc d s).finish = pole)
    (hft : (finalArc d s).trace ⊆ closure half) {A : Curve} (hn : A.Nontrivial) (hA' : A.finish = d.w)
    (hB : (A.join ((oldSide d s).map (outD d))).StrictPrefix (d.b.arm d.j s)) (hB' : (A.join ((oldSide d s).map (outD d))).finish = attachment d s)
    (hZ : Z.map (Ch d) = (A.join ((oldSide d s).map (outD d))).join ((finalArc d s).map (outD d))) : ∃ ρ T e, Par d s F Z ρ T e := by
  have he := depths h.R
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have o1 : (oldSide d s).finish = foot d s := N63_1Fin.olS_fin he s
  have o2 : (oldSide d s).start = pt 0 ∧ (oldSide d s).trace ⊆ closure half := old_cl h s
  have hO := N63_1Fin.outD_cont h.R
  -- the path in the closed half-plane of the common disk
  have hj : (oldSide d s).finish = (finalArc d s).start := o1.trans hf.symm
  set Y := (oldSide d s).join (finalArc d s) with hY
  obtain ⟨θ₁, t1, y1, y2⟩ := join_split hj
  have y3 : Y.start = pt 0 := (N42_1Fin.start_join hj).trans o2.1
  have y4 : Y.finish = pole := (N42_1Fin.finish_join hj).trans hf'
  have y5 : Y.trace ⊆ closure half := by rw [hY, N7_3Fin.trace_join hj]; exact union_subset o2.2 hft
  have y6 : ∀ r ∈ Icc (0 : ℝ) 1, Y.run r ∈ closure half := fun r hr => y5 ⟨r, hr, rfl⟩
  have y7 : Y.run θ₁ = foot d s := by rw [← o1, ← y1, N60_4Fin.part_finish]
  have t10 : 0 < θ₁ := lt_of_le_of_ne t1.1 fun h0 => foot_ne d s (by rw [← y7, ← h0]; exact y3)
  have ew : ((oldSide d s).map (outD d)).start = d.w := by
    rw [mstart (hO.mono o2.2), o2.1]
    show inD d (exchange (pt 0)) = _
    rw [N7_1C.exchange_zero]; exact h.R.2.2.2.2.1.2.2
  set W := Y.map (outD d) with hW
  have hW' : W = ((oldSide d s).map (outD d)).join ((finalArc d s).map (outD d)) := N8_2Fin.map_join' hj o2.2 hft hO
  set V := Z.map (Ch d) with hV
  have hVA : V = A.join W := by
    rw [hZ, hW', N8_2Fin.join_assoc' (hA'.trans ew.symm)]
    rw [mfinish (hO.mono o2.2), mstart (hO.mono hft), hj]
  -- the clock of the image of this path
  have nY : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ Icc a b, outD d (Y.run r) ≠ outD d (Y.run a) := by
    intro a b ha hab hb
    by_contra hn
    push Not at hn
    have h1 : ∀ r ∈ Icc a b, r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨ha.trans hr.1, hr.2.trans hb⟩
    have h2 := const_of hab.le (hF.cont.comp (run_cont Y).continuousOn fun r hr => y6 r (h1 r hr)) fun r hr =>
      cov_exp h (hF.re _ (y6 r (h1 r hr))) (hF.re _ (y6 a (h1 a ⟨le_rfl, hab.le⟩)))
        (by rw [Function.comp_apply, Function.comp_apply, hF.ovr' h (y6 r (h1 r hr)), hF.ovr' h (y6 a (h1 a ⟨le_rfl, hab.le⟩)), hn r hr])
    obtain ⟨r, hr, hne⟩ := run_moves (c := Y) (by rw [y3, y4]; exact fun h => OnePoint.coe_ne_infty _ h) ha hab hb
    exact hne (hF.inj (y6 r (h1 r hr)) (y6 a (h1 a ⟨le_rfl, hab.le⟩)) (h2 r hr))
  obtain ⟨κ₁, k1, k10, k11⟩ : ∃ κ, Fol (outD d) Y W κ 0 1 ∧ κ 0 = 0 ∧ κ 1 = 1 := fol_map (hO.mono y5) nY
  -- the clock of the image of the bank
  have z6 : ∀ r ∈ Icc (0 : ℝ) 1, Z.run r ∈ closure half := fun r hr => z4 ⟨r, hr, rfl⟩
  have z7 : ∀ r ∈ Ioc (0 : ℝ) 1, Z.run r ≠ pt 0 := fun r hr h0 => hr.1.ne' (z1 ⟨hr.1.le, hr.2⟩ m0 (h0.trans z2.symm))
  have z8 : ContinuousOn (fun t => lg (Z.run t)) (Ioc 0 1) := fun t ht =>
    (continuousAt_const.mul (ContinuousAt.comp (g := wc) (continuousAt_wc (z7 t ht)) (run_cont Z).continuousAt)).continuousWithinAt
  have hCh : ContinuousOn (Ch d) Z.trace := h.X.extC.2.comp z5 fun x hx => cov_cl h (z4 hx)
  obtain ⟨κ, k2, k20, k21⟩ : ∃ κ, Fol (Ch d) Z V κ 0 1 ∧ κ 0 = 0 ∧ κ 1 = 1 := by
    refine fol_map hCh fun a b ha hab hb => ?_
    by_contra hn
    push Not at hn
    set a' := (a + b) / 2 with ha'
    have h1 : ∀ r ∈ Icc a' b, r ∈ Ioc (0 : ℝ) 1 := fun r hr => ⟨by linarith [hr.1], hr.2.trans hb⟩
    have h3 : ∀ r ∈ Icc a' b, r ∈ Icc a b := fun r hr => ⟨by linarith [hr.1], hr.2⟩
    have hab' : a' ≤ b := by linarith
    have ma : a' ∈ Icc a' b := ⟨le_rfl, hab'⟩
    have h2 := const_of hab' (z8.mono h1) fun r hr =>
      cov_exp h (lg_re (z6 r ⟨(h1 r hr).1.le, (h1 r hr).2⟩) (z7 r (h1 r hr))) (lg_re (z6 a' ⟨(h1 a' ma).1.le, (h1 a' ma).2⟩) (z7 a' (h1 a' ma)))
        (by rw [up_lg (z7 r (h1 r hr)), up_lg (z7 a' (h1 a' ma)), hn r (h3 r hr), hn a' (h3 a' ma)])
    have h4 := h2 b ⟨hab', le_rfl⟩
    have h5 := congrArg up h4
    rw [up_lg (z7 b (h1 b ⟨hab', le_rfl⟩)), up_lg (z7 a' (h1 a' ma))] at h5
    have := z1 ⟨(h1 b ⟨hab', le_rfl⟩).1.le, hb⟩ ⟨(h1 a' ma).1.le, (h1 a' ma).2⟩ h5
    linarith
  -- the part which is the image of the path
  have ew' : A.finish = W.start := by
    rw [hA', hW, mstart (hO.mono y5), y3, ← ew, mstart (hO.mono o2.2), o2.1]
  obtain ⟨θ₀, t0, v1, v2⟩ := join_split ew'
  rw [← hVA] at v1 v2
  have t00 : 0 < θ₀ := lt_of_le_of_ne t0.1 fun h0 => by
    rw [← h0, N7_3Fin.part_same] at v1
    rw [← v1] at hn
    have h1 := DefectA06.trace_const (V.run 0)
    obtain ⟨x, hx, y, hy, hne⟩ := hn
    rw [h1] at hx hy
    exact hne (hx.trans hy.symm)
  have t01 : θ₀ < 1 := lt_of_le_of_ne t0.2 fun h0 => by
    rw [h0, N7_3Fin.part_same] at v2
    have h1 := DefectA06.trace_const (V.run 1)
    rw [v2] at h1
    obtain ⟨r, hr, hne⟩ := nY 0 1 le_rfl zero_lt_one le_rfl
    refine hne ?_
    rw [← k1.run r hr, ← k1.run 0 m0]
    have a1 : W.run (κ₁ 0) ∈ W.trace := ⟨_, k1.maps 0 m0, rfl⟩
    have a2 : W.run (κ₁ r) ∈ W.trace := ⟨_, k1.maps r hr, rfl⟩
    rw [h1] at a1 a2; exact a2.trans a1.symm
  have hVne : V.start ≠ V.finish := by
    rw [mstart hCh, mfinish hCh, z2, z3]
    intro h1
    have h2 := h.hc.2.2.2.1 (cov_cl h (N8_2Fin.zero_mem)) (cov_cl h N17_2Chart.pole_mem) h1
    rw [N56_9Fin.coverIn_zero, N56_9Fin.coverIn_pole h.S.q_mem] at h2
    exact N43_5Fin.ne_zero_of_H h.S.q_mem (OnePoint.coe_injective h2)
  obtain ⟨g, g1, g2, g3⟩ := fol_part hVne t00.le t01 le_rfl
  rw [v2] at g1
  obtain ⟨g', i1, i2, i3, i4⟩ := inv_clock t01.le g1.mono g1.cont
  rw [g2, g3] at i1 i2 i4
  obtain ⟨κ', j1, j2, j3, j4⟩ := inv_clock zero_le_one k2.mono k2.cont
  rw [k20, k21] at j1 j2 j4
  -- the time change from the path to the bank
  set μ : ℝ → ℝ := fun v => κ' (g' (κ₁ v)) with hμ
  have a1 : ∀ v ∈ Icc (0 : ℝ) 1, κ₁ v ∈ Icc (0 : ℝ) 1 := fun v hv => k1.maps v hv
  have a2 : ∀ v ∈ Icc (0 : ℝ) 1, g' (κ₁ v) ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨t00.le.trans (i4 _ (a1 v hv)).1.1, (i4 _ (a1 v hv)).1.2⟩
  have a3 : ∀ v ∈ Icc (0 : ℝ) 1, κ (μ v) = g' (κ₁ v) := fun v hv => (j4 _ (a2 v hv)).2
  have a4 : StrictMonoOn μ (Icc 0 1) := fun x hx y hy hxy => j1 (a2 x hx) (a2 y hy) (i1 (a1 x hx) (a1 y hy) (k1.mono hx hy hxy))
  have a5 : ContinuousOn μ (Icc 0 1) := j2.comp (i2.comp k1.cont a1) a2
  have a6 : ∀ v ∈ Icc (0 : ℝ) 1, μ v ∈ Icc (0 : ℝ) 1 := fun v hv => (j4 _ (a2 v hv)).1
  have a7 : 0 < μ 0 := by
    have h1 : κ' 0 < κ' (g' (κ₁ 0)) := j1 m0 (a2 0 m0) (t00.trans_le (i4 _ (a1 0 m0)).1.1)
    have h2 : κ' 0 = 0 := by conv_lhs => rw [← k20]
                             exact j3 0 m0
    rwa [h2] at h1
  have a8 : ∀ v ∈ Icc (0 : ℝ) 1, μ v ∈ Ioc (0 : ℝ) 1 := fun v hv => ⟨a7.trans_le (a4.monotoneOn m0 hv hv.1), (a6 v hv).2⟩
  have a9 : μ 1 = 1 := by
    show κ' (g' (κ₁ 1)) = 1
    rw [k11]
    have h1 : g' 1 = 1 := by conv_lhs => rw [← g3]
                             exact i3 1 ⟨t01.le, le_rfl⟩
    rw [h1]
    conv_lhs => rw [← k21]
    exact j3 1 m1
  have b1 : ∀ v ∈ Icc (0 : ℝ) 1, Ch d (Z.run (μ v)) = outD d (Y.run v) := fun v hv => by
    rw [← k2.run _ (a6 v hv), a3 v hv, ← k1.run v hv]
    have h1 := g1.run _ (i4 _ (a1 v hv)).1
    rw [(i4 _ (a1 v hv)).2] at h1; exact h1.symm
  have b2 : ∀ v ∈ Icc (0 : ℝ) 1, lg (Z.run (μ v)) = F (Y.run v) := by
    refine log_uniq zero_le_one (z8.comp a5 a8) (hF.cont.comp (run_cont Y).continuousOn y6) (fun v hv => ?_) ?_
    · refine cov_exp h (lg_re (z6 _ (a6 v hv)) (z7 _ (a8 v hv))) (hF.re _ (y6 v hv)) ?_
      rw [up_lg (z7 _ (a8 v hv)), b1 v hv, hF.ovr' h (y6 v hv)]
    · rw [a9, show Z.run 1 = pole from z3, show Y.run 1 = pole from y4, lg_pole, hF.inf]
  -- the time of the switch
  have c1 : 0 < κ₁ θ₁ := by rw [← k10]; exact k1.mono m0 t1 t10
  set T := μ θ₁ with hT
  have T0 : 0 < T := (a8 θ₁ t1).1
  have T1 : T ≤ 1 := (a8 θ₁ t1).2
  set b := κ T with hb
  have b0 : 0 < b := by rw [← k20]; exact k2.mono m0 (a6 θ₁ t1) T0
  have bI : b ∈ Icc (0 : ℝ) 1 := k2.maps _ (a6 θ₁ t1)
  have bg : b = g' (κ₁ θ₁) := a3 θ₁ t1
  have bθ : θ₀ < b := by
    have h1 : g' 0 = θ₀ := by conv_lhs => rw [← g2]
                              exact i3 θ₀ ⟨le_rfl, t01.le⟩
    rw [bg, ← h1]; exact i1 m0 (a1 θ₁ t1) c1
  have gb : g b = κ₁ θ₁ := by rw [bg]; exact (i4 _ (a1 θ₁ t1)).2
  have hBV : V.part 0 b = A.join ((oldSide d s).map (outD d)) := by
    have e1 : (oldSide d s).map (outD d) = W.part 0 (κ₁ θ₁) := by
      have := (k1.mono' le_rfl t1.2).part t10 (hO.mono (by rintro _ ⟨r, hr, rfl⟩; exact y6 r ⟨hr.1, hr.2.trans t1.2⟩))
      rw [y1, k10] at this; exact this
    have e2 : V.part θ₀ b = W.part 0 (κ₁ θ₁) := by
      have := (g1.mono' le_rfl bI.2).part bθ continuousOn_id
      rw [g2, gb, N60_4Fin.map_self (f := id) fun _ _ => rfl] at this; exact this
    rw [e1, ← e2, ← v1]; exact (join_adj V t0.1 bθ.le).symm
  have hZB : (Z.part 0 T).map (Ch d) = V.part 0 b := by
    have := (k2.mono' le_rfl T1).part T0 (hCh.mono (by rintro _ ⟨r, hr, rfl⟩; exact ⟨r, ⟨hr.1, hr.2.trans T1⟩, rfl⟩))
    rw [k20] at this; exact this
  obtain ⟨⟨e, he', hBe⟩, hBn⟩ := hB
  have e1 : e < 1 := lt_of_le_of_ne he'.2 fun h1 => hBn (by rw [← hBe, h1]; exact N60_4Fin.part_all _)
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, (d.b.arm d.j s).run (e * v) = V.run (b * v) := fun v hv => by
    rw [← N48_3Fin.part_run _ he' hv, hBe, ← hBV, N48_3Fin.part_run _ bI hv]
  have e0 : 0 < e := lt_of_le_of_ne he'.1 fun h1 => by
    obtain ⟨r, hr, hne⟩ := run_moves hVne le_rfl b0 bI.2
    refine hne ?_
    have h2 := hrun (r / b) ⟨div_nonneg hr.1 b0.le, (div_le_one b0).2 hr.2⟩
    have h3 := hrun 0 m0
    rw [← h1, zero_mul, mul_div_cancel₀ _ b0.ne'] at h2
    rw [← h1, zero_mul, mul_zero] at h3
    exact h2.symm.trans h3
  refine ⟨fun t => e * (κ t / b), T, e, ⟨T0, T1, z1, z2, z3, z6, z5, ?_, ?_, ?_, ?_, ?_, e1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [b2 θ₁ t1, y7]
  · exact continuousOn_const.mul ((k2.cont.mono (Icc_subset_Icc_right T1)).div_const b)
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (k2.mono ⟨hx.1, hx.2.trans T1⟩ ⟨hy.1, hy.2.trans T1⟩ hxy) b0) e0
  · show e * (κ 0 / b) = 0
    rw [k20, zero_div, mul_zero]
  · show e * (κ T / b) = e
    rw [← hb, div_self b0.ne', mul_one]
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans T1⟩
    have h1 : κ t / b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (k2.maps t ht').1 b0.le, (div_le_one b0).2 (k2.mono.monotoneOn ht' (a6 θ₁ t1) ht.2)⟩
    show (d.b.arm d.j s).run (e * (κ t / b)) = _
    rw [hrun _ h1, mul_div_cancel₀ _ b0.ne']; exact k2.run t ht'
  · intro t ht
    have h1 : μ 0 < T := a4 m0 t1 t10
    set m := (max t (μ 0) + T) / 2 with hm
    have h2 : max t (μ 0) < T := max_lt ht h1
    have h3 : t < m := by linarith [le_max_left t (μ 0)]
    have h4 : μ 0 < m := by linarith [le_max_right t (μ 0)]
    have h5 : m < T := by linarith
    obtain ⟨v, hv, ev⟩ := intermediate_value_Icc t10.le (a5.mono (Icc_subset_Icc_right t1.2)) ⟨h4.le, h5.le⟩
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans t1.2⟩
    have h6 : 0 < v := lt_of_le_of_ne hv.1 fun h => by rw [← h] at ev; exact h4.ne ev
    have h7 : v < θ₁ := lt_of_le_of_ne hv.2 fun h => by rw [h] at ev; exact h5.ne' ev
    have h8 : Y.run v ∈ (oldSide d s).openTrace := by
      refine ⟨v / θ₁, ⟨div_pos h6 t10, (div_lt_one t10).2 h7⟩, ?_⟩
      rw [← y1, N48_3Fin.part_run _ t1 ⟨(div_pos h6 t10).le, ((div_lt_one t10).2 h7).le⟩, mul_div_cancel₀ _ t10.ne']
    obtain ⟨x, hx, -⟩ := N63_1Fin.old_real he h8
    exact ⟨m, ⟨h3, h5⟩, x, by rw [← ev, b2 v hv', hx]⟩
  · rw [hZB, hBV, hBe]
  · rw [hZB, hBV]; exact hB'
  · rw [hZB]; exact ⟨b, bI, rfl⟩
  · intro t ht
    obtain ⟨v, hv, ev⟩ := intermediate_value_Icc t1.2 (a5.mono (Icc_subset_Icc_left t1.1)) ⟨ht.1, by rw [a9]; exact ht.2⟩
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨t1.1.trans hv.1, hv.2⟩
    exact ⟨_, y6 v hv', by rw [← ev]; exact b2 v hv'⟩

end IGBlueprint.Lib.N63_5Fin
