import IGBlueprint.Lib.N11_4SqcDrv
import IGBlueprint.Lib.N11_1RepConvFrame
import IGBlueprint.Lib.N17_3FinPath
import InteractingSLE.Spec.Supplement.S9DActivity

/-!
# Node 11.4, `RunStep`: what one knows of the path of a stage

`Nice`: a simple path from `0` in the closed half plane off the pole, which never enters what its past has cut off, and is above the line at a dense set
of times. `nice_of_fine`: the path of a `Fine` stage up to a time is so if it is simple. `fine_of_nice`: a nice path is the path of a `Fine` stage.
`simple_of_map`: the path of a stage is simple if its image in a chart is.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqc

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N17_3Fin (Clocked)
open QuantumZipper (H Hbar fwdHull)

/-- The past of a path, in the plane. -/
def past (y : Curve) (s : ℝ) : Set ℂ := pth y '' Icc 0 s

/-- **A path which can be the path of a stage.** -/
structure Nice (y : Curve) : Prop where
  simple : y.Simple
  start : y.start = pt 0
  fin : pole ∉ y.trace
  maps : MapsTo (pth y) (Icc 0 1) Hbar
  out : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc s 1, pth y u ∈ closure (H \ fillH (past y s))
  thin : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ u ∈ Icc s t, pth y u ∈ H

theorem fine_of_nice {w : Word} (hw : w.ordered) {y : Curve} (h : Nice y) :
    ∃ (b : Stage) (T : ℝ≥0), N11_1FinDefs.Fine w b ∧ 0 < T ∧ b.life = T ∧ y = b.segment T := by
  refine exists_fine hw h.simple h.start h.fin h.maps ?_ ?_
  · rintro s hs _ ⟨u, hu, rfl⟩
    exact h.out s ⟨hs.1.le, hs.2.le⟩ u ⟨hu.1.le, hu.2⟩
  · refine Sec6.drivingCriterionB_of_injOn (pth_inj h.simple h.fin) (eq_empty_of_forall_notMem fun u hu => ?_)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
    have h1 : ∀ v ∈ Icc u (u + ε / 2), v ∈ Ioo (0 : ℝ) 1 ∧ (pth y v).im = 0 := fun v hv =>
      have h2 : v ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.2 ⟨by linarith only [hv.1, hε], by linarith only [hv.2, hε]⟩
      have h3 : v ∈ {u ∈ Ioo (0 : ℝ) 1 | (pth y u).im = 0} := interior_subset (hb h2)
      h3
    obtain ⟨v, hv, hv'⟩ := h.thin u (u + ε / 2) (h1 u ⟨le_rfl, by linarith⟩).1.1.le (by linarith) (h1 _ ⟨by linarith, le_rfl⟩).1.2.le
    exact (show 0 < (pth y v).im from hv').ne' (h1 v hv).2

section Stage

variable {w : Word} {a : Stage} {t : ℝ≥0} (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)

/-- The path of the stage in the time of the stage. -/
def raw (a : Stage) (t : ℝ≥0) (r : ℝ) : ℂ := a.η ((t : ℝ) * r).toNNReal

include ha in
theorem raw_cont : Continuous fun r => (pt (raw a t r) : Sph) :=
  OnePoint.continuous_coe.comp ((N4_3Start.eta_continuous ha.traced.generated).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))

include ha in
theorem exists_clk : ∃ φ, Clocked (a.segment t) (fun r => pt (raw a t r)) φ := N17_3Fin.clocked_fun (raw_cont ha).continuousOn

include ht in
theorem time_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ((((t : ℝ) * r).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life :=
  (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hr.2))).trans ht

include ha h0 ht in
/-- Between two times the path is in the half plane, before the end of the life. -/
theorem raw_up {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 1) : ∃ v ∈ Ioo r s, raw a t v ∈ H := by
  obtain ⟨η, h1, h2, -⟩ := N11_1Rep.global_trace ha
  have t0 : (0 : ℝ) < t := h0
  have hx : ((t : ℝ) * r).toNNReal < ((t : ℝ) * s).toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (mul_pos t0 (hr.trans_lt hrs))).2 (mul_lt_mul_of_pos_left hrs t0)
  obtain ⟨z, hz, hzH⟩ := Supp9D.exists_mem_H_of_isGeneratingTrace (IsLoewnerTrace.isGeneratingTrace (w := a.W) h1)
    ha.traced.frozen.1.continuousOn ha.traced.zero hx ENNReal.coe_lt_top
  have e1 : ((((t : ℝ) * r).toNNReal : ℝ≥0) : ℝ) = t * r := Real.coe_toNNReal _ (mul_nonneg t0.le hr)
  have e2 : ((((t : ℝ) * s).toNNReal : ℝ≥0) : ℝ) = t * s := Real.coe_toNNReal _ (mul_nonneg t0.le (hr.trans hrs.le))
  have z1 : (t : ℝ) * r < z := by rw [← e1]; exact_mod_cast hz.1
  have z2 : (z : ℝ) < t * s := by rw [← e2]; exact_mod_cast hz.2
  refine ⟨z / t, ⟨(lt_div_iff₀' t0).2 z1, (div_lt_iff₀' t0).2 z2⟩, ?_⟩
  have e3 : (t : ℝ) * (z / t) = z := mul_div_cancel₀ _ t0.ne'
  unfold raw
  rw [e3, Real.toNNReal_coe, ← h2 z ((ENNReal.coe_le_coe.2 hz.2.le).trans (time_le ht ⟨hr.trans hrs.le, hs⟩))]
  exact hzH

include ha h0 ht in
/-- **The path of a stage is simple if its image in a chart is.** -/
theorem simple_of_map {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f half) (h : ((a.segment t).map f).Simple) : (a.segment t).Simple := by
  obtain ⟨φ, hφ⟩ := exists_clk (t := t) ha
  set y := a.segment t with hy
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, y.run r ∈ closure half := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := hφ.surj hr
    rw [hφ.run s hs]
    exact N4_5.pt_mem_closure_half (ha.traced.generated.2.1 _ (time_le ht hs))
  have hF : ContinuousOn (f ∘ y.run) (Icc 0 1) := hc.comp (N17_2Window.continuous_run y).continuousOn hrun
  obtain ⟨ψ, hψ⟩ := N17_3Fin.clocked_fun hF
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → y.run u ≠ y.run v := by
    intro u hu v hv huv e
    have e1 : ψ u = ψ v := h (hψ.maps hu) (hψ.maps hv) (by
      show (Curve.ofFun (f ∘ y.run)).run _ = (Curve.ofFun (f ∘ y.run)).run _
      rw [hψ.run u hu, hψ.run v hv]; exact congrArg f e)
    have hcon : ∀ r ∈ Icc u v, f (y.run r) = f (y.run u) := fun r hr => by
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
      have : ψ r = ψ u := le_antisymm ((hψ.mono hr' hv hr.2).trans e1.ge) (hψ.mono hu hr' hr.1)
      have h1 := hψ.run r hr'
      rw [this, hψ.run u hu] at h1
      exact h1.symm
    obtain ⟨r, hr, rfl⟩ := hφ.surj hu
    obtain ⟨s, hs, rfl⟩ := hφ.surj hv
    have hrs : r < s := lt_of_not_ge fun hsr => not_lt.2 (hφ.mono hs hr hsr) huv
    obtain ⟨x, hx, hxH⟩ := raw_up ha h0 ht hr.1 hrs hs.2
    obtain ⟨z, hz, hzH⟩ := raw_up ha h0 ht (hr.1.trans hx.1.le) hx.2 hs.2
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hr.1.trans hx.1.le, hx.2.le.trans hs.2⟩
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hxI.1.trans hz.1.le, hz.2.le.trans hs.2⟩
    have k1 := hcon (φ x) ⟨hφ.mono hr hxI hx.1.le, hφ.mono hxI hs hx.2.le⟩
    have k2 := hcon (φ z) ⟨hφ.mono hr hzI (hx.1.trans hz.1).le, hφ.mono hzI hs hz.2.le⟩
    rw [hφ.run x hxI] at k1
    rw [hφ.run z hzI] at k2
    have k3 : raw a t x = raw a t z := OnePoint.coe_injective (hi (mem_image_of_mem pt hxH) (mem_image_of_mem pt hzH) (k1.trans k2.symm))
    have t0 : (0 : ℝ) < t := h0
    have lt1 : ∀ x : ℝ, 0 ≤ x → x < 1 → (((t : ℝ) * x).toNNReal : ℝ≥0∞) < a.life := fun x hx0 hx1 => by
      refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ?_) ht
      exact (Real.toNNReal_lt_iff_lt_coe (mul_nonneg t0.le hx0)).2 (by nlinarith)
    have k4 := ha.simple.1 (lt1 x hxI.1 (hx.2.trans_le hs.2)) (lt1 z hzI.1 (hz.2.trans_le hs.2)) k3
    have k5 := (Real.toNNReal_eq_toNNReal_iff (mul_nonneg t0.le hxI.1) (mul_nonneg t0.le hzI.1)).1 k4
    exact hz.1.ne (mul_left_cancel₀ t0.ne' k5)
  intro u hu v hv e
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd e (key u hu v hv h1)
  · exact h1
  · exact absurd e.symm (key v hv u hu h1)

include ha ht in
/-- The past of the path is the past of the stage. -/
theorem past_eq {φ : ℝ → ℝ} (hφ : Clocked (a.segment t) (fun r => pt (raw a t r)) φ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    past (a.segment t) (φ r) = a.η '' Icc 0 ((t : ℝ) * r).toNNReal := by
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, pth (a.segment t) (φ s) = raw a t s := fun s hs => by unfold pth; rw [hφ.run s hs]; rfl
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj ⟨hu.1, hu.2.trans (hφ.maps hr).2⟩
    rw [hv s hs]
    rcases le_total s r with h | h
    · exact ⟨_, ⟨zero_le, Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left h t.coe_nonneg)⟩, rfl⟩
    · have e : φ s = φ r := le_antisymm hu.2 (hφ.mono hr hs h)
      rw [← hv s hs, e, hv r hr]
      exact ⟨_, ⟨zero_le, le_rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
    · refine ⟨φ 0, ⟨(hφ.maps ⟨le_rfl, zero_le_one⟩).1, hφ.mono ⟨le_rfl, zero_le_one⟩ hr hr.1⟩, ?_⟩
      rw [hv 0 ⟨le_rfl, zero_le_one⟩]
      have h2 : x ≤ 0 := by simpa [← h] using hx.2
      unfold raw
      rw [mul_zero, Real.toNNReal_zero, le_antisymm h2 zero_le]
    · have t0 : (0 : ℝ) < t := h
      have hx2 : (x : ℝ) ≤ t * r := by
        have := NNReal.coe_le_coe.2 hx.2
        rwa [Real.coe_toNNReal _ (mul_nonneg t0.le hr.1)] at this
      have h1 : (x : ℝ) / t ≤ r := (div_le_iff₀' t0).2 hx2
      have h2 : (x : ℝ) / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, h1.trans hr.2⟩
      refine ⟨φ (x / t), ⟨(hφ.maps h2).1, hφ.mono h2 hr h1⟩, ?_⟩
      rw [hv _ h2]
      unfold raw
      rw [mul_div_cancel₀ _ t0.ne', Real.toNNReal_coe]

include ha in
/-- The hull of a stage at a time up to the end of its life. -/
theorem hull_eq_fill {x : ℝ≥0} (hx : (x : ℝ≥0∞) ≤ a.life) : a.toDrive.hull x = fillH (a.η '' Icc 0 x) := by
  obtain ⟨η, h1, h2, -⟩ := N11_1Rep.global_trace ha
  refine (h1.2.2 x x.coe_nonneg).trans (congrArg fillH ?_)
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, ?_⟩
    rw [← h2 _ ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hx), Real.coe_toNNReal _ hs.1]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s.coe_nonneg, hs.2⟩, h2 s ((ENNReal.coe_le_coe.2 hs.2).trans hx)⟩

include ha h0 ht in
theorem nice_of_fine (hs : (a.segment t).Simple) : Nice (a.segment t) := by
  obtain ⟨φ, hφ⟩ := exists_clk (t := t) ha
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, pth (a.segment t) (φ s) = raw a t s := fun s hs => by unfold pth; rw [hφ.run s hs]; rfl
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ.ends.1]
    unfold raw
    rw [mul_zero, Real.toNNReal_zero, ha.traced.generated.1.1]
  · rintro ⟨u, hu, e⟩
    obtain ⟨r, hr, rfl⟩ := hφ.surj hu
    rw [hφ.run r hr] at e
    exact OnePoint.coe_ne_infty _ e
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := hφ.surj hu
    rw [hv r hr]
    exact ha.traced.generated.2.1 _ (time_le ht hr)
  · intro s hs u hu
    obtain ⟨r, hr, rfl⟩ := hφ.surj hs
    obtain ⟨x, hx, hxu, hrx⟩ : ∃ x ∈ Icc (0 : ℝ) 1, φ x = u ∧ r ≤ x := by
      obtain ⟨x, hx, e⟩ := hφ.surj ⟨hs.1.trans hu.1, hu.2⟩
      rcases le_total r x with h | h
      · exact ⟨x, hx, e, h⟩
      · exact ⟨r, hr, le_antisymm hu.1 (e ▸ hφ.mono hx hr h), le_rfl⟩
    subst hxu
    rw [hv x hx, past_eq ha ht hφ hr]
    obtain ⟨η, h1, h2, -⟩ := N11_1Rep.global_trace ha
    have k := Sec6.trace_mem_closure_domain h1 (ha.traced.frozen.1.comp continuous_real_toNNReal)
      (by show a.W (Real.toNNReal 0) = 0; rw [Real.toNNReal_zero]; exact ha.traced.zero) (NNReal.coe_nonneg ((t : ℝ) * x).toNNReal)
    rw [h2 _ (time_le ht hx)] at k
    have e : fwdHull a.toDrive.realDriver (((t : ℝ) * x).toNNReal : ℝ≥0) = _ := hull_eq_fill ha (time_le ht hx)
    rw [e] at k
    refine closure_mono (Supp9D.H_diff_fillH_anti (image_mono (Icc_subset_Icc_right ?_))) k
    exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hrx t.coe_nonneg)
  · intro u v hu huv hv'
    obtain ⟨r, hr, rfl⟩ := hφ.surj ⟨hu, huv.le.trans hv'⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj ⟨hu.trans huv.le, hv'⟩
    have hrs : r < s := lt_of_not_ge fun h => not_lt.2 (hφ.mono hs hr h) huv
    obtain ⟨x, hx, hxH⟩ := raw_up ha h0 ht hr.1 hrs hs.2
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hr.1.trans hx.1.le, hx.2.le.trans hs.2⟩
    exact ⟨φ x, ⟨hφ.mono hr hxI hx.1.le, hφ.mono hxI hs hx.2.le⟩, by rw [hv x hxI]; exact hxH⟩

end Stage

end IGBlueprint.Lib.N11_4Sqc

end
