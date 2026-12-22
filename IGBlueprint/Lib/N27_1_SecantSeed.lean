import IGBlueprint.Lib.N27_1_BankPair
import IGBlueprint.Lib.N27_1_CommonMean
import IGBlueprint.Lib.N27_1_ReadFinal
import IGBlueprint.Lib.N27_1_LateIsolated
import IGBlueprint.Lib.N24_3PhysicalClock
import IGBlueprint.S22

/-! Node 27.1, piece 11c: immediately before the exit the secant lifts of the two coupled curves
agree through the chart, with no integer left. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

theorem chi_ne_zero_of_flowing {k : ℝ} (hk : flowing k) : chi k ≠ 0 := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk.1
  have hs2 : √k < 2 := (Real.sqrt_lt' two_pos).2 (by linarith [hk.2])
  have h : 0 < 2 / √k - √k / 2 := by
    rw [sub_pos, div_lt_div_iff₀ two_pos hs]
    nlinarith
  exact ne_of_gt (show 0 < 2 / √k - √k / 2 from h)

theorem oldLine_pos {U : Window} {b : PlaneRay} {T : ℝ} (h : ExitReg U b T) {t : ℝ} (ht : t ≤ T) :
    (oldLine b T).pos t = b.η t := by
  change Complex.exp (b.tipLog t) + 0 = b.η t
  rw [add_zero, h.2.2.2.2.2.1 t ht]

theorem earlier_subset_trace {U : Window} {b : PlaneRay} {T : ℝ} (h : ExitReg U b T) :
    (oldLine b T).earlier T ⊆ b.trace T := by
  refine closure_minimal ?_ h.2.1.isClosed
  rintro _ ⟨t, ht, rfl⟩
  rw [oldLine_pos h ht.2]
  exact Or.inr ⟨t, ht.2, rfl⟩

/-- A reading of the final mean is a bank chart. -/
theorem bank_of_read {k : ℝ} {U : Window} {b : PlaneRay} {T : ℝ} {u : ℂ → ℝ} (hreg : ExitReg U b T)
    {e : Side} {r : ℝ} {g : ℂ → ℂ} {p : ℝ → ℝ} {L : ℂ → ℂ → ℝ} {F : ℂ → ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ g (halfDisk r))
    (hcut : MapsTo g (halfDisk r) (points (cutResidual U (T, b))))
    (hI : MapsTo p (Ioo (-r) r) (Iio T)) (h : oldRead (oldLine b T) u F g p L k r e) :
    Bank (oldLine b T) T e r g p L F := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, -, -⟩ := h
  have hs := lidDisk_subset_closure r
  exact {
    pos := hr
    cont := h1.mono hs
    inj := h2.mono hs
    diff := hd
    pair := ⟨h3.1.mono fun q hq => ⟨hs hq.1, hs hq.2.1, hq.2.2⟩,
      fun z hz w hw => h3.2 z (hs hz) w (hs hw)⟩
    diag := h5
    tcont := h6
    time := fun x hx => ⟨(h7 x hx).1, hI hx, (h7 x hx).2⟩
    order := h8
    off := fun z hz he => (interior_subset (hcut hz)).2 (earlier_subset_trace hreg he) }

/-- The chart carries a bank of the second curve to a bank of the first. -/
theorem Bank.carry {c : InteriorChart} (hc : c.good) {L : ℂ → ℂ → ℝ}
    (hL : anchored (points c.V) c.g c.a L) {X Y : Passage} {T S : ℝ} {σ : ℝ ≃o ℝ} (hσ : σ T = S)
    (hXI : X.I = Iic T) (hYpos : ∀ v ≤ T, c.f (X.pos v) = Y.pos (σ v))
    (hXU : ∀ v ≤ T, X.pos v ∈ points c.U)
    {e : Side} {r : ℝ} {g : ℂ → ℂ} {p : ℝ → ℝ} {M : ℂ → ℂ → ℝ} {F : ℂ → ℝ}
    (h : Bank Y S e r g p M F) (hV : MapsTo g (lidDisk r) (points c.V))
    (hoff : ∀ z ∈ halfDisk r, c.g (g z) ∉ X.earlier T) :
    Bank X T e r (fun z => c.g (g z)) (fun x => σ.symm (p x))
      (fun z w => M z w + L (g z) (g w)) (fun z => F z + c.a (g z)) := by
  have hg := (N24_3.chart_bijections hc).2
  have hsub := halfDisk_subset_lidDisk r
  have hO : IsOpen (halfDisk r) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  exact {
    pos := h.pos
    cont := hg.1.continuousOn.comp h.cont hV
    inj := fun z hz w hw hzw => h.inj hz hw (hg.2.injOn (hV hz) (hV hw) hzw)
    diff := hg.1.comp h.diff fun z hz => hV (hsub hz)
    pair := by
      refine ⟨h.pair.1.add (hL.1.1.comp (f := fun q : ℂ × ℂ => (g q.1, g q.2))
        ((h.cont.comp continuousOn_fst fun q hq => hq.1).prodMk
          (h.cont.comp continuousOn_snd fun q hq => hq.2.1))
        fun q hq => ⟨hV hq.1, hV hq.2.1, h.inj.ne hq.1 hq.2.1 hq.2.2⟩), fun z hz w hw hzw => ?_⟩
      have hne : g z ≠ g w := h.inj.ne hz hw hzw
      obtain ⟨h1, h2⟩ := h.pair.2 z hz w hw hzw
      obtain ⟨h3, h4⟩ := hL.1.2 _ (hV hz) _ (hV hw) hne
      refine ⟨?_, by show M z w + L (g z) (g w) = M w z + L (g w) (g z); rw [h2, h4]⟩
      have h5 := N27_2.arg_mul h1 h3
      have h6 : g w - g z ≠ 0 := sub_ne_zero.2 hne.symm
      have h7 : (g w - g z) / (w - z) * ((c.g (g w) - c.g (g z)) / (g w - g z)) =
          (c.g (g w) - c.g (g z)) / (w - z) := by
        rw [mul_comm, div_mul_div_cancel₀ h6]
      rwa [h7] at h5
    diag := fun z hz => by
      refine (h.diag z hz).add ((hL.2.2 _ (hV (hsub hz))).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      · exact ((h.diff.continuousOn z hz).continuousAt (hO.mem_nhds hz)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz)]
          with w hw hwr
        exact h.inj.ne (hsub hwr) (hsub hz) hw
    tcont := σ.symm.continuous.comp_continuousOn h.tcont
    time := fun x hx => by
      obtain ⟨-, h2, h3⟩ := h.time x hx
      have h4 : σ.symm (p x) < T := by
        rw [← σ.symm_apply_apply T, hσ]
        exact σ.symm.strictMono h2
      refine ⟨by rw [hXI]; exact h4.le, h4, ?_⟩
      have h5 := hYpos _ h4.le
      rw [σ.apply_symm_apply] at h5
      show c.g (g x) = _
      rw [h3, ← h5]
      exact hc.2.2.2.2.2.1.1 (hXU _ h4.le)
    order := fun x hx y hy => by
      rw [← h.order x hx y hy]
      exact σ.symm.lt_iff_lt
    off := hoff }

/-- The deterministic part: two final readings with a common mean leave no integer. -/
theorem gap_of_readings {k : ℝ} (hk : flowing k) (e : Side) {c : InteriorChart} (hc : c.good)
    {B : Window} {L : ℂ → ℂ → ℝ} (hL : anchored (points c.V) c.g c.a L) {x y : PlaneRay} {T S : ℝ}
    {M₁ : Fld c.U} {M₂ : Fld c.V}
    (h₁ : ReadsFinal k c.U (T, x) M₁) (h₂ : ReadsFinal k c.V (S, y) M₂)
    (hx : ∀ t < T, x.η T ∉ x.trace t) (hy : ∀ t < S, y.η S ∉ y.trace t)
    (hM : c.g '' (points c.V \ y.trace S) = points c.U \ x.trace T →
      ∀ z ∈ points c.V \ y.trace S, hvalue M₂ z = hvalue M₁ (c.g z) - chi k * c.a z)
    {σ : ℝ ≃o ℝ} (hσ : σ T = S)
    (hpos : ∀ v ≤ T, c.f ((oldLine x T).pos v) = (oldLine y S).pos (σ v)) {r : ℝ} (hr : r < T) :
    ∃ v ∈ Ioo r T, ∃ w ∈ Ioo v T,
      (oldLine x T).arg v w - ((oldLine y S).arg (σ v) (σ w) +
        L ((oldLine y S).pos (σ v)) ((oldLine y S).pos (σ w))) = 0 := by
  have hreg₁ : ExitReg c.U x T := h₁.1
  have hreg₂ : ExitReg c.V y S := h₂.1
  have hinv := hc.2.2.2.2.2.1
  have hbij := hc.2.2.2.2.1
  -- the two traces correspond
  have hηU : ∀ t ≤ T, x.η t ∈ points c.U := fun t ht => hreg₁.2.2.1 (Or.inr ⟨t, ht, rfl⟩)
  have htr : c.f '' x.trace T = y.trace S := by
    have h3 := N24_3.trace_chart_of_order_clock (e := x) (y := y) c.f hc.2.2.1 σ.symm (t := S)
      fun v hv => by
        have h4 : σ.symm v ≤ T := by
          rw [← σ.symm_apply_apply T, hσ]
          exact σ.symm.monotone hv
        have h5 := hpos _ h4
        rwa [σ.apply_symm_apply, oldLine_pos hreg₁ h4, oldLine_pos hreg₂ hv, eq_comm] at h5
    rw [h3, ← hσ, σ.symm_apply_apply]
  have himg : c.g '' (points c.V \ y.trace S) = points c.U \ x.trace T := by
    ext u
    constructor
    · rintro ⟨z, ⟨hzV, hzt⟩, rfl⟩
      refine ⟨(N24_3.chart_bijections hc).2.2.mapsTo hzV, fun h => hzt ?_⟩
      rw [← htr, ← hinv.2 hzV]
      exact ⟨_, h, rfl⟩
    · rintro ⟨huU, hut⟩
      refine ⟨c.f u, ⟨hbij.mapsTo huU, fun h => hut ?_⟩, hinv.1 huU⟩
      rw [← htr] at h
      obtain ⟨w, hw, hwu⟩ := h
      rwa [← hbij.injOn (hreg₁.2.2.1 hw) huU hwu]
  have hmean := hM himg
  -- a late time isolated on both curves
  have hσt : Tendsto σ (𝓝[<] T) (𝓝[<] S) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hσ]
      exact (σ.continuous.tendsto T).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [← hσ]
      exact σ.strictMono hv
  obtain ⟨s, ⟨hs1, hs2⟩, ⟨hs3, hs4⟩, hs5⟩ := ((lateIsolated hreg₁ hx).and
    ((hσt.eventually (lateIsolated hreg₂ hy)).and (Ioo_mem_nhdsLT hr))).exists
  have hsS : σ s < S := by
    rw [← hσ]
    exact σ.strictMono hs5.2
  obtain ⟨r₁, g₁, p₁, L₁, F₁, hr₁, hd₁, -, hcut₁, ⟨x₁, hx₁, hs₁⟩, hI₁, hread₁⟩ :=
    h₁.2.2.2.2 s hs5.2 hs1 hs2 e
  obtain ⟨r₂, g₂, p₂, L₂, F₂, hr₂, hd₂, hV₂, hcut₂, ⟨x₂, hx₂, hs₂⟩, hI₂, hread₂⟩ :=
    h₂.2.2.2.2 (σ s) hsS hs3 hs4 e
  have hb₁ := bank_of_read hreg₁ hr₁ hd₁ hcut₁ hI₁ hread₁
  have hb₂ := bank_of_read hreg₂ hr₂ hd₂ hcut₂ hI₂ hread₂
  have hV₂' : MapsTo g₂ (lidDisk r₂) (points c.V) := hV₂.mono_left (lidDisk_subset_closure r₂)
  have hcomp : ∀ z ∈ halfDisk r₂, g₂ z ∈ points c.V \ y.trace S := fun z hz =>
    interior_subset (hcut₂ hz)
  have hb₂' := Bank.carry hc hL hσ (X := oldLine x T) rfl hpos
    (fun v hv => by rw [oldLine_pos hreg₁ hv]; exact hηU v hv) hb₂ hV₂' fun z hz h => by
      have h3 : c.g (g₂ z) ∈ points c.U \ x.trace T := by
        rw [← himg]
        exact ⟨_, hcomp z hz, rfl⟩
      exact h3.2 (earlier_subset_trace hreg₁ h)
  have hlim₂ : Tendsto (fun z => hvalue M₁ (c.g (g₂ z)) - chi k * (F₂ z + c.a (g₂ z)))
      (𝓝[halfDisk r₂] (x₂:ℂ)) (𝓝 (e.sign * lam k)) := by
    refine (hread₂.2.2.2.2.2.2.2.2.2 x₂ hx₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hmean _ (hcomp z hz)]
    ring
  have hiso : (oldLine x T).isolatedIn ((oldLine x T).I ∩ Iic T) s := by
    have h3 : (oldLine x T).I ∩ Iic T = Iic T := inter_self _
    rw [h3]
    exact hs1
  have key := bank_pair hiso hs5.2 hb₁ hb₂' hx₁ hx₂ hs₁
    (by show σ.symm (p₂ x₂) = s; rw [hs₂, σ.symm_apply_apply])
    (chi_ne_zero_of_flowing hk) (hread₁.2.2.2.2.2.2.2.2.2 x₁ hx₁) hlim₂
  obtain ⟨w, ⟨y₁, hy₁, y₂, hy₂, hw₁, hw₂, hLL⟩, hw⟩ := (key.and (Ioo_mem_nhdsGT hs5.2)).exists
  refine ⟨s, hs5, w, hw, ?_⟩
  have hw₂' : p₂ y₂ = σ w := by
    rw [← hw₂]
    exact (σ.apply_symm_apply _).symm
  have h3 := hread₁.2.2.2.2.2.2.2.2.1 x₁ hx₁ y₁ hy₁ (by rw [hs₁, hw₁]; exact hw.1)
  have h4 := hread₂.2.2.2.2.2.2.2.2.1 x₂ hx₂ y₂ hy₂ (by rw [hs₂, hw₂']; exact σ.strictMono hw.1)
  have h5 := (hread₂.2.2.2.2.2.2.1 x₂ hx₂).2
  have h6 := (hread₂.2.2.2.2.2.2.1 y₂ hy₂).2
  rw [hs₁, hw₁] at h3
  rw [hs₂, hw₂'] at h4
  rw [hs₂] at h5
  rw [hw₂'] at h6
  rw [h3, h4, ← h5, ← h6]
  have h7 : L₁ x₁ y₁ = L₂ x₂ y₂ + L (g₂ x₂) (g₂ y₂) := hLL
  rw [h7]
  ring

theorem exit_not_trace {V : Window} (h0 : (0:ℂ) ∈ points V) {b : PlaneRay} (h : b.stoppedAt V) :
    ∀ t < b.exitTime V, b.η (b.exitTime V) ∉ b.trace t := by
  rintro t ht (h1 | ⟨s, hs, h1⟩)
  · exact h.1 (h1 ▸ h0)
  · exact h.1 (h1 ▸ h.2.1 s (lt_of_le_of_lt hs ht))

theorem secantSeed {k : ℝ} (hk : flowing k) (seven : I7 k) (eight : I8 k) (e : Side)
    {c : InteriorChart} (hc : c.good) (hm : properData c.U (physMean k e c)) {B : Window}
    (hB : exitWindow B c.U) {L : ℂ → ℂ → ℝ} (hL : anchored (points c.V) c.g c.a L)
    {P : Measure (ExitPair c.U × ExitPair c.V)}
    (hP : Coupling P (exitJoint (Seed.flow k 0 0) (physMean k e c) B c.U)
      (exitJoint (Seed.flow k 0 0) (c.imageMean k (physMean k e c)) (c.image B) c.V))
    (hae : ∀ᵐ x ∂P, x.2.2 = c.write k x.1.2 ∧
      x.2.1.exitPath (c.image B) = (x.1.1.exitPath B).map (atInfinity c.f))
    (h12 : Recovers P (fun x => x.1.1) (fun x => x.2.1))
    (h21 : Recovers P (fun x => x.2.1) (fun x => x.1.1)) :
    ∀ᵐ x ∂P, ∀ σ : ℝ ≃o ℝ, clockOf c B x.1.1 x.2.1 σ →
      ∀ r < x.1.1.exitTime B, ∃ v ∈ Ioo r (x.1.1.exitTime B), ∃ w ∈ Ioo v (x.1.1.exitTime B),
        secantGap c B L x.1.1 x.2.1 σ v w = 0 := by
  have hm' := N24_3.image_properData hc hm k
  have hB' := N24_3.image_exitWindow hc hB
  have hJ₁ := exitJoint_spec n22_1 (flow_good' hk) hm hB
  have hJ₂ := exitJoint_spec n22_1 (flow_good' hk) hm' hB'
  obtain ⟨M₁, hM₁⟩ := (readFinal hk seven eight).1 c.U B _ _ _ hm hB hJ₁ (exitStop_exit hJ₁)
  obtain ⟨M₂, hM₂⟩ := (readFinal hk seven eight).1 c.V (c.image B) _ _ _ hm' hB' hJ₂
    (exitStop_exit hJ₂)
  have hcm := common_height hc hm hP.1 hP.2 hJ₁ hJ₂ (hae.mono fun _ h => h.1) h12 h21 hM₁ hM₂
  have w1 := hM₁.and hJ₁.2.1
  have w2 := hM₂.and hJ₂.2.1
  rw [← hP.1] at w1
  rw [← hP.2] at w2
  filter_upwards [hcm, ae_of_ae_map measurable_fst.aemeasurable w1,
    ae_of_ae_map measurable_snd.aemeasurable w2] with x hx k1 k2 σ hσ r hr
  have e1 : x.1.1.absolute (x.1.1.exitTime B) = x.1.1 := k1.2.1.2.2
  have e2 : x.2.1.absolute (x.2.1.exitTime (c.image B)) = x.2.1 := k2.2.1.2.2
  have r1 : ReadsFinal k c.U (x.1.1.exitTime B, x.1.1) (M₁ x.1) := by
    have h := k1.1.2
    unfold oldObs at h
    rwa [e1] at h
  have r2 : ReadsFinal k c.V (x.2.1.exitTime (c.image B), x.2.1) (M₂ x.2) := by
    have h := k2.1.2
    unfold oldObs at h
    rwa [e2] at h
  exact gap_of_readings (B := B) hk e hc hL r1 r2 (exit_not_trace hB.1 k1.2.1)
    (exit_not_trace hB'.1 k2.2.1) hx hσ.1 hσ.2 hr

end Items

end IGBlueprint.Lib.N27_1.Q025
