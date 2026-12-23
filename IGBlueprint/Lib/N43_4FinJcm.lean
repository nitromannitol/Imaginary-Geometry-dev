import IGBlueprint.Lib.N43_4FinJrt

/-!
# Node 43.4: a ray does not end at an earlier contact of a chord, for all rational times

`cut_miss`: almost surely, for every rational time `T`: if the seed of a ray is off the hull of the chord at the time `T` and the ray ends at a
contact before `T`, then the ray meets the first part of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open QuantumZipper (fwdHull)
open IGBlueprint.Lib.N43_1Fin (Rst ratW ratW_basis RatIx)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N43_3Fin.Cho (measurableSet_meets)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {k θ φ : ℝ} {b : Steps} {v : ℂ} {a b' : Stage} {T : ℝ≥0}

theorem cut_off (hg : a.generated) (hT : (T : ℝ≥0∞) < a.life) (hv : v ∈ H \ fwdHull a.toDrive.realDriver T) : v ∉ a.η '' Icc 0 T := by
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := hg.1.2.2 T hT
  have hcomp' : connectedComponentIn (H \ a.η '' Icc 0 T) z₀ = H \ fwdHull a.toDrive.realDriver T := hcomp
  rw [← hcomp'] at hv
  exact (connectedComponentIn_subset _ _ hv).2

/-- A point off the hull is joined to a far point off the trace. -/
theorem cut_join (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hT : (T : ℝ≥0∞) < a.life) (hv : v ∈ H \ fwdHull a.toDrive.realDriver T) (n : ℝ) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ K ⊆ H \ a.η '' Icc 0 T ∧ v ∈ K ∧ ∃ y ∈ K, n < ‖y‖ := by
  have hd : Continuous a.toDrive.realDriver ∧ a.toDrive.realDriver 0 = 0 := by
    refine ⟨hW.comp continuous_real_toNNReal, ?_⟩
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  have hi : a.unzip T '' H = H \ fwdHull a.toDrive.realDriver T := QuantumZipper.RS.image_fwdMapInv_H hd.1 hd.2 T.coe_nonneg
  have hj : InjOn (a.unzip T) H := QuantumZipper.RS.injOn_fwdMapInv_H hd.1 hd.2 T.coe_nonneg
  have hu : DifferentiableOn ℂ (a.unzip T) H := QuantumZipper.RS.differentiableOn_fwdMapInv hd.1 hd.2 T.coe_nonneg
  obtain ⟨M, hM⟩ := (InteractingSLE.isBounded_fwdHull hd.1 (T : ℝ)).subset_closedBall 0
  have ho : IsOpen (H \ fwdHull a.toDrive.realDriver T) := by
    rw [← hi]
    exact SmallGammaGeodesics.CC.isOpen_image_conf N1_2.isOpen_H hu hj
  have hc : IsConnected (H \ fwdHull a.toDrive.realDriver T) := by
    rw [← hi]
    exact ((convex_halfSpace_im_gt (0 : ℝ)).isConnected ⟨Complex.I, by simp⟩ : IsConnected H).image _ hu.continuousOn
  have hsub : H \ fwdHull a.toDrive.realDriver T ⊆ H \ a.η '' Icc 0 T := fun z hz => ⟨hz.1, cut_off hg hT hz⟩
  set y : ℂ := ((|M| + |n| + 1 : ℝ) : ℂ) * Complex.I with hy
  have hyn : ‖y‖ = |M| + |n| + 1 := by
    rw [hy, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hyH : y ∈ H \ fwdHull a.toDrive.realDriver T := by
    refine ⟨?_, fun h => ?_⟩
    · show 0 < y.im
      rw [hy]; simp; positivity
    · have := hM h
      rw [mem_closedBall_zero_iff, hyn] at this
      linarith [le_abs_self M, abs_nonneg n]
  obtain ⟨γ, hγ⟩ := (ho.isConnected_iff_isPathConnected.1 hc).joinedIn v hv y hyH
  refine ⟨range γ, isCompact_range γ.continuous, isConnected_range γ.continuous, ?_, ⟨0, γ.source⟩, y, ⟨1, γ.target⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact hsub (hγ t)
  · rw [hyn]; linarith [abs_nonneg M, le_abs_self n]

/-- **One time and one window.** -/
theorem cut_miss_win (R25 : R25.Repaired25_6) (hk : flowing k) (hk2 : k ≤ 2) (hb : b.valid) (hr : (b.word k 0 φ).ready)
    (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < (b.word k 0 φ).cum s |x|) (hv : v ∈ H) {G : HField → Curve} (hG : Measurable G)
    (hGe : ∀ᵐ h ∂b.law, halfPath k θ b v h = G h) (hT : 0 < T) (l : RatIx (points hWin)) (n : ℕ)
    (hvl : v ∈ points (ratW (points hWin) l).1) (hy : ∃ y ∈ points (ratW (points hWin) l).1, (n : ℝ) < ‖y‖) :
    ∀ᵐ p ∂coupled k (b.word k 0 φ), (T : ℝ≥0∞) < p.1.life →
      Disjoint (p.1.segment T).trace (pt '' closure (points (ratW (points hWin) l).1)) → (p.1.segment T).trace ⊆ pt '' ball 0 n →
      (G (shift p.2 (-(φ * chi k)))).finish ∈ (p.1.segment T).trace →
      ¬ Disjoint (p.1.segment T).trace (G (shift p.2 (-(φ * chi k)))).openTrace := by
  have hsm : Measurable fun g : HField => G (shift g (-(φ * chi k))) := hG.comp (N14_1.measurable_shift_c _)
  have hpr := (ratW_basis (points hWin)).pair l
  set O := points (ratW (points hWin) l).1 with hO
  have hcO : IsCompact (closure O) := hpr.cpt.of_isClosed_subset isClosed_closure (closure_mono (subset_closure.trans hpr.ins.2))
  have hOH : O ⊆ H := (subset_closure.trans hpr.ins.2).trans (subset_closure.trans hpr.sub)
  have hB : IsClosed (pt '' ball (0 : ℂ) n)ᶜ := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  let E : Set (Curve × HField) := {p | Disjoint p.1.trace (pt '' closure O) → p.1.trace ⊆ pt '' ball 0 n →
    (G (shift p.2 (-(φ * chi k)))).finish ∈ p.1.trace → ¬ Disjoint p.1.trace (G (shift p.2 (-(φ * chi k)))).openTrace}
  have hf1 : Measurable (Prod.fst : Curve × HField → Curve) := measurable_fst
  have hE : MeasurableSet E := by
    have e1 : MeasurableSet {p : Curve × HField | Disjoint p.1.trace (pt '' closure O)} := by
      have h1 := (measurableSet_meets ((hcO.image OnePoint.continuous_coe).isClosed)).compl.preimage hf1
      convert h1 using 1
      ext p
      simp only [mem_setOf_eq, mem_preimage, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
      exact Iff.rfl
    have e2 : MeasurableSet {p : Curve × HField | p.1.trace ⊆ pt '' ball (0 : ℂ) n} := by
      have h1 := (measurableSet_meets hB).compl.preimage hf1
      convert h1 using 1
      ext p
      simp only [mem_setOf_eq, mem_preimage, mem_compl_iff, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty,
        disjoint_compl_right_iff_subset]
    have e3 : MeasurableSet {p : Curve × HField | (G (shift p.2 (-(φ * chi k)))).finish ∈ p.1.trace} :=
      measurableSet_mem_trace.preimage ((N43_3Fin.measurable_finish.comp (hsm.comp measurable_snd)).prodMk measurable_fst)
    have e4 : MeasurableSet {p : Curve × HField | Disjoint p.1.trace (G (shift p.2 (-(φ * chi k)))).openTrace} := by
      have h1 := N14_1.measurableSet_disjoint_openTrace.preimage ((hsm.comp measurable_snd).prodMk hf1)
      convert h1 using 1
      ext p
      exact disjoint_comm
    exact e1.imp (e2.imp (e3.imp e4.compl))
  let N : Stage → HField → Prop := fun y h => volume {c : ℝ | realPt c ∈ y.path.trace} = 0 ∧
    One k θ b v (shift h (-(φ * chi k))) ∧ Phys k θ b v (shift h (-(φ * chi k))) ∧
      (∀ n, (Ray.geometry hWin v (halfRay k θ b v (shift h (-(φ * chi k)))) n).Prefix (halfPath k θ b v (shift h (-(φ * chi k))))) ∧
        halfPath k θ b v (shift h (-(φ * chi k))) = G (shift h (-(φ * chi k)))
  have hN : ∀ᵐ p ∂coupled k (b.word k 0 φ), N p.1 p.2 := by
    have h1 := null_contacts hk hr hc
    rw [← N15_6.coupled_fst hk.1 hr.1] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, of_snd hk hb hr (ae_one (θ := θ) hk hk2 hb hv),
      of_snd hk hb hr (ae_phys (θ := θ) hk hb hv), of_snd hk hb hr (ae_rep (θ := θ) hk (by linarith) hb hv), of_snd hk hb hr hGe]
      with p a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4.2, a5⟩
  refine coupled_cut (E := E) hk hr hT hE hN fun a₀ b₀ B R hp hr' ⟨h₀, hN0, _⟩ => ?_
  by_cases h1 : Disjoint (a₀.segment T).trace (pt '' closure O)
  swap
  · exact ae_of_all _ fun g a b h _ _ _ _ _ h2 => absurd h2 h1
  by_cases h2 : (a₀.segment T).trace ⊆ pt '' ball 0 n
  swap
  · exact ae_of_all _ fun g a b h _ _ _ _ _ _ h3 => absurd h3 h2
  obtain ⟨y, hyO, hyn⟩ := hy
  have hO' : O ⊆ H \ a₀.η '' Icc 0 T := fun z hz => ⟨hOH hz, fun h => by
    rw [segment_trace R] at h1
    exact Set.disjoint_left.1 h1 ⟨z, h, rfl⟩ ⟨z, subset_closure hz, rfl⟩⟩
  have hn' : a₀.η '' Icc 0 T ⊆ closedBall 0 n := fun z hz => by
    rw [segment_trace R] at h2
    obtain ⟨z', hz', e⟩ := h2 ⟨z, hz, rfl⟩
    rw [← OnePoint.coe_injective e]; exact ball_subset_closedBall hz'
  have hfree := cut_free R hpr.c1.isPreconnected hO' hvl hyO hn' hyn
  have h0 : volume {c : ℝ | realPt c ∈ (a₀.segment T).trace} = 0 := by
    refine measure_mono_null (fun c hc => ?_) hN0
    have hc' : realPt c ∈ (a₀.segment T).trace := hc
    rw [segment_trace R] at hc'
    obtain ⟨_, ⟨t, -, rfl⟩, e⟩ := hc'
    show realPt c ∈ a₀.path.trace
    rw [← e]; exact N42_1Fin.mem_path R.ga t
  filter_upwards [fibre_miss (θ := θ) (φ := φ) (b₀ := b) R25 hk hk2 hr.1 R hp h0 hfree (cut_off R.ga R.lt hfree)] with g h3 a b h _ hh _ _ hg
  obtain ⟨-, x1, x2, x3, x4⟩ := hh
  intro _ _ h4
  rw [← x4] at h4 ⊢
  exact h3 h hg x1 x2 x3 h4

/-- **A ray does not end at an earlier contact**: all rational times. -/
theorem cut_miss (R25 : R25.Repaired25_6) (hk : flowing k) (hk2 : k ≤ 2) (hb : b.valid) (hr : (b.word k 0 φ).ready)
    (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < (b.word k 0 φ).cum s |x|) (hv : v ∈ H) (θ : ℝ) :
    ∀ᵐ g ∂b.law, ∀ q : ℚ, 0 < (q : ℝ).toNNReal → ((q : ℝ).toNNReal : ℝ≥0∞) < (boundarySample k φ b g).life →
      v ∈ H \ fwdHull (boundarySample k φ b g).toDrive.realDriver (q : ℝ).toNNReal →
      (halfPath k θ b v g).finish ∈ pt '' ((boundarySample k φ b g).η '' Icc 0 (q : ℝ).toNNReal) →
      ¬ Disjoint (pt '' ((boundarySample k φ b g).η '' Icc 0 (q : ℝ).toNNReal)) (halfPath k θ b v g).openTrace := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hA := aem_half (θ := θ) hk hb hv
  have h1 : ∀ q : ℚ, ∀ l : RatIx (points hWin), ∀ n : ℕ, ∀ᵐ p ∂coupled k (b.word k 0 φ), 0 < (q : ℝ).toNNReal →
      v ∈ points (ratW (points hWin) l).1 → (∃ y ∈ points (ratW (points hWin) l).1, (n : ℝ) < ‖y‖) →
      (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < p.1.life →
      Disjoint (p.1.segment (q : ℝ).toNNReal).trace (pt '' closure (points (ratW (points hWin) l).1)) →
      (p.1.segment (q : ℝ).toNNReal).trace ⊆ pt '' ball 0 n →
      (hA.mk _ (shift p.2 (-(φ * chi k)))).finish ∈ (p.1.segment (q : ℝ).toNNReal).trace →
      ¬ Disjoint (p.1.segment (q : ℝ).toNNReal).trace (hA.mk _ (shift p.2 (-(φ * chi k)))).openTrace := fun q l n => by
    by_cases hq : 0 < (q : ℝ).toNNReal
    swap
    · exact ae_of_all _ fun _ h => absurd h hq
    by_cases hvl : v ∈ points (ratW (points hWin) l).1
    swap
    · exact ae_of_all _ fun _ _ h => absurd h hvl
    by_cases hy : ∃ y ∈ points (ratW (points hWin) l).1, (n : ℝ) < ‖y‖
    swap
    · exact ae_of_all _ fun _ _ _ h => absurd h hy
    filter_upwards [cut_miss_win (θ := θ) R25 hk hk2 hb hr hc hv hA.measurable_mk hA.ae_eq_mk hq l n hvl hy] with p h _ _ _ using h
  have h2 := N43_1Fin.ae_sample hk hb hr (ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun n => h1 q l n)
  have h3 := N43_1Fin.ae_sample hk hb hr (Q := fun p => N42_1Fin.Reg (b.word k 0 φ) p.1) (by
    have := N40_1Fin.ae_reg hk hr
    rw [← N15_6.coupled_fst hk.1 hr.1] at this
    exact (ae_of_ae_map measurable_fst.aemeasurable this).mono fun p hp => hp.1)
  filter_upwards [h2, h3, hA.ae_eq_mk] with g g1 g2 g3 q hq hl hv' hf
  set a := boundarySample k φ b g with ha
  have hg : a.generated := g2.gen
  have hs : shift (shift g (φ * chi k)) (-(φ * chi k)) = g := by
    rw [N25_2Pin.shift_shift, add_neg_cancel]; exact shift_zero' g
  have hcpt : IsCompact (a.η '' Icc 0 (q : ℝ).toNNReal) := isCompact_Icc.image (N4_3Start.eta_continuous hg)
  obtain ⟨M, hM⟩ := hcpt.isBounded.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_ge M
  obtain ⟨K, hK, hKc, hKs, hvK, y, hyK, hyn⟩ := cut_join hg g2.fr.1 g2.zero hl hv' n
  obtain ⟨l, l1, l2⟩ := (ratW_basis (points hWin)).ex K (H \ a.η '' Icc 0 (q : ℝ).toNNReal) hK hKc (N1_2.isOpen_H.sdiff hcpt.isClosed) hKs
    sdiff_subset
  have hpr := (ratW_basis (points hWin)).pair l
  have h4 := g1 q l n hq (l1 hvK) ⟨y, l1 hyK, hyn⟩ hl
  rw [segment_trace_of hg hq] at h4
  have h5 := h4 ?_ ?_
  · rw [show (shift (shift g (φ * chi k)) (-(φ * chi k))) = g from hs, ← g3] at h5
    exact h5 hf
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    rw [OnePoint.coe_injective e] at hz'
    exact (l2 (subset_closure (hpr.ins.2 hz'))).2 hz
  · exact image_mono (hM.trans (ball_subset_ball hn))

end IGBlueprint.Lib.N43_4Fin
