import IGBlueprint.Lib.N72_6FinHlrCel
import IGBlueprint.Lib.N72_6FinClrCar

/-!
# Node 72.6, the banks which ride: from a clear walk to the bank

`pair_inv`, `carries_inv`: a turn and a carried passage in the inverse direction. `bank_of_clear`: along a clear walk, off countably many times, a bank has over the half-plane the
heights of its angle for its normalised secants, with no extra turn (the calibration of the walk).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Hlr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N72_6Fin.Fib IGBlueprint.Lib.N72_6Fin.Car
open IGBlueprint.Lib.N66_1Fin (cp reoff cont_inv)
open IGBlueprint.Lib.N46_3Fin (dpts)
open IGBlueprint.Lib.N72_5Fin (SecantLift passageField)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_8Fin.Goi (plane proj_facts)

/-- The turn of the inverse map. -/
theorem pair_inv {V V' : Set ℂ} {ψ F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift V ψ T) (hF : ContinuousOn F V') (hV : ∀ z ∈ V', F z ∈ V ∧ ψ (F z) = z) :
    PairLift V' F fun z w => -T (F z) (F w) := by
  have hne : ∀ z ∈ V', ∀ w ∈ V', z ≠ w → F z ≠ F w := fun z hz w hw h e => h (by rw [← (hV z hz).2, ← (hV w hw).2, e])
  refine ⟨?_, fun z hz w hw h => ?_⟩
  · exact (hT.1.comp (f := fun q : ℂ × ℂ => (F q.1, F q.2)) ((hF.comp continuousOn_fst fun q hq => hq.1).prodMk (hF.comp continuousOn_snd fun q hq => hq.2.1))
      fun q hq => ⟨(hV _ hq.1).1, (hV _ hq.2.1).1, hne _ hq.1 _ hq.2.1 hq.2.2⟩).neg
  · obtain ⟨h1, h2⟩ := hT.2 _ (hV z hz).1 _ (hV w hw).1 (hne z hz w hw h)
    refine ⟨?_, by dsimp only; rw [h2]⟩
    have h3 := N27_1Fin.argOf_inv' h1
    rwa [inv_div, (hV z hz).2, (hV w hw).2] at h3

/-- **A carried passage in the inverse direction.** -/
theorem carries_inv {k : ℝ} {V V' : Set ℂ} {ψ F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {a v : Passage} {I : Set ℝ} {κ : ℝ → ℝ} (C : Carries k 0 V ψ T a v I κ) {s : ℝ} (hI : I ∈ 𝓝 s)
    (h : ∀ᶠ r in 𝓝 s, a.pos r ∈ V' ∧ F (a.pos r) = v.pos (κ r)) :
    ∃ J ∈ 𝓝 (κ s), ∃ σ, σ (κ s) = s ∧ Carries k 0 V' F (fun z w => -T (F z) (F w)) v a J σ := by
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hI)
  set J := Icc (s - η / 2) (s + η / 2) with hJ
  have hJ' : ∀ r ∈ J, (a.pos r ∈ V' ∧ F (a.pos r) = v.pos (κ r)) ∧ r ∈ I := fun r hr => h1 r (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hle : s - η / 2 ≤ s + η / 2 := by linarith
  have mc : ContinuousOn κ J := C.cont.mono fun r hr => (hJ' r hr).2
  have mm : StrictMonoOn κ J := C.mono.mono fun r hr => (hJ' r hr).2
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have him : κ '' J = Icc (κ (s - η / 2)) (κ (s + η / 2)) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hle mc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mm.monotoneOn (left_mem_Icc.2 hle) hx hx.1, mm.monotoneOn hx (right_mem_Icc.2 hle) hx.2⟩
  set σ := Function.invFunOn κ J with hσ
  have k1 : ∀ y ∈ κ '' J, σ y ∈ J ∧ κ (σ y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have k3 : StrictMonoOn σ (κ '' J) := fun y hy y' hy' hyy => (mm.lt_iff_lt (k1 y hy).1 (k1 y' hy').1).1 (by rwa [(k1 y hy).2, (k1 y' hy').2])
  have hm : κ s ∈ κ '' J := ⟨s, hsJ, rfl⟩
  refine ⟨κ '' J, ?_, σ, mm.injOn (k1 _ hm).1 hsJ (k1 _ hm).2, ⟨?_, fun y hy => C.sub (hJ' _ (k1 y hy).1).2, k3, cont_inv isCompact_Icc mc mm.injOn, fun y hy => ?_, fun y hy y' hy' hyy => ?_⟩⟩
  · rw [him]; exact Icc_mem_nhds (mm (left_mem_Icc.2 hle) hsJ (by linarith)) (mm hsJ (right_mem_Icc.2 hle) (by linarith))
  · rintro _ ⟨r, hr, rfl⟩; exact C.maps (hJ' r hr).2
  · obtain ⟨⟨h2, h3⟩, -⟩ := hJ' _ (k1 y hy).1
    exact ⟨h2, by rw [h3, (k1 y hy).2]⟩
  · obtain ⟨⟨-, h3⟩, h4⟩ := hJ' _ (k1 y hy).1
    obtain ⟨⟨-, h3'⟩, h4'⟩ := hJ' _ (k1 y' hy').1
    have h5 := C.arg _ h4 _ h4' (k3 hy hy' hyy)
    rw [(k1 y hy).2, (k1 y' hy').2] at h5
    rw [h3, h3', (k1 y hy).2, (k1 y' hy').2]
    linarith

variable {p : ConeProfile} {x : DiskPair} {s : Side} {B : Curve} {α : ℝ → ℝ → ℝ} {t l r : ℝ}

/-- **The heights of a bank at one time**, in the plane of the banks, for its normalised secants, with no extra turn. At a real time nothing is said. -/
def Bk0 (p : ConeProfile) (x : DiskPair) (s : Side) (B : Curve) (α : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ P ∈ H, B.run t = pt P → ∃ δ > 0, ball P δ ⊆ H ∧ InjOn (localCoord coneProjection) (ball P δ) ∧
    ∀ W : Window, points W ⊆ ball P δ → P ∈ points W → Banked (dual p.K) (plane p x W) (reoff (cp B α) (-s.θ * chi (dual p.K))) t

/-- **The field of the walk is the field of the plane.** -/
theorem field_walk {f : SphereMap} {a : ℂ → ℝ} (hp : ∀ z ∈ H, f (pt z) = pt (localCoord f z)) (hd : DifferentiableOn ℂ (localCoord f) H) (hm : MapsTo (localCoord f) H H)
    (hi : InjOn (localCoord (coneProjection ∘ f)) H) (hf : InjOn (localCoord f) H) (ha : ContinuousOn a H) {V W V' : Window} {G : HField}
    (hG : restrictField V G = restrictField V (passageField p x f a)) (hV : V ≤ hWin) (hV' : V' ≤ V) (hW : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W))
    (hmW : MapsTo (localCoord f) (points V') (points W)) : restrictField V' G = shift (coordField V' (localCoord f) a (chi (dual p.K)) (plane p x W)) 0 := by
  have hVH : points V' ⊆ H := fun z hz => hV (hV' hz)
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) :=
    (((differentiableOn_const _).div hd fun y hy => ne0 (hm hy)).cexp).congr fun z hz => proj_val hp hm hz
  have q3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun z hz => by
    rw [dpts, proj_val hp hm hz]
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg (hm hz)
  obtain ⟨g1, g2⟩ := proj_facts hW
  rw [N21_2Fin.shift_zero, ← N28_2Fin.restrict_restrict hV' hV, hG, N28_2Fin.restrict_restrict hV' hV, passage_eq,
    N21_2.restrictField_pullAdd (U := dWin) (hV'.trans hV) q2 hi q3 (padd_cont hd hm ha)]
  have e : coordField V' (localCoord f) a (chi (dual p.K)) (plane p x W) = pullAdd V' (localCoord f) (fun z => -chi (dual p.K) * a z)
      (pullAdd W (localCoord coneProjection) (N72_8Fin.Goi.corr p) (-x.2)) := rfl
  have hc : ContinuousOn (fun z => -chi (dual p.K) * a z) (points V') := continuousOn_const.mul (ha.mono hVH)
  rw [e, N4_6FieldCompose.pullAdd_comp g1 hWi g2 (N72_8Fin.Goi.corr_cont.mono hW) (hd.mono hVH) (hf.mono hVH) hmW hc]
  refine N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_
  · show _ = localCoord coneProjection (localCoord f z)
    rw [proj_val hp hm (hVH hz), N72_8Fin.Goi.proj_plane (hm (hVH hz))]
  · unfold padd N72_8Fin.Goi.corr
    dsimp only
    ring

/-- **The normalised secants are unique.** -/
theorem sec_uniq (hB : Arc0 B) {α' : ℝ → ℝ → ℝ} (h : SecantLift B α) (h' : SecantLift B α') {o o' : ℝ} (ho : 0 ≤ o) (hoo : o < o') (ho' : o' < 1) : α o o' = α' o o' := by
  have e0 : B.start = pt 0 := hB.zero
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (N72_5Fin.sec_conv 0).isPreconnected h.1.1 h'.1.1 h.1.2 h'.1.2
  have m : ((0 : ℝ), (1 / 2 : ℝ)) ∈ secantDomain (Ico (0 : ℝ) 1) := ⟨⟨le_rfl, one_pos⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h1 := h.2.1 e0 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := h'.2.1 e0 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 := hj _ m
  simp only [Function.uncurry_apply_pair] at h3
  have h4 := hj (o, o') ⟨⟨ho, hoo.trans ho'⟩, ⟨ho.trans hoo.le, ho'⟩, hoo⟩
  simp only [Function.uncurry_apply_pair] at h4
  have h5 : j = 0 := int_zero (by rw [abs_lt]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos, Real.pi_lt_d2])
  rw [h5] at h4; simpa using h4

/-- **Along a clear walk the bank has its heights**, off countably many times. -/
theorem bank_of_clear (hp : p.good) (hB : Arc0 B) (hα : SecantLift B α) (hl : 0 < l) (hlr : l < r) (hr : r < 1) (hcl : Clear p (tameWalk (dual p.K)) x (s.θ+π) B l r) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo l r, t ∉ E → Bk0 p x s B α t := by
  obtain ⟨U, f, a, b, u, O, V, G, hf, hU, hUi, ha, -, -, -, -, -, hre, hO, hV, ⟨⟨g1, g2⟩, g3, g4⟩, hres, n, hn, hθ, c, hc, q, hq, w, hw, hRC, hsub, he, hcal⟩ := hcl
  set R := (Outward.result (dual p.K) b u G).state.past with hRd
  have hK : 4 < p.K := hp.1
  have hk : 0 < chi (dual p.K) := chi_pos (N47_2Fin.dual_flowing hK)
  have hq0 : 0 ≤ q := hc.1.trans hq.1
  have hfc : ContinuousOn f (R.part q w).trace := hf.1.2.mono (by
    rw [N15_1.trace_part R hq0 hw.1 hw.2]; rintro _ ⟨v, hv, rfl⟩; exact g4 ⟨v, ⟨hq0.trans hv.1, hv.2.trans hw.2⟩, rfl⟩)
  -- the walk moves
  have hR : R.Simple := by
    refine g1 ?_
    by_contra hn
    push Not at hn
    have h1 : f '' (R.part q w).trace = B.run '' Icc l r := by
      rw [← N67_1Fin.trace_map' hfc, he, N15_1.trace_part _ hl.le hlr.le hr.le]
    have h2 : ∀ y ∈ B.run '' Icc l r, y = f (R.run 0) := by
      rw [← h1, N15_1.trace_part R hq0 hw.1 hw.2]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [hn v ⟨hq0.trans hv.1, hv.2.trans hw.2⟩]
    exact hlr.ne (hB.simple ⟨hl.le, by linarith⟩ ⟨by linarith, hr.le⟩ ((h2 _ ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩).trans (h2 _ ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩).symm))
  obtain ⟨α', β, hα', hβ, t₀, ht₀, v₀, hv₀, e₀, hc₀⟩ := hcal
  obtain ⟨κ, S, k3, k4, k5, k6⟩ := trk_of hf hU ha hO hre hR g3 g4 hB hq0 hw.1 hw.2 hl hlr hr hsub he hβ hα'
  have hz := zero_of (o₀ := -s.θ * chi (dual p.K)) hk S k5 ⟨hl.trans ht₀.1, ht₀.2.trans hr⟩ hv₀ e₀ hc₀
  obtain ⟨E, hE, hgood⟩ := g2 n hn s.θ (fun i hi => by rw [hθ i hi]; ring) c hc hRC hR β hβ
  refine ⟨κ '' (E ∩ Ioo q w), (hE.mono inter_subset_left).image _, fun t ht htE P hPH hP => ?_⟩
  obtain ⟨v, hv, rfl⟩ : t ∈ κ '' Ioo q w := intermediate_value_Ioo S.lt.le S.cont (by rwa [k3, k4])
  have hvE : v ∉ E := fun h => htE ⟨v, ⟨h, hv⟩, rfl⟩
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hq0.trans hv.1.le, hv.2.le.trans hw.2⟩
  obtain ⟨c1, c2, c3, c4⟩ := chart_facts hf hU
  have e1 : f (R.run v) = pt P := by rw [← k5 v (Ioo_subset_Icc_self hv), hP]
  -- the point of the walk is over the half-plane
  have hhalf : R.run v ∈ half := by
    rcases N7_3Fin.closed_cases (g4 ⟨v, hv01, rfl⟩) with h | h | ⟨y, h⟩
    · exact h
    · exact absurd h (k6 v hv).1
    · have h1 := hre y (h ▸ (k6 v hv).2)
      rw [← h, e1] at h1
      exact absurd h1 (N64_4Fin.frontier_half_not ⟨P, hPH, rfl⟩)
  obtain ⟨z₀, hz₀, e2⟩ := hhalf
  have e2' : pl R v = z₀ := by show value (R.run v) = _; rw [← e2]; rfl
  have e3 : localCoord f z₀ = P := by
    have h1 := c1 z₀ hz₀
    rw [show pt z₀ = R.run v from e2, e1] at h1
    exact (OnePoint.coe_injective h1).symm
  have hpi := proj_inj hf hU hUi
  have hopen : IsOpen (localCoord f '' H) := QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H c2 c4
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen P ⟨z₀, hz₀, e3⟩
  have hBH : ball P δ ⊆ H := fun y hy => by obtain ⟨z, hz, rfl⟩ := hball hy; exact c3 hz
  have hBi : InjOn (localCoord coneProjection) (ball P δ) := by
    intro y hy y' hy' h
    obtain ⟨z, hz, rfl⟩ := hball hy
    obtain ⟨z', hz', rfl⟩ := hball hy'
    have h1 : ∀ z ∈ H, localCoord (coneProjection ∘ f) z = localCoord coneProjection (localCoord f z) := fun z hz => by
      show value (coneProjection (f (pt z))) = value (coneProjection (pt (localCoord f z))); rw [c1 z hz]
    rw [hpi hz hz' (by rw [h1 z hz, h1 z' hz', h])]
  refine ⟨δ, hδ, hBH, hBi, fun W hW hPW => ?_⟩
  have hVH : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := hV ▸ ⟨z, hz, rfl⟩
    obtain ⟨-, z', h3, h4⟩ := h1
    exact OnePoint.coe_injective h4 ▸ h3
  have hz₀V : z₀ ∈ points V := by
    obtain ⟨z', h3, h4⟩ : pt z₀ ∈ onSphere V := hV ▸ ⟨by rw [show pt z₀ = R.run v from e2]; exact (k6 v hv).2, z₀, hz₀, rfl⟩
    exact OnePoint.coe_injective h4 ▸ h3
  -- the local inverse, turned around
  obtain ⟨V₁, ψ, T, b₁, N, I, hI, hIs, D⟩ := hz v hv
  have hvI := mem_of_mem_nhds hI
  have hrunL : ∀ o ∈ Ioo q w, R.run o ∈ half → localCoord f (pl R o) = pl B (κ o) := fun o ho hoh => by
    show value (f (pt (value (R.run o)))) = value (B.run (κ o))
    rw [N57_2Fin.pt_value (k6 o ho).1, k5 o (Ioo_subset_Icc_self ho)]
  have hPV : P ∈ V₁ := by
    have h1 := (D.pos v hvI).1
    have h2 : pl B (κ v) = P := by show value (B.run (κ v)) = P; rw [hP]; rfl
    exact h2 ▸ h1
  have hψP : ψ P = z₀ := by
    have h1 := (D.pos v hvI).2
    have h2 : pl B (κ v) = P := by show value (B.run (κ v)) = P; rw [hP]; rfl
    have h3 : ψ (pl B (κ v)) = pl R v := h1
    rw [h2, e2'] at h3; exact h3
  have hFc : ContinuousAt (localCoord f) z₀ := (c2.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz₀)).continuousAt
  have hΩ : IsOpen (ψ '' (V₁ ∩ H)) := QuantumZipper.CA.isOpen_image_of_injOn' (N.op.inter QuantumZipper.isOpen_H) (N.diff.mono inter_subset_left) (N.inj.mono inter_subset_left)
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ ψ '' (V₁ ∩ H) ∧ z ∈ points V ∧ localCoord f z ∈ points W := by
    filter_upwards [hΩ.mem_nhds ⟨P, ⟨hPV, hPH⟩, hψP⟩, V.isOpen.mem_nhds hz₀V, hFc.eventually (show points W ∈ 𝓝 (localCoord f z₀) by rw [e3]; exact W.isOpen.mem_nhds hPW)] with z a1 a2 a3
      using ⟨a1, a2, a3⟩
  obtain ⟨ρ, hρ, hbz⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set V' := win (ball z₀ ρ) with hV'
  have hpts : points V' = ball z₀ ρ := isOpen_ball.interior_eq
  have hinv : ∀ z ∈ points V', z ∈ H ∧ localCoord f z ∈ V₁ ∧ ψ (localCoord f z) = z ∧ b₁ (localCoord f z) = -a z := fun z hz => by
    obtain ⟨z', ⟨h1, h2⟩, rfl⟩ := (hbz z (hpts ▸ hz)).1
    obtain ⟨m1, m2, m3⟩ := N.up z' h1 h2
    exact ⟨m1, by rw [m2]; exact h1, by rw [m2], by rw [m2, m3]⟩
  have hV'H : points V' ⊆ H := fun z hz => (hinv z hz).1
  have hRc : ContinuousAt (pl R) v := (N59_2Fin.continuousAt_value' (k6 v hv).1).comp (N17_2Window.continuous_run R).continuousAt
  have hnear : ∀ᶠ o in 𝓝 v, pl R o ∈ points V' ∧ localCoord f (pl R o) = pl B (κ o) := by
    filter_upwards [hRc.eventually (show points V' ∈ 𝓝 (pl R v) by rw [e2']; exact V'.isOpen.mem_nhds (show z₀ ∈ points V' by rw [hpts]; exact mem_ball_self hρ)), Ioo_mem_nhds hv.1 hv.2] with o h1 h2
    refine ⟨h1, hrunL o h2 ⟨pl R o, hV'H h1, N57_2Fin.pt_value (k6 o h2).1⟩⟩
  have hT' := pair_inv (V := V₁) (V' := points V') (F := localCoord f) N.pair (c2.continuousOn.mono hV'H) fun z hz => ⟨(hinv z hz).2.1, (hinv z hz).2.2.1⟩
  obtain ⟨J, hJ, σ, hσ, D'⟩ := carries_inv D hI (V' := points V') (F := localCoord f) hnear
  have hJ01 : ∀ y ∈ J, y ∈ Ioo (0 : ℝ) 1 := fun y hy => D'.sub hy
  have D2 : Carries (dual p.K) 0 (points V') (localCoord f) (fun z w => -T (localCoord f z) (localCoord f w)) (reoff (cp B α) (-s.θ * chi (dual p.K)))
      (reoff (cp R β) (-s.θ * chi (dual p.K))) J σ := ⟨D'.sub, D'.maps, D'.mono, D'.cont, D'.pos, fun y hy y' hy' hyy => by
    have h1 := D'.arg y hy y' hy' hyy
    have h2 := sec_uniq hB hα hα' (hJ01 y hy).1.le hyy (hJ01 y' hy').2
    simp only [reoff, cp, Int.cast_zero, zero_mul, add_zero] at h1 ⊢
    rw [h2]; exact h1⟩
  have hb0 := (hgood v ⟨hq.1.trans_lt hv.1, hv.2.trans_le hw.2⟩ hvE).1 ⟨z₀, hz₀, e2⟩
  refine banked_carry (V := V') (W := hWin) (O := W) (f := localCoord f) (β := a) (c := 0) (h' := G) (v := reoff (cp R β) (-s.θ * chi (dual p.K))) (u := v)
    hV'H (c2.mono hV'H) (c4.mono hV'H) (fun z hz => (hbz z (hpts ▸ hz)).2.2) (ha.1.mono hV'H) hT' (fun z hz => ?_)
    (field_walk c1 c2 c3 hpi c4 ha.1 hres hVH (fun z hz => (hbz z (hpts ▸ hz)).2.1) (hW.trans hBH) (hBi.mono hW) fun z hz => (hbz z (hpts ▸ hz)).2.2) D2 hJ hσ hb0
  -- the diagonal
  obtain ⟨m1, m2, m3, m4⟩ := hinv z hz
  have h1 : Tendsto (fun w => T (localCoord f z) (localCoord f w)) (𝓝[≠] z) (𝓝 (b₁ (localCoord f z))) := by
    refine (N.diag _ m2).comp (tendsto_nhdsWithin_iff.2 ⟨(c2.differentiableAt (QuantumZipper.isOpen_H.mem_nhds m1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (QuantumZipper.isOpen_H.mem_nhds m1)] with w hw hw' h
    exact hw (c4 hw' m1 h)
  have h2 := h1.neg
  rwa [m4, neg_neg] at h2

end IGBlueprint.Lib.N72_6Fin.Hlr
