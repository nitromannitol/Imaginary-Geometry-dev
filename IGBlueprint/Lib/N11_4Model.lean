import IGBlueprint.Lib.N11_4ArcBox
import IGBlueprint.Lib.N11_4Passes
import IGBlueprint.Lib.N11_4Track
import IGBlueprint.Lib.N11_4Tube
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N10_9FinRev
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N11_4FixedChart
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N11_3FinStp

/-!
# 11.4, "Labels": the box and the tubes of one limit arc

`m` is a simple arc given in the turned coordinates of the end `e` (the end is at `0`). A chart `H`
of the plane straightens it near a point of the upper half plane (`Charted`); the box is
`e.turn ∘ pt ∘ H`.  `exists_tubes` builds, along `m`, two tubes which share their first patches, one
to the levels beyond `n1 L` and one to the levels beyond `n2 L`, and shows that every chord which
runs near `m` on a part of it, and is far in levels outside that part, passes the box and follows
both tubes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Md
open IGBlueprint IGBlueprint.Lib
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology
attribute [local irreducible] sdist

local notation "I" => unitInterval

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := by
  cases e
  · rfl
  · exact N3_2.exchange_exchange p

theorem sdist_turn (e : End) (p q : Sph) : sdist (e.turn p) (e.turn q) = sdist p q := by
  cases e
  · rfl
  · exact N6_3.iso_exchange p q

theorem turn_cont (e : End) : Continuous e.turn := N11_4FC.turn_continuous e

theorem turn_inj (e : End) : Function.Injective e.turn :=
  Function.LeftInverse.injective (turn_turn e)

theorem turn_half (e : End) {z : ℂ} (hz : 0 < z.im) : e.turn (pt z) ∈ half := by
  rw [N11_4FC.turn_pt e hz]
  exact ⟨_, N11_4FC.turnC_im e hz, rfl⟩

/-- The chart `H` straightens the part `σ [-10, 10]` of `m`, and `m` enters the disc of radius `10`
of the chart nowhere else. -/
structure Charted (m : Curve) (H : ℂ ≃ₜ ℂ) (σ : ℝ → ℝ) : Prop where
  im : ∀ z ∈ closedBall (0 : ℂ) 10, 0 < (H z).im
  mono : StrictMonoOn σ (Icc (-10) 10)
  cont : ContinuousOn σ (Icc (-10) 10)
  maps : MapsTo σ (Icc (-10) 10) (Ioo 0 1)
  on : ∀ x ∈ Icc (-10 : ℝ) 10, m.run (σ x) = pt (H x)
  only : ∀ s ∈ I, ∀ z ∈ closedBall (0 : ℂ) 10, m.run s = pt (H z) →
    ∃ x ∈ Icc (-10 : ℝ) 10, s = σ x ∧ z = (x : ℂ)

theorem exists_box {m : Curve} (hm : m.Simple) {s₀ : ℝ} (hs : s₀ ∈ Ioo (0 : ℝ) 1) {z₀ : ℂ}
    (hz0 : 0 < z₀.im) (hz : m.run s₀ = pt z₀) {V : Set Sph} (hV : IsOpen V) (hzV : pt z₀ ∈ V) :
    ∃ H : ℂ ≃ₜ ℂ, ∃ σ : ℝ → ℝ, σ 0 = s₀ ∧ Charted m H σ ∧
      ∀ z ∈ closedBall (0 : ℂ) 10, pt (H z) ∈ V := by
  have hrc := N11_3Fin.run_cont m
  have hs' : s₀ ∈ I := ⟨hs.1.le, hs.2.le⟩
  have hfin : ∀ᶠ s in 𝓝 s₀, s ∈ I ∧ m.run s ∈ range (fun z : ℂ => pt z) := by
    have hI : I ∈ 𝓝 s₀ := Icc_mem_nhds hs.1 hs.2
    have hn : range (fun z : ℂ => pt z) ∈ 𝓝 (m.run s₀) :=
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpen_range.mem_nhds ⟨z₀, hz.symm⟩
    exact inter_mem hI ((hrc.continuousAt hI).eventually hn)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hfin
  set a : ℝ := s₀ - δ / 2 with ha
  set b : ℝ := s₀ + δ / 2 with hb
  have hab : a < b := by rw [ha, hb]; linarith
  have hmemab : ∀ s ∈ Icc a b, s ∈ I ∧ m.run s ∈ range (fun z : ℂ => pt z) := by
    intro s h
    refine hball s ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h.1, h.2]
  have ha0 : 0 ≤ a := (hmemab a (left_mem_Icc.2 hab.le)).1.1
  have hb1 : b ≤ 1 := (hmemab b (right_mem_Icc.2 hab.le)).1.2
  set ℓ : ℝ → ℝ := fun t => a + t * (b - a) with hℓ
  have hℓmem : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ Icc a b := by
    intro t ht
    simp only [hℓ]
    constructor <;> nlinarith [ht.1, ht.2]
  set w : ℝ → ℂ := fun t => value (m.run (ℓ t)) with hw
  have hwm : ∀ t ∈ Icc (0 : ℝ) 1, m.run (ℓ t) = pt (w t) := by
    intro t ht
    obtain ⟨z, hz'⟩ := (hmemab _ (hℓmem t ht)).2
    have hz'' : m.run (ℓ t) = pt z := hz'.symm
    simp only [hw, hz'']
    rfl
  have hℓc : Continuous ℓ := by simp only [hℓ]; fun_prop
  have hwc : ContinuousOn w (Icc 0 1) := by
    have h1 : ContinuousOn (fun t => m.run (ℓ t)) (Icc 0 1) :=
      hrc.comp hℓc.continuousOn fun t ht => (hmemab _ (hℓmem t ht)).1
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2 ?_
    exact h1.congr fun t ht => (hwm t ht).symm
  have hℓinj : Function.Injective ℓ := by
    intro x y h
    simp only [hℓ, add_right_inj] at h
    exact mul_right_cancel₀ (sub_pos.2 hab).ne' h
  have hwi : InjOn w (Icc 0 1) := by
    intro x hx y hy h
    refine hℓinj (hm (hmemab _ (hℓmem x hx)).1 (hmemab _ (hℓmem y hy)).1 ?_)
    rw [hwm x hx, hwm y hy, h]
  set t₀ : ℝ := 1 / 2 with ht₀
  have hℓ0 : ℓ t₀ = s₀ := by simp only [hℓ, ht₀, ha, hb]; ring
  have ht₀m : t₀ ∈ Ioo (0 : ℝ) 1 := by rw [ht₀]; norm_num
  have hwt : w t₀ = z₀ := by
    simp only [hw, hℓ0, hz]
    rfl
  set R : Set ℝ := I ∩ (Ioo a b)ᶜ with hR
  have hRc : IsCompact R := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have hRi : IsClosed (m.run '' R) := (hRc.image_of_continuousOn (hrc.mono inter_subset_left)).isClosed
  set U : Set ℂ := {z | 0 < z.im} ∩ (fun z : ℂ => pt z) ⁻¹' (V ∩ (m.run '' R)ᶜ) with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((hV.inter hRi.isOpen_compl).preimage OnePoint.continuous_coe)
  have hzU : w t₀ ∈ U := by
    rw [hwt]
    refine ⟨hz0, hzV, ?_⟩
    rintro ⟨s, ⟨hsI, hsn⟩, h⟩
    have : s = s₀ := hm hsI hs' (h.trans hz.symm)
    rw [this] at hsn
    refine hsn ?_
    rw [ha, hb]
    constructor <;> linarith
  obtain ⟨H, σ, hHU, hσ0, hσm, hσc, hσI, hon, honly⟩ :=
    N11_4AB.exists_arc_box hwc hwi ht₀m hUo hzU
  have hHm : ∀ z ∈ closedBall (0 : ℂ) 10, H z ∈ U := fun z h => hHU (mem_image_of_mem _ h)
  have h01 : ∀ x ∈ Icc (-10 : ℝ) 10, σ x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    Ioo_subset_Icc_self (hσI hx)
  refine ⟨H, fun x => ℓ (σ x), by simp only [hσ0, hℓ0], ⟨fun z h => (hHm z h).1, ?_, ?_, ?_, ?_, ?_⟩,
    fun z h => (hHm z h).2.1⟩
  · intro x hx y hy h
    simp only [hℓ]
    nlinarith [hσm hx hy h]
  · exact hℓc.comp_continuousOn hσc
  · intro x hx
    have h := hσI hx
    refine ⟨?_, ?_⟩
    · simp only [hℓ]; nlinarith [h.1]
    · simp only [hℓ]; nlinarith [h.2]
  · intro x hx
    rw [hwm _ (h01 x hx), hon x hx]
  · intro s hsI z hzb h
    have hsab : s ∈ Ioo a b := by
      by_contra hn
      exact (hHm z hzb).2.2 ⟨s, ⟨hsI, hn⟩, h⟩
    set t : ℝ := (s - a) / (b - a) with ht
    have hℓt : ℓ t = s := by
      simp only [hℓ, ht, div_mul_cancel₀ _ (sub_pos.2 hab).ne']
      ring
    have htm : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hsab.1]) (by linarith),
        (div_le_one (sub_pos.2 hab)).2 (by linarith [hsab.2])⟩
    have hwz : w t = H z := by
      simp only [hw, hℓt, h]
      rfl
    obtain ⟨x, hx, htx⟩ := honly t htm (hwz ▸ mem_image_of_mem _ hzb)
    refine ⟨x, hx, ?_, H.injective ?_⟩
    · rw [← htx, hℓt]
    · rw [← hwz, htx, hon x hx]

/-- The box of a chart, in the coordinates of the configuration. -/
def box (e : End) (H : ℂ ≃ₜ ℂ) : EndBox := ⟨fun z => e.turn (pt (H z))⟩

theorem box_F (e : End) (H : ℂ ≃ₜ ℂ) (z : ℂ) : (box e H).F z = e.turn (pt (H z)) := rfl

theorem box_cont (e : End) (H : ℂ ≃ₜ ℂ) : Continuous (box e H).F :=
  (turn_cont e).comp (OnePoint.continuous_coe.comp H.continuous)

theorem box_inj (e : End) (H : ℂ ≃ₜ ℂ) : Function.Injective (box e H).F :=
  fun _ _ h => H.injective (OnePoint.coe_injective (turn_inj e h))

theorem box_openEmbedding (e : End) (H : ℂ ≃ₜ ℂ) : IsOpenEmbedding (box e H).F := by
  have h : IsOpenMap e.turn := by
    have he : ⇑(Equiv.ofBijective e.turn ⟨turn_inj e, fun p => ⟨e.turn p, turn_turn e p⟩⟩) = e.turn :=
      rfl
    intro s hs
    have : e.turn '' s = e.turn ⁻¹' s := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        rwa [mem_preimage, turn_turn]
      · exact fun hq => ⟨_, hq, turn_turn e q⟩
    rw [this]
    exact hs.preimage (turn_cont e)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (box_cont e H) (box_inj e H)
    (h.comp (OnePoint.isOpenEmbedding_coe.isOpenMap.comp H.isOpenMap))

theorem frame_ball {z : ℂ} (hz : z ∈ EndBox.frame) : z ∈ closedBall (0 : ℂ) 10 :=
  closedBall_subset_closedBall (by norm_num) (N11_4P.mem_frame_norm hz)

theorem box_valid {m : Curve} {H : ℂ ≃ₜ ℂ} {σ : ℝ → ℝ} (h : Charted m H σ) (e : End) :
    (box e H).valid := by
  refine ⟨(box_cont e H).continuousOn, (box_inj e H).injOn, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact turn_half e (h.im z (frame_ball hz))

/-- `d` runs within `η` of `m` (turned) between the times `a` and `b`. -/
def Shadow (e : End) (m : Curve) (η a b : ℝ) (d : Curve) : Prop :=
  ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ ContinuousOn φ I ∧ φ 0 = a ∧ φ 1 = b ∧
    ∀ x ∈ I, sdist (e.turn (d.run (φ x))) (m.run x) < η

theorem Shadow.mono {e : End} {m : Curve} {η η' a b : ℝ} {d : Curve} (h : Shadow e m η a b d)
    (hη : η ≤ η') : Shadow e m η' a b d := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨φ, h1, h2, h3, h4, fun x hx => (h5 x hx).trans_le hη⟩

/-- Before `a` the chord is beyond the levels `30L` of the end, after `b` beyond those of the other. -/
def Outside (e : End) (L a b : ℝ) (d : Curve) : Prop :=
  (∀ t ∈ Icc 0 a, low (-(30 * L)) (e.turn (d.run t))) ∧
    ∀ t ∈ Icc b 1, high (30 * L) (e.turn (d.run t))

theorem image_Icc_clock {φ : ℝ → ℝ} (hm : StrictMonoOn φ I) (hc : ContinuousOn φ I) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) : φ '' Icc x y = Icc (φ x) (φ y) := by
  have hsub : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hm.monotoneOn hx (hsub ht) ht.1, hm.monotoneOn (hsub ht) hy ht.2⟩
  · exact intermediate_value_Icc hxy (hc.mono hsub)

theorem follows_of_shadow {m : Curve} {H : ℂ ≃ₜ ℂ} {σ : ℝ → ℝ} (h : Charted m H σ) (e : End)
    {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0) :
    ∃ η > 0, ∀ (d : Curve) (a b : ℝ) (φ : ℝ → ℝ), 0 ≤ a → b ≤ 1 → StrictMonoOn φ I →
      ContinuousOn φ I → φ 0 = a → φ 1 = b →
      (∀ x ∈ I, sdist (e.turn (d.run (φ x))) (m.run x) < η) → Outside e L a b d →
        StrictMonoOn (φ ∘ σ) (Icc (-9) 9) ∧ ContinuousOn (φ ∘ σ) (Icc (-9) 9) ∧
        MapsTo (φ ∘ σ) (Icc (-9) 9) I ∧
        (∀ x ∈ Icc (-9 : ℝ) 9, ∃ ζ, d.run (φ (σ x)) = (box e H).F ζ ∧ ‖ζ - x‖ < 1 / 10) ∧
        ∀ t ∈ I, ∀ ζ ∈ closedBall (0 : ℂ) 8, d.run t = (box e H).F ζ →
          ∃ x ∈ Icc (-9 : ℝ) 9, t = φ (σ x) ∧ ‖ζ - x‖ < 1 / 10 := by
  obtain ⟨η, hη, hnear⟩ := N11_4Tr.near_coord H (ε := 1 / 10) (by norm_num)
  refine ⟨η, hη, fun d a b φ ha hb hφm hφc hφ0 hφ1 hφ hout => ?_⟩
  have hsub : Icc (-9 : ℝ) 9 ⊆ Icc (-10) 10 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hσI : MapsTo σ (Icc (-9) 9) I := fun x hx => Ioo_subset_Icc_self (h.maps (hsub hx))
  have hφI : MapsTo φ I I := by
    intro x hx
    have h0 := hφm.monotoneOn N11_3Fin.I0 hx hx.1
    have h1 := hφm.monotoneOn hx N11_3Fin.I1 hx.2
    rw [hφ0] at h0
    rw [hφ1] at h1
    exact ⟨ha.trans h0, h1.trans hb⟩
  refine ⟨?_, hφc.comp (h.cont.mono hsub) hσI, hφI.comp hσI, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hφm (hσI hx) (hσI hy) (h.mono (hsub hx) (hsub hy) hxy)
  · intro x hx
    have hsh := hφ (σ x) (hσI hx)
    rw [h.on x (hsub hx)] at hsh
    have hxb : (x : ℂ) ∈ closedBall (0 : ℂ) 10 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [CurveBorel.sdist_comm] at hsh
    obtain ⟨ζ, hq, hζ⟩ := hnear x hxb _ hsh
    refine ⟨ζ, ?_, hζ⟩
    change d.run (φ (σ x)) = e.turn (pt (H ζ))
    rw [← hq, turn_turn]
  · intro t ht ζ hζ hdt
    have hζ10 : ζ ∈ closedBall (0 : ℂ) 10 := closedBall_subset_closedBall (by norm_num) hζ
    have hq : e.turn (d.run t) = pt (H ζ) := by rw [hdt, box_F, turn_turn]
    obtain ⟨hl, h0⟩ := hlev ζ hζ10
    rw [abs_lt] at hl
    have hat : a < t := by
      by_contra hc
      have := hout.1 t ⟨ht.1, not_lt.1 hc⟩
      rw [hq] at this
      rcases this with h | ⟨-, h⟩
      · exact h0 h
      · linarith [hl.1]
    have htb : t < b := by
      by_contra hc
      have := hout.2 t ⟨not_lt.1 hc, ht.2⟩
      rw [hq] at this
      rcases this with h | ⟨-, h⟩
      · exact OnePoint.coe_ne_infty _ h
      · linarith [hl.2]
    have himg : t ∈ φ '' Icc 0 1 := by
      rw [image_Icc_clock hφm hφc N11_3Fin.I0 N11_3Fin.I1 zero_le_one, hφ0, hφ1]
      exact ⟨hat.le, htb.le⟩
    obtain ⟨s, hsI, hst⟩ := himg
    have hsh := hφ s hsI
    rw [hst, hq] at hsh
    obtain ⟨ζ', hm', hζ'⟩ := hnear ζ hζ10 _ hsh
    have hζn : ‖ζ‖ ≤ 8 := mem_closedBall_zero_iff.1 hζ
    have hζ'n : ‖ζ'‖ ≤ 81 / 10 := by
      have := norm_le_norm_add_norm_sub' ζ' ζ
      linarith
    obtain ⟨x, hx, hsx, hzx⟩ := h.only s hsI ζ'
      (mem_closedBall_zero_iff.2 (by linarith)) hm'
    have hx9 : x ∈ Icc (-9 : ℝ) 9 := by
      rw [hzx, Complex.norm_real, Real.norm_eq_abs] at hζ'n
      have := abs_le.1 hζ'n
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine ⟨x, hx9, by rw [← hst, hsx], ?_⟩
    rw [← hzx, norm_sub_rev]
    exact hζ'

theorem passing_of_shadow {m : Curve} {H : ℂ ≃ₜ ℂ} {σ : ℝ → ℝ} (h : Charted m H σ) (e : End)
    {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0) :
    ∃ η > 0, ∀ (d : Curve) (a b : ℝ) (φ : ℝ → ℝ), d.Simple → 0 ≤ a → b ≤ 1 → StrictMonoOn φ I →
      ContinuousOn φ I → φ 0 = a → φ 1 = b →
      (∀ y ∈ I, sdist (e.turn (d.run (φ y))) (m.run y) < η) → Outside e L a b d →
        N11_4P.Passing (box e H) d ∧
        ∃ x ∈ Icc (-(1 / 10) : ℝ) (1 / 10), φ (σ x) ∈ I ∧ 0 < φ (σ x) ∧
          (box e H).toV d = N11_3Fin.seg d.run 0 (φ (σ x)) ∧ d.run (φ (σ x)) ∈ (box e H).v := by
  obtain ⟨η, hη, hF⟩ := follows_of_shadow h e hL hlev
  refine ⟨η, hη, fun d a b φ hd ha hb hφm hφc hφ0 hφ1 hφ hout => ?_⟩
  obtain ⟨t1, t2, t3, t4, t5⟩ := hF d a b φ ha hb hφm hφc hφ0 hφ1 hφ hout
  have hB := box_valid h e
  have hP := N11_4P.passing_of_follows H hB (turn_cont e) (turn_turn e) rfl hd
    ⟨φ ∘ σ, t1, t2, t3, t4, t5⟩
  refine ⟨hP, ?_⟩
  obtain ⟨T, σd, c, -, -⟩ := N11_3Fin.exists_cut hB d
  have hσd : σd ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hv : d.run σd ∈ (box e H).v := by
    have h1 := hP.passes.1.1
    have h2 : ((box e H).toV d).finish = d.run σd := by
      rw [c.toV]
      unfold N11_3Fin.seg
      rw [(N11_3Fin.ends_ofFun (N11_3Fin.seg_cont (N11_3Fin.run_cont d) N11_3Fin.I0 hσd)).2]
      congr 1
      ring
    rwa [h2] at h1
  obtain ⟨ζ, ⟨hζf, hζ0⟩, hζ⟩ := hv
  obtain ⟨x, hx, hσx, hxζ⟩ := t5 σd hσd ζ (N11_4P.mem_frame_norm hζf) hζ.symm
  have hx0 : x ∈ Icc (-(1 / 10) : ℝ) (1 / 10) := by
    have h1 := Complex.abs_re_le_norm (ζ - x)
    rw [Complex.sub_re, hζ0, Complex.ofReal_re, zero_sub, abs_neg] at h1
    have := abs_le.1 (h1.trans hxζ.le)
    exact ⟨this.1, this.2⟩
  have hσ0 : 0 < σd := by
    refine hσd.1.lt_of_ne fun h0 => ?_
    have h3 := hout.1 σd ⟨hσd.1, h0 ▸ ha⟩
    rw [← hζ, box_F, turn_turn] at h3
    obtain ⟨hl, hne⟩ := hlev ζ (frame_ball hζf)
    rw [abs_lt] at hl
    rcases h3 with h3 | ⟨-, h3⟩
    · exact hne h3
    · linarith [hl.1]
  exact ⟨x, hx0, hσx ▸ hσd, hσx ▸ hσ0, hσx ▸ c.toV, hσx ▸ ⟨ζ, ⟨hζf, hζ0⟩, hζ⟩⟩

/-! ### The tubes -/

def boxPatch : Set ℂ := {z | z.re ∈ Ioo (-2) (1 / 2) ∧ |z.im| < 2}
def extSet : Set ℂ := {z | z ∈ EndBox.frame ∧ 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}
def rearSet : Set ℂ := {z | z ∈ EndBox.frame ∧ -1 ≤ z.re}

theorem boxPatch_frame : boxPatch ⊆ EndBox.frame := by
  rintro z ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem frame_compact : IsCompact EndBox.frame := by
  have hc : IsClosed EndBox.frame :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  exact (isCompact_closedBall (0 : ℂ) 10).of_isClosed_subset hc fun _ => frame_ball

theorem extSet_compact : IsCompact extSet :=
  frame_compact.inter_right ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))

theorem rearSet_compact : IsCompact rearSet :=
  frame_compact.inter_right (isClosed_le continuous_const Complex.continuous_re)

theorem extSet_rear : extSet ⊆ rearSet := fun _ h => ⟨h.1, by linarith [h.2.1]⟩

/-- The tube of the box along `m`, to the levels beyond `nL`. -/
def tubeOf (e : End) (H : ℂ ≃ₜ ℂ) (m : Curve) (p : ℕ → ℝ) (ρ L n : ℝ) (M : ℕ) : Tube :=
  N11_4Tu.tube ((box e H).F '' boxPatch) (e.near (n * L)) ((box e H).F '' extSet)
    (fun s => e.turn (m.run s)) p ρ M

theorem mem_near {e : End} {d : ℝ} {q : Sph} : q ∈ e.near d ↔ low (-d) (e.turn q) := Iff.rfl

theorem low_mono {h h' : ℝ} (hh : h ≤ h') {q : Sph} (hq : low h q) : low h' q :=
  hq.imp_right fun ⟨a, b⟩ => ⟨a, b.trans_le hh⟩

/-- A point of the box is not beyond the levels `L` of either end. -/
theorem box_not_low {H : ℂ ≃ₜ ℂ} {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0)
    {e : End} {z : ℂ} (hz : z ∈ EndBox.frame) {n : ℝ} (hn : 1 ≤ n) :
    (box e H).F z ∉ e.near (n * L) := by
  intro h
  rw [mem_near, box_F, turn_turn] at h
  obtain ⟨hl, h0⟩ := hlev z (frame_ball hz)
  rw [abs_lt] at hl
  rcases h with h | ⟨-, h⟩
  · exact h0 h
  · nlinarith [hl.1]

theorem box_low {H : ℂ ≃ₜ ℂ} {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0)
    {e : End} {z : ℂ} (hz : z ∈ EndBox.frame) : (box e H).F z ∈ e.near (-L) := by
  rw [mem_near, box_F, turn_turn, neg_neg]
  obtain ⟨hl, -⟩ := hlev z (frame_ball hz)
  rw [abs_lt] at hl
  exact Or.inr ⟨OnePoint.coe_ne_infty _, by linarith [hl.2]⟩

theorem near_mono {e : End} {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := fun _ hq =>
  low_mono (neg_le_neg h) hq

theorem follows_trace {T : Tube} {c : Curve} (h : T.follows c) :
    c.trace ⊆ ⋃ k ∈ Iio T.n, T.patch k := by
  obtain ⟨a, ⟨a0, an, am⟩, hsub⟩ := h
  have mono : ∀ i j, i ≤ j → j ≤ T.n → a i ≤ a j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (am j (by omega))
  have cover : ∀ n ≤ T.n, ∀ t, 0 < n → t ∈ Icc 0 (a n) → ∃ k < n, t ∈ Icc (a k) (a (k + 1)) := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (lt_irrefl 0)
    | succ n ih =>
      intro hn t _ ht
      rcases le_total (a n) t with h | h
      · exact ⟨n, n.lt_succ_self, h, ht.2⟩
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          exact ⟨0, one_pos, a0 ▸ ht.1, ht.2⟩
        · obtain ⟨k, hk, hk'⟩ := ih (by omega) t h0 ⟨ht.1, h⟩
          exact ⟨k, hk.trans n.lt_succ_self, hk'⟩
  have hn : 0 < T.n := by
    rcases Nat.eq_zero_or_pos T.n with h0 | h0
    · rw [h0, a0] at an
      exact absurd an zero_ne_one
    · exact h0
  rintro q ⟨t, htI, rfl⟩
  have ht : t ∈ Icc 0 (a T.n) := an ▸ htI
  obtain ⟨k, hk, hkt⟩ := cover T.n le_rfl t hn ht
  refine mem_iUnion₂.2 ⟨k, hk, hsub k hk ?_⟩
  have h0 : 0 ≤ a k := a0 ▸ mono 0 k (Nat.zero_le _) hk.le
  have h1 : a (k + 1) ≤ 1 := an ▸ mono (k + 1) T.n hk le_rfl
  rw [N15_1.trace_part c h0 (am k hk) h1]
  exact ⟨t, hkt, rfl⟩

/-- What the tubes of one box have, from the two facts on their discs. -/
theorem tube_facts {m : Curve} {H : ℂ ≃ₜ ℂ} (e : End) {L : ℝ}
    (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0)
    {p : ℕ → ℝ} {ρ n : ℝ} {M : ℕ} (hn : 1 ≤ n)
    (hdisc : ∀ i < M, N11_4D.disc (e.turn (m.run (p i))) ρ ⊆
      e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ) :
    let T := tubeOf e H m p ρ L n M
    T.valid ∧ T.n = M + 2 ∧ T.patch 0 = (box e H).F '' boxPatch ∧
      T.patch (T.n - 1) = e.near (n * L) ∧ Disjoint (T.patch 0) (e.near (n * L)) ∧
      (∀ k < T.n, T.patch k ⊆ e.near (-L)) ∧
      (∀ k, 1 ≤ k → Disjoint (T.patch k) ((box e H).F '' rearSet)) ∧
      (∀ c, T.follows c → Disjoint c.trace (box e H).w) ∧
      ∀ c, T.follows c → c.start ∈ (box e H).v → (box e H).exterior c.rev := by
  intro T
  have hF := box_openEmbedding e H
  have hXc : IsClosed ((box e H).F '' extSet) := (extSet_compact.image (box_cont e H)).isClosed
  have hXY : (box e H).F '' extSet ⊆ (box e H).F '' rearSet := image_mono extSet_rear
  have hTn : T.n = M + 2 := rfl
  have h0 : T.patch 0 = (box e H).F '' boxPatch := N11_4Tu.patch_first
  have hlast : T.patch (T.n - 1) = e.near (n * L) := by
    rw [hTn]
    exact N11_4Tu.patch_end (by omega)
  have hopen : IsOpen ((box e H).F '' boxPatch) := by
    refine hF.isOpenMap _ ?_
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hdisj0 : Disjoint ((box e H).F '' boxPatch) (e.near (n * L)) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    exact box_not_low hL hlev (boxPatch_frame hz) hn
  have hdisjN : Disjoint (e.near (n * L)) ((box e H).F '' rearSet) := by
    rw [disjoint_right]
    rintro _ ⟨z, hz, rfl⟩
    exact box_not_low hL hlev hz.1 hn
  have hpatch : ∀ k < T.n, k ≠ 0 → k ≤ M →
      T.patch k ⊆ e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ := by
    intro k _ hk hkM
    change (tubeOf e H m p ρ L n M).patch k ⊆ _
    unfold tubeOf
    rw [N11_4Tu.patch_disc hk hkM]
    exact sdiff_subset.trans (hdisc (k - 1) (by omega))
  have hend : ∀ k, M < k → T.patch k = e.near (n * L) := fun k hk => N11_4Tu.patch_end hk
  have hlow : ∀ k < T.n, T.patch k ⊆ e.near (-L) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [h0]
      rintro _ ⟨z, hz, rfl⟩
      exact box_low hL hlev (boxPatch_frame hz)
    by_cases hkM : k ≤ M
    · exact (hpatch k hk hk0.ne' hkM).trans inter_subset_left
    rw [hend k (by omega)]
    exact near_mono (by nlinarith)
  have hrear : ∀ k, 1 ≤ k → Disjoint (T.patch k) ((box e H).F '' rearSet) := by
    intro k hk
    by_cases hkM : k ≤ M
    · exact disjoint_compl_left.mono_left
        ((hpatch k (by omega) (by omega) hkM).trans inter_subset_right)
    rw [hend k (by omega)]
    exact hdisjN
  have hbox : ∀ q ∈ (box e H).F '' boxPatch, ∀ z : ℂ, 1 / 2 ≤ z.re → q ≠ (box e H).F z := by
    rintro _ ⟨z', hz', rfl⟩ z hz heq
    rw [box_inj e H heq] at hz'
    linarith [hz'.1.2]
  refine ⟨N11_4Tu.tube_valid hopen (N10_9Fin.isOpen_near e _) hXc, hTn, h0, hlast,
    h0 ▸ hdisj0, hlow, hrear, fun c hc => ?_, fun c hc hcv => ?_⟩
  · refine Disjoint.mono_left (follows_trace hc) ?_
    rw [disjoint_iUnion₂_left]
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [h0, disjoint_left]
      rintro q hq ⟨z, ⟨-, hz⟩, rfl⟩
      exact hbox _ hq z (by rw [hz]; norm_num) rfl
    · refine (hrear k hk0).mono_right (image_mono fun z hz => ?_)
      exact ⟨hz.1, by rw [hz.2]; norm_num⟩
  · refine ⟨by rw [N31_6.finish_rev]; exact hcv, ?_⟩
    rw [N10_7Fin.rev_trace]
    refine Disjoint.mono_left (follows_trace hc) ?_
    rw [disjoint_iUnion₂_left]
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [h0, disjoint_left]
      rintro q hq ⟨z, hz, rfl⟩
      exact hbox _ hq z hz.2.1 rfl
    · exact (hrear k hk0).mono_right hXY

end IGBlueprint.Lib.N11_4Md
