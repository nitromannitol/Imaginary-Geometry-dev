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

/-! ### The first exit of the model from a low set -/

theorem low_of_left (c : Curve) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {h h' : ℝ} (hh : h < h')
    (hc : ∀ u ∈ Ico 0 s, low h (c.run u)) : low h' (c.run s) := by
  have hK : IsClosed (pt '' closedBall (0 : ℂ) (Real.exp h)) :=
    ((isCompact_closedBall (0 : ℂ) _).image OnePoint.continuous_coe).isClosed
  have hmaps : MapsTo c.run (Ico 0 s) (pt '' closedBall (0 : ℂ) (Real.exp h)) := by
    intro u hu
    have h1 : c.run u ∈ {z | low h z} := hc u hu
    rw [N14_1.low_eq_disk] at h1
    exact image_mono ball_subset_closedBall h1
  have hcl : s ∈ closure (Ico 0 s) := by
    rw [closure_Ico hs.ne]
    exact right_mem_Icc.2 hs.le
  have hcont : ContinuousWithinAt c.run (Ico 0 s) s :=
    ((N11_3Fin.run_cont c) s ⟨hs.le, hs1⟩).mono fun u hu => ⟨hu.1, hu.2.le.trans hs1⟩
  have h2 := hK.closure_subset (hcont.mem_closure hcl hmaps)
  have h3 : c.run s ∈ {z | low h' z} := by
    rw [N14_1.low_eq_disk]
    exact image_mono (closedBall_subset_ball (Real.exp_strictMono hh)) h2
  exact h3

theorem exists_exit (c : Curve) {h s : ℝ} (h0 : low h (c.run 0)) (hs : s ∈ I)
    (hex : ¬ low h (c.run s)) :
    ∃ s0 ∈ Ioc (0 : ℝ) 1, s0 ≤ s ∧ ¬ low h (c.run s0) ∧ ∀ u ∈ Ico 0 s0, low h (c.run u) := by
  have hcl : IsClosed (I ∩ c.run ⁻¹' {q | low h q}ᶜ) :=
    (N11_3Fin.run_cont c).preimage_isClosed_of_isClosed isClosed_Icc
      (N14_1.isOpen_low h).isClosed_compl
  have hcpt : IsCompact (I ∩ c.run ⁻¹' {q | low h q}ᶜ) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨s0, hs0, hleast⟩ := hcpt.exists_isLeast ⟨s, hs, hex⟩
  refine ⟨s0, ⟨?_, hs0.1.2⟩, hleast ⟨hs, hex⟩, hs0.2, fun u hu => ?_⟩
  · refine hs0.1.1.lt_of_ne fun he => hs0.2 ?_
    rw [← he]
    exact h0
  · by_contra hu'
    exact absurd (hleast ⟨⟨hu.1, hu.2.le.trans hs0.1.2⟩, hu'⟩) (not_le.2 hu.2)

/-! ### The tubes along the model -/

theorem exists_tubes {m : Curve} {H : ℂ ≃ₜ ℂ} {σ : ℝ → ℝ} (h : Charted m H σ) (e : End) {L : ℝ}
    (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0)
    (hbelow : ∀ z ∈ closedBall (0 : ℂ) 10, level (pt (H z)) < -(L / 10))
    (h30 : low (-(30 * L)) (m.run 0)) (hret : noReturn 0 (L / 10) m)
    (hdeep : noReturn (-(20 * L)) (L / 10) m)
    {n1 n2 : ℝ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 19) {r : ℝ} (hr : 0 < r) :
    ∃ (p : ℕ → ℝ) (ρ : ℝ) (M K : ℕ), 0 < ρ ∧ ρ ≤ r ∧ M ≤ K ∧
      (∀ i ≤ K, p i ∈ Icc 0 (σ (-(3 / 2)))) ∧ (∀ i ≤ K, high (-(21 * L)) (m.run (p i))) ∧
      (∀ i < K, N11_4D.disc (e.turn (m.run (p i))) ρ ⊆
        e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ) ∧
      (∀ c, (tubeOf e H m p ρ L n2 K).follows c → (tubeOf e H m p ρ L n1 M).follows c) ∧
      ∃ η > 0, ∀ (d : Curve) (a b : ℝ) (φ : ℝ → ℝ), d.Simple → 0 ≤ a → b ≤ 1 →
        StrictMonoOn φ I → ContinuousOn φ I → φ 0 = a → φ 1 = b →
        (∀ y ∈ I, sdist (e.turn (d.run (φ y))) (m.run y) < η) → Outside e L a b d →
          N11_4P.Passing (box e H) d ∧
          (tubeOf e H m p ρ L n1 M).follows ((box e H).toV d).rev ∧
          (tubeOf e H m p ρ L n2 K).follows ((box e H).toV d).rev := by
  classical
  set c : ℝ → Sph := fun s => e.turn (m.run s) with hcdef
  have hcI : ContinuousOn c I := (turn_cont e).comp_continuousOn (N11_3Fin.run_cont m)
  have hsub10 : ∀ x ∈ Icc (-2 : ℝ) 2, x ∈ Icc (-10 : ℝ) 10 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx32 : (-(3 / 2) : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  have hx14 : ((1 / 4) : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  have hx1 : (-1 : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  have hball : ∀ x ∈ Icc (-10 : ℝ) 10, (x : ℂ) ∈ closedBall (0 : ℂ) 10 := by
    intro x hx
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hx
  set t1 := σ (-(3 / 2)) with ht1def
  set t2 := σ (1 / 4) with ht2def
  have ht1I : t1 ∈ I := Ioo_subset_Icc_self (h.maps hx32)
  have ht2I : t2 ∈ I := Ioo_subset_Icc_self (h.maps hx14)
  have h12t : t1 ≤ t2 := (h.mono hx32 hx14 (by norm_num)).le
  have hm1 : m.run t1 = pt (H ((-(3 / 2) : ℝ) : ℂ)) := h.on _ hx32
  -- before the box the model stays low
  have hbefore : ∀ u ∈ Icc 0 t1, low L (m.run u) := by
    intro u hu
    have hlow1 : low (0 - L / 10) (m.run t1) := by
      rw [hm1, zero_sub]
      exact Or.inr ⟨OnePoint.coe_ne_infty _, hbelow _ (hball _ hx32)⟩
    have hnot : ¬ high (0 + L / 10) (m.run u) := by
      rcases hu.2.lt_or_eq with hlt | heq
      · exact fun hh => hret u t1 hu.1 hlt ht1I.2 hh hlow1
      · rw [heq, hm1, zero_add]
        rintro (hh | ⟨-, hh⟩)
        · exact OnePoint.coe_ne_infty _ hh
        · linarith [hbelow _ (hball _ hx32)]
    by_cases h00 : m.run u = pt 0
    · exact Or.inl h00
    refine Or.inr ⟨fun hp => hnot (Or.inl hp), ?_⟩
    by_contra hlv
    exact hnot (Or.inr ⟨h00, by linarith [not_lt.1 hlv]⟩)
  -- the last times at which the model is beyond the levels `n1 L`, `n2 L`
  have hnotlow : ∀ n : ℝ, 1 ≤ n → ¬ low (-((n + 1 / 2) * L)) (m.run t1) := by
    intro n hn
    rw [hm1]
    obtain ⟨hl, h0⟩ := hlev _ (hball _ hx32)
    rw [abs_lt] at hl
    rintro (hh | ⟨-, hh⟩)
    · exact h0 hh
    · nlinarith [hl.1]
  have hstart : ∀ n : ℝ, n ≤ 19 → low (-((n + 1 / 2) * L)) (m.run 0) := fun n hn =>
    low_mono (by nlinarith) h30
  obtain ⟨s1, hs1, hs1t, hs1n, hs1l⟩ :=
    exists_exit m (hstart n1 (h12.trans h2)) ht1I (hnotlow n1 h1)
  obtain ⟨s2, hs2, hs2t, hs2n, hs2l⟩ :=
    exists_exit m (hstart n2 h2) ht1I (hnotlow n2 (h1.trans h12))
  have hs21 : s2 ≤ s1 := by
    by_contra hlt
    exact hs1n (low_mono (by nlinarith) (hs2l s1 ⟨hs1.1.le, not_le.1 hlt⟩))
  have hfar : ∀ (n s : ℝ), 0 < s → s ≤ 1 →
      (∀ u ∈ Ico 0 s, low (-((n + 1 / 2) * L)) (m.run u)) →
      c '' Icc 0 s ⊆ e.near (n * L) := by
    rintro n s hs hs1' hl _ ⟨u, hu, rfl⟩
    change low (-(n * L)) (e.turn (e.turn (m.run u)))
    rw [turn_turn]
    rcases hu.2.lt_or_eq with hlt | heq
    · exact low_mono (by nlinarith) (hl u ⟨hu.1, hlt⟩)
    · rw [heq]
      exact low_of_left m hs hs1' (by nlinarith) hl
  have hN1 := hfar n1 s1 hs1.1 hs1.2 hs1l
  have hN2 := hfar n2 s2 hs2.1 hs2.2 hs2l
  -- the stretch of the model before the box lies in the patches
  set G : Set Sph := e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ with hGdef
  have hG : IsOpen G := (N10_9Fin.isOpen_near e _).inter
    (rearSet_compact.image (box_cont e H)).isClosed.isOpen_compl
  have hcG : c '' Icc s2 t1 ⊆ G := by
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ I := ⟨hs2.1.le.trans hs.1, hs.2.trans ht1I.2⟩
    refine ⟨?_, ?_⟩
    · change low (- -L) (e.turn (e.turn (m.run s)))
      rw [turn_turn, neg_neg]
      exact hbefore s ⟨hsI.1, hs.2⟩
    · rintro ⟨ζ, hζ, heq⟩
      rw [box_F] at heq
      have hm : m.run s = pt (H ζ) := (turn_inj e heq).symm
      obtain ⟨x, hx, hsx, hζx⟩ := h.only s hsI ζ (frame_ball hζ.1) hm
      have h3 : (-1 : ℝ) ≤ x := by
        have := hζ.2
        rwa [hζx, Complex.ofReal_re] at this
      have h4 : σ (-1) ≤ s := hsx ▸ h.mono.monotoneOn hx1 hx h3
      have h5 : t1 < σ (-1) := h.mono hx32 hx1 (by norm_num)
      linarith [hs.2]
  have hU : IsOpen ((box e H).F '' boxPatch) := by
    refine (box_openEmbedding e H).isOpenMap _ ?_
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hcU : c '' Icc t1 t2 ⊆ (box e H).F '' boxPatch := by
    rintro _ ⟨s, hs, rfl⟩
    have hsub : Icc (-(3 / 2) : ℝ) (1 / 4) ⊆ Icc (-10) 10 :=
      Icc_subset_Icc (by norm_num) (by norm_num)
    obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc (by norm_num : (-(3 / 2) : ℝ) ≤ 1 / 4)
      (h.cont.mono hsub) hs
    refine ⟨(x : ℂ), ⟨?_, by simp⟩, ?_⟩
    · rw [Complex.ofReal_re]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [box_F, ← h.on x (hsub hx), hxs]
  obtain ⟨r1, hr1, hcol⟩ := N11_4D.collar
    (isCompact_Icc.image_of_continuousOn (hcI.mono (Icc_subset_Icc le_rfl hs1.2)))
    (N10_9Fin.isOpen_near e (n1 * L)) hN1
  obtain ⟨K, p, ρ, hK, hρ, hρr, p0, pK, hanti, hpI, hdisc, η1, hη1, hch⟩ :=
    N11_4Tu.exists_chainTube hcI hs2.1.le hs2t h12t ht2I.2 hU hG hcG hcU (lt_min hr hr1)
  have hex : ∃ i, p i ≤ s1 := ⟨K, pK ▸ hs21⟩
  obtain ⟨M, hMs, hMK⟩ : ∃ M, p M ≤ s1 ∧ M ≤ K :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (pK ▸ hs21)⟩
  have hp0 : ∀ i ≤ K, 0 ≤ p i := fun i hi => hs2.1.le.trans (hpI i hi).1
  have hmono : ∀ i, M ≤ i → i ≤ K → p i ≤ p M := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (hanti j (by omega)).trans (ih (by omega))
  have hdiscN : ∀ i, M ≤ i → i < K → N11_4D.disc (c (p i)) ρ ⊆ e.near (n1 * L) := by
    intro i hi hiK q hq
    refine hcol _ ⟨p i, ⟨hp0 i hiK.le, (hmono i hi hiK.le).trans hMs⟩, rfl⟩ q ?_
    exact lt_of_lt_of_le hq (hρr.trans (min_le_right _ _))
  have hshort : ∀ γ, (tubeOf e H m p ρ L n2 K).follows γ →
      (tubeOf e H m p ρ L n1 M).follows γ := by
    intro γ hγ
    have hn1 : (tubeOf e H m p ρ L n1 M).n = M + 2 := rfl
    have hn2 : (tubeOf e H m p ρ L n2 K).n = K + 2 := rfl
    refine N11_4D.follows_shorter (by omega) (by omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) hγ
    · unfold tubeOf
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [N11_4Tu.patch_first, N11_4Tu.patch_first]
      · rw [N11_4Tu.patch_disc hk0.ne' (by omega), N11_4Tu.patch_disc hk0.ne' (by omega)]
    · have hlast : (tubeOf e H m p ρ L n1 M).patch ((tubeOf e H m p ρ L n1 M).n - 1) =
          e.near (n1 * L) := by
        rw [hn1]
        exact N11_4Tu.patch_end (by omega)
      rw [hlast]
      unfold tubeOf
      by_cases hkK : k ≤ K
      · rw [N11_4Tu.patch_disc (by omega) hkK]
        exact sdiff_subset.trans (hdiscN (k - 1) (by omega) (by omega))
      · rw [N11_4Tu.patch_end (by omega)]
        exact near_mono (by nlinarith)
  obtain ⟨η0, hη0, hpass⟩ := passing_of_shadow h e hL hlev
  obtain ⟨η2, hη2, hst1⟩ := N11_4Tu.exists_stay hcI (le_refl 0)
    ((hmono M le_rfl hMK).trans (hMs.trans hs1.2)) (N10_9Fin.isOpen_near e (n1 * L))
    ((image_mono (Icc_subset_Icc le_rfl hMs)).trans hN1)
  obtain ⟨η3, hη3, hst2⟩ := N11_4Tu.exists_stay hcI (le_refl 0)
    (show p K ≤ 1 from pK ▸ hs2.2) (N10_9Fin.isOpen_near e (n2 * L)) (pK.symm ▸ hN2)
  have hhigh : ∀ i ≤ K, high (-(21 * L)) (m.run (p i)) := by
    intro i hi
    have h00 : m.run s2 ≠ pt 0 := fun hh => hs2n (Or.inl hh)
    have h199 : high (-(20 * L) + L / 10) (m.run s2) := by
      by_cases hpo : m.run s2 = pole
      · exact Or.inl hpo
      refine Or.inr ⟨h00, ?_⟩
      have : ¬level (m.run s2) < -((n2 + 1 / 2) * L) := fun hh => hs2n (Or.inr ⟨hpo, hh⟩)
      nlinarith [not_lt.1 this]
    rcases (hpI i hi).1.lt_or_eq with hlt | heq
    · have hv : ¬low (-(20 * L) - L / 10) (m.run (p i)) :=
        fun hh => hdeep s2 (p i) hs2.1.le hlt ((hpI i hi).2.trans ht1I.2) h199 hh
      have hv0 : m.run (p i) ≠ pt 0 := fun hh => hv (Or.inl hh)
      by_cases hpo : m.run (p i) = pole
      · exact Or.inl hpo
      refine Or.inr ⟨hv0, ?_⟩
      have : ¬level (m.run (p i)) < -(20 * L) - L / 10 := fun hh => hv (Or.inr ⟨hpo, hh⟩)
      nlinarith [not_lt.1 this]
    · rw [← heq]
      rcases h199 with hh | ⟨-, hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨h00, by linarith⟩
  refine ⟨p, ρ, M, K, hρ, hρr.trans (min_le_left _ _), hMK,
    fun i hi => ⟨hp0 i hi, (hpI i hi).2⟩, hhigh, hdisc, hshort,
    min η0 (min η1 (min η2 η3)), lt_min hη0 (lt_min hη1 (lt_min hη2 hη3)),
    fun d a b φ hd ha hb φm φc φ0 φ1 hφ hout => ?_⟩
  obtain ⟨hP, x, hx, hσI, hσ0, htoV, -⟩ := hpass d a b φ hd ha hb φm φc φ0 φ1
    (fun y hy => (hφ y hy).trans_le (min_le_left _ _)) hout
  refine ⟨hP, ?_⟩
  set u : ℝ → Sph := fun y => d.run (φ y) with hudef
  have hu : ∀ y ∈ I, sdist (u y) (c y) < min η1 (min η2 η3) := by
    intro y hy
    have : sdist (u y) (c y) = sdist (e.turn (d.run (φ y))) (m.run y) := by
      rw [← sdist_turn e (u y) (c y)]
      simp only [hudef, hcdef, turn_turn]
    rw [this]
    exact (hφ y hy).trans_le (min_le_right _ _)
  obtain ⟨hubox, huchain⟩ := hch u fun y hy => (hu y hy).trans_le (min_le_left _ _)
  have hu2 := hst1 u fun y hy => (hu y hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu3 := hst2 u fun y hy => (hu y hy).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxI : x ∈ Icc (-10 : ℝ) 10 := hsub10 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set s := σ x with hsdef
  have hsI : s ∈ I := Ioo_subset_Icc_self (h.maps hxI)
  have hs12 : s ∈ Icc t1 t2 :=
    ⟨(h.mono hx32 hxI (by linarith [hx.1])).le, (h.mono hxI hx14 (by linarith [hx.2])).le⟩
  have h0I : (0 : ℝ) ∈ I := N11_3Fin.I0
  have haφ : ∀ y ∈ I, a ≤ φ y := fun y hy => φ0 ▸ φm.monotoneOn h0I hy hy.1
  have hX : Disjoint (u '' Icc 0 s) ((box e H).F '' extSet) := by
    have h3 : Disjoint ((box e H).toV d).trace ((box e H).F '' extSet) := hP.passes.1.2
    rw [htoV] at h3
    unfold N11_3Fin.seg at h3
    refine h3.mono_left ?_
    rw [show u '' Icc 0 s = d.run '' (φ '' Icc 0 s) from (image_image _ _ _).symm,
      image_Icc_clock φm φc h0I hsI hsI.1, φ0]
    rintro _ ⟨w, hw, rfl⟩
    have hsd : 0 < φ s := hσ0
    have hw0 : 0 ≤ w := ha.trans hw.1
    have := N11_3Fin.seg_trace (N11_3Fin.run_cont d) h0I hσI
    unfold N11_3Fin.seg at this
    rw [this, uIcc_of_le hσ0.le]
    exact ⟨w, ⟨hw0, hw.2⟩, rfl⟩
  have key : ∀ (M' : ℕ) (n : ℝ), M' ≤ K → n ≤ 19 → u '' Icc 0 (p M') ⊆ e.near (n * L) →
      (tubeOf e H m p ρ L n M').follows ((box e H).toV d).rev := by
    intro M' n hM' hn hend
    obtain ⟨t, t0, t1', tl, tanti, tsub⟩ := N11_4Tu.tube_cuts (U := (box e H).F '' boxPatch)
      (N := e.near (n * L)) (X := (box e H).F '' extSet) (d := c) (ρ := ρ) hM' p0 hp0
      (fun i hi => (hpI i hi).2) hanti hubox huchain hend hs12 hX
    have tmono : ∀ i j, i ≤ j → j ≤ M' + 2 → t j ≤ t i := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih => exact fun hk => (tanti k (by omega)).trans (ih (by omega))
    have tI : ∀ i ≤ M' + 2, t i ∈ I := fun i hi =>
      ⟨tl ▸ tmono i _ hi le_rfl, (t0 ▸ tmono 0 i (Nat.zero_le _) hi).trans hsI.2⟩
    set td : ℕ → ℝ := fun i => if i < M' + 2 then φ (t i) else 0 with htd
    have htd1 : ∀ i < M' + 2, td i = φ (t i) := fun i hi => by simp only [htd, ite_eq_left hi]
    have htd2 : td (M' + 2) = 0 := by simp only [htd, lt_irrefl, ite_false]
    have hφ0' : ∀ i ≤ M' + 2, 0 ≤ φ (t i) := fun i hi => ha.trans (haφ _ (tI i hi))
    rw [htoV]
    refine N11_4D.follows_rev_of hσ0 hσI.2 (hd.mono (Icc_subset_Icc le_rfl hσI.2)) _ td ?_ htd2 ?_ ?_
    · rw [htd1 0 (by omega), t0]
    · intro i hi
      have hi' : i < M' + 2 := hi
      by_cases hlt : i + 1 < M' + 2
      · rw [htd1 i hi', htd1 _ hlt]
        exact φm.monotoneOn (tI _ hlt.le) (tI i hi'.le) (tanti i hi')
      · rw [htd1 i hi', show i + 1 = M' + 2 by omega, htd2]
        exact hφ0' i hi'.le
    · intro i hi
      have hi' : i < M' + 2 := hi
      have himg : ∀ j < M' + 2, d.run '' Icc (φ (t (j + 1))) (φ (t j)) =
          u '' Icc (t (j + 1)) (t j) := by
        intro j hj
        rw [show u '' Icc (t (j + 1)) (t j) = d.run '' (φ '' Icc (t (j + 1)) (t j)) from
          (image_image _ _ _).symm,
          image_Icc_clock φm φc (tI _ (by omega)) (tI j hj.le) (tanti j hj)]
      by_cases hlt : i + 1 < M' + 2
      · rw [htd1 i hi', htd1 _ hlt, himg i hi']
        exact tsub i hi'
      have hiM : i = M' + 1 := by omega
      have hlast : (tubeOf e H m p ρ L n M').patch i = e.near (n * L) :=
        N11_4Tu.patch_end (by omega)
      rw [hlast, htd1 i hi', show i + 1 = M' + 2 by omega, htd2]
      rintro _ ⟨w, hw, rfl⟩
      rcases le_total w a with hwa | hwa
      · change low (-(n * L)) (e.turn (d.run w))
        exact low_mono (by nlinarith) (hout.1 w ⟨hw.1, hwa⟩)
      · have h6 : d.run w ∈ d.run '' Icc (φ (t (i + 1))) (φ (t i)) := by
          refine ⟨w, ⟨?_, hw.2⟩, rfl⟩
          rw [show i + 1 = M' + 2 by omega, tl, φ0]
          exact hwa
        rw [himg i hi'] at h6
        have h7 := tsub i hi' h6
        have h8 : (N11_4Tu.tube ((box e H).F '' boxPatch) (e.near (n * L))
            ((box e H).F '' extSet) c p ρ M').patch i = e.near (n * L) := hlast
        rwa [h8] at h7
  exact ⟨key M n1 hMK (h12.trans h2) hu2, key K n2 le_rfl h2 hu3⟩

end IGBlueprint.Lib.N11_4Md
