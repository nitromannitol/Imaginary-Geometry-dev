import IGBlueprint.Lib.N11_4Model
import IGBlueprint.Lib.N11_4SubArcs
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N42_1Fin
import IGBlueprint.Lib.N10_8FinSym
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.CurveMeasCore

/-!
# 11.4, "Labels": the arcs from which the models are taken

The model of an arc `M` of a chord at the end `e` is `M`, run outward from `e`, in the turned
coordinates.  This file has the facts on models which the construction of the labels uses: the
models of the members of a compact family which satisfy closed conditions form a compact set, "no
return" passes to parts and to models, the model of an arc of a chord lies on the chord between two
of its times, and a model of an arc on an active side has points off the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Ar
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_4Md (turn_turn turn_cont turn_inj turn_half)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-! ### The clock of an injective path -/

theorem run_ofFun_inj {G : ℝ → Sph} (hG : ContinuousOn G I) (hi : InjOn G I) :
    ∃ θ : ℝ → ℝ, StrictMonoOn θ I ∧ ContinuousOn θ I ∧ MapsTo θ I I ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      SurjOn θ I I ∧ ∀ x ∈ I, (Curve.ofFun G).run x = G (θ x) := by
  obtain ⟨φ, h1, -, h3, h4, h5, h6, h7⟩ := N11_1FinFin.clock_exists hG
  have hs : StrictMonoOn φ I := by
    intro s hs t ht hst
    refine (h1 hs ht hst.le).lt_of_ne fun h => hst.ne (hi hs ht ?_)
    rw [← h7 s hs, ← h7 t ht, h]
  let f : I → I := fun s => ⟨φ s, h3 s.2⟩
  have hf : StrictMono f := fun a b hab => hs a.2 b.2 hab
  have hfs : Function.Surjective f := fun t => by
    obtain ⟨s, hs', e⟩ := h6 t t.2
    exact ⟨⟨s, hs'⟩, Subtype.ext e⟩
  let o : I ≃o I := StrictMono.orderIsoOfSurjective f hf hfs
  set θ : ℝ → ℝ := fun x => (o.symm (projIcc (0 : ℝ) 1 zero_le_one x) : ℝ) with hθ
  have hval : ∀ (x : ℝ) (hx : x ∈ I), θ x = (o.symm ⟨x, hx⟩ : ℝ) := by
    intro x hx
    change (o.symm (projIcc (0 : ℝ) 1 zero_le_one x) : ℝ) = _
    rw [projIcc_of_mem zero_le_one hx]
  have hback : ∀ (x : ℝ) (hx : x ∈ I), φ (θ x) = x := by
    intro x hx
    rw [hval x hx]
    exact congrArg Subtype.val (o.apply_symm_apply ⟨x, hx⟩)
  have hfwd : ∀ s ∈ I, θ (φ s) = s := by
    intro s hs'
    rw [hval (φ s) (h3 hs')]
    exact congrArg Subtype.val (o.symm_apply_apply ⟨s, hs'⟩)
  have hI : MapsTo θ I I := fun x _ => (o.symm _).2
  refine ⟨θ, ?_, ?_, hI, ?_, ?_, fun s hs' => ⟨φ s, h3 hs', hfwd s hs'⟩, fun x hx => ?_⟩
  · intro x hx y hy hxy
    rw [hval x hx, hval y hy]
    exact o.symm.strictMono (show (⟨x, hx⟩ : I) < ⟨y, hy⟩ from hxy)
  · exact (continuous_subtype_val.comp (o.symm.continuous.comp continuous_projIcc)).continuousOn
  · conv_lhs => rw [← h4]
    exact hfwd 0 N11_3Fin.I0
  · conv_lhs => rw [← h5]
    exact hfwd 1 N11_3Fin.I1
  · conv_lhs => rw [← hback x hx]
    exact h7 _ (hI hx)

/-! ### "No return" -/

theorem not_low_high {p : Sph} {a d : ℝ} (hd : 0 ≤ d) (h : high (a + d) p) : ¬ low (a - d) p := by
  rintro (h0 | ⟨hp, hl⟩)
  · rcases h with h | ⟨h, -⟩
    · exact OnePoint.coe_ne_infty (0 : ℂ) (h0.symm.trans h)
    · exact h h0
  · rcases h with h | ⟨-, h⟩
    · exact hp h
    · linarith

theorem noReturn_ofFun {G : ℝ → Sph} (hG : ContinuousOn G I) {a d : ℝ} (hd : 0 ≤ d) :
    noReturn a d (Curve.ofFun G) ↔
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → high (a + d) (G u) → ¬ low (a - d) (G v) := by
  obtain ⟨φ, h1, -, h3, -, -, h6, h7⟩ := N11_1FinFin.clock_exists hG
  constructor
  · intro h u hu v hv huv hh hl
    rw [← h7 u hu] at hh
    rw [← h7 v hv] at hl
    rcases (h1 hu hv huv).lt_or_eq with hlt | heq
    · exact h _ _ (h3 hu).1 hlt (h3 hv).2 hh hl
    · rw [heq] at hh
      exact not_low_high hd hh hl
  · intro h u v hu huv hv hh hl
    obtain ⟨s, hs, es⟩ := h6 u ⟨hu, huv.le.trans hv⟩
    obtain ⟨t, ht, et⟩ := h6 v ⟨hu.trans huv.le, hv⟩
    have hst : s ≤ t := by
      by_contra hc
      have := h1 ht hs (not_le.1 hc).le
      rw [es, et] at this
      exact absurd huv (not_lt.2 this)
    rw [← es, h7 s hs] at hh
    rw [← et, h7 t ht] at hl
    exact h s hs t ht hst hh hl

theorem near_open {S : Set Sph} (hS : IsOpen S) {p : Sph} (hp : p ∈ S) :
    ∃ η > 0, ∀ q, sdist q p < η → q ∈ S := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hS p hp
  exact ⟨ε, hε, fun q hq => h (lt_of_le_of_lt (CurveBorel.dist_le_sdist q p) hq)⟩

theorem isClosed_noReturn (a d : ℝ) : IsClosed {c : Curve | noReturn a d c} := by
  refine isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun c hc => ?_)
  have hc' : ¬ noReturn a d c := hc
  unfold noReturn at hc'
  push Not at hc'
  obtain ⟨u, v, hu, huv, hv, hh, hl⟩ := hc'
  have huI : u ∈ I := ⟨hu, huv.le.trans hv⟩
  have hvI : v ∈ I := ⟨hu.trans huv.le, hv⟩
  obtain ⟨η1, hη1, k1⟩ := near_open (N14_1.isOpen_high (a + d)) (p := c.run u) hh
  obtain ⟨η2, hη2, k2⟩ := near_open (N14_1.isOpen_low (a - d)) (p := c.run v) hl
  refine ⟨min η1 η2, lt_min hη1 hη2, fun c' hc'' h => ?_⟩
  obtain ⟨φ, hm, -, hI, -, -, hs, -⟩ := N11_4S.exists_clock_near (mem_ball.1 hc'')
  exact h (φ u) (φ v) (hI huI).1 (hm huI hvI huv) (hI hvI).2
    (k1 _ ((hs u huI).trans_le (min_le_left _ _)))
    (k2 _ ((hs v hvI).trans_le (min_le_right _ _)))

theorem noReturn_part {c : Curve} {a d u t : ℝ} (hd : 0 ≤ d) (h : noReturn a d c)
    (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) : noReturn a d (c.part u t) := by
  have hmem : ∀ x ∈ I, u + (t - u) * x ∈ I := fun x hx =>
    ⟨add_nonneg hu (mul_nonneg (sub_nonneg.2 hut) hx.1), by
      have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hut)
      linarith⟩
  have hcont : ContinuousOn (fun x => c.run (u + (t - u) * x)) I :=
    (N11_3Fin.run_cont c).comp (by fun_prop) hmem
  refine (noReturn_ofFun hcont hd).2 fun x hx y hy hxy hh hl => ?_
  have hle : u + (t - u) * x ≤ u + (t - u) * y := by
    have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hut)
    linarith
  rcases hle.lt_or_eq with hlt | heq
  · exact h _ _ (hmem x hx).1 hlt (hmem y hy).2 hh hl
  · rw [heq] at hh
    exact not_low_high hd hh hl

/-! ### Models -/

/-- The curve `c`, run outward from the end `e`, in the turned coordinates of `e`. -/
def model (e : End) (c : Curve) : Curve := (e.outward c).map e.turn

/-- The clock of `c` which runs outward from `e`. -/
def flip (e : End) (x : ℝ) : ℝ := if e = .bottom then x else 1 - x

theorem flip_flip (e : End) (x : ℝ) : flip e (flip e x) = x := by
  cases e
  · rfl
  · change 1 - (1 - x) = x
    ring

theorem flip_maps (e : End) : MapsTo (flip e) I I := by
  cases e
  · exact fun x hx => hx
  · intro x hx
    change 1 - x ∈ I
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem flip_cont (e : End) : Continuous (flip e) := by
  cases e
  · exact continuous_id
  · change Continuous fun x : ℝ => 1 - x
    fun_prop

theorem flip_inj (e : End) : Function.Injective (flip e) :=
  Function.LeftInverse.injective (flip_flip e)

theorem run_flip_cont (e : End) (c : Curve) : ContinuousOn (fun x => c.run (flip e x)) I :=
  (N11_3Fin.run_cont c).comp (flip_cont e).continuousOn (flip_maps e)

theorem outward_eq (e : End) (c : Curve) :
    e.outward c = Curve.ofFun (fun x => c.run (flip e x)) := by
  cases e
  · exact (N42_1Fin.ofFun_run c).symm
  · change c.part 1 0 = _
    refine N5_2.ofFun_congr fun x _ => ?_
    change c.run (1 + (0 - 1) * x) = c.run (1 - x)
    congr 1
    ring

theorem model_eq (e : End) (c : Curve) :
    model e c = Curve.ofFun (fun x => e.turn (c.run (flip e x))) := by
  unfold model
  rw [outward_eq]
  exact N11_1FinFin.map_path (run_flip_cont e c) (turn_cont e).continuousOn

theorem continuous_model (e : End) : Continuous (model e) := by
  cases e
  · have h : model .bottom = id := by
      funext c
      exact N1_1.map_id c
    rw [h]
    exact continuous_id
  · exact (N17_2Chart.continuous_mapCurve (turn_cont .top)).comp N17_2Rev.continuous_rev

theorem isCompact_of_compactCurves {K : Set Curve} (hK : compactCurves K) : IsCompact K := by
  refine isCompact_iff_isSeqCompact.2 fun f hf => ?_
  obtain ⟨c, hc, u, hu, h⟩ := hK.2 f hf
  exact ⟨c, hc, u, hu, (CurveMeas.directedLimit_iff _ _).1 h⟩

/-- The models of the members of a compact family which satisfy closed conditions. -/
theorem isCompact_models {K : Set Curve} (hK : compactCurves K) (e : End) {ι : Type*}
    (g : ι → ℝ) (d h0 h1 : ℝ) :
    IsCompact (model e '' K ∩ ({m | ¬ high h0 m.start} ∩ {m | ¬ low h1 m.finish} ∩
      ⋂ i, {m | noReturn (g i) d m})) := by
  refine ((isCompact_of_compactCurves hK).image (continuous_model e)).inter_right ?_
  refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_iInter fun i => isClosed_noReturn _ _)
  · exact ((N14_1.isOpen_high h0).preimage N4_3Start.continuous_start).isClosed_compl
  · exact ((N14_1.isOpen_low h1).preimage N17_2Ends.continuous_finish).isClosed_compl

theorem simple_model {e : End} {c : Curve} (hc : c.Simple) :
    InjOn (fun x => e.turn (c.run (flip e x))) I := by
  intro x hx y hy h
  exact flip_inj e (hc (flip_maps e hx) (flip_maps e hy) (turn_inj e h))

/-- "No return" of a chord at the level `-e.sign * a` is "no return" of its model at `a`. -/
theorem noReturn_model {e : End} {c : Curve} {a d : ℝ} (hd : 0 ≤ d)
    (h : noReturn (-e.sign * a) d c) : noReturn a d (model e c) := by
  rw [model_eq]
  refine (noReturn_ofFun ((turn_cont e).comp_continuousOn (run_flip_cont e c)) hd).2
    fun x hx y hy hxy hh hl => ?_
  have hc : c = Curve.ofFun c.run := (N42_1Fin.ofFun_run c).symm
  rw [hc, noReturn_ofFun (N11_3Fin.run_cont c) hd] at h
  cases e
  · have ea : -End.sign .bottom * a = a := by
      change - (-1 : ℝ) * a = a
      ring
    rw [ea] at h
    exact h x hx y hy hxy hh hl
  · have ea : -End.sign .top * a = -a := by
      change - (1 : ℝ) * a = -a
      ring
    rw [ea] at h
    change high (a + d) (exchange (c.run (1 - x))) at hh
    change low (a - d) (exchange (c.run (1 - y))) at hl
    rw [N10_8Fin.high_exch] at hh
    rw [N10_8Fin.low_exch] at hl
    refine h (1 - y) (flip_maps .top hy) (1 - x) (flip_maps .top hx) (by linarith) ?_ ?_
    · rwa [show -a + d = -(a - d) by ring]
    · rwa [show -a - d = -(a + d) by ring]

/-! ### The model of an arc of a chord -/

/-- The model of the arc `[u, t]` of the chord `c` is the arc of the chord `e.outward c` between two
times, in turned coordinates, and outside these times this chord runs over the rest of `c`. -/
theorem model_part {e : End} {c : Curve} (hc : c.Simple) {u t : ℝ} (hu : 0 ≤ u) (hut : u < t)
    (ht : t ≤ 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      model e (c.part u t) = Curve.ofFun (fun x => e.turn ((e.outward c).run (a + (b - a) * x))) ∧
      (∀ x ∈ Icc 0 a, ∃ s ∈ I, (e.outward c).run x = c.run s ∧
        (e = .bottom → s ≤ u) ∧ (e = .top → t ≤ s)) ∧
      (∀ x ∈ Icc b 1, ∃ s ∈ I, (e.outward c).run x = c.run s ∧
        (e = .bottom → t ≤ s) ∧ (e = .top → s ≤ u)) := by
  have htu : 0 < t - u := sub_pos.2 hut
  have hmem : ∀ x ∈ I, u + (t - u) * x ∈ I := fun x hx =>
    ⟨add_nonneg hu (mul_nonneg htu.le hx.1), by
      have := mul_le_mul_of_nonneg_left hx.2 htu.le
      linarith⟩
  have hP : ContinuousOn (fun x => c.run (u + (t - u) * x)) I :=
    (N11_3Fin.run_cont c).comp (by fun_prop) hmem
  have hPi : InjOn (fun x => c.run (u + (t - u) * x)) I := fun x hx y hy h => by
    have := hc (hmem x hx) (hmem y hy) h
    exact mul_left_cancel₀ htu.ne' (add_left_cancel this)
  obtain ⟨θ, θm, θc, θI, θ0, θ1, -, θr⟩ := run_ofFun_inj hP hPi
  have hF := run_flip_cont e c
  have hFi : InjOn (fun x => c.run (flip e x)) I := fun x hx y hy h =>
    flip_inj e (hc (flip_maps e hx) (flip_maps e hy) h)
  obtain ⟨κ, κm, κc, κI, κ0, κ1, κs, κr⟩ := run_ofFun_inj hF hFi
  have hout : ∀ x ∈ I, (e.outward c).run x = c.run (flip e (κ x)) := fun x hx => by
    rw [outward_eq]
    exact κr x hx
  set α : ℝ := if e = .bottom then u else 1 - t with hα
  set β : ℝ := if e = .bottom then t else 1 - u with hβ
  have hαI : α ∈ I := by
    cases e
    · exact ⟨hu, hut.le.trans ht⟩
    · exact ⟨sub_nonneg.2 ht, by change 1 - t ≤ 1; linarith⟩
  have hβI : β ∈ I := by
    cases e
    · exact ⟨hu.trans hut.le, ht⟩
    · exact ⟨by change 0 ≤ 1 - u; linarith, by change 1 - u ≤ 1; linarith⟩
  have hαβ : α < β := by
    cases e
    · exact hut
    · change 1 - t < 1 - u
      linarith
  obtain ⟨a, haI, ha⟩ := κs hαI
  obtain ⟨b, hbI, hb⟩ := κs hβI
  have hab : a < b := by
    refine (κm.lt_iff_lt haI hbI).1 ?_
    rw [ha, hb]
    exact hαβ
  have hseg : ∀ x ∈ I, a + (b - a) * x ∈ I := fun x hx =>
    ⟨add_nonneg haI.1 (mul_nonneg (sub_nonneg.2 hab.le) hx.1), by
      have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hab.le)
      linarith [hbI.2]⟩
  set G : ℝ → Sph := fun y => e.turn (c.run (flip e (α + (β - α) * y))) with hG
  have hGmem : ∀ y ∈ I, α + (β - α) * y ∈ I := fun y hy =>
    ⟨add_nonneg hαI.1 (mul_nonneg (sub_nonneg.2 hαβ.le) hy.1), by
      have := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 hαβ.le)
      linarith [hβI.2]⟩
  have hGc : ContinuousOn G I :=
    (turn_cont e).comp_continuousOn (hF.comp (by fun_prop) hGmem)
  set χ : ℝ → ℝ := fun x => flip e (θ (flip e x)) with hχ
  set ρ : ℝ → ℝ := fun x => (κ (a + (b - a) * x) - α) / (β - α) with hρ
  have hχI : MapsTo χ I I := fun x hx => flip_maps e (θI (flip_maps e hx))
  have hχc : ContinuousOn χ I :=
    (flip_cont e).comp_continuousOn (θc.comp (flip_cont e).continuousOn (flip_maps e))
  have hχm : MonotoneOn χ I := by
    intro x hx y hy hxy
    change flip e (θ (flip e x)) ≤ flip e (θ (flip e y))
    cases e
    · exact θm.monotoneOn hx hy hxy
    · have := θm.monotoneOn (flip_maps .top hy) (flip_maps .top hx)
        (show (1 : ℝ) - y ≤ 1 - x by linarith)
      change 1 - θ (1 - x) ≤ 1 - θ (1 - y)
      change θ (1 - y) ≤ θ (1 - x) at this
      linarith
  have hχ0 : χ 0 = 0 := by
    change flip e (θ (flip e 0)) = 0
    cases e
    · exact θ0
    · change 1 - θ (1 - 0) = 0
      rw [sub_zero, θ1, sub_self]
  have hχ1 : χ 1 = 1 := by
    change flip e (θ (flip e 1)) = 1
    cases e
    · exact θ1
    · change 1 - θ (1 - 1) = 1
      rw [sub_self, θ0, sub_zero]
  have hρm : MonotoneOn ρ I := by
    intro x hx y hy hxy
    refine div_le_div_of_nonneg_right (sub_le_sub_right (κm.monotoneOn (hseg x hx) (hseg y hy) ?_) α)
      (sub_nonneg.2 hαβ.le)
    have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hab.le)
    linarith
  have hρ0 : ρ 0 = 0 := by
    change (κ (a + (b - a) * 0) - α) / (β - α) = 0
    rw [mul_zero, add_zero, ha, sub_self, zero_div]
  have hρ1 : ρ 1 = 1 := by
    change (κ (a + (b - a) * 1) - α) / (β - α) = 1
    rw [mul_one, add_sub_cancel, hb]
    exact div_self (sub_pos.2 hαβ).ne'
  have hρI : MapsTo ρ I I := fun x hx =>
    ⟨hρ0.symm.le.trans (hρm N11_3Fin.I0 hx hx.1), (hρm hx N11_3Fin.I1 hx.2).trans hρ1.le⟩
  have hρc : ContinuousOn ρ I :=
    ((κc.comp (by fun_prop) hseg).sub continuousOn_const).div_const _
  have e1 : model e (c.part u t) = Curve.ofFun (G ∘ χ) := by
    rw [model_eq]
    refine N5_2.ofFun_congr fun x hx => ?_
    have h1 : (c.part u t).run (flip e x) = c.run (u + (t - u) * θ (flip e x)) :=
      θr _ (flip_maps e hx)
    change e.turn ((c.part u t).run (flip e x)) =
      e.turn (c.run (flip e (α + (β - α) * flip e (θ (flip e x)))))
    rw [h1]
    congr 2
    cases e
    · rfl
    · change u + (t - u) * θ (1 - x) = 1 - ((1 - t) + ((1 - u) - (1 - t)) * (1 - θ (1 - x)))
      ring
  have e2 : Curve.ofFun (fun x => e.turn ((e.outward c).run (a + (b - a) * x)))
      = Curve.ofFun (G ∘ ρ) := by
    refine N5_2.ofFun_congr fun x hx => ?_
    change e.turn ((e.outward c).run (a + (b - a) * x)) =
      e.turn (c.run (flip e (α + (β - α) * ρ x)))
    rw [hout _ (hseg x hx)]
    have h2 : α + (β - α) * ρ x = κ (a + (b - a) * x) := by
      change α + (β - α) * ((κ (a + (b - a) * x) - α) / (β - α)) = _
      rw [mul_div_cancel₀ _ (sub_pos.2 hαβ).ne']
      ring
    rw [h2]
  have e3 : Curve.ofFun (G ∘ χ) = Curve.ofFun G :=
    N5_2.ofFun_comp hGc hχI hχc hχm hχ0 hχ1
  have e4 : Curve.ofFun (G ∘ ρ) = Curve.ofFun G :=
    N5_2.ofFun_comp hGc hρI hρc hρm hρ0 hρ1
  refine ⟨a, b, haI.1, hab, hbI.2, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e1, e3, e2, e4]
  · have hxI : x ∈ I := ⟨hx.1, hx.2.trans haI.2⟩
    refine ⟨flip e (κ x), flip_maps e (κI hxI), hout x hxI, ?_⟩
    have hle : κ x ≤ α := ha ▸ κm.monotoneOn hxI haI hx.2
    cases e
    · exact ⟨fun _ => hle, fun h => (End.noConfusion h)⟩
    · refine ⟨fun h => (End.noConfusion h), fun _ => ?_⟩
      change κ x ≤ 1 - t at hle
      change t ≤ 1 - κ x
      linarith
  · have hxI : x ∈ I := ⟨hbI.1.trans hx.1, hx.2⟩
    refine ⟨flip e (κ x), flip_maps e (κI hxI), hout x hxI, ?_⟩
    have hle : β ≤ κ x := hb ▸ κm.monotoneOn hbI hxI hx.1
    cases e
    · exact ⟨fun _ => hle, fun h => (End.noConfusion h)⟩
    · refine ⟨fun h => (End.noConfusion h), fun _ => ?_⟩
      change 1 - u ≤ κ x at hle
      change 1 - κ x ≤ u
      linarith

/-- An arc of a simple chord which is close to `μ` can be put on the clock of `μ`. -/
theorem clock_member {e : End} {d μ : Curve} (hd : d.Simple) {a b η : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1)
    (h : dist (Curve.ofFun (fun x => e.turn (d.run (a + (b - a) * x)))) μ < η) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ ContinuousOn φ I ∧ φ 0 = a ∧ φ 1 = b ∧
      ∀ y ∈ I, sdist (e.turn (d.run (φ y))) (μ.run y) < η := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hseg : ∀ x ∈ I, a + (b - a) * x ∈ I := fun x hx =>
    ⟨add_nonneg ha (mul_nonneg hba.le hx.1), by
      have := mul_le_mul_of_nonneg_left hx.2 hba.le
      linarith⟩
  have hGc : ContinuousOn (fun x => e.turn (d.run (a + (b - a) * x))) I :=
    (turn_cont e).comp_continuousOn ((N11_3Fin.run_cont d).comp (by fun_prop) hseg)
  have hGi : InjOn (fun x => e.turn (d.run (a + (b - a) * x))) I := fun x hx y hy h => by
    have := hd (hseg x hx) (hseg y hy) (turn_inj e h)
    exact mul_left_cancel₀ hba.ne' (add_left_cancel this)
  obtain ⟨θ, θm, θc, θI, θ0, θ1, -, θr⟩ := run_ofFun_inj hGc hGi
  obtain ⟨ψ, ψm, ψc, ψI, ψ0, ψ1, ψs, -⟩ := N11_4S.exists_clock_near h
  refine ⟨fun y => a + (b - a) * θ (ψ y), ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  · intro x hx y hy hxy
    have := θm (ψI hx) (ψI hy) (ψm hx hy hxy)
    have := mul_lt_mul_of_pos_left this hba
    change a + (b - a) * θ (ψ x) < a + (b - a) * θ (ψ y)
    linarith
  · exact continuousOn_const.add (continuousOn_const.mul (θc.comp ψc ψI))
  · change a + (b - a) * θ (ψ 0) = a
    rw [ψ0, θ0, mul_zero, add_zero]
  · change a + (b - a) * θ (ψ 1) = b
    rw [ψ1, θ1, mul_one, add_sub_cancel]
  · have := ψs y hy
    rwa [θr _ (ψI hy)] at this

/-! ### Points of an arc off the real line -/

theorem exists_inner {c : Curve} (hc : c.Simple) (hcl : c.trace ⊆ closure half) {s : Side}
    (hopp : Disjoint c.trace s.opp.physicalRay) (hni : noRealInterval c s) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ 1) (hfin : ∀ x ∈ Icc p q, c.run x ≠ pt 0 ∧ c.run x ≠ pole) :
    ∃ x ∈ Icc p q, c.run x ∈ half := by
  by_contra hno
  push Not at hno
  have hsub : Icc p q ⊆ I := Icc_subset_Icc hp hq
  set r : ℝ → ℝ := fun x => (value (c.run x)).re with hr
  have hreal : ∀ x ∈ Icc p q, c.run x = realPt (r x) := by
    intro x hx
    have hmem : c.run x ∈ closure half := hcl ⟨x, hsub hx, rfl⟩
    have h1 := (hfin x hx).2
    obtain ⟨z, hz⟩ : ∃ z : ℂ, c.run x = pt z := by
      cases hcr : c.run x using OnePoint.rec with
      | infty => exact absurd hcr h1
      | coe z => exact ⟨z, rfl⟩
    have him : 0 ≤ z.im := N1_1.mem_closure_half (hz ▸ hmem)
    have him0 : z.im = 0 := by
      refine le_antisymm (not_lt.1 fun h => hno x hx ?_) him
      rw [hz]
      exact N17_2Chart.mem_half.2 h
    have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him0])
    have er : r x = z.re := by
      change (value (c.run x)).re = z.re
      rw [hz]
      rfl
    rw [er, hz]
    exact congrArg pt ez
  have hrc : ContinuousOn r (Icc p q) := by
    intro x hx
    have h1 : ContinuousWithinAt c.run (Icc p q) x := ((N11_3Fin.run_cont c).mono hsub) x hx
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((N4_5.continuousAt_value (hfin x hx).2).comp_continuousWithinAt h1)
  have hr0 : ∀ x ∈ Icc p q, r x ≠ 0 := by
    intro x hx h
    refine (hfin x hx).1 ?_
    rw [hreal x hx, h]
    change pt ((0 : ℝ) : ℂ) = pt 0
    rw [Complex.ofReal_zero]
  have hpm : p ∈ Icc p q := left_mem_Icc.2 hpq.le
  have hqm : q ∈ Icc p q := right_mem_Icc.2 hpq.le
  have hne : r p ≠ r q := by
    intro h
    refine hpq.ne (hc (hsub hpm) (hsub hqm) ?_)
    rw [hreal p hpm, hreal q hqm, h]
  have himg : uIcc (r p) (r q) ⊆ r '' Icc p q := by
    have := intermediate_value_uIcc (a := p) (b := q) (f := r) (by rwa [uIcc_of_le hpq.le])
    rwa [uIcc_of_le hpq.le] at this
  have h0 : (0 : ℝ) ∉ uIcc (r p) (r q) := by
    intro h
    obtain ⟨x, hx, hx0⟩ := himg h
    exact hr0 x hx hx0
  have htr : ∀ y ∈ uIcc (r p) (r q), realPt y ∈ c.trace := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := himg hy
    exact ⟨x, hsub hx, hreal x hx⟩
  have hside : ∀ y ∈ uIcc (r p) (r q), y ∈ s.ray := by
    intro y hy
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
    by_contra hn
    refine Set.disjoint_left.1 hopp (htr y hy) ⟨y, ?_, rfl⟩
    change 0 < s.opp.sign * y
    have hn' : ¬ 0 < s.sign * y := hn
    cases s
    · change 0 < (1 : ℝ) * y
      change ¬ 0 < (-1 : ℝ) * y at hn'
      rcases lt_or_gt_of_ne hy0 with h | h
      · exact absurd (by linarith : 0 < (-1 : ℝ) * y) hn'
      · linarith
    · change 0 < (-1 : ℝ) * y
      change ¬ 0 < (1 : ℝ) * y at hn'
      rcases lt_or_gt_of_ne hy0 with h | h
      · linarith
      · exact absurd (by linarith : 0 < (1 : ℝ) * y) hn'
  have hint : Ioo (min (r p) (r q)) (max (r p) (r q)) ⊆ interior (c.realTrace ∩ s.ray) := by
    refine interior_maximal (fun y hy => ?_) isOpen_Ioo
    have hy' : y ∈ uIcc (r p) (r q) := Ioo_subset_Icc_self hy
    exact ⟨htr y hy', hside y hy'⟩
  have hnon : (Ioo (min (r p) (r q)) (max (r p) (r q))).Nonempty :=
    nonempty_Ioo.2 (min_lt_max.2 hne)
  have hnil : interior (c.realTrace ∩ s.ray) = ∅ := hni
  rw [hnil] at hint
  exact hnon.ne_empty (subset_empty_iff.1 hint)

end IGBlueprint.Lib.N11_4Ar
