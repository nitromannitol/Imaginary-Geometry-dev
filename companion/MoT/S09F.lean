import MoT.S09FD
import MoT.S09FE
import MoT.S09D2F
import MoT.S09D2K
import MoT.S09C

/-!
# Pieces 9f1 and 9f: the lists of the components of the slit plane, `w < k/2` (`paper/parts/12-inward.tex` lines 139 to 162)

* `gap_reads` (part C) is piece 9f1.
* `circle_lists` is piece 9f.

Proof of 9f. The coupling of 9c times an independent ray `a`. The ray is read in the scale `e^{D_b}`, which is independent of it, so the pair `(h¹, a)` has
still the right law (`mp_view`), and there the slit plane with the field `h¹ - b` is the slit plane of `a` with the coupled field (`slit_view`).
For almost every sample the lists agree for all large `b` along a subsequence (`lists_agree`), so the total variation tends to zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S09F

open Anc Anc6 Anc7 Anc8 Sk09 S09D2

variable {γ w : ℝ}

theorem ray_cts (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, Cts a := by
  have h := Lib.N24_5.planeLaw_rayLaw (p := ⟨γ ^ 2, w - 2, 0⟩) ⟨(consts hγ).1, by show -2 < w - 2; linarith⟩
  rw [show (⟨γ ^ 2, w - 2, 0⟩ : Seed).rayLaw = wpLaw (γ ^ 2) (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at h
  have hl := S08C.ae_ln (p := ⟨γ ^ 2, w - 2, 0⟩) ⟨(consts hγ).1, by show -2 < w - 2; linarith⟩ (consts hγ).2
  rw [show (⟨γ ^ 2, w - 2, 0⟩ : Seed).rayLaw = wpLaw (γ ^ 2) (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hl
  filter_upwards [h.2.1, hl] with a h1 h2
  refine ⟨⟨?_, ?_⟩, h1.2.1⟩
  · exact continuous_iff_continuousAt.2 fun t => ((h1.1 (t + 1)).2.1).continuousAt (Iic_mem_nhds (lt_add_one t))
  · rw [show a.η = fun t => Complex.exp (a.tipLog t) from funext fun t => (h2.fine.exp t).symm]
    exact Complex.continuous_exp.comp h2.fine.cont

/-- A map which keeps the law `ν` for each value of a parameter, with a random parameter independent of `ν`. -/
theorem skew {α α' β : Type*} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β] {P : Measure α} [SFinite P] {μ : Measure α'} {ν : Measure β}
    [SFinite ν] {H : α → α'} (hH : MeasurePreserving H P μ) {T : α → ℝ} (hT : Measurable T) {v : ℝ → β → β} (hv : Measurable fun q : ℝ × β => v q.1 q.2)
    (h : ∀ t, ν.map (v t) = ν) : MeasurePreserving (fun q : α × β => (H q.1, v (T q.1) q.2)) (P.prod ν) (μ.prod ν) := by
  have hm : Measurable (Function.uncurry fun (x : α) (a : β) => v (T x) a) := by
    have h1 : Measurable fun q : α × β => (T q.1, q.2) := (hT.comp measurable_fst).prodMk measurable_snd
    exact hv.comp h1
  exact hH.skew_product hm (ae_of_all _ fun x => h (T x))

theorem vw_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (T : ℝ) : (wpLaw (γ ^ 2) (w - 2) 0).map (vw T) = wpLaw (γ ^ 2) (w - 2) 0 := by
  rw [Measure.map_congr ((ray_cts hγ hw).mono fun a ha => vw_eq ha T)]
  exact Lib.N73_1Fin.wp_view (μ := 0) (consts hγ).1 (show -2 < w - 2 by linarith) T

/-- **The ray read in a random scale which is independent of it.** -/
theorem mp_view (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → PlaneField}
    {μ : Measure PlaneField} (hH : MeasurePreserving H P μ) {T : Ω → ℝ} (hT : Measurable T) :
    MeasurePreserving (fun q : Ω × PlaneRay => (H q.1, vw (T q.1) q.2)) (P.prod (wpLaw (γ ^ 2) (w - 2) 0)) (μ.prod (wpLaw (γ ^ 2) (w - 2) 0)) := by
  have := prob_ray hγ hw
  exact skew (v := vw) hH hT measurable_vw (vw_law hγ hw)

/-- `tendsto_tv` along a sequence. -/
theorem tendsto_tv_nat {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {X : ℕ → Ω → Lst n} {Y : Ω → Lst n}
    (hX : ∀ k, AEMeasurable (X k) P) (hY : AEMeasurable Y P) (h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, X k ω = Y ω) :
    Tendsto (fun k => tvDist (P.map (X k)) (P.map Y)) atTop (𝓝 0) := by
  have h1 := (tendsto_tv (X := fun b : ℝ => X ⌊b⌋₊) (Y := fun _ => Y) (fun b => hX _) (fun _ => hY)
    (h.mono fun ω hω => tendsto_nat_floor_atTop.eventually hω)).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Nat.floor_natCast] using h1

/-- **9f, the limit with the unit circle pin**. As `b → ∞` the joint lists of the slit plane for `h¹ - b` converge in total
variation to those of the slit plane cut from the cone; and the components of the cut cone are a good family. -/
theorem circle_lists {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∀ (n : ℕ) (ε : Fin n → ℝ), (∀ i, 0 < ε i) →
      Tendsto (fun b : ℝ => tvDist ((circleRay γ w).map fun p i => slitBig γ (ε i) p.2 (shift p.1 (-b)))
        ((coneRay γ w).map fun p i => slitBig γ (ε i) p.2 p.1)) atTop (𝓝 0)) ∧
    ∀ᵐ p ∂coneRay γ w, GoodBeads γ SlitGap.before (gapField γ p.1 (a := p.2)) := by
  have iray := prob_ray hγ hw
  have icirc := prob_model (Q γ - w / (2 * γ))
  set ν := wpLaw (γ ^ 2) (w - 2) 0 with hν
  have hbd := S08K.bounded_domains (consts hγ).1 (consts hγ).2 hw hw'
  have hfin : ∀ᵐ h ∂coneField γ w, ∀ r : ℝ, planeArea γ h (Metric.ball 0 r) < ⊤ := (good_cone hγ hw).mono fun _ h => h.2.1
  -- what holds almost surely for the cone with the ray
  have cone : ∀ᵐ p ∂coneRay γ w, Fit γ p.2 p.1 ∧ (∀ t : ℝ, Bornology.IsBounded (rayChart p.2 t '' D)) ∧
      ∀ r : ℝ, planeArea γ p.1 (Metric.ball 0 r) < ⊤ := by
    filter_upwards [fit_cone hγ hw hw', Measure.quasiMeasurePreserving_snd.ae hbd, Measure.quasiMeasurePreserving_fst.ae hfin] with p h1 h2 h3
      using ⟨h1, h2, h3⟩
  refine ⟨fun n ε hε => ?_, cone.mono fun p h => good_beads hγ h.1 h.2.1 h.2.2⟩
  obtain ⟨Ω, _, P, hs, h1, D, C⟩ := S09C.unit_circle_pin hγ hw
  have iP := C.prob
  obtain ⟨R1, R0⟩ := gap_reads hγ hw hw'
  have R1 := R1 (inward_circle hγ hw)
  -- the readings of the two experiments
  let G : ℝ → PlaneField × PlaneRay → Lst n := fun b p i => slitBig γ (ε i) p.2 (shift p.1 (-b))
  let G0 : PlaneField × PlaneRay → Lst n := fun p i => slitBig γ (ε i) p.2 p.1
  have mG : ∀ b, AEMeasurable (G b) (circleRay γ w) := fun b => aemeasurable_pi_iff.2 fun i => by
    obtain ⟨F, hF, hr⟩ := R1.read (ε i) (hε i)
    exact ⟨fun p => F (p.2, shift p.1 (-b)), hF.comp (measurable_snd.prodMk ((S04L4.measurable_shift _).comp measurable_fst)), hr.mono fun p hp => hp _⟩
  have mG0 : AEMeasurable G0 (coneRay γ w) := aemeasurable_pi_iff.2 fun i => by
    obtain ⟨F, hF, hr⟩ := R0.read (ε i) (hε i)
    refine ⟨fun p => F (p.2, p.1), hF.comp measurable_swap, hr.mono fun p hp => ?_⟩
    have := hp 0
    rwa [shift_zero] at this
  -- the cone on the space of the coupling
  have pcone : MeasurePreserving (C.cone.1.mk hs) P (coneField γ w) :=
    ⟨C.cone.1.measurable_mk, (Measure.map_congr C.cone.1.ae_eq_mk).symm.trans C.cone.2⟩
  have M0 : MeasurePreserving (fun q : Ω × PlaneRay => (C.cone.1.mk hs q.1, q.2)) (P.prod ν) (coneRay γ w) := pcone.prod (MeasurePreserving.id ν)
  have up : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ q ∂P.prod ν, p q.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  have down : ∀ {p : PlaneRay → Prop}, (∀ᵐ a ∂ν, p a) → ∀ᵐ q ∂P.prod ν, p q.2 := fun h => Measure.quasiMeasurePreserving_snd.ae h
  let Y : Ω × PlaneRay → Lst n := fun q i => slitBig γ (ε i) q.2 (hs q.1)
  have eY : Y =ᵐ[P.prod ν] fun q => G0 (C.cone.1.mk hs q.1, q.2) := (up C.cone.1.ae_eq_mk).mono fun q hq => by
    funext i; show slitBig γ (ε i) q.2 (hs q.1) = slitBig γ (ε i) q.2 (C.cone.1.mk hs q.1); rw [← hq]
  have mY : AEMeasurable Y (P.prod ν) := (mG0.comp_quasiMeasurePreserving M0.quasiMeasurePreserving).congr eY.symm
  have lY : (P.prod ν).map Y = (coneRay γ w).map G0 := by
    rw [Measure.map_congr eY, ← M0.map_eq]
    exact (AEMeasurable.map_map_of_aemeasurable (by rw [M0.map_eq]; exact mG0) M0.measurable.aemeasurable).symm
  -- subsequences
  show Tendsto (fun b : ℝ => tvDist ((circleRay γ w).map (G b)) ((coneRay γ w).map G0)) atTop (𝓝 0)
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨κ, hκ, hpos, hsm⟩ := exists_sub C hu
  refine ⟨κ, ?_⟩
  have hv : Tendsto (fun k => u (κ k)) atTop atTop := hu.comp hκ.tendsto_atTop
  let X : ℕ → Ω × PlaneRay → Lst n := fun k q i => slitBig γ (ε i) q.2 (far1 γ h1 D (u (κ k)) q.1)
  have key : ∀ k, AEMeasurable (X k) (P.prod ν) ∧ (P.prod ν).map (X k) = (circleRay γ w).map (G (u (κ k))) := fun k => by
    have c1 := C.circle _ (hpos k)
    have c2 := C.time _ (hpos k)
    have pc : MeasurePreserving (c1.1.mk (h1 (u (κ k)))) P (modelC (Q γ - w / (2 * γ))) := ⟨c1.1.measurable_mk, (Measure.map_congr c1.1.ae_eq_mk).symm.trans c1.2⟩
    have M := mp_view hγ hw pc c2.measurable_mk
    have eX : X k =ᵐ[P.prod ν] fun q => G (u (κ k)) (c1.1.mk (h1 (u (κ k))) q.1, vw (c2.mk (D (u (κ k))) q.1) q.2) := by
      filter_upwards [up c1.1.ae_eq_mk, up c2.ae_eq_mk, down (ray_cts hγ hw)] with q h2 h3 h4
      funext i
      show slitBig γ (ε i) q.2 (rescale γ (Real.exp (D (u (κ k)) q.1)) (-u (κ k)) (h1 (u (κ k)) q.1)) =
        slitBig γ (ε i) (vw (c2.mk (D (u (κ k))) q.1) q.2) (shift (c1.1.mk (h1 (u (κ k))) q.1) (-u (κ k)))
      rw [← h2, ← h3, vw_eq h4, slit_view]
    refine ⟨((mG _).comp_quasiMeasurePreserving M.quasiMeasurePreserving).congr eX.symm, ?_⟩
    rw [Measure.map_congr eX]
    have h5 : AEMeasurable (G (u (κ k))) ((P.prod ν).map fun q => (c1.1.mk (h1 (u (κ k))) q.1, vw (c2.mk (D (u (κ k))) q.1) q.2)) := by rw [M.map_eq]; exact mG _
    exact (AEMeasurable.map_map_of_aemeasurable h5 M.measurable.aemeasurable).symm.trans (by rw [M.map_eq]; rfl)
  have lim := tendsto_tv_nat (P := P.prod ν) (X := X) (Y := Y) (fun k => (key k).1) mY (by
    filter_upwards [M0.quasiMeasurePreserving.ae cone, up C.cone.1.ae_eq_mk, up (near_ae hγ hw C hv hpos hsm)] with q h2 h3 h4
    rw [← h3] at h2
    have h5 := eventually_all.2 fun i => lists_agree hγ h2.1.ray h2.2.1 h4.2 h2.2.2 (hε i)
    exact h5.mono fun k hk => funext hk)
  simpa only [(key _).2, lY] using lim

end MoT.S09F
