import IGBlueprint.Lib.N6_1Theta
import IGBlueprint.Lib.N6_1Stop
import IGBlueprint.Lib.N6_1Agree
import InteractingSLE.Spec.Sec2.Assembly3Cont

/-!
# Node 6.1: the local path of `v` up to the stop, and the input processes

* `vpath_beyond`: along a sample of `w`, the driver with the geometric images of `v` and the
  Brownian path `b + ∫ (D_w − D_v)/√q` is a local path of `v` beyond a time `T` before the entry
  and the lifetime;
* `path_in`, `goodWord_in`: the same path stopped at `T` is a local path up to `T`, and the word
  seen from the driver at `T` is good;
* `Win`, `VLin`, `VRin`: these stopped processes on the event `G` (`0` off `G`): continuous for
  every sample and adapted.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow

/-! ### The local path of `v` along one sample -/

section Path

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ} {a : Stage} {b : ℝ≥0 → ℝ}

/-- **The local path of `v` beyond `T`.** -/
theorem vpath_beyond (hq : 0 < q) (h : L.comparison w v δ) (hg : a.generated)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hη : Continuous a.η)
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    {T : ℝ≥0} (hTl : (T : ℝ≥0∞) < a.life) (hTU : ∀ s ≤ T, pt (a.η s) ∉ L.union) :
    ∃ σ : ℝ≥0∞, (T : ℝ≥0∞) < σ ∧ σ ≤ a.life ∧
      (∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ L.union) ∧
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
        (btil q w v a.realDriver b) σ := by
  obtain ⟨σe, hTσe, hσU⟩ := exists_entry hη hTU
  set σ := min a.life σe
  have hσl : σ ≤ a.life := min_le_left _ _
  have hTσ : (T : ℝ≥0∞) < σ := lt_min hTl hTσe
  have hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ L.union := fun s hs =>
    hσU s (hs.trans_le (min_le_right _ _))
  have hσ0 : 0 < σ := lt_of_le_of_lt bot_le hTσ
  have hgeo := geom_path (hpw.isSLEPathUpTo hσl) hW hσ0
  exact ⟨σ, hTσ, hσl, hU, vpath hq h hg hW hW0 hσl hU hgeo
    (fun s hs => hsR s (hs.trans_le hσl)) (fun s hs => hsL s (hs.trans_le hσl))⟩

/-- **The local path of `v` stopped at `T`.** -/
theorem path_in {σ : ℝ≥0∞} {T : ℝ≥0} (hTσ : (T : ℝ≥0∞) < σ)
    (hv : IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
      (btil q w v a.realDriver b) σ) {b' : ℝ≥0 → ℝ}
    (hb' : ∀ t : ℝ≥0, t < T → b' t = btil q w v a.realDriver b t) :
    IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR (fun t => a.W (min t T))
      (fun i t => imgL v a.realDriver i (min t T)) (fun j t => imgR v a.realDriver j (min t T))
      b' T := by
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → t < T := fun t ht => by exact_mod_cast ht
  refine Assembly2.isSLEPathUpTo_congr (hv.mono hTσ.le) (by rw [min_eq_left zero_le])
    (fun i => by rw [min_eq_left zero_le]) (fun j => by rw [min_eq_left zero_le])
    (fun t ht => by rw [min_eq_left (hlt t ht).le])
    (fun t ht i => by simp only [min_eq_left (hlt t ht).le])
    (fun t ht j => by simp only [min_eq_left (hlt t ht).le]) (fun t ht => hb' t (hlt t ht))

/-- **The word seen from the driver at `T` is good.** -/
theorem goodWord_in (h : L.comparison w v δ) (hW : Continuous a.W) {σ : ℝ≥0∞} {T : ℝ≥0}
    (hT0 : 0 < T) (hTσ : (T : ℝ≥0∞) < σ)
    (hv : IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
      (btil q w v a.realDriver b) σ) {r : ℝ} (hr : LocalExt.IsSeedRadius v.xL v.xR r)
    (hWT : |a.W T| ≤ r / 4) :
    Assembly2.GoodWord v.ρL v.ρR
      ((fun i => imgL v a.realDriver i T - a.W T), (fun j => imgR v a.realDriver j T - a.W T)) :=
  goodWord_of_path hv h.2.2.2.2.1.1 h.2.2.2.2.1.2 hr hTσ hWT fun i j =>
    imgL_lt_imgR (continuous_realDriver hW) h.2.2.2.2.1.1 hT0 i j

end Path

/-! ### The input processes -/

section Input

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {X : Ω → Drive}
  {v : Word} {Tn : Ω → ℝ≥0} {G : Set Ω}

open Classical in
/-- The driver stopped at `T` on `G`. -/
def Win (X : Ω → Drive) (Tn : Ω → ℝ≥0) (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then (X ω).W (min t (Tn ω)) else 0

open Classical in
/-- The left geometric images of `v` stopped at `T` on `G`. -/
def VLin (v : Word) (X : Ω → Drive) (Tn : Ω → ℝ≥0) (G : Set Ω) (i : Fin v.left.length)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then imgL v (X ω).realDriver i (min t (Tn ω)) else 0

open Classical in
/-- The right geometric images of `v` stopped at `T` on `G`. -/
def VRin (v : Word) (X : Ω → Drive) (Tn : Ω → ℝ≥0) (G : Set Ω) (j : Fin v.right.length)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then imgR v (X ω).realDriver j (min t (Tn ω)) else 0

theorem continuous_Win (hXc : ∀ ω, Continuous (X ω).W) (ω : Ω) :
    Continuous (Win X Tn G · ω) := by
  unfold Win
  by_cases hω : ω ∈ G
  · simp only [hω, ↓reduceIte]; exact (hXc ω).comp (continuous_id.min continuous_const)
  · simp only [hω, ↓reduceIte]; exact continuous_const

theorem continuous_VLin (hXc : ∀ ω, Continuous (X ω).W) (i : Fin v.left.length) (ω : Ω) :
    Continuous (VLin v X Tn G i · ω) := by
  unfold VLin
  by_cases hω : ω ∈ G
  · simp only [hω, ↓reduceIte]
    have hg := continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
    exact (continuous_limg_nn hg _).comp (continuous_id.min continuous_const)
  · simp only [hω, ↓reduceIte]; exact continuous_const

theorem continuous_VRin (hXc : ∀ ω, Continuous (X ω).W) (j : Fin v.right.length) (ω : Ω) :
    Continuous (VRin v X Tn G j · ω) := by
  unfold VRin
  by_cases hω : ω ∈ G
  · simp only [hω, ↓reduceIte]
    have hg := continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
    exact (continuous_rightImg_nn hg _).comp (continuous_id.min continuous_const)
  · simp only [hω, ↓reduceIte]; exact continuous_const

/-- A process agreeing before the lifetime with an adapted one is adapted before the lifetime. -/
theorem adaptedBefore_of_eq {ζ : Ω → ℝ≥0∞} {Y Y' : ℝ≥0 → Ω → ℝ}
    (hζ : ∀ t, MeasurableSet[𝓗 t] {ω | (t : ℝ≥0∞) < ζ ω}) (hY' : ∀ t, Measurable[𝓗 t] (Y' t))
    (h : ∀ (t : ℝ≥0) ω, (t : ℝ≥0∞) < ζ ω → Y t ω = Y' t ω) : AdaptedBefore 𝓗 ζ Y := by
  intro t A hA
  have e : {ω | (t : ℝ≥0∞) < ζ ω ∧ Y t ω ∈ A} = {ω | (t : ℝ≥0∞) < ζ ω} ∩ Y' t ⁻¹' A := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h t ω h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h t ω h1).symm ▸ h2⟩
  rw [e]
  exact (hζ t).inter (hY' t hA)

variable (hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t))
  (hXc : ∀ ω, Continuous (X ω).W)
include hXa hXc

theorem adaptedBefore_imgR (j : Fin v.right.length) :
    AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => imgR v (X ω).realDriver j t) := by
  set W : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).W t
  set ζ : Ω → ℝ≥0∞ := fun ω => (X ω).life
  have hζ : ∀ t, MeasurableSet[𝓗 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => by
    simpa using hXa t univ MeasurableSet.univ
  refine adaptedBefore_of_eq hζ (Y' := fun t ω =>
    rightImg (Bessel.realPath (N2_5.frzP W ζ t) ω) (v.xR j) t) (fun t => ?_) fun t ω ht => ?_
  · exact MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓗 t) (𝓗.le t))
      (W := N2_5.frzP W ζ t) (measurable_frzP hXa t) (continuous_frzP hXc t) (v.xR j) t
  · have hYc := continuous_frzP (W := W) (ζ := ζ) hXc t ω
    refine Supp8.GB6.rightImg_congr (hYc.comp continuous_real_toNNReal) t.coe_nonneg
      fun r hr => ?_
    have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    show (X ω).W r.toNNReal = N2_5.frzP W ζ t r.toNNReal ω
    simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζ ω from ht, ↓reduceIte, min_eq_left h1, W]

theorem adaptedBefore_imgL (i : Fin v.left.length) :
    AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => imgL v (X ω).realDriver i t) := by
  set W : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).W t
  set ζ : Ω → ℝ≥0∞ := fun ω => (X ω).life
  have hζ : ∀ t, MeasurableSet[𝓗 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => by
    simpa using hXa t univ MeasurableSet.univ
  have hWa' : AdaptedBefore 𝓗 ζ (fun t ω => -W t ω) := fun t A hA => by
    have := hXa t (Neg.neg ⁻¹' A) (measurable_neg hA)
    simpa using this
  refine adaptedBefore_of_eq hζ (Y' := fun t ω =>
    -rightImg (Bessel.realPath (N2_5.frzP (fun t ω => -W t ω) ζ t) ω) (-v.xL i) t)
    (fun t => ?_) fun t ω ht => ?_
  · exact (MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓗 t) (𝓗.le t))
      (W := N2_5.frzP (fun t ω => -W t ω) ζ t) (measurable_frzP hWa' t)
      (continuous_frzP (fun ω => (hXc ω).neg) t) (-v.xL i) t).neg
  · have hYc := continuous_frzP (W := fun t ω => -W t ω) (ζ := ζ) (fun ω => (hXc ω).neg) t ω
    show -rightImg _ _ _ = -rightImg _ _ _
    congr 1
    refine Supp8.GB6.rightImg_congr (hYc.comp continuous_real_toNNReal) t.coe_nonneg
      fun r hr => ?_
    have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    show -(X ω).W r.toNNReal = N2_5.frzP (fun t ω => -W t ω) ζ t r.toNNReal ω
    simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζ ω from ht, ↓reduceIte, min_eq_left h1, W]

variable (hT : IsStoppingTime 𝓗 fun ω => (Tn ω : WithTop ℝ≥0)) (hG : MeasurableSet[𝓗 0] G)
  (hGT : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life)
include hT hG hGT

open Classical in
/-- A process stopped at `T` on `G` is adapted. -/
theorem measurable_stopIn {Y : ℝ≥0 → Ω → ℝ}
    (hY : AdaptedBefore 𝓗 (fun ω => (X ω).life) Y) (hYc : ∀ ω, Continuous (Y · ω)) (t : ℝ≥0) :
    Measurable[𝓗 t] fun ω => if ω ∈ G then Y (min t (Tn ω)) ω else 0 := by
  classical
  have hm := Assembly3.measurable_stopK hY (fun ω => (hYc ω).continuousOn) hT t
  have e : (fun ω => if ω ∈ G then Y (min t (Tn ω)) ω else 0) =
      fun ω => if ω ∈ G then Assembly3.stopK (fun ω => (X ω).life) Tn Y t ω else 0 := by
    funext ω
    by_cases hω : ω ∈ G
    · simp only [hω, ↓reduceIte, Assembly3.stopK]
      exact (Girsanov.killed_of_lt (ζ := fun ω => (X ω).life) (X := Y) (ω := ω)
        (lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) (hGT ω hω))).symm
    · simp only [hω, ↓reduceIte]
  rw [e]
  exact Measurable.ite (𝓗.mono zero_le _ hG) hm measurable_const

theorem measurable_Win (t : ℝ≥0) : Measurable[𝓗 t] (Win X Tn G t) := by
  have := measurable_stopIn hXa hXc hT hG hGT hXa hXc t
  unfold Win
  convert this

theorem measurable_VLin (i : Fin v.left.length) (t : ℝ≥0) :
    Measurable[𝓗 t] (VLin v X Tn G i t) := by
  have hg : ∀ ω, Continuous fun t : ℝ≥0 => imgL v (X ω).realDriver i t := fun ω =>
    continuous_limg_nn (continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)) _
  have := measurable_stopIn hXa hXc hT hG hGT (adaptedBefore_imgL hXa hXc i) hg t
  unfold VLin
  convert this

theorem measurable_VRin (j : Fin v.right.length) (t : ℝ≥0) :
    Measurable[𝓗 t] (VRin v X Tn G j t) := by
  have hg : ∀ ω, Continuous fun t : ℝ≥0 => imgR v (X ω).realDriver j t := fun ω =>
    continuous_rightImg_nn (continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 })
      (hXc ω)) _
  have := measurable_stopIn hXa hXc hT hG hGT (adaptedBefore_imgR hXa hXc j) hg t
  unfold VRin
  convert this

end Input

end IGBlueprint.Lib.N6_1
