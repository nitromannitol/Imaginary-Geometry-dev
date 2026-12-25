import MoT.S07N4H
import MoT.S04B3C

/-!
# 7.5, part A: the recurrent Bessel path and its local time as functions of the driving path

`exists_canon`: on Wiener space the Bessel path of coefficient `a ∈ (0, 1/2)` from zero with its local time (4.B3a).
`Canon.pull`: on any space, a Bessel path driven by a path of Wiener law, with a clock of its zeros given by the count of gaps,
is the image of the canonical one. `Canon.reverse`: 4.B3c for the labels `0` and `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open InteractingSLE.Bessel

namespace MoT.S07E

/-- The coordinate process on the space of paths. -/
def coord (t : ℝ≥0) (w : HalfPath) : ℝ := w t

/-- The Bessel path from zero of coefficient `a` on Wiener space, with its local time. -/
structure Canon (a : ℝ) (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace HalfPath)) (X : ℝ≥0 → HalfPath → ℝ)
    (ℓ : ℝ≥0 → HalfPath → ℝ≥0) : Prop where
  filt : Lev.IsIncrFilt 𝓕 coord wiener
  adapted : ∀ t, Measurable[𝓕 t] (X t)
  bessel : ∀ᵐ w ∂wiener, IsBesselPath a 0 (coord · w) (X · w)
  time : Lev.IsLocalTime 𝓕 (fun w => {t | X t w = 0}) X (1 / 2 - a) ℓ wiener

theorem exists_canon {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ 𝓕 X ℓ, Canon a 𝓕 X ℓ := by
  have hB : IsPreBrownianReal coord wiener := S04B1.isPreBrownianReal_coord
  have hm : ∀ t, Measurable (coord t) := fun t => S04L2.measurable_evalP t
  have hF := S07N4.isIncrFilt_aug hB hm
  obtain ⟨X, h1, h2⟩ := exists_isBesselPath (P := wiener) (x := 0) _ hB hF.adapted (fun w => w.continuous) ha.1 le_rfl
  obtain ⟨-, ℓ, h3⟩ := MoT.S04B3A.n4_B3a ha isWiener_wiener hF h1 h2
  exact ⟨_, X, ℓ, hF, h1, h2, h3⟩

/-- A clock given by the count of gaps is determined by the set. -/
theorem clock_unique {β : ℝ} {F : Set ℝ≥0} {l l' : ℝ≥0 → ℝ≥0} (h : Lev.GapClock β F l) (h' : Lev.GapClock β F l') : l = l' :=
  funext fun t => NNReal.coe_injective (tendsto_nhds_unique (Pf.S02_B6b.GapClock.at h t) (Pf.S02_B6b.GapClock.at h' t))

variable {a : ℝ} {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace HalfPath)} {X : ℝ≥0 → HalfPath → ℝ}
  {ℓ : ℝ≥0 → HalfPath → ℝ≥0}

theorem Canon.pull (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (h : Canon a 𝓕 X ℓ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → HalfPath}
    (hb : AEMeasurable b P) (hl : P.map b = wiener) {Y : Ω → ℝ≥0 → ℝ} {m : Ω → ℝ≥0 → ℝ≥0}
    (hY : ∀ᵐ ω ∂P, IsBesselPath a 0 (b ω) (Y ω)) (hm : ∀ᵐ ω ∂P, Lev.GapClock (1 / 2 - a) {t | Y ω t = 0} (m ω)) :
    ∀ᵐ ω ∂P, Y ω = (X · (b ω)) ∧ m ω = Lev.path ℓ (b ω) := by
  have h1 := h.bessel.and (h.time.gaps (by linarith [ha.1]))
  rw [← hl] at h1
  filter_upwards [ae_of_ae_map hb h1, hY, hm] with ω h2 h3 h4
  have e : Y ω = (X · (b ω)) := h3.eq ha.1 h2.1
  refine ⟨e, clock_unique h4 ?_⟩
  rw [e]
  exact h2.2

/-- The time of the label `u`, the path up to this time. -/
def fwdB (X : ℝ≥0 → HalfPath → ℝ) (ℓ : ℝ≥0 → HalfPath → ℝ≥0) (u : ℝ≥0) (w : HalfPath) : ℝ≥0 × HalfPath :=
  (Lev.invR (Lev.path ℓ w) u, Lev.toC fun s => X (min s (Lev.invR (Lev.path ℓ w) u)) w)

/-- The same path read backwards. -/
def bwdB (X : ℝ≥0 → HalfPath → ℝ) (ℓ : ℝ≥0 → HalfPath → ℝ≥0) (u : ℝ≥0) (w : HalfPath) : ℝ≥0 × HalfPath :=
  (Lev.invR (Lev.path ℓ w) u, Lev.toC fun s => X (Lev.invR (Lev.path ℓ w) u - min s (Lev.invR (Lev.path ℓ w) u)) w)

theorem Canon.reverse (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (h : Canon a 𝓕 X ℓ) (u : ℝ≥0) :
    (∀ᵐ w ∂wiener, Lev.invL (Lev.path ℓ w) u = Lev.invR (Lev.path ℓ w) u ∧ X (Lev.invR (Lev.path ℓ w) u) w = 0) ∧
      IdentDistrib (fwdB X ℓ u) (bwdB X ℓ u) wiener wiener := by
  obtain ⟨h1, h2⟩ := MoT.S04B3C.block_reversal ha isWiener_wiener h.filt h.adapted h.bessel h.time
  refine ⟨h1 u, ?_⟩
  have h3 := h2 0 u zero_le
  have h0 := Pf.S02_B6b.ae_invR_zero h.time
  have e1 : (fun w => Sk04.block (X · w) (Lev.invR (Lev.path ℓ w) 0) (Lev.invR (Lev.path ℓ w) u)) =ᵐ[wiener] fwdB X ℓ u := by
    filter_upwards [h0] with w hw
    simp only [Sk04.block, fwdB, hw, tsub_zero, zero_add]
  have e2 : (fun w => Sk04.blockRev (X · w) (Lev.invR (Lev.path ℓ w) 0) (Lev.invR (Lev.path ℓ w) u)) =ᵐ[wiener] bwdB X ℓ u := by
    filter_upwards [h0] with w hw
    simp only [Sk04.blockRev, bwdB, hw, tsub_zero]
  exact ⟨h3.aemeasurable_snd.congr e1, h3.aemeasurable_fst.congr e2, by
    rw [← Measure.map_congr e1, ← Measure.map_congr e2]; exact h3.map_eq.symm⟩

/-- The path of a Brownian motion has the law of Wiener. -/
theorem law_path {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (fun ω => (Lev.toC (B · ω) : HalfPath)) P ∧ P.map (fun ω => (Lev.toC (B · ω) : HalfPath)) = wiener := by
  obtain ⟨B₁, h1, h2, h3, h4⟩ := S04B1.exists_good_version hB.toIsPreBrownianReal hB.cont
  obtain ⟨n1, n2⟩ := S04B1.map_toPath_eq_wiener h1 h3 (F := S04B1.toPath B₁ h2) fun _ _ => rfl
  have e : S04B1.toPath B₁ h2 =ᵐ[P] fun ω => (Lev.toC (B · ω) : HalfPath) := by
    filter_upwards [h4] with ω hω
    have e1 : (B · ω) = (B₁ · ω) := by
      funext t; first | exact hω t | exact (hω t).symm
    ext t
    rw [e1, S04L2.toC_apply (h2 ω)]
    rfl
  exact ⟨n1.aemeasurable.congr e, (Measure.map_congr e).symm.trans n2⟩

end MoT.S07E
