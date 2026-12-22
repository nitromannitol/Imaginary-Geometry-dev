import IGBlueprint.Lib.Stm27_6
import IGBlueprint.WallArrivalData
import IGBlueprint.Lib.N27_4FinPock
import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.N5_2Ready

/-!
# Node 27.6: input 25.6 in the wording of the other group, and the steps

`Input25_6` is, word for word, the statement of 25.6 proved by the other group. It differs from our
frozen text only in `Aimed` (their version is copied here as `Aimed'`).

The steps `Geometry`, `Overshoot`, `FinalField`, `LocalGraph` are statements, not theorems;
`n27_6_from` is the compiled assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint

/-- `Aimed` in the wording of the other group. -/
def Aimed' (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ) (F : SphereMap) (α : ℂ → ℝ) :=
  let V := around hWin z
  let a := Ray.atClock V γ s
  let c := Ray.front hWin z γ s
  let p := Seed.flow k 0 0
  let A := F '' half
  Ray.fresh hWin z γ s ∧ A ⊆ half \ c.trace ∧
  (∀ᶠ u in 𝓝 (0 : ℝ), F (realPt u) ∈ c.trace) ∧
  (∀ᶠ u in 𝓝 (0 : ℝ), ∃ v : ℝ, F (exchange (realPt u)) = realPt v) ∧
  ChordChart F A c.finish (realPt x) ∧ Lift H (localCoord F) α ∧
  (∀ t, s < t → Ray.live V γ t → pt (Ray.atPoint hWin z γ t) ∈ A) ∧
  Tendsto (fun u => InverseOn F half (pt (Ray.atPoint hWin z γ u)))
    (𝓝[>] s) (𝓝 (pt 0)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ side : Side, ∀ u ∈ side.ray, |u| < δ →
    Tendsto (fun w => a.mean p s (localCoord F w - z) - chi k * α w)
      (𝓝[H] (u : ℂ)) (𝓝 (side.sign * lam k))

/-- **25.6 as proved by the other group.** -/
def Input25_6 : Prop := ∀ (k : ℝ) (_ : flowing k),
    InteriorTests k ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m) ∧
    ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
      let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
      ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
        (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
        (∃ s F α, Aimed' k z y.1 x s F α) ∧
        ∀ s F α, Aimed' k z y.1 x s F α → terminalTest k d x α

/-- Holds for almost every ray of the data of 27.6. -/
def ForRays (R : Seed → (U : Window) → (ℂ → ℝ) → WallCollar → Ray → Prop) : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar), p.good → p.q < 4 → properData U m →
    W.good p U m → ∀ᵐ γ ∂(maximal p U m).map Prod.fst, R p U m W γ

/-- Step 1. At a landing both wall gaps and both incident sectors exist. -/
def Geometry : Prop := ForRays fun p U _ W γ => ∀ j x, W.lands U p γ j x → ∀ e : Side,
  (∃ d, (W.arm U p γ j).wallGap p.q x W.value e d) ∧ ∃ S α, W.sector U p γ j x e S α

/-- Step 2. The bounds of the gaps. -/
def Overshoot : Prop := ForRays fun p U _ W γ => ∀ j x, W.lands U p γ j x → ∀ (e : Side) d,
  (W.arm U p γ j).wallGap p.q x W.value e d →
    e.sign * d ∈ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ)

/-- The outgoing word. -/
def outW (k : ℝ) (e : Side) (d : ℝ) : Word := Word.one e.opp 0 (e.sign * d / lam k - 2)

/-- Step 3. The field given the whole ray, read in any incident sector, is equivalent to the field
with constant values on the two sides. -/
def FinalField : Prop := ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar), p.good → p.q < 4 →
  properData U m → W.good p U m → ∃ K : Ray → Measure (Fld U),
    Given (maximal p U m) Prod.fst Prod.snd K ∧ ∀ᵐ γ ∂(maximal p U m).map Prod.fst,
      ∀ j x, W.lands U p γ j x → ∀ (e : Side) d, (W.arm U p γ j).wallGap p.q x W.value e d →
        ∀ S α, W.sector U p γ j x e S α →
          Equivalent ((K γ).map (W.reflectedField p d e S α))
            (((outW p.q e d).field p.q).map (restrictField (hCap 2)))

/-- Step 4. In the reference the path is read from the field in the half-disk. -/
def LocalGraph : Prop := ∀ (k : ℝ) (w : Word), flowing k → w.legal →
  (localReference k w).map Prod.snd = (w.field k).map (restrictField (hCap 2)) ∧
  ∃ G : Fld (hCap 2) → Curve, Measurable G ∧ ∀ᵐ x ∂localReference k w, G x.2 = x.1

theorem lam_pos' {k : ℝ} (hk : 0 < k) : 0 < lam k :=
  div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- The stage stops: the outgoing weight is at the threshold. -/
theorem not_ready {k : ℝ} (hk : 0 < k) {e : Side} {d : ℝ} (hd : e.sign * d ≤ 0) : ¬ (outW k e d).ready := by
  have h : e.sign * d / lam k - 2 ≤ -2 := by
    have := div_nonpos_of_nonpos_of_nonneg hd (lam_pos' hk).le
    linarith
  rintro ⟨-, h2⟩
  apply h2
  unfold outW
  generalize e.sign * d / lam k - 2 = v at h
  cases e
  · right
    rw [show Word.one Side.left.opp 0 v = ⟨[], [(0, v)]⟩ from rfl, N4_6.sum_single]
    exact (ite_eq_left (show (0 : ℝ) = 0 from rfl)).trans_le h
  · left
    rw [show Word.one Side.right.opp 0 v = ⟨[(0, v)], []⟩ from rfl, N4_6.sum_single]
    exact (ite_eq_left (show (0 : ℝ) = 0 from rfl)).trans_le h

theorem is_legal {k : ℝ} (hk : 0 < k) {e : Side} {d : ℝ} (hd : 0 < e.sign * d) : (outW k e d).legal := by
  have h : -2 < e.sign * d / lam k - 2 := by
    have := div_pos hd (lam_pos' hk)
    linarith
  exact N27_4Fin.one_legal h

/-- **Assembly.** -/
theorem n27_6_from (h1 : Geometry) (h2 : Overshoot) (h3 : FinalField) (h4 : LocalGraph) :
    IGBlueprint.Lib.Stm.n27_6 := by
  intro p U m W hp hk hu hw
  obtain ⟨K, hK, h3⟩ := h3 p U m W hp hk hu hw
  refine ⟨K, hK, ?_⟩
  filter_upwards [h1 p U m W hp hk hu hw, h2 p U m W hp hk hu hw, h3] with γ g1 g2 g3
  intro j x hl e
  obtain ⟨hg, hs⟩ := g1 j x hl e
  refine ⟨hg, hs, fun d hd => ?_⟩
  refine ⟨g2 j x hl e d hd, fun h0 => not_ready hp.1 h0, fun h0 => ⟨is_legal hp.1 h0, fun S α hS => ?_⟩⟩
  have hE := g3 j x hl e d hd S α hS
  obtain ⟨hL, G, hG, hGL⟩ := h4 p.q (outW p.q e d) ⟨hp.1, hk⟩ (is_legal hp.1 h0)
  have hE' : Equivalent ((K γ).map (W.reflectedField p d e S α))
      ((localReference p.q (outW p.q e d)).map Prod.snd) := by rw [hL]; exact hE
  refine ⟨hE', G, ⟨hG, hGL⟩, fun G' hG' => ?_⟩
  refine hE'.1.ae_le ?_
  have hm : MeasurableSet {y | G' y = G y} := measurableSet_eq_fun hG'.1 hG
  refine (ae_map_iff measurable_snd.aemeasurable hm).2 ?_
  filter_upwards [hGL, hG'.2] with x hx hx'
  rw [hx, hx']

/-- **Step 4 holds.** -/
theorem localGraph : LocalGraph := by
  intro k w hk hw
  have hr : w.ready := N5_2.ready_of_legal hw
  obtain ⟨h1, G, hG, hGL⟩ := N27_4Fin.recovers_reference hk.1 hr
  refine ⟨?_, G, hG, hGL⟩
  have hrm : Measurable (restrictField (hCap 2) : HField → Fld (hCap 2)) :=
    N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)
  have hN := N5_2Fin.nst_valid (one_pos : (0 : ℝ) < 1) one_lt_two (by norm_num : (2 : ℝ) < 3)
  have hMC := N37_3.MC k w (N5_2Fin.nst 1 2 3) hN
  have hae : AEMeasurable (fun x : Curve × HField =>
      (x.1.through (outerCircle 1), restrictField (hCap 2) x.2)) (paired k w) := by
    refine AEMeasurable.congr (hMC.prodMk (hrm.comp measurable_snd).aemeasurable) ?_
    filter_upwards [N37_3.ae_paired_geom hk.1 hr.1] with x hx
    rw [show x.1.through (N5_2Fin.nst 1 2 3).inner.edge.trace = _ from
      N27_4Fin.through_outer hx.1 hx.2 one_pos]
    rfl
  unfold localReference
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hae,
    ← N37_3.paired_snd hk.1 hr.1, Measure.map_map hrm measurable_snd]
  rfl

/-- **27.6 from 25.6** in the wording of the other group, and from the three open steps. The steps
may use `Input25_6`. -/
theorem n27_6_steps (h : Input25_6) (h1 : Input25_6 → Geometry) (h2 : Input25_6 → Overshoot)
    (h3 : Input25_6 → FinalField) : IGBlueprint.Lib.Stm.n27_6 :=
  n27_6_from (h1 h) (h2 h) (h3 h) localGraph

end IGBlueprint.Lib.N27_6Fin
