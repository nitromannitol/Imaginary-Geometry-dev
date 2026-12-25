import MoTWeld.CutSum
import MoTWeld.PieceEnds
import MoTWeld.PlaneCoupling
import MoT.Sk16C1
import MoT.S16C3A

/-!
# The shores of the pinned plane field which is cut by the curve from `0` to `∞`

`planeShores`: the two shores have the same length on the time line, the times of multiple points have length zero, and every bead has all readings.
Modulo constants the plane field is the cone field plus a function which is continuous off `0`, so this follows from the seam of the cone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PlaneShores

open MoT.Anc

variable {γ W : ℝ}

theorem ae_crv (h : Rng γ W) : ∀ᵐ c ∂wpTrace (γ ^ 2) (W - 2) 0, Crv γ c := by
  have hk : 0 < γ ^ 2 := by have := h.1.1; positivity
  filter_upwards [S16C4.ae_clocked hk (by nlinarith [h.1.1, h.1.2]) h.2.1, SlitPieces.curveEnds γ W h] with c ⟨⟨L, θ, K⟩, hc⟩ h1
  exact ⟨hc, fun h d hd => K.geometry (q := (h, fun _ => c)) hc rfl hd, h1⟩

/-- What is used of the slit cone. -/
def ConeOk (γ : ℝ) (q : Dec ⊤ 1) : Prop := ∃ d, IsSlitCut γ q d ∧ (∀ m, (d.out m).isSome → Rd γ (fieldAt d.out m)) ∧
  shoreLen γ d .left = shoreLen γ d .right ∧ ∀ s, shoreLen γ d s (multipleTimes (q.2 0)) = 0

theorem ae_cone (h : Rng γ W) : ∀ᵐ q ∂coneSlit γ W, ConeOk γ q := by
  obtain ⟨hγ, hW, -⟩ := id h
  have h1 := S16C3B.ae_wedge_rep hγ hW (ae_rd_wedge h)
  rw [← (Sk16.n16_C1 hγ hW).2] at h1
  filter_upwards [(S08S1.slit_pieces hγ hW).1, ae_of_ae_map (Sk16.n16_C1 hγ hW).1 h1, S16C3A.shores hγ hW] with q ⟨⟨d, hd⟩, h2⟩ ⟨r, hr, e⟩ h3
  exact ⟨d, hd, fun m hm => rd_same hγ (S16C3B.sameBeads (e.trans (h2 d hd))) hr hm, (h3 d hd).1, (h3 d hd).2⟩

/-- **The shores of the pinned plane field**: for the curve from `0` to `∞` there is a cut with equal lengths of the two shores, no length on the
times of multiple points, and beads with area and lengths along all radii. -/
theorem planeShores :
    ∀ (γ W : ℝ), Rng γ W → ∀ P : Measure PlaneField, planeUnitPinned γ W P →
    ∀ᵐ x ∂(wpTrace (γ ^ 2) (W - 2) 0).prod P, S13C0.OnceDense x.1 ∧ x.1.start = pt 0 ∧ x.1.finish = pole ∧
      ∃ d : CutData, IsSlitCut γ (x.2, fun _ => x.1) d ∧ Sk16.SlitGeometry x.1 d ∧
        (∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) ∧ {m | (d.out m).isSome}.Infinite ∧
        shoreLen γ d .left = shoreLen γ d .right ∧ (∀ s, shoreLen γ d s (multipleTimes x.1) = 0) ∧
        ∀ m, (d.out m).isSome → let k := chg γ quantumStrip Complex.exp (fieldAt d.out m)
          (AreaLimit γ k (areaLimit γ k) ∧ areaLimit γ k univ ∈ Ioo 0 ⊤) ∧
          ∀ s, StripLengthLimit γ (stripShore k s) (stripLengthLimit γ (stripShore k s)) ∧
            (stripLengthLimit γ (stripShore k s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ (fieldAt d.out m) s := by
  intro γ W hR P hP
  have hγ := hR.1
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hPp : IsProbabilityMeasure P := hP.1
  have hν : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
    have := (Lib.N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith [hR.2.1])).1
    unfold wpTrace; infer_instance
  set ν := wpTrace (γ ^ 2) (W - 2) 0 with hνd
  let S : Measure Smp := fieldSample ⊤ latC
  have hS : IsProbabilityMeasure S := by show IsProbabilityMeasure (fieldSample ⊤ latC); infer_instance
  let F : Smp → PlaneField := fun p => cen (free₁ p + regular ⊤ (ins₇₆ γ W))
  obtain ⟨mF, eF⟩ : AEMeasurable F S ∧ S.map F = P.map cen := cen_law hP free_law
  obtain ⟨mC, eC⟩ : HasLawOn S (cone₁ γ W) (coneField γ W) := cone_law γ W
  -- the slit cone on the product space
  have mj : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have a1 : ∀ᵐ x ∂S.prod ν, ConeOk γ (cone₁ γ W x.1, fun _ => x.2) := by
    have h1 := ae_cone hR
    have e1 : coneSlit γ W = (S.prod ν).map (Prod.map mC.mk fun (c : Curve) (_ : Fin 1) => c) := by
      rw [← Measure.map_prod_map _ _ mC.measurable_mk mj, ← Measure.map_congr mC.ae_eq_mk, eC]; rfl
    rw [e1] at h1
    filter_upwards [ae_of_ae_map (mC.measurable_mk.prodMap mj).aemeasurable h1, Measure.quasiMeasurePreserving_fst.ae mC.ae_eq_mk] with x h2 h3
    rw [h3]; exact h2
  have a2 : ∀ᵐ x ∂S.prod ν, ∀ K : ℝ, Concl γ x.2 (F x.1 + regular ⊤ fun _ => K) := by
    filter_upwards [a1, Measure.quasiMeasurePreserving_snd.ae (ae_crv hR), Measure.quasiMeasurePreserving_fst.ae (ae_diff γ W)]
      with x ⟨d, hd, h1, h2, h3⟩ hc hu K
    obtain ⟨u, u1, u2, u3⟩ := hu K
    show Concl γ x.2 (cen (free₁ x.1 + regular ⊤ (ins₇₆ γ W)) + regular ⊤ fun _ => K)
    rw [u3]
    exact concl_add hγ hc hd h1 h2 h3 u1 u2
  -- the transfer
  have a3 : ∀ᵐ x ∂S.prod ν, ∀ K : ℝ, Concl γ x.2 (mF.mk F x.1 + regular ⊤ fun _ => K) := by
    filter_upwards [a2, Measure.quasiMeasurePreserving_fst.ae mF.ae_eq_mk] with x h1 h2
    rw [← h2]; exact h1
  have mf : Measurable fun x : Smp × Curve => (x.2, mF.mk F x.1) := measurable_snd.prodMk (mF.measurable_mk.comp measurable_fst)
  have mg : Measurable (Prod.map id cen : Curve × PlaneField → Curve × PlaneField) := measurable_id.prodMap measurable_cen
  have e : (S.prod ν).map (fun x : Smp × Curve => (x.2, mF.mk F x.1)) = (ν.prod P).map (Prod.map id cen) := by
    have e1 : (S.prod ν).map (Prod.map (mF.mk F) id) = (S.map (mF.mk F)).prod ν := by
      rw [← Measure.map_prod_map _ _ mF.measurable_mk measurable_id, Measure.map_id]
    have e2 : (ν.prod P).map (Prod.map id cen) = ν.prod (S.map (mF.mk F)) := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_cen, Measure.map_id, ← eF, Measure.map_congr mF.ae_eq_mk]
    have : IsProbabilityMeasure (S.map (mF.mk F)) := ⟨by
      rw [Measure.map_apply mF.measurable_mk MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have e3 : ((S.map (mF.mk F)).prod ν).map Prod.swap = ν.prod (S.map (mF.mk F)) := Measure.prod_swap
    rw [e2, ← e3, ← e1, Measure.map_map measurable_swap (mF.measurable_mk.prodMap measurable_id)]
    rfl
  have a4 := ae_transfer mf mg.aemeasurable e (p := fun y => ∀ K : ℝ, Concl γ y.1 (y.2 + regular ⊤ fun _ => K)) a3
  filter_upwards [a4] with x hx
  have h1 := hx (x.2 (unitTest ⊤))
  show Concl γ x.1 x.2
  rw [← cen_back x.2]; exact h1

end MoT.Weld.PlaneShores
