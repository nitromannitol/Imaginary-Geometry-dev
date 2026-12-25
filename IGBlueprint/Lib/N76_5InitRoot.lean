import IGBlueprint.Lib.N76_5InitCone
import IGBlueprint.Lib.N76_5InitAgree
import IGBlueprint.Lib.N76_5InitGluedField
import IGBlueprint.Lib.N76_5LoopsRoot

/-! Initial side agreement: the assembly. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (sgn pt_continuous pt_injective)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ### The assembly -/

theorem initialSideAgreement_of (h : BeadReadings) : InitialSideAgreement := by
  intro γ W hγ hW P hP D J hD hweld hres hwedge
  have hG : ∀ᵐ x ∂J, Good γ (D x) x.1 x.2.2 :=
    ae_good hγ hW hP hD hweld hres hwedge (coneSeamPremise γ W hγ hW) (h γ W hγ hW).1
  refine ⟨{x | Good γ (D x) x.1 x.2.2}, hG, fun T ℓ hT hℓ q hq R hR A hA => ?_⟩
  have T0 : 0 < T := lt_of_lt_of_le zero_lt_one hT.1
  have sjT : ∀ j : ℕ, T*(j+1)/(j+2) ∈ Ioo 0 T := fun j => by
    have h2 : (0:ℝ) < j+2 := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ h2]
    nlinarith
  have sj : ∀ t < T, ∃ j : ℕ, t < T*(j+1)/(j+2) := fun t ht => by
    obtain ⟨j, hj⟩ := exists_nat_gt (T/(T-t))
    have h1 : 0 < T-t := sub_pos.2 ht
    have h2 : (0:ℝ) < j+2 := by positivity
    rw [div_lt_iff₀ h1] at hj
    refine ⟨j, ?_⟩
    rw [lt_div_iff₀ h2]
    nlinarith
  have hex := exhaustingLoops_of_readings h γ W T ℓ hγ hW hT hℓ (J.map D) q hwedge hq R hR A hA
  have hsam : ∀ j : ℕ, ∀ᵐ D' ∂ R, ∃ x, Good γ (D x) x.1 x.2.2 ∧
      bridgeConfiguration (T*(j+1)/(j+2)) (D x) = bridgeConfiguration (T*(j+1)/(j+2)) D' :=
    fun j => samples (h γ W hγ hW).1 hD hwedge hG hR (sjT j)
  refine ⟨{D' | (∀ s, sideMass γ D' s (Ioo 0 T) = ENNReal.ofReal ℓ) ∧
      InjOn (fun n => (D' n).1) {n | (D' n).1 ∈ Ioo 0 T} ∧ A D' ∈ properCurves ∧
      (∀ E, weldsWith γ ℓ D' T (A D') E →
        ∃ (n : ℕ → ℕ) (x yL yR : ℕ → ℝ),
          (∀ k, (D' (n k)).1 ∈ Ioo 0 T) ∧ StrictMono (fun k => (D' (n k)).1) ∧
          Tendsto (fun k => (D' (n k)).1) atTop (𝓝 T) ∧
          (∀ k, OverlapAt γ D' (n k) (x k) (yL k) (yR k)) ∧
          (∀ k, closure (initSide (E (n k)) (yL k) (yR k)) ⊆
            initSide (E (n (k+1))) (yL (k+1)) (yR (k+1))) ∧
          (⋃ k, initSide (E (n k)) (yL k) (yR k)) = {pole}ᶜ ∧
          ∀ k m, (D' m).1 ∈ Ioo 0 T →
            ((D' m).1 < (D' (n k)).1 → (E m).openDisk ⊆ initSide (E (n k)) (yL k) (yR k)) ∧
            ((D' (n k)).1 < (D' m).1 →
              Disjoint (E m).openDisk (closure (initSide (E (n k)) (yL k) (yR k))))) ∧
      ∀ j : ℕ, ∃ x, Good γ (D x) x.1 x.2.2 ∧
        bridgeConfiguration (T*(j+1)/(j+2)) (D x) = bridgeConfiguration (T*(j+1)/(j+2)) D'},
    ?_, ?_⟩
  · filter_upwards [hR.2.1, hA, hex, ae_all_iff.2 hsam] with D' h1 h2 h3 h4
    exact ⟨h1.1, h1.2, h2.1, h3, h4⟩
  rintro D' ⟨hmass, hinj, hprop, hexh, hs⟩ E hw
  obtain ⟨n, x, yL, yR, hmem, -, htend, hov, nest, all, incl⟩ := hexh E hw
  have hE := hw.1
  have geom : ∀ i, (diag D' E T (n 0) i).2.geometry (A D') := fun i => by
    change (if (D' i).1 ∈ Ioo 0 T then E i else E (n 0)).geometry (A D')
    split
    · rename_i hi
      exact (hE i hi).2
    · exact (hE _ (hmem 0)).2
  obtain ⟨M⟩ := maps_of hprop.1 geom
  have Hd := clocked_diag M hprop hw (fun s => by rw [hmass s]; exact ENNReal.ofReal_ne_top) hinj
  have hEf : ∀ i, (D' i).1 ∈ Ioo 0 T → (E i).field = (D' i).2.field := fun i hi => (hE i hi).1
  have X : Bridge T D' E (A D') (n 0) := ⟨M, Hd.P, hEf, hprop.1⟩
  have each : ∀ k, ∃ (y : Curve × C(ℝ, ℝ) × PlaneField) (i : ℕ) (f : SphereMap),
      Good γ (D y) y.1 y.2.2 ∧
        SideChart γ T D' E (A D') (D y) y.1 (n k) (yL k) (yR k) f i := fun k => by
    obtain ⟨j, hj⟩ := sj _ (hmem k).2
    obtain ⟨y, hy, e⟩ := hs j
    obtain ⟨i, f, S⟩ := side_chart M Hd hprop.1 hEf hy (sjT j) e ⟨(hmem k).1, hj⟩ (hov k)
    exact ⟨y, i, f, hy, S⟩
  choose y i f G S using each
  obtain ⟨H, sob, pull⟩ := glued_field_proof X (fun k => D (y k)) (fun k => (y k).1)
    (fun k => (y k).2.2) G n yL yR f i S nest all
    (fun l hl => by
      obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hl.2)).exists
      exact ⟨k, (incl k l hl).1 hk⟩)
    (fun l hl => (hE l hl).2)
  refine ⟨H, sob, pull, fun z hz s hs' hconf m l x₀ yL' yR' hms htime hO => ?_⟩
  have Gz : Good γ (D z) z.1 z.2.2 := hz
  have m0 : 0 < (D' m).1 := htime ▸ Gz.chain.pos l
  obtain ⟨l', f', S'⟩ := side_chart M Hd hprop.1 hEf Gz hs' hconf ⟨m0, hms⟩ hO
  have el : l' = l := Gz.chain.inj (S'.time.trans htime.symm)
  subst el
  exact ⟨f', S'.unif, S'.zero, S'.strip, fieldAgrees_of_chart X Gz S' sob pull⟩

end IGBlueprint.Lib.N76_5Tail.Init
