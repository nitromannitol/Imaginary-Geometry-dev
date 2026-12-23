import IGBlueprint.Lib.N64_3FinLie
import IGBlueprint.Lib.N65_3FinDefs
import IGBlueprint.Lib.N64_4FinCnd

/-!
# Node 65.3: the stem of the arrival in the chart of the fusion

`landOwn`, `liesOwn`: for the two extreme angles, 64.3 without the repaired 25.6: that the root ray does not land at the pole is read from 63.7.
`stem_eq`: the root ray of the extreme angle is the stem of the arrival `arr` of 64.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_3Fin
open IGBlueprint.Lib.N64_4Fin (arr Reg reg_ae I_mem seedI)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N43_2Fin (closeStep)

/-- From the root word to the unsigned field. -/
theorem to_signed {K : ℝ} (hK : narrow K) (s : Side) {p : HField → Prop} (h : ∀ᵐ g ∂JR K s, p g) : ∀ᵐ h ∂s.rootLaw K, p (rootSigned K 0 h) := by
  have hL : HasLawOn (s.rootLaw K) (rootSigned K 0) ((s.rootWord K).field K) := N49_2Fin.law_root (by linarith [hK.1]) 0
  unfold JR at h
  rw [← hL.2] at h
  exact ae_of_ae_map hL.1 h

/-- **The root ray of an extreme angle is the stem of the arrival.** -/
theorem stem_eq (h57 : N57_2Fin.Statement) {K : ℝ} (hK : narrow K) (s t : Side) : ∀ᵐ h ∂s.rootLaw K,
    (arr K s t (rootSigned K 0 h)).stem = (rootArr K s (t.θ + π) h).stem := by
  filter_upwards [stemStep (rootStem_of h57) K s t hK, to_signed hK s (rootStem_of h57 K s hK)] with h a1 a2
  have a3 : N57_2Fin.rootBanks K s Complex.I h = N56_9Fin.geometricBanks K (s.rootWord K) Complex.I (rootSigned K 0 h) := by
    unfold N57_2Fin.rootBanks; rw [seedI]; rfl
  rw [← a1, a3]
  exact (a2 t).symm

theorem landOwn (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} (hK : narrow K) (s t : Side) {A : Set ℝ} (hA : volume A = 0) :
    ∀ᵐ h ∂s.rootLaw K, let a := rootArr K s (t.θ + π) h
      a.regularHit ∧ a.x ∉ A ∧ a.stem.trace ⊆ closure half ∧ Good (dual K) (t.θ + π) a.b Complex.I a.h := by
  obtain ⟨hk, hk2⟩ := flow_of hK
  have hb := const_valid (s.rootHeight K + -period (dual K))
  have h0 := (stem_eq h57 hK s t).and (to_signed hK s (reg_ae h63 hK s t))
  have key : ∀ᵐ h ∂s.rootLaw K, (halfPath (dual K) (t.θ + π) (StepConstant (s.rootHeight K + -period (dual K))) Complex.I
      (shift h (-period (dual K)))).finish ≠ pole := by
    filter_upwards [h0] with h ⟨e1, e2⟩ e3
    have e4 : (arr K s t (rootSigned K 0 h)).stem.finish = pole := by
      rw [e1]
      show (halfPath (dual K) (t.θ + π) (StepConstant (s.rootHeight K - period (dual K))) _ _).finish = _
      rw [sub_eq_add_neg]; exact e3
    rw [e2.hit.1.2.2] at e4
    exact OnePoint.coe_ne_infty _ e4
  have h1 := root_ae hk.1 s (-period (dual K)) (ae_good (θ := t.θ + π) hk hb I_H)
  have h2 := root_ae hk.1 s (-period (dual K)) (N43_2Fin.nullStep N31_2Fin.n31_2 (dual K) (t.θ + π) _ Complex.I hk hb I_H A (by simp [StepConstant]) hA)
  filter_upwards [key, h1, h2] with h h2 h1 h3
  unfold rootArr
  rw [sub_eq_add_neg]
  obtain ⟨hP, q, hq, hl⟩ := h1
  obtain ⟨c1, c2, c3, -⟩ := closeStep Complex.I _ q I_H hP.1 hq hl
  obtain ⟨r, rfl⟩ := (N17_2Far.frontier_half_cases hq).resolve_left fun e => h2 (e ▸ c2)
  have hx : Arrival.x ⟨dual K, t.θ + π, StepConstant (s.rootHeight K + -period (dual K)), Complex.I, shift h (-period (dual K))⟩ = r := by
    show (value (halfPath _ _ _ _ _).finish).re = r
    unfold halfPath
    rw [c2]; rfl
  refine ⟨⟨⟨c1, stem_open I_H ⟨hP, _, hq, hl⟩, ?_⟩, by simp [StepConstant]⟩, ?_, c3, hP, _, hq, hl⟩
  · rw [hx]; exact c2
  · rw [hx]; exact fun h => h3 r h hl

/-- **The two clauses**, for an extreme angle. -/
theorem liesOwn (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h60 : N60_1Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} {w : Word} {u : ℂ}
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) : ∀ᵐ g ∂w.field K, Lies (fusedAt K w g u) (t.θ + π) := by
  obtain ⟨hk, -⟩ := flow_of hK
  set θ := t.θ + π with hθ
  have h6 : ∀ᵐ g ∂w.field K, exposedShore (fusedAt K w g u) (radialComparisons K w u) :=
    (h60 K w (fun _ => u) hK hw (by rintro _ ⟨_, rfl⟩; exact hu)).mono fun g hg => hg 0
  refine fibreStep h35 K w hK hw u hu (fun g => Good (dual K) (θ - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) ∧
    exposedShore (fusedAt K w g u) (radialComparisons K w u) ∧
      N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u))) _ ?_ (measStep h35 K w θ hK hw u hu) ?_
  · filter_upwards [parent_ae w θ hK hu, h6, N51_1Fin.Krn.tgt_ae h35 hK hw hu] with g a1 a2 a3 using ⟨a1, a2, a3.ck⟩
  rintro g₀ ⟨-, b2, b3⟩
  obtain ⟨c1, c2, -, c4, c5, c6, c7, c8, -⟩ := chartStep (fusedAt K w g₀ u) b3
  have hA := shoreStep (fusedAt K w g₀ u) _ (cell_half _) b2
  set s := Fusion.side (fusedAt K w g₀ u)
  set f := outChart (fusedAt K w g₀ u) with hf
  have hb := const_valid (s.rootHeight K + -(π * chi (dual K)))
  have e1 := root_ae hk.1 s (-(π * chi (dual K))) (localStep (dual K) (θ - π) _ (w.outerSteps K) Complex.I (-u⁻¹) f
    (outLift (fusedAt K w g₀ u)) hk hb I_H (neg_inv_H hu) c4 c5 c6 c7 c8)
  have e2 := root_ae hk.1 s (-(π * chi (dual K))) (ae_good (θ := θ - π) hk hb I_H)
  filter_upwards [e1, e2, landOwn h57 h63 hK s t hA] with U a1 a2 ⟨a3, a4, a5, a6⟩ g ⟨hpar, _, _⟩ hs hU
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := hs
  -- the root ray of `g`
  have hr : rootRay (fusedAt K w g u) θ = rootArr K s θ U := by
    show rootArr K (Fusion.side (fusedAt K w g u)) θ (Fusion.unsigned (fusedAt K w g u)) = _
    rw [hU, ← s4]
  have hst : (rootArr K s θ U).stem = halfPath (dual K) (θ - π) (StepConstant (s.rootHeight K + -(π * chi (dual K)))) Complex.I
      (shift U (-(π * chi (dual K)))) := by
    refine angleStep (dual K) θ (θ - π) _ _ Complex.I _ _ hk I_H a6 a2 ?_
    show shift (shift U (-period (dual K))) _ = _
    rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift]
    congr 1; unfold period; ring
  have hfin : ((rootArr K s θ U).stem.map (Fusion.chart (fusedAt K w g₀ u))).finish =
      Fusion.chart (fusedAt K w g₀ u) (realPt (rootArr K s θ U).x) := by
    rw [N6_4Fin.finish_map_on a5 c1, a3.1.2.2]
  have hin : Fusion.chart (fusedAt K w g₀ u) (realPt (rootArr K s θ U).x) ∈ half \ {(Fusion.past (fusedAt K w g₀ u)).finish} := not_not.1 a4
  obtain ⟨-, -, -, -, -, -, -, -, d9⟩ := chartStep (fusedAt K w g u) s2
  have hfield : shift U (-(π * chi (dual K))) =
      coordField hWin (localCoord f) (outLift (fusedAt K w g₀ u)) (chi (dual K)) (centeredOut (dual K) g) := by
    have h1 : outChart (fusedAt K w g u) = f := by rw [hf]; unfold outChart; rw [s5]
    rw [h1, ← s6, hU] at d9
    exact d9
  show _ ∈ half \ {_} ∧ ∃ i, _
  rw [hr, ← s5, ← s3]
  refine ⟨by rw [hfin]; exact hin, ?_⟩
  have hex : ((rootArr K s θ U).stem.map (Fusion.chart (fusedAt K w g₀ u))).map exchange = (rootArr K s θ U).stem.map f :=
    N17_2Chart.map_map (K := closure half) (L := univ) isClosed_closure.isCompact isCompact_univ a5 c1 (mapsTo_univ _ _)
      N17_2Rev.continuous_exchange.continuousOn
  rw [hex, hst]
  refine a1 _ hfield hpar ?_
  rw [← hst, a3.1.2.2]
  exact N17_2Raw.mapsTo_exchange_half hin.1

/-- **The stem of the arrival in the chart of the fusion** is the start of the ray of the original field from the image of the target. -/
theorem stem_rides (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h60 : N60_1Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} {w : Word} {u : ℂ}
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      let a := arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d))
      a.stem.trace ⊆ closure half ∧ Fusion.chart d (realPt a.x) ∈ half ∧
      ∃ i, (a.stem.map (outChart d)).StrictPrefix (Ray.geometry hWin (-u⁻¹) (halfRay (dual K) t.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)) i) := by
  have h1 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => (arr K s t (rootSigned K 0 h)).stem = (rootArr K s (t.θ + π) h).stem ∧
    (rootArr K s (t.θ + π) h).stem.trace ⊆ closure half ∧ (arr K s t (rootSigned K 0 h)).regularHit) fun s => by
      filter_upwards [stem_eq h57 hK s t, landOwn h57 h63 hK s t (A := ∅) (by simp), to_signed hK s (reg_ae h63 hK s t)] with h a1 a2 a3
        using ⟨a1, a2.2.2.1, a3.hit⟩
  filter_upwards [h1, liesOwn h35 h57 h60 h63 hK hw hu t, N51_1Fin.Krn.tgt_ae h35 hK hw hu] with g ⟨e1, e2, e3⟩ ⟨e4, i, e5⟩ e6
  obtain ⟨c1, -⟩ := chartStep (fusedAt K w g u) e6.ck
  intro d a
  have e1' : a.stem = (rootRay d (t.θ + π)).stem := e1
  have e2' : a.stem.trace ⊆ closure half := by rw [e1']; exact e2
  refine ⟨e2', ?_, i, ?_⟩
  · have h2 := e4.1
    rw [← e1', N6_4Fin.finish_map_on e2' c1, e3.1.2.2] at h2
    exact h2
  · rw [← e1', N17_2Chart.map_map (K := closure half) (L := univ) isClosed_closure.isCompact isCompact_univ e2' c1 (mapsTo_univ _ _)
      N17_2Rev.continuous_exchange.continuousOn] at e5
    have h3 : (outwardArrival K w u (t.θ + π) g).ray = halfRay (dual K) t.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) := by
      show halfRay (dual K) (t.θ + π - π) _ _ _ = _
      rw [add_sub_cancel_right]; rfl
    rw [← h3]
    exact e5

end IGBlueprint.Lib.N65_3Fin
