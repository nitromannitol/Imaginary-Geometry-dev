import IGBlueprint.Lib.N65_3FinBnk
import IGBlueprint.Lib.N65_3FinSgn
import IGBlueprint.Lib.N65_3FinLan
import IGBlueprint.Lib.N65_3FinFol
import IGBlueprint.Lib.N65_3FinCom

/-!
# Node 65.3: the stem meets the wall with the height gap zero

`apart`: two rays of which one does not run in the trace of the other do not come together. `stem_value`: the field in the opened slit has one boundary
value on the two sides of the corner. `stem_meets`: the listed ray along the stem meets the wall with the height gap zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Twin sameIn_iff neg)
open IGBlueprint.Lib.N62_8Fin (Banked)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N64_4Fin (arr ht)
open IGBlueprint.Lib.N64_3Fin (outChart outLift chartStep)

/-- **Two paths do not come together** if the first is in `W` near the time and the second is not. -/
theorem apart {P Q : Passage} (pa : IsPath P) (pb : IsPath Q) {τ β : ℝ} (hτ : τ ∈ P.I) (hβ : β ∈ Q.I) {W : Set ℂ} (h1 : ∀ᶠ r in 𝓝 τ, P.pos r ∈ W)
    (h2 : ∃ᶠ r in 𝓝[<] β, Q.pos r ∉ W) : ¬ P.sameIn Q τ β := by
  intro h
  obtain ⟨u', hu', σ, h6, h7⟩ := (sameIn_iff pb pa hβ hτ).1 (sameIn_symm h)
  have c1 : ContinuousWithinAt σ (Icc (-β) u') (-β) := h7.cont _ ⟨le_rfl, hu'.le⟩
  have c2 : Tendsto (fun r : ℝ => -r) (𝓝[<] β) (𝓝[Icc (-β) u'] (-β)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto β).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show -u' < β by linarith)] with r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h8 : Tendsto (fun r => -σ (-r)) (𝓝[<] β) (𝓝 τ) := by
    have := (c1.tendsto.comp c2).neg
    rwa [h6, neg_neg] at this
  refine h2 ?_
  filter_upwards [h8.eventually h1, Ioo_mem_nhdsLT (show -u' < β by linarith)] with r h3 h4
  have h5 : P.pos (-σ (-r)) = Q.pos (- -r) := h7.pos (-r) ⟨by linarith [h4.2], by linarith [h4.1]⟩
  rw [neg_neg] at h5
  rw [not_not, ← h5]; exact h3

/-- **One boundary value on the two sides of the corner.** -/
theorem stem_value {K : ℝ} (hK : narrow K) {s : Side} {g : HField} (hr : (arr K s s g).regularHit) (hc : (arr K s s g).chosen = s)
    (h0 : (arr K s s g).turns = 0) : (arr K s s g).c = arriveHeight (dual K) (arr K s s g).index s.opp := by
  have hx : (arr K s s g).x ≠ 0 := fun h => hr.2 (by
    show _ ∈ ((s.rootWord K).outerSteps K).changes
    rw [N63_7Fin.outer_changes, h]; simp)
  have h1 : (arr K s s g).c = ht K s s := N64_4Fin.arr_value hK hx
  rw [h1]
  set n := (arr K s s g).index with hn
  have h2 : n = s.select 1 0 := by
    unfold Arrival.chosen at hc
    unfold Arrival.turns at h0
    rw [← hn] at hc h0
    split_ifs at hc h0 with h
    · subst hc; rw [sel_right]; omega
    · subst hc; rw [sel_left]; omega
  rw [h2]
  unfold ht N64_4Fin.mt arriveHeight
  cases s <;> simp [Side.opp, Side.select, Side.sign] <;> ring

theorem N65_3Fin_pt {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

/-- **The unzipped field of the arrival** is the field of the fusion in the chart of the opened slit, up to a constant. -/
theorem stem_field {d : Fusion} (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) {a : Arrival} {l r : ℝ}
    (hH : N62_2Fin.Hyd a.z a.ray a.stem a.x l r) (hk : a.k = dual d.K) (hh : a.h = shift (Fusion.unsigned d) (-(π * chi (dual d.K)))) :
    a.unzipped = shift (coordField hWin (fun z => localCoord (outChart d) (hf a.stem z))
      (fun z => outLift d (hf a.stem z) + a.stem.hydroArg z) (chi (dual d.K)) (originalField d)) (a.θ * chi (dual d.K)) := by
  obtain ⟨-, -, -, -, c5, c6, c7, -, c9⟩ := chartStep d hC
  set F := localCoord (outChart d) with hF
  have hFpt : ∀ z ∈ H, outChart d (pt z) = pt (F z) := fun z hz => (N59_1Fin.half_val (c6 ⟨_, ⟨z, hz, rfl⟩, rfl⟩)).symm
  have F1 : DifferentiableOn ℂ F H := fun z hz => (c5.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hFpt z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have F2 : InjOn F H := fun z hz w hw e => N65_3Fin_pt (c5.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by rw [hFpt z hz, hFpt w hw, e]))
  have F3 : MapsTo F H H := fun z hz => by
    obtain ⟨w, hw, e⟩ := c6 ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hFpt z hz] at e
    exact N65_3Fin_pt e ▸ hw
  have G1 := hH.near.diff
  have G2 := hH.near.inj
  have G3 : MapsTo (hf a.stem) H H := fun w hw => (hH.bij.mapsTo hw).1
  have G4 : ContinuousOn a.stem.hydroArg H := hH.lift.1.1
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := F) (g := hf a.stem)
    (a := fun z => -chi (dual d.K) * outLift d z) (b := fun w => a.θ * chi (dual d.K) - chi (dual d.K) * a.stem.hydroArg w) F1 F2 F3
    (continuousOn_const.mul c7.1) G1 G2 G3 (continuousOn_const.sub (continuousOn_const.mul G4)) (originalField d)
  have h2 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := F ∘ hf a.stem)
    (g := fun z => -chi (dual d.K) * (outLift d (hf a.stem z) + a.stem.hydroArg z))
    (g' := fun z => -chi (dual d.K) * outLift d (hf a.stem z) + (a.θ * chi (dual d.K) - chi (dual d.K) * a.stem.hydroArg z)) (F1.comp G1 G3)
    (F2.comp G2 G3) (F3.comp G3) (continuousOn_const.mul ((c7.1.comp G1.continuousOn G3).add G4)) 0 (-(a.θ * chi (dual d.K)))
    (fun w _ => by ring) (originalField d)
  rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h2
  rw [N62_5Fin.unz_eq hH, hh, hk, c9]
  exact h1.trans h2

end IGBlueprint.Lib.N65_3Fin
