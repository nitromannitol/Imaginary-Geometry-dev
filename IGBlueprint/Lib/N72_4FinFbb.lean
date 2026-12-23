import IGBlueprint.Lib.N72_4FinCod

/-!
# Node 72.4: the law in the fibres

`part`: a map `Φ` to pairs of a profile `q`, such that the pair after the collision of `Φ x` has its conditional law given the record of `x`. Then in almost every
fibre the pair after the collision has the law `one`. For `Φ = id` and for the reflection this is `FibStep`: `fibStep_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec rad T hK0 prob_rad marked_ordered ae_all Used72_2 reflected fsd_cut)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N35_2Fin (Cls Good)

variable {p q : ConeProfile}

theorem good_cset {a : CircleWord} {ε K μ : ℝ} {r : Radial} (h : Good a ε K μ r) (t : ℝ≥0) : r.rest t ∈ Cset := by
  have hsh : Continuous fun s : ℝ≥0 => t + s := continuous_const.add continuous_id
  exact ⟨h.contW.comp hsh, fun i => (h.contV i).comp hsh⟩

/-- The marks at a fused word. -/
theorem one_ae (hq : Fit q) {ε : ℝ} {d : CircleWord} (hd : Cls (markedWord q) ε d) (h0 : ∀ i, d.gap i = 0) :
    ∀ᵐ u ∂diskK q.K (-q.b) q.C d, u.1.life = ⊤ ∧ u.1 ∈ Cset := by
  have hl : -2 < d.total := by rw [hd.sib.total_eq, N72_3Fin.total_marked]; exact N72_3Fin.low hq
  have h := N35_2Fin.ae_fused_mem (b := -q.b) (hK0 hq) hd.ord h0 hl
  rw [← ((N35_2Fin.diskK_spec q.K (-q.b) q.C (hK0 hq)).2 _ hd.ord).1.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem part (hq : Fit q) {P : Measure DiskPair} [IsProbabilityMeasure P] {F : DiskPair → Rec} {J : Rec → Measure DiskPair} (hJ : Given P F id J)
    {Φ : DiskPair → DiskPair} {mw : CircleWord → CircleWord} {ε : ℝ}
    (hG : Given P F (fun x => fut q (Φ x)) (fun z => diskK q.K (-q.b) q.C (mw z.2.2)))
    (hw : ∀ᵐ x ∂P, mw (F x).2.2 = (Φ x).1.atCut (markedWord q) (T q (Φ x).1) ∧ Good (markedWord q) ε q.K (-q.b / Real.sqrt q.K) (Φ x).1) :
    ∀ᵐ ρ ∂P.map F, ∀ A : DiskPair → Prop, (∀ᵐ u ∂one q (mw ρ.2.2).w, A u) →
      ∀ᵐ x ∂J ρ, (Φ x).1.fullFusion (markedWord q) (collisionTime q (Φ x)) → Sees A (fut q (Φ x)) := by
  have : Nonempty DiskPair := ⟨(default, 0)⟩
  have hs : N22_1Fin.StdAe (P.map fun x => fut q (Φ x)) := N24_2Fin.stdAe_pair (by
    refine (ae_map_iff hG.2.1 (measurable_fst measurableSet_Cset)).2 ?_
    filter_upwards [hw] with x hx using good_cset hx.2 _)
  filter_upwards [fibre_ac hJ hG hs, fibre_code hJ measurable_encR, fibre_id hJ hw] with ρ h1 h2 h3 A hA
  by_cases h : ∃ x, encR (F x) = encR ρ ∧ (mw (F x).2.2 = (Φ x).1.atCut (markedWord q) (T q (Φ x).1) ∧ Good (markedWord q) ε q.K (-q.b / Real.sqrt q.K) (Φ x).1) ∧
      (Φ x).1.fullFusion (markedWord q) (collisionTime q (Φ x))
  · obtain ⟨x, a1, ⟨a2, a3⟩, a4⟩ := h
    rw [encR_word a1] at a2
    have hc := a3.cut (T q (Φ x).1)
    have h0 := (fsd_cut hc.ord a4).gap
    rw [← a2] at hc h0
    filter_upwards [h1 _ (sees_fused hq hc h0 (one_ae hq hc h0) hA)] with y hy _ using hy
  · filter_upwards [h2, h3] with x b1 b2 b3
    exact (h ⟨x, b1, b2, b3⟩).elim

/-- **The mirrored pair given the record.** -/
def MirGiven : Prop := ∀ p, Fit p → Fit (reflected p) → ∃ Φ : DiskPair → DiskPair, ∃ mw : CircleWord → CircleWord, ∃ ε : ℝ,
  (∀ x g, Reflects p x g → Φ x = (reverseDriver p x.1, g)) ∧ (∀ d, (mw d).w = -d.w) ∧
  Given (markedLaw p) (rcd p) (fun x => fut (reflected p) (Φ x)) (fun z => diskK p.K p.b (reflected p).C (mw z.2.2)) ∧
  ∀ᵐ x ∂markedLaw p, mw (rcd p x).2.2 = (Φ x).1.atCut (markedWord (reflected p)) (T (reflected p) (Φ x).1) ∧
    Good (markedWord (reflected p)) ε p.K (p.b / Real.sqrt p.K) (Φ x).1

theorem measurable_rcd (h72 : Used72_2) (hp : Fit p) : AEMeasurable (rcd p) (markedLaw p) := (given_fut h72 hp).1

theorem prob_marked (hp : Fit p) : IsProbabilityMeasure (markedLaw p) :=
  (Measure.isProbabilityMeasure_map_iff (N72_3Fin.ae_fst hp)).1 (N72_3Fin.marginal hp ▸ prob_rad hp)

/-- The conditional law of the pair given the record. -/
theorem exists_J (h72 : Used72_2) (hp : Fit p) : ∃ J : Rec → Measure DiskPair, Given (markedLaw p) (rcd p) id J := by
  have := prob_marked hp
  have hF := measurable_rcd h72 hp
  obtain ⟨ε, -, -, hg⟩ := ae_goodW hp
  have : Nonempty (RadialCode × DiskField) := ⟨N24_2Fin.pc (default, 0)⟩
  obtain ⟨κ, hκ, h⟩ := N24_2Fin.exists_givenL_code (P := markedLaw p) hF.measurable_mk measurable_id N24_2Fin.measurable_pc N24_2Fin.measurable_pd (by
    rw [← N72_3Fin.marginal hp] at hg
    filter_upwards [ae_of_ae_map (N72_3Fin.ae_fst hp) hg] with x hx
    exact N24_2Fin.pd_pc ⟨hx.contW, hx.contV⟩)
  exact ⟨κ, (h.congr hF.ae_eq_mk.symm (ae_eq_refl _)).given⟩

/-- **`FibStep`.** -/
theorem fibStep_of (h72 : Used72_2) (hm : MirGiven) : FibStep := by
  intro p hp
  have := prob_marked hp
  have : Nonempty DiskPair := ⟨(default, 0)⟩
  obtain ⟨J, hJ⟩ := exists_J h72 hp
  refine ⟨J, hJ, ?_⟩
  obtain ⟨ε, -, -, hg⟩ := ae_goodW hp
  rw [← N72_3Fin.marginal hp] at hg
  have hg' := ae_of_ae_map (N72_3Fin.ae_fst hp) hg
  have h1 := part (Φ := id) (mw := id) hp hJ (given_fut h72 hp) (hg'.mono fun x hx => ⟨rfl, hx⟩)
  have h2 : ∀ᵐ ρ ∂(markedLaw p).map (rcd p), Fit (reflected p) → ∀ A : DiskPair → Prop, (∀ᵐ u ∂one (reflected p) (-ρ.2.2.w), A u) →
      ∀ᵐ x ∂J ρ, (∀ i : (markedWord p).Idx, x.1.gap (markedWord p) i (collisionTime p x) = fullTurn) →
        ∀ g, Reflects p x g → collisionTime (reflected p) (reverseDriver p x.1, g) = collisionTime p x →
          Sees A (fut (reflected p) (reverseDriver p x.1, g)) := by
    by_cases hf : Fit (reflected p)
    · obtain ⟨Φ, mw, ε', a1, a2, a3, a4⟩ := hm p hp hf
      have hfr : ∀ᵐ x ∂markedLaw p, x.1.frozen (markedWord p) := by
        have := N72_3Fin.ae_frozen hp ((ae_all h72 hp).mono fun r h => h.1.life)
        rw [← N72_3Fin.marginal hp] at this
        exact ae_of_ae_map (N72_3Fin.ae_fst hp) this
      have e : -(reflected p).b = p.b := neg_neg _
      filter_upwards [part (q := reflected p) (Φ := Φ) (mw := mw) (ε := ε') hf hJ (by rw [e]; exact a3) (by rw [e]; exact a4), fibre_id hJ hfr] with ρ b1 b2 _ A hA
      rw [← a2] at hA
      filter_upwards [b1 A hA, b2] with x c1 c2 c3 g hr hT
      rw [a1 x g hr] at c1
      refine c1 ?_
      rw [hT]
      show (reverseDriver p x.1).fullFusion _ _
      rw [N72_3Fin.rev_eq c2]
      exact (N72_3Fin.full_mir _).2 c3
    · exact ae_of_all _ fun ρ h => (hf h).elim
  filter_upwards [h1, h2, fibre_code hJ measurable_encR, fibre_id hJ hg', hJ.2.2.2.1] with ρ a1 a2 a3 a4 a5
  have hc : ∀ x : DiskPair, Good (markedWord p) ε p.K (-p.b / Real.sqrt p.K) x.1 → recP (rcd p x) ∈ Cset := fun x hx =>
    ⟨hx.contW.comp (continuous_const.min continuous_id), fun i => (hx.contV i).comp (continuous_const.min continuous_id)⟩
  obtain ⟨x₀, b1, b2⟩ := (a3.and a4).exists
  have hw : (rcd p x₀).2.2 = ρ.2.2 := encR_word b1
  refine ⟨rcd p x₀, ?_, ?_, ?_⟩
  · filter_upwards [a3, a4] with x c1 c2
    exact encR_inj (hc x c2) (hc x₀ b2) (c1.trans b1.symm)
  · rw [hw]; exact a1
  · rw [hw]; exact fun A hf hA => a2 hf A hA

end IGBlueprint.Lib.N72_4Fin
