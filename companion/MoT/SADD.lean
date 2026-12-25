import MoT.Sk16Join

/-!
# Two additions to the numbered statements of Sections 13 and 16

* `SADD.cut_total` (addition to 13.3): the chord which cuts a chain of law `P_{a+b}` has infinite total length, for all weights `a, b > 0`. In `anc_13_3`
  this stands only for `a + b < γ²/2`. Reason: the lengths of the pieces of the chord add up to the right bank of the left side, a chain of law `P_a`,
  and both banks of `P_a` are infinite (`S13V.aux_inf`).
* `SADD.kernel_all` (addition to `anc_16_text_kernel`): for a cone in any embedding the pieces of the plane cut along the ray are all components of its
  complement, each once. Reason: this holds for the sample (16.C4) and does not depend on the chart `z ↦ a z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.SADD

/-! ## The total length of the chord -/

/-- Deterministic part: if the cut matches and the left side has an infinite right bank, the chord is infinite. -/
theorem total_of {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (hg : S13V.Chords r) (hall : S13V.AllMatch γ r)
    (hsum : sector γ 0 r ∈ S13V.InfC γ) (hd : IsCut γ r d) : (∑' i, if (r i).isSome then seamLen γ d i else 0) = ⊤ := by
  have h2 : sector γ 0 r = plainBeads γ (d .left).out := S13V.side_eq hg hall hd .left
  have h3 := hsum .right
  rw [h2, S13V.sumOf_beads] at h3
  refine ((tsum_congr fun j => S13T2.ite_inst _ _ _ _).trans (S13T2.regroup γ d fun i => (r i).isSome)).trans ?_
  rw [← h3]
  refine tsum_congr fun m => ?_
  by_cases hm : ((d .left).out m).isSome
  · have hS := S13V.seamed' hg hall hd
    rw [ite_eq_left hm, ite_eq_left ⟨hm, ((hS.list .left).piece m hm).1⟩]
    exact (Sk15.beadLen_eq fun α hα => S13V.piece_bank hg hall hd .left hm hα).symm
  · rw [ite_eq_right hm, ite_eq_right fun h => hm h.1]

/-- **Addition to 13.3: the total length of the cut is infinite, for all weights `a, b > 0`** (text, Section 13: "with common finite initial lengths
and infinite total length in the infinite case"). The hypotheses are those of `Anc.anc_13_3`. Used for 13.4 and 15.4. -/
theorem cut_total {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ) :
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → (∑' i, if (r i).isSome then seamLen γ d i else 0) = ⊤ := by
  have := S13V.prob_rep hρ
  have h := (Sk13.text_13_3 hγ ha hb hρ).1
  have h4 : ∀ᵐ r ∂cutAux γ a b ρ, sector γ 0 r ∈ S13V.InfC γ := by
    have h' : ∀ᵐ p ∂(auxLaw γ a).prod (auxLaw γ b), p.1 ∈ S13V.InfC γ :=
      Measure.quasiMeasurePreserving_fst.ae (S13V.aux_inf hγ ha)
    rw [← h.2] at h'
    exact ae_of_ae_map h.1 h'
  filter_upwards [S13V.ae_good (ρ := ρ) hγ ha hb, (Sk13.text_13_3 hγ ha hb hρ).2.1, h4] with r g1 g2 g3 d hd
  exact total_of g1 g2.2 g3 hd

/-! ## All components -/

/-- The pieces are all components of the complement of the curve, each listed once; for every list of the pieces. -/
def AllOnce (γ : ℝ) (q : Dec ⊤ 1) : Prop :=
  ∀ d, IsSlitCut γ q d → ∀ U, IsComp ((q.2 0).trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U

/-- This does not depend on the chart `z ↦ a z`. -/
theorem allOnce_mul {γ : ℝ} {q : Dec ⊤ 1} (hq : AllOnce γ q) {a : ℂ} (ha : a ≠ 0) : AllOnce γ (mulDec γ a q) := by
  intro d hd U hU
  obtain ⟨τ, hτ⟩ := S16RB.exists_time (inv_ne_zero ha) (q.2 0)
  have hτ' : S16RB.Moved a⁻¹ τ (q.2 0) ((mulDec γ a q).2 0) := hτ
  have hback : mulDec γ a⁻¹ (mulDec γ a q) = q := by
    rw [mulDec_mul γ ha (inv_ne_zero ha) (conf_mul_plane ha) (conf_mul_plane (inv_ne_zero ha)), mul_inv_cancel₀ ha, mulDec_one]
  have hs : S16RB.Moved (a⁻¹)⁻¹ τ.symm ((mulDec γ a q).2 0) ((mulDec γ a⁻¹ (mulDec γ a q)).2 0) := by rw [hback]; exact hτ'.symm
  have h1 := S16RB.slitCut_move (inv_ne_zero ha) hs hd
  rw [hback] at h1 hs
  have hU' : IsComp ((q.2 0).trace)ᶜ (S16RB.mul (a⁻¹)⁻¹ '' U) := by
    have := S16RB.isComp_mul hs.ne hU
    have e : S16RB.mul (a⁻¹)⁻¹ '' ((mulDec γ a q).2 0).traceᶜ = (S16RB.mul (a⁻¹)⁻¹ '' ((mulDec γ a q).2 0).trace)ᶜ :=
      image_compl_eq (S16RB.mulHomeo hs.ne).bijective
    rwa [e, ← hs.trace] at this
  have key : ∀ m, (d.piece m).U = U ↔ S16RB.mul (a⁻¹)⁻¹ '' (d.piece m).U = S16RB.mul (a⁻¹)⁻¹ '' U := fun m =>
    ⟨fun e => by rw [e], fun e => (S16RB.mul_inj hs.ne).image_injective e⟩
  obtain ⟨m, ⟨h2, h3⟩, h4⟩ := hq _ h1 _ hU'
  exact ⟨m, ⟨h2, (key m).2 h3⟩, fun m' h => h4 m' ⟨h.1, (key m').1 h.2⟩⟩

/-- **Addition to `Anc.anc_16_text_kernel`: the pieces are all components, each once.** Hypotheses and the first conclusions are those of
`anc_16_text_kernel`; the last clause is new (compare the last clause of `anc_15_text_kernel`). For the field `h ω` and the curve `c ω` of the
kernel, every component of the complement of the curve is a piece, and is listed once. Used in 18.1 and 19.1 of the text. -/
theorem kernel_all (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve)
    (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)))) :
    let F := fun q : Dec ⊤ 1 => (DSphere.mk γ q, coneCut γ q)
    HasLawOn P (fun ω => F (h ω, c ω)) ((coneSlit γ W).map F) ∧
    ∀ᵐ ω ∂P, (∃ d, IsSlitCut γ (h ω, c ω) d) ∧ ∀ d, IsSlitCut γ (h ω, c ω) d → SlitMatches γ (c ω 0) d ∧
      ∀ U, IsComp ((c ω 0).trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U := by
  have h0 := Sk16.j16_kernel γ W hγ hW P h c hh hc
  obtain ⟨κ, _, h1, h2⟩ := MoT.S16RA.any_embedding hγ hW hh hc
  have h3 : ∀ᵐ q ∂coneSlit γ W, q ∈ {q | AllOnce γ q} :=
    (Sk16.j16_quotient γ W hγ hW).mono fun q hq d hd => (hq d hd).1
  have h4 := Sk16.transfer h1 h2 h3 fun q hq a ha => allOnce_mul hq ha
  refine ⟨h0.1, ?_⟩
  filter_upwards [h0.2, h4] with ω h5 h6
  exact ⟨h5.1, fun d hd => ⟨h5.2 d hd, h6 d hd⟩⟩

end MoT.SADD
