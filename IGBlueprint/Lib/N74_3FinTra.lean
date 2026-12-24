import IGBlueprint.Lib.N74_3FinChd
import IGBlueprint.Lib.N77_1FinPairMea

/-!
# Node 74.3: from the walls to the path

`transfer`: if the conditional law of a curve is determined by an observation `S`, if this description is symmetric, and if the law of `S` is
symmetric, then the law of the curve is symmetric. `pairStep`: the pair of projected walls, from 74.0. The assembly is in `N74_3Fin`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N74_0Fin (meas_swapReversed)
open IGBlueprint.Lib.N77_1Fin (curveAt curveAt_eq canonical_eq)
open IGBlueprint.Lib.N40_4Fin (walls)

/-- **From an observation to the curve.** -/
theorem transfer {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] (hP : StdAe P)
    {F : Ω → X} {S : Ω → DirectedPair} {c : Ω → Curve} {κ : X → Measure Curve} {R : DirectedPair → Measure Curve → Prop}
    (h : Given P F c κ) (hS : AEMeasurable S P) (hR : ∀ᵐ ω ∂P, R (S ω) (κ (F ω)))
    (uniq : ∀ x ν ν', R x ν → R x ν' → ν = ν') (sym : ∀ x ν, R x ν → R (swapReversed x) (ν.map invertedReverse))
    (hM : (P.map S).map swapReversed = P.map S) : (P.map c).map invertedReverse = P.map c := by
  classical
  obtain ⟨hF,hc,hκ,-,hK⟩ := h
  let ν : DirectedPair → Measure Curve := fun x => Classical.epsilon (R x)
  have hν : ∀ᵐ ω ∂P, R (S ω) (ν (S ω)) ∧ ν (S ω) = κ (F ω) := hR.mono fun ω h1 => by
    have h2 : R (S ω) (ν (S ω)) := Classical.epsilon_spec ⟨_,h1⟩
    exact ⟨h2,uniq _ _ _ h2 h1⟩
  have hm : ∀ B : Set Curve, MeasurableSet B → AEMeasurable (fun x => ν x B) (P.map S) := fun B hB => by
    refine N77_1Fin.aem_of_comp hP hS (g := fun x => ν x B) ?_
    refine (((Measure.measurable_coe hB).comp_aemeasurable (hκ.comp_aemeasurable hF))).congr ?_
    filter_upwards [hν] with ω h1
    show κ (F ω) B = ν (S ω) B
    rw [h1.2]
  have hl : ∀ B : Set Curve, MeasurableSet B → P.map c B = ∫⁻ x, ν x B ∂P.map S := fun B hB => by
    have h1 := hK univ B MeasurableSet.univ hB
    simp only [mem_univ,true_and,preimage_univ,Measure.restrict_univ] at h1
    rw [Measure.map_apply_of_aemeasurable hc hB,lintegral_map' (hm B hB) hS]
    refine h1.trans (lintegral_congr_ae ?_)
    filter_upwards [hν] with ω h2
    rw [h2.2]
  have h1 : ∀ᵐ x ∂P.map S, R x (ν x) := N26_1Fin.ae_push hP hS (q := fun x => R x (ν x)) (hν.mono fun _ h => h.1)
  have h2 : ∀ᵐ x ∂P.map S, R (swapReversed x) (ν (swapReversed x)) := by
    rw [←hM] at h1
    exact ae_of_ae_map meas_swapReversed.aemeasurable h1
  refine Measure.ext fun B hB => ?_
  have hJ := N77_2Fin.meas_inv
  rw [Measure.map_apply hJ hB,hl _ (hJ hB),hl _ hB]
  conv_rhs => rw [←hM]
  rw [lintegral_map' (by rw [hM]; exact hm B hB) meas_swapReversed.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h1,h2] with x a1 a2
  rw [uniq _ _ _ a2 (sym _ _ a1),Measure.map_apply hJ hB]

/-! ### The pair of projected walls -/

variable {K : ℝ} {p : Seed}

theorem nums (hp : p.sector K) : p.good ∧ p.q < 4 ∧ 0 < p.σ ∧ 0 < lam p.q ∧ p.q ∈ Ioo 0 4 ∧ π * p.σ ≤ p.r := by
  have hk := N40_2Rep.sector_q_lt hp
  obtain ⟨hσ,hr⟩ := N40_3Fin.sigma_facts hp
  exact ⟨hp.2.2.1,hk,hσ,N14_1.lam_pos' hp.2.2.1.1,⟨hp.2.2.1.1,hk⟩,hr⟩

/-- The parameters of the pair with the angle `d`. -/
theorem seed_eq (hp : p.sector K) (d : ℝ) : (PairParameters.mk p.q p.r d).seed p.b = p := by
  obtain ⟨-,-,-,hl,-⟩ := nums hp
  have h : (PairParameters.mk p.q p.r d).ρ = p.ρ := by
    show ((p.r-d)/lam p.q-2)+(d/lam p.q-2)+2 = p.ρ
    unfold Seed.r
    field_simp; ring
  show (⟨p.q,_,p.b⟩ : Seed) = p
  rw [h]

/-- **One ray is reversible** (74.0). -/
theorem one_rev (h : IGBlueprint.Lib.N74_0Fin.Goal) (hp : p.sector K) (θ : ℝ) :
    ((wpField p.r).map fun x => curveAt p θ x.rep).map invertedReverse = (wpField p.r).map fun x => curveAt p θ x.rep := by
  obtain ⟨hg,hk,hσ,hl,hq,hr⟩ := nums hp
  have hr0 : 0 < p.r := N21_2.seed_r_pos hg
  have hP := h ⟨p.q,p.r,p.r/2⟩ ⟨hq,by show 0 < p.r/2; linarith,by show p.r/2 < p.r; linarith⟩ p.b
  obtain ⟨⟨h1,h2⟩,h3,-⟩ := hP
  rw [(N74_0Fin.curve_law hg hk θ).2]
  have e : wpTrace (PairParameters.mk p.q p.r (p.r/2)).q (PairParameters.mk p.q p.r (p.r/2)).ρ
      (-p.b/Real.sqrt (PairParameters.mk p.q p.r (p.r/2)).q) = wpTrace p.q p.ρ p.μ := by
    have := congrArg Seed.ρ (seed_eq hp (p.r/2))
    show wpTrace p.q _ _ = _
    rw [show (PairParameters.mk p.q p.r (p.r/2)).ρ = p.ρ from this]; rfl
  rw [e] at h1 h2
  have hs := meas_swapReversed
  have h4 := congrArg (Measure.map Prod.snd) h3
  rw [Measure.map_map measurable_snd hs,h2] at h4
  rw [←h4]
  conv_lhs => rw [h4,←h1]
  rw [Measure.map_map N77_2Fin.meas_inv measurable_fst]
  rfl

theorem raise_raise {r : ℝ} (hr : 0 < r) (x : WPField r) (a b : ℝ) : (x.raise a).raise b = x.raise (a+b) := by
  show (reduceField r (shift x.rep a)).raise b = _
  rw [N29_1.modField_raise_reduce hr,N25_2Pin.shift_shift]
  rfl

theorem raise_period {r : ℝ} (hr : 0 < r) (x : WPField r) (j : ℤ) : x.raise ((j:ℝ)*r) = x := by
  conv_rhs => rw [←N21_2.reduce_rep hr x]
  exact (N21_2.reduce_eq_iff.mpr ⟨j,rfl⟩).symm

/-- **The pair of projected walls** (74.0). -/
theorem pairStep : PairStep := by
  intro h K p hp
  obtain ⟨hg,hk,hσ,hl,hq,hr⟩ := nums hp
  have hr0 : 0 < p.r := N21_2.seed_r_pos hg
  have hπ := Real.pi_pos
  have hA : AEMeasurable (prs p) (wpField p.r) := (N74_0Fin.curve_law hg hk _).1.prodMk (N74_0Fin.curve_law hg hk _).1
  refine ⟨hA,?_⟩
  have rr : ∀ (x : WPField p.r) (a b : ℝ), (x.raise a).raise b = x.raise (a+b) := fun x a b => raise_raise hr0 x a b
  rcases hr.lt_or_eq with hr | hr
  · have hP := (h ⟨p.q,p.r,π*p.σ⟩ ⟨hq,by show 0 < π*p.σ; positivity,hr⟩ p.b).2.1
    have e : canonicalPair ⟨p.q,p.r,π*p.σ⟩ p.b = (wpField p.r).map (prs p) := by
      rw [canonical_eq,seed_eq hp]
      have e1 : (PairParameters.mk p.q p.r (π*p.σ)).d/p.σ = π := by
        show π*p.σ/p.σ = π
        exact mul_div_cancel_right₀ _ hσ.ne'
      rw [e1]
      have hR := N29_1.measurable_modField_raise hr0 (π/2*p.σ)
      have hG : AEMeasurable (fun x : WPField p.r => ((curveAt p 0 x.rep,curveAt p π x.rep) : DirectedPair)) (wpField p.r) :=
        (N74_0Fin.curve_law hg hk _).1.prodMk (N74_0Fin.curve_law hg hk _).1
      have hw := N29_1.wpField_map_raise hg (π/2*p.σ)
      conv_lhs => rw [←hw]
      rw [AEMeasurable.map_map_of_aemeasurable (by rw [hw]; exact hG) hR.aemeasurable]
      refine Measure.map_congr ?_
      have b0 := curveAt_eq hg hk 0
      have b1 := curveAt_eq hg hk π
      rw [←hw] at b0 b1
      filter_upwards [ae_of_ae_map hR.aemeasurable b0,ae_of_ae_map hR.aemeasurable b1,curveAt_eq hg hk (π/2),curveAt_eq hg hk (3*π/2)]
        with x a0 a1 a2 a3
      refine Prod.ext ?_ ?_
      · show curveAt p 0 (x.raise _).rep = curveAt p (π/2) x.rep
        rw [a0,a2,rr]; congr 3; ring
      · show curveAt p π (x.raise _).rep = curveAt p (3*π/2) x.rep
        rw [a1,a3,rr]; congr 3; ring
    rw [e] at hP
    exact hP
  · have e : prs p =ᵐ[wpField p.r] fun x => (curveAt p (π/2) x.rep,curveAt p (π/2) x.rep) := by
      filter_upwards [curveAt_eq hg hk (π/2),curveAt_eq hg hk (3*π/2)] with x a2 a3
      refine Prod.ext rfl ?_
      show curveAt p (3*π/2) x.rep = curveAt p (π/2) x.rep
      rw [a2,a3,show 3*π/2*p.σ = π/2*p.σ + ((1:ℤ):ℝ)*p.r by rw [←hr]; push_cast; ring,←rr]
      rw [raise_period hr0]
    have hc := (N74_0Fin.curve_law hg hk (π/2)).1
    have hd : Measurable fun A : Curve => ((A,A) : DirectedPair) := measurable_id.prodMk measurable_id
    have e2 : (wpField p.r).map (prs p) = ((wpField p.r).map fun x => curveAt p (π/2) x.rep).map fun A => (A,A) := by
      rw [Measure.map_congr e,AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hc]; rfl
    rw [e2,Measure.map_map meas_swapReversed hd]
    conv_rhs => rw [←one_rev h hp (π/2)]
    rw [Measure.map_map hd N77_2Fin.meas_inv]
    rfl

end IGBlueprint.Lib.N74_3Fin
