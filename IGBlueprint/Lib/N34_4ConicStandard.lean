import IGBlueprint.Lib.N34_4_MarkLaw
import IGBlueprint.Lib.ConicCanonical

/-!
# Node 34.4: the conic pair on a standard Borel space

The rays with continuous paths form a standard Borel space. A conic pair has a copy on a
standard Borel space with the same law of the two rays and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7

/-- The rays with continuous paths form a standard Borel space. -/
theorem goodRays_standard : StandardBorelSpace goodRays := by
  obtain ⟨κ, hκ, hdec⟩ := exists_encodeRay
  let S : Set (ℕ → PathCode) := {c | ∀ n, κ (decodeRay (c n)) = c n}
  have hS : MeasurableSet S := by
    have e : S = ⋂ n, {c : ℕ → PathCode | κ (decodeRay (c n)) = c n} := by
      ext c
      simp [S]
    rw [e]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun
      (hκ.comp (measurable_decodeRay.comp (measurable_pi_apply n))) (measurable_pi_apply n)
  have := hS.standardBorel
  have hgood : ∀ a ∈ goodRays, ∀ n, a n ∈ N24_5.Good := fun a ha n => ha n
  let f : goodRays → S := fun a => ⟨fun n => κ (a.1 n), fun n => by
    rw [hdec _ (hgood a.1 a.2 n)]⟩
  let g : S → goodRays := fun c => ⟨fun n => decodeRay (c.1 n), fun n => decodeRay_good _⟩
  have hf : Measurable f := (measurable_pi_iff.2 fun n =>
    hκ.comp ((measurable_pi_apply n).comp measurable_subtype_coe)).subtype_mk
  have hg : Measurable g := (measurable_pi_iff.2 fun n =>
    measurable_decodeRay.comp ((measurable_pi_apply n).comp measurable_subtype_coe)).subtype_mk
  have hgf : Function.LeftInverse g f := fun a =>
    Subtype.ext (funext fun n => hdec _ (hgood a.1 a.2 n))
  have hfg : Function.RightInverse g f := fun c => Subtype.ext (funext c.2)
  let E : goodRays ≃ᵐ S := MeasurableEquiv.mk ⟨f, g, hgf, hfg⟩ hf hg
  obtain ⟨τ, hbs, hps⟩ := (inferInstance : StandardBorelSpace S).polish
  letI : TopologicalSpace goodRays := TopologicalSpace.induced E.toEquiv τ
  have hP : PolishSpace goodRays := @Equiv.polishSpace_induced _ _ τ hps E.toEquiv
  refine ⟨⟨inferInstance, ⟨?_⟩, hP⟩⟩
  exact E.measurableEmbedding.comap_eq.symm.trans ((congrArg (MeasurableSpace.comap ⇑E)
    (@BorelSpace.measurable_eq S τ _ hbs)).trans borel_comap.symm)

/-- The conic pair has a version on a standard Borel space with the same law of the two
rays and the field. -/
theorem conic_standard {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (hp : p.good) (hk : p.q < 4)
    (hg : conicPair p P θ h γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (P' : Measure Ω')
      (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray),
      conicPair p P' θ h' γ' ∧
      P'.map (fun y => ((γ' y 0).ground, (γ' y 0).companion (γ' y 1),
          (γ' y 0).groundField p (h' y))) =
        P.map (fun x => ((γ x 0).ground, (γ x 0).companion (γ x 1),
          (γ x 0).groundField p (h x))) := by
  obtain ⟨Ω', m, sb, P', h', γ', hc, -, ⟨c, hcm, hP', hce⟩, hh', code, hcode, hsel⟩ :=
    ConicCanonical.conicPair_copy hp hk hg
  refine ⟨Ω', m, sb, P', h', γ', hc, ?_⟩
  obtain ⟨J0, hJ0, h0⟩ := hsel 0
  obtain ⟨J1, hJ1, h1⟩ := hsel 1
  -- the turn which grounds the first ray
  have hidx : Measurable fun d => (decodeRay (code 0 d)).index 0 := by
    have e1 : (fun c : PathCode => (decodeRay c).index 0) =
        fun c => ⌊(c.1 0 - fracTurn (c.1 0)) / fullTurn⌋ := by
      funext c
      have h1 := N22_1.index_spec (decodeRay c) 0
      change c.1 0 - fracTurn (c.1 0) = ((decodeRay c).index 0 : ℝ) * fullTurn at h1
      have h2 : (c.1 0 - fracTurn (c.1 0)) / fullTurn = ((decodeRay c).index 0 : ℝ) := by
        rw [div_eq_iff (by unfold fullTurn; positivity : (fullTurn : ℝ) ≠ 0)]
        exact h1
      rw [h2, Int.floor_intCast]
    have h2 : Measurable fun c : PathCode => (decodeRay c).index 0 := by
      rw [e1]
      have h0 : Measurable fun c : PathCode => c.1 0 :=
        (continuous_eval_const 0).measurable.comp measurable_fst
      have hfr : Measurable fracTurn := by
        unfold fracTurn cis
        exact Complex.measurable_arg.comp
          (by fun_prop : Continuous fun w : ℝ => Complex.exp ((w : ℂ) * Complex.I)).measurable
      exact Int.measurable_floor.comp ((h0.sub (hfr.comp h0)).div_const _)
    exact h2.comp (hcode 0)
  let k : Ω' → ℤ := fun d => -((decodeRay (code 0 d)).index 0) - J0 d
  have hkm : Measurable k := hidx.neg.sub hJ0
  -- a measurable form of the three data
  have hpick : ∀ {E : Type} [MeasurableSpace E] (F : ℤ → Ω' → E), (∀ j, Measurable (F j)) →
      ∀ i : Ω' → ℤ, Measurable i → Measurable fun d => F (i d) d := by
    intro E _ F hF i hi
    have hu : Measurable fun q : ℤ × Ω' => F q.1 q.2 := measurable_from_prod_countable_right hF
    exact hu.comp (hi.prodMk measurable_id)
  let A : Ω' → Ray := fun d => groundOf (decodeRay (code 0 d))
  let B : Ω' → Ray := fun d n => ((decodeRay (code 1 d)).addIndex (J1 d + k d)).sequence n
  let C : Ω' → PlaneField := fun d => shift (h' d) ((k d : ℝ)*p.r)
  have hA : Measurable A := measurable_pi_iff.2 fun n =>
    (measurable_groundOf_decode n).comp (hcode 0)
  have hB : Measurable B := measurable_pi_iff.2 fun n =>
    hpick (fun j d => ((decodeRay (code 1 d)).addIndex j).sequence n)
      (fun j => (ConicCanonical.measurable_turned j n).comp (hcode 1)) _ (hJ1.add hkm)
  have hC : Measurable C :=
    hpick (fun j d => shift (h' d) ((j : ℝ)*p.r))
      (fun j => (N25_2.measurable_add_fld _).comp hh') _ hkm
  have hF : Measurable fun d => (A d, B d, C d) := hA.prodMk (hB.prodMk hC)
  have hae : ∀ᵐ d ∂P', ((γ' d 0).ground, (γ' d 0).companion (γ' d 1),
      (γ' d 0).groundField p (h' d)) = (A d, B d, C d) := by
    filter_upwards [h0, h1] with d ⟨e0, t0⟩ ⟨e1, _⟩
    have hA' : (γ' d 0).ground = A d := ground_of_sample t0 e0
    have hk' : (γ' d 0).groundIndex = k d := by
      have h2 : (γ' d 0).addIndex (γ' d 0).groundIndex = A d := hA'
      generalize (γ' d 0).groundIndex = g at h2 ⊢
      rw [e0, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex] at h2
      set e := decodeRay (code 0 d) with he
      have key : ∀ j : ℤ, (((e.addIndex j).sequence 0).U 0) =
          (e.sequence 0).U 0 + (j : ℝ)*fullTurn := fun j => rfl
      have h3 : ((e.addIndex (J0 d + g)).sequence 0).U 0 =
          ((e.addIndex (-(e.index 0))).sequence 0).U 0 :=
        congrArg (fun f : PlaneRay => f.U 0) (congrFun h2 0)
      rw [key, key, add_right_inj] at h3
      have h4 := mul_right_cancel₀ (by unfold fullTurn; positivity : (fullTurn : ℝ) ≠ 0) h3
      have h5 : J0 d + g = -(e.index 0) := by exact_mod_cast h4
      show g = -(e.index 0) - J0 d
      omega
    refine Prod.ext hA' (Prod.ext ?_ ?_)
    · change (γ' d 1).addIndex (γ' d 0).groundIndex = B d
      rw [hk', e1]
      funext n
      rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    · change shift (h' d) (((γ' d 0).groundIndex : ℝ)*p.r) = C d
      rw [hk']
  have hside : ∀ᵐ x ∂P, (A (c x), B (c x), C (c x)) = ((γ x 0).ground,
      (γ x 0).companion (γ x 1), (γ x 0).groundField p (h x)) := by
    rw [hP'] at hae
    filter_upwards [ae_of_ae_map hcm hae, hce] with x hx hy
    rw [← hx, hy.1, hy.2]
  rw [Measure.map_congr hae, hP',
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hcm]
  exact Measure.map_congr hside

end IGBlueprint.Lib.N34_4
