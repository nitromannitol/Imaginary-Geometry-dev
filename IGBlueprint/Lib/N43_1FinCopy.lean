import IGBlueprint.Lib.N43_1FinBrc
import IGBlueprint.Lib.N43_1FinTwin
import IGBlueprint.Lib.N43_1FinFam
import IGBlueprint.Lib.N8_1FinMart

/-!
# Node 43.1: equal conditional copies are functions of the field

`factor_of_copies`: if two members of a conditionally independent family are almost surely equal,
they are a measurable function of the observation. `shift_of_bare`: two consistent
sequences of stopped rays which agree without lifts differ by one shift of the lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
open IGBlueprint.Lib.N26_1Fin (bare)
open IGBlueprint.Lib.N25_1Fin (Rg)

/-- **Equal conditional copies are functions of the observation.** -/
theorem factor_of_copies {Ω X Y Z ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Y} {G : Ω → ι → X} (hI : IndependentOver P h G) {i j : ι} (hij : i ≠ j)
    (heq : ∀ᵐ x ∂P, G x i = G x j) {c : X → Z} (hc : Measurable c) :
    ∃ g : Y → Z, Measurable g ∧ ∀ᵐ x ∂P, c (G x i) = g (h x) := by
  obtain ⟨K, hK, hind⟩ := hI
  refine known_factor (P := P) (F := h) (M := fun x => c (G x i)) fun B hB => ?_
  set A : Set X := c ⁻¹' B with hA
  have hAm : MeasurableSet A := hc hB
  set S : ι → Set (ι → X) := fun l => {z | z l ∈ A} with hS
  have hSm : ∀ l, MeasurableSet (S l) := fun l => measurable_pi_apply l hAm
  have hsym : ∀ {l l' : ι}, (∀ᵐ x ∂P, G x l = G x l') → ∀ᵐ y ∂P.map h, K y (S l ∩ (S l')ᶜ) = 0 := by
    intro l l' hl
    have hB : MeasurableSet (S l ∩ (S l')ᶜ) := (hSm l).inter (hSm l').compl
    have h2 := hK.2.2.2.2 univ _ MeasurableSet.univ hB
    have h3 : P {ω | h ω ∈ univ ∧ G ω ∈ S l ∩ (S l')ᶜ} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hl] with x hx h4
      exact h4.2.2 (show G x l' ∈ A by rw [← hx]; exact h4.2.1)
    rw [h3, preimage_univ, Measure.restrict_univ,
      ← lintegral_map' (f := fun y => K y (S l ∩ (S l')ᶜ))
        ((Measure.measurable_coe hB).comp_aemeasurable hK.2.2.1) hK.1] at h2
    exact (lintegral_eq_zero_iff' ((Measure.measurable_coe hB).comp_aemeasurable hK.2.2.1)).1 h2.symm
  have h1 : ∀ᵐ y ∂P.map h, ∀ᵐ z ∂K y, (z i ∈ A ↔ z j ∈ A) := by
    filter_upwards [hsym heq, hsym (heq.mono fun _ h => h.symm)] with y h2 h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, measure_eq_zero_iff_ae_notMem.1 h3] with z h4 h5
    exact ⟨fun h => by_contra fun h' => h4 ⟨h, h'⟩, fun h => by_contra fun h' => h5 ⟨h, h'⟩⟩
  have h01 : ∀ᵐ y ∂P.map h, K y (S i) = 0 ∨ K y (S i) = 1 := by
    filter_upwards [h1, hind, hK.2.2.2.1] with y h2 h3 h4
    have e1 : K y (S i ∩ S j) = K y (S i) := measure_congr (by
      filter_upwards [h2] with z hz
      exact propext ⟨fun h => h.1, fun h => ⟨h, hz.1 h⟩⟩)
    have e2 : K y (S j) = K y (S i) := measure_congr (by
      filter_upwards [h2] with z hz
      exact propext hz.symm)
    have e3 : K y (S i ∩ S j) = K y (S i) * K y (S j) :=
      (h3.indepFun hij).measure_inter_preimage_eq_mul A A hAm hAm
    rw [e1, e2] at e3
    have h5 : K y (S i) ≠ ⊤ := measure_ne_top _ _
    rcases eq_or_ne (K y (S i)) 0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ?_
      have := (ENNReal.mul_right_inj h0 h5).1 ((mul_one _).trans e3)
      exact this.symm
  set K' := hK.2.2.1.mk K with hK'
  have hKm : Measurable K' := hK.2.2.1.measurable_mk
  have hKe : K =ᵐ[P.map h] K' := hK.2.2.1.ae_eq_mk
  have hF : AEMeasurable h P := hK.1
  refine ⟨{y | K' y (S i) = 1}, (Measure.measurable_coe (hSm i)).comp hKm (measurableSet_singleton _), ?_⟩
  set C : Set Y := {y | K' y (S i) = 1} with hC
  have hCm : MeasurableSet C := (Measure.measurable_coe (hSm i)).comp hKm (measurableSet_singleton _)
  have q1 : P {x | h x ∈ C ∧ G x ∈ (S i)ᶜ} = 0 := by
    rw [hK.2.2.2.2 C _ hCm (hSm i).compl]
    refine (lintegral_congr_ae (g := fun _ => 0)
      ((ae_restrict_iff'₀ (hF.nullMeasurable hCm)).2 ?_)).trans lintegral_zero
    · filter_upwards [ae_of_ae_map hF hKe, ae_of_ae_map hF hK.2.2.2.1] with x h2 h3 h4
      rw [prob_compl_eq_zero_iff (hSm i), h2]
      exact h4
  have q2 : P {x | h x ∈ Cᶜ ∧ G x ∈ S i} = 0 := by
    rw [hK.2.2.2.2 _ _ hCm.compl (hSm i)]
    refine (lintegral_congr_ae (g := fun _ => 0)
      ((ae_restrict_iff'₀ (hF.nullMeasurable hCm.compl)).2 ?_)).trans lintegral_zero
    · filter_upwards [ae_of_ae_map hF hKe, ae_of_ae_map hF h01] with x h2 h3 h4
      exact h3.resolve_right fun h5 => h4 (show K' (h x) (S i) = 1 by rw [← h2]; exact h5)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 q1, measure_eq_zero_iff_ae_notMem.1 q2] with x h2 h3
  constructor
  · intro h4
    by_contra h5
    exact h3 ⟨h5, h4⟩
  · intro h4
    by_contra h5
    exact h2 ⟨h4, h5⟩

variable {p : Seed} {V : Window}

/-- **Two sequences of stopped rays which agree without lifts differ by one shift.** -/
theorem shift_of_bare {γ γ' : Ray} (h : Rg p V γ) (h' : Rg p V γ')
    (he : ∀ n, bare (exhauster V n) (γ n) = bare (exhauster V n) (γ' n)) :
    ∃ j : ℤ, γ' = γ.addIndex j := by
  have key : ∀ n, ∃ j : ℤ, γ' n = (γ n).addIndex j := fun n => by
    set W := exhauster V n
    have hT : (γ n).exitTime W = (γ' n).exitTime W := by
      rw [← N26_1Fin.bare_exit (h.adm n).leaves, ← N26_1Fin.bare_exit (h'.adm n).leaves, he n]
    set T := (γ n).exitTime W with hTd
    have h1 : ∀ s, fracTurn ((γ n).U T) + ((γ n).U (min s T) - (γ n).U T) =
        fracTurn ((γ' n).U T) + ((γ' n).U (min s T) - (γ' n).U T) := fun s => by
      have h2 := congrArg (fun e : PlaneRay => e.U s) (he n)
      change fracTurn ((γ n).U T) + ((γ n).U (min s T) - (γ n).U T) =
        fracTurn ((γ' n).U ((γ' n).exitTime W)) +
          ((γ' n).U (min s ((γ' n).exitTime W)) - (γ' n).U ((γ' n).exitTime W)) at h2
      rwa [← hT] at h2
    have e1 : (γ n).absolute T = γ n := (h.cons n).1.2.2
    have e2 : (γ' n).absolute T = γ' n := by rw [hT]; exact (h'.cons n).1.2.2
    have e3 : (bare W (γ n)).X = (bare W (γ' n)).X := by rw [he n]
    have e4 : (bare W (γ n)).η = (bare W (γ' n)).η := by rw [he n]
    have e3' : ((γ n).absolute T).X = ((γ' n).absolute T).X := by
      change (γ n).X ∘ min T = (γ' n).X ∘ min ((γ' n).exitTime W) at e3
      rw [← hT] at e3; exact e3
    have e4' : ((γ n).absolute T).η = ((γ' n).absolute T).η := by
      change (γ n).η ∘ min T = (γ' n).η ∘ min ((γ' n).exitTime W) at e4
      rw [← hT] at e4; exact e4
    rw [e1, e2] at e3' e4'
    have eU : ∀ s, (γ n).U s = (γ n).U (min s T) := fun s => by
      have := congrArg (fun e : PlaneRay => e.U s) e1
      change (γ n).U (min T s) = _ at this
      rw [min_comm]; exact this.symm
    have eU' : ∀ s, (γ' n).U s = (γ' n).U (min s T) := fun s => by
      have := congrArg (fun e : PlaneRay => e.U s) e2
      change (γ' n).U (min T s) = _ at this
      rw [min_comm]; exact this.symm
    obtain ⟨a, ha⟩ := exists_turn ((γ n).U T)
    obtain ⟨b, hb⟩ := exists_turn ((γ' n).U T)
    refine ⟨b - a, ?_⟩
    have hU : (γ' n).U = ((γ n).addIndex (b - a)).U := funext fun s => by
      show (γ' n).U s = (γ n).U s + ((b - a : ℤ) : ℝ) * fullTurn
      have h3 := h1 s
      rw [← eU, ← eU'] at h3
      push_cast
      linarith
    calc γ' n = ⟨(γ' n).U, (γ' n).X, (γ' n).η⟩ := rfl
      _ = (γ n).addIndex (b - a) := by rw [hU, ← e3', ← e4']; rfl
  choose j hj using key
  have hfull : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hstep : ∀ n, j (n + 1) = j n := fun n => by
    have h1 : γ' n = (γ n).addIndex (j (n + 1)) := by
      rw [← (h'.cons n).2, hj (n + 1), N25_1Fin.exitRay_addIndex, (h.cons n).2]
    rw [hj n] at h1
    have h2 := congrArg (fun e : PlaneRay => e.U 0) h1
    change (γ n).U 0 + (j n : ℝ) * fullTurn = (γ n).U 0 + (j (n + 1) : ℝ) * fullTurn at h2
    have h3 := mul_right_cancel₀ hfull.ne' (add_left_cancel h2)
    exact_mod_cast h3.symm
  refine ⟨j 0, funext fun n => ?_⟩
  have : j n = j 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
  rw [hj n, this]
  rfl

end IGBlueprint.Lib.N43_1Fin
