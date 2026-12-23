import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N27_5FinOrd
import IGBlueprint.Lib.N28_4FinHist
import IGBlueprint.Lib.N27_1FinUni

/-!
# Node 27.3, piece K9: the record of a ray stopped at `min q e`

`e` is the exit time with a fixed number. The record at this stop is read from the record at the fixed
time `q` (`history_min`); so the stop is `Ray.individual` and its record is measurable. `trials_of`:
the second clause of 27.1 for a choice of a time and of helpers which is a function of the recorded path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_3K9

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N25_1Fin (Rg)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : Window} {γ : Ray} {X : Ω → Ray} {p : Seed}

theorem level_absolute (h : N25_6Fin.Walks V γ) (q : ℝ) (n i : ℕ) :
    (γ i).absolute (min q (Ray.endTime V γ n)) = (γ (min i n)).absolute q := by
  have h1 : ∀ m s, (γ m).absolute s = (γ m).absolute (min s (Ray.endTime V γ m)) := fun m s => by
    conv_lhs => rw [← h.frozen m]
    exact absolute_absolute_min _ _ _
  rcases le_total i n with hin | hin
  · rw [min_eq_left hin, h1 i, h1 i q, min_assoc, min_eq_right (h.past hin).1]
  · rw [min_eq_right hin, ← N27_1Fin.past_absolute h hin (min_le_right _ _), ← h1]

/-- The record at the smaller of `q` and an exit time is read from the record at `q`. -/
theorem history_min (h : N25_6Fin.Walks V γ) (q : ℝ) (n : ℕ) :
    Ray.history V γ (min q (Ray.endTime V γ n)) = fun i => Ray.history V γ q (min i n) := by
  have h0 := (h.past (Nat.zero_le n)).1
  funext i
  unfold Ray.history
  rw [level_absolute h, min_assoc, min_eq_right h0]

theorem good_of (h : Rg p V γ) (n : ℕ) : γ n ∈ Good := (h.adm n).good

theorem aem_history (hX : AEMeasurable X P) (hg : ∀ᵐ x ∂P, ∀ n, X x n ∈ Good) (q : ℝ) :
    AEMeasurable (fun x => Ray.history V (X x) q) P := by
  suffices h : ∀ Y : Ω → Ray, Measurable Y → (∀ᵐ x ∂P, ∀ n, Y x n ∈ Good) →
      AEMeasurable (fun x => Ray.history V (Y x) q) P by
    refine (h (hX.mk X) hX.measurable_mk ?_).congr ?_
    · filter_upwards [hg, hX.ae_eq_mk] with x h1 h2
      rw [← h2]; exact h1
    · filter_upwards [hX.ae_eq_mk] with x h2
      rw [h2]
  intro Y hY hg'
  by_cases hV : V = ⊤
  · rw [hV]; exact N28_4Fin.aemeasurable_history hY hg' q
  · refine ⟨fun x i => (onGood (fun e => e.absolute q) (Y x i)).addIndex (-0), ?_, ?_⟩
    · refine measurable_pi_iff.2 fun i => measurable_addIndexP.comp (measurable_const.prodMk
        ((measurable_onGood (f := fun e : PlaneRay => e.absolute q) (measurable_absolute q)).comp
          ((measurable_pi_apply i).comp hY)))
    · filter_upwards [hg'] with x hx
      funext i
      unfold Ray.history
      rw [ite_eq_right hV, onGood_eq (f := fun e : PlaneRay => e.absolute q) (hx i)]

theorem aem_endTime (hX : AEMeasurable X P) (hg : ∀ᵐ x ∂P, ∀ n, X x n ∈ Good) (n : ℕ) :
    AEMeasurable (fun x => Ray.endTime V (X x) n) P := by
  have h1 := (measurable_onGood (f := fun e : PlaneRay => e.exitTime (exhauster V n))
    (measurable_exitTime (exhauster V n))).comp_aemeasurable
    ((measurable_pi_apply n).comp_aemeasurable hX)
  refine h1.congr ?_
  filter_upwards [hg] with x hx
  exact onGood_eq (f := fun e : PlaneRay => e.exitTime (exhauster V n)) (hx n)

theorem endTime_le_iff (h : N25_6Fin.Walks V γ) (n : ℕ) (t : ℝ) :
    Ray.endTime V γ n ≤ t ↔ (γ n).η t ∉ points (exhauster V n) := by
  constructor
  · intro h1
    have h2 : (γ n).η t = (γ n).η (Ray.endTime V γ n) := by
      conv_lhs => rw [← h.frozen n]
      show (γ n).η (min _ t) = _
      rw [min_eq_left h1]
    rw [h2]; exact (h.cons n).1.1
  · intro h1
    by_contra h2
    exact h1 ((h.cons n).1.2.1 t (not_le.1 h2))

variable (hX : AEMeasurable X P) (hr : ∀ᵐ x ∂P, Rg p V (X x)) (q : ℝ) (n : ℕ)
include hX hr

theorem individual_min : Ray.individual V P X fun x => min q (Ray.endTime V (X x) n) := by
  have hg : ∀ᵐ x ∂P, ∀ n, X x n ∈ Good := hr.mono fun x hx => good_of hx
  refine ⟨⟨aemeasurable_const.min (aem_endTime hX hg n), fun t => ?_⟩,
    ae_of_all _ fun x => ⟨n, min_le_right _ _⟩⟩
  by_cases hqt : q ≤ t
  · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun x =>
      ⟨fun _ => trivial, fun _ => (min_le_left _ _).trans hqt⟩⟩
  · let B : Set Ray := {y | (y n).η t ∉ points (exhauster V n)}
    have hB : MeasurableSet B := ((measurable_rayη t).comp (measurable_pi_apply n))
      (exhauster V n).isOpen.measurableSet.compl
    refine ⟨(fun x => Ray.history V (X x) t) ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
    filter_upwards [hr] with x hx
    have hw := walks_of_rg hx
    show min q (Ray.endTime V (X x) n) ≤ t ↔ (X x n).η (min t t) ∉ points (exhauster V n)
    rw [min_self, ← endTime_le_iff hw, min_le_iff]
    exact ⟨fun h => h.resolve_left hqt, Or.inr⟩

theorem aem_record : AEMeasurable
    (Ray.markedRecord V X fun x => min q (Ray.endTime V (X x) n)) P := by
  have hg : ∀ᵐ x ∂P, ∀ n, X x n ∈ Good := hr.mono fun x hx => good_of hx
  refine (aemeasurable_const.min (aem_endTime hX hg n)).prodMk ?_
  have h1 : Measurable fun (y : Ray) (i : ℕ) => y (min i n) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine (h1.comp_aemeasurable (aem_history (V := V) hX hg q)).congr ?_
  filter_upwards [hr] with x hx
  exact (history_min (walks_of_rg hx) q n).symm

omit hX hr

variable {b : Background} {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {δ : Ω → ℕ → Ray}

/-- **Trials for a choice made by the recorded path.** -/
theorem trials_of (hS : ShrinkingTrials k) (hF : OrdinaryFamily b k P z (fun _ => θ) h δ) (T₀ : ℝ) (n₀ : ℕ)
    {f : (ℝ → ℂ) → ℝ} {g : (ℝ → ℂ) → ℕ → ℕ} (hf : Measurable f) (hg : Measurable g) (e : Side) :
    ∀ᵐ x ∂P, T₀ ≤ Ray.endTime (around b.U (z 0)) (δ x 0) n₀ →
      let a := fun j => Passage.ray b.U (z j) (δ x j) k θ
      let y : ℝ → ℂ := fun t => (δ x 0 n₀).η (min T₀ t) + z 0
      f y < T₀ → (a 0).isolatedIn ((a 0).I ∩ Iic T₀) (f y) → (a 0).pos (f y) ≠ z 0 →
        Function.Injective (z ∘ g y) → (∀ n, g y n ≠ 0) → (a 0).approaching (f y) e (z ∘ g y) →
        ∀ O ∈ 𝓝 ((a 0).pos (f y)), ∃ᶠ n in atTop, (a 0).trial (a (g y n)) k e T₀ O := by
  have hs := hF.2.2.2.2.1 0
  have hr := N43_1Fin.ae_rg_one (N26_1Fin.flow_good k hF.1) hF.2.1 hs
  let ζ : Ray → ℝ → ℂ := fun H t => (H n₀).η t + z 0
  have hζ : Measurable ζ := measurable_pi_iff.2 fun t =>
    ((measurable_rayη t).comp (measurable_pi_apply n₀)).add_const _
  let T : Ω → ℝ := fun x => min T₀ (Ray.endTime (around b.U (z 0)) (δ x 0) n₀)
  have h1 := hS b P z θ h δ hF T
    (fun x => f (ζ (Ray.history (around b.U (z 0)) (δ x 0) (T x))))
    (fun x => g (ζ (Ray.history (around b.U (z 0)) (δ x 0) (T x)))) e
    (individual_min hs.2.1 hr T₀ n₀)
    ⟨aem_record hs.2.1 hr T₀ n₀, fun y => (f (ζ y.2), g (ζ y.2)),
      (hf.comp (hζ.comp measurable_snd)).prodMk (hg.comp (hζ.comp measurable_snd)), ae_of_all _ fun _ => rfl⟩
  filter_upwards [h1] with x hx hT
  have hT' : T x = T₀ := min_eq_left hT
  dsimp only at hx ⊢
  rw [hT'] at hx
  exact hx

end IGBlueprint.Lib.N27_3K9
