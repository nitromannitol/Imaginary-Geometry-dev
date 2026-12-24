import IGBlueprint.Lib.N48_3FinCelRdx

/-!
# Node 48.3, the last clause: random functions

`rec_fun`: a random function which is continuous on a set and whose values are read from a variable `f`, is a measurable function of `f` as a whole.
`fun_mod`: a version which is continuous at each point of the space. `pre_win_ae`: the preimage of a random window under a random chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib

section
variable {Ω Y X T : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [TopologicalSpace X] [FirstCountableTopology X]
  [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty T]

/-- **A random function is read from a variable** if its values are read and it is continuous. -/
theorem rec_fun {f : Ω → Y} {ψ : Ω → X → T} {S D : Set X} (hD : D ⊆ S) (hDc : D.Countable) (hDS : S ⊆ closure D)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (ψ ω) S) (hr : ∀ w ∈ D, Recovers P f fun ω => ψ ω w) (t₀ : T) :
    ∃ φ : Y → X → T, (∀ w, Measurable fun y => φ y w) ∧ (∀ y, ∀ w ∉ S, φ y w = t₀) ∧ ∀ᵐ ω ∂P, ∀ w ∈ S, φ (f ω) w = ψ ω w := by
  choose! u hu using fun w (hw : w ∈ D) => (hr w hw).2
  have h1 : ∀ w : X, ∃ d : ℕ → X, w ∈ S → (∀ n, d n ∈ D) ∧ Tendsto d atTop (𝓝 w) := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨d, h2, h3⟩ := mem_closure_iff_seq_limit.1 (hDS hw); exact ⟨d, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨fun _ => w, fun h => absurd h hw⟩
  choose d hd using h1
  refine ⟨fun y w => if w ∈ S then limUnder atTop fun n => u (d w n) y else t₀, fun w => ?_, fun y w hw => ite_eq_right hw, ?_⟩
  · by_cases hw : w ∈ S
    · simp only [ite_eq_left hw]
      exact measurable_limUnder fun n => (hu _ ((hd w hw).1 n)).1
    · simp only [ite_eq_right hw]; exact measurable_const
  · filter_upwards [hc, (ae_ball_iff hDc).2 fun w hw => (hu w hw).2] with ω h2 h3 w hw
    rw [ite_eq_left hw]
    refine Tendsto.limUnder_eq (((h2 w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hd w hw).2, .of_forall fun n => hD ((hd w hw).1 n)⟩)).congr fun n => ?_)
    exact (h3 _ ((hd w hw).1 n)).symm

/-- **A continuous version.** -/
theorem fun_mod {ψ : Ω → X → T} {S D : Set X} (hD : D ⊆ S) (hDc : D.Countable) (hDS : S ⊆ closure D)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (ψ ω) S) (hm : ∀ w ∈ D, AEMeasurable (fun ω => ψ ω w) P) (t₀ : T) :
    ∃ φ : Ω → X → T, (∀ ω, ContinuousOn (φ ω) S) ∧ (∀ w, Measurable fun ω => φ ω w) ∧ ∀ᵐ ω ∂P, ∀ w ∈ S, φ ω w = ψ ω w := by
  obtain ⟨φ, h1, -, h3⟩ := rec_fun (f := id) hD hDc hDS hc (fun w hw => ⟨aemeasurable_id, (hm w hw).mk, (hm w hw).measurable_mk, (hm w hw).ae_eq_mk.symm⟩) t₀
  obtain ⟨N, n1, n2, n3⟩ := exists_measurable_superset_of_null (ae_iff.1 (hc.and h3))
  have hN : ∀ ω ∉ N, ContinuousOn (ψ ω) S ∧ ∀ w ∈ S, φ ω w = ψ ω w := fun ω h => by
    by_contra h4; exact h (n1 h4)
  refine ⟨fun ω w => if ω ∈ N then t₀ else φ ω w, fun ω => ?_, fun w => Measurable.ite n2 measurable_const (h1 w), ?_⟩
  · by_cases hω : ω ∈ N
    · simp only [ite_eq_left hω]; exact continuousOn_const
    · simp only [ite_eq_right hω]; exact (hN ω hω).1.congr (hN ω hω).2
  · filter_upwards [compl_mem_ae_iff.2 n3] with ω h w hw
    rw [ite_eq_right h]; exact (hN ω h).2 w hw
end

/-- **The preimage of a random window.** -/
theorem pre_win_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ψ : Ω → ℂ → ℂ} {O : Ω → Window} (hc : ∀ᵐ ω ∂P, ContinuousOn (ψ ω) H)
    (hψ : ∀ w ∈ H, AEMeasurable (fun ω => ψ ω w) P) (hO : AEMeasurable O P) : AEMeasurable (fun ω => win {w | w ∈ H ∧ ψ ω w ∈ points (O ω)}) P := by
  obtain ⟨D, h1, h2, h3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace H).exists_countable_dense_subset
  obtain ⟨φ, p1, p2, p3⟩ := fun_mod h1 h2 h3 hc (fun w hw => hψ w (h1 hw)) (0 : ℂ)
  refine ⟨_, N48_2Fin.pre_win p1 (fun w _ => p2 w) hO.measurable_mk, ?_⟩
  filter_upwards [p3, hO.ae_eq_mk] with ω a b
  rw [← b]
  congr 1
  ext w
  exact and_congr_right fun hw => by rw [a w hw]

end IGBlueprint.Lib.N48_3Fin
