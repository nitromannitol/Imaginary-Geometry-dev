import IGBlueprint.Lib.N11_4SglInt
import IGBlueprint.Lib.N11_4ShlMsr

/-! # Node 11.4, the middle of a walk, `MarkStep`: the sum over the strokes

`int_two`: two functions of the state of the cursor and of the stroke have the same integral over the event that the pass is alive at `n` if they have the same
integral over every stroke. `glue`: the equation of the strong Markov property from countably many almost disjoint events. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sgl
open IGBlueprint.Lib.N8_1Fin (Reg st)

/-- **Equality over the strokes gives equality over the pass.** -/
theorem int_two {k : ℝ} {t : Side} {w : Wall} (hk : ordinary k) (hw : w.valid) {E₁ E₂ : Cst × Curve → ℝ≥0∞} (m₁ : Measurable E₁) (m₂ : Measurable E₂)
    (h0 : ∀ x : Cst × Curve, ¬x.1.2.1.ready → E₁ x = E₂ x)
    (hc : ∀ (c : Cursor) (h : HField), N11_4Sdg.Runs k t w c → St k t w h c → c.w.ready →
      ∫⁻ a, E₁ (st c, pth a) ∂stageLaw k c.w = ∫⁻ a, E₂ (st c, pth a) ∂stageLaw k c.w) (n : ℕ) :
    ∫⁻ h in lv k t w n, E₁ (sn k t w n h) ∂(passWord k t w).field k = ∫⁻ h in lv k t w n, E₂ (sn k t w n h) ∂(passWord k t w).field k := by
  have I := ind (t := t) hk hw n
  have step : ∀ E : Cst × Curve → ℝ≥0∞, Measurable E → ∫⁻ h in lv k t w n, E (sn k t w n h) ∂(passWord k t w).field k =
      ∫⁻ h in lv k t w n, ∫⁻ g, E (st (pc k t w h n), pth (smp k ((pc k t w h n).w, g))) ∂kap Unit k n (obs k t (fun _ => ()) (fun _ => w) id n h)
        ∂(passWord k t w).field k := fun E hE => by
    have e := I.law.test (fun q => E (rdn k n q)) (hE.comp (meas_rdn k n))
    simp only [rdn_eq] at e
    exact e
  rw [step _ m₁, step _ m₂]
  refine lintegral_congr_ae ((ae_restrict_iff'₀ I.nul).2 ?_)
  filter_upwards [ae_nice (t := t) hk hw] with h hN ha
  have hS := hN.st hk hw (n := n) ha
  have hR := hN.runs hk hw n ha
  rw [kap_eq hk hS]
  by_cases hr : (pc k t w h n).w.ready
  · have ms : Measurable fun g : HField => smp k ((pc k t w h n).w, g) := (measurable_smp k).comp (measurable_const.prodMk measurable_id)
    have mE : ∀ E : Cst × Curve → ℝ≥0∞, Measurable E → ∫⁻ g, E (st (pc k t w h n), pth (smp k ((pc k t w h n).w, g))) ∂(pc k t w h n).w.field k =
        ∫⁻ a, E (st (pc k t w h n), pth a) ∂stageLaw k (pc k t w h n).w := fun E hE => by
      have m1 : Measurable fun a : Stage => E (st (pc k t w h n), pth a) := hE.comp (measurable_const.prodMk measurable_pth)
      rw [← smp_stage hk hr, lintegral_map m1 ms]
    rw [mE _ m₁, mE _ m₂]
    exact hc _ h hR hS hr
  · exact lintegral_congr fun g => h0 _ hr

/-- **The equation from the parts.** `N n`: the walk comes through the point `q n` within the stroke `n`; `M n`: then it goes on as asked. -/
theorem glue {Ω Y Q : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Q] {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : Ω → Y} (hC : AEMeasurable C μ) {N M : ℕ → Set Ω} {q : ℕ → Ω → Q} (hN : ∀ n, NullMeasurableSet (N n) μ)
    (hM : ∀ n, NullMeasurableSet (N n ∩ M n) μ) (hq : ∀ n, AEMeasurable (q n) (μ.restrict (N n)))
    (hd : ∀ᵐ x ∂μ, ∀ n m, x ∈ N n → x ∈ N m → n = m) {S : Set Q} {Λ : Measure Q}
    {A₁ : Set Q → Set Y} {A₂ : Set Y} (h1 : ∀ E, MeasurableSet E → ∀ᵐ x ∂μ, C x ∈ A₁ E ↔ ∃ n, x ∈ N n ∧ q n x ∈ E)
    (h2 : ∀ᵐ x ∂μ, C x ∈ A₂ ↔ ∃ n, x ∈ N n ∧ x ∈ M n) (hΛ : ∀ E, MeasurableSet E → μ.map C (A₁ E) = Λ (S ∩ E))
    {f : Q → ℝ≥0∞} (hf : Measurable f) (hn : ∀ n, μ (N n ∩ M n) = ∫⁻ x in N n, f (q n x) ∂μ) : μ.map C A₂ = ∫⁻ z in S, f z ∂Λ := by
  have part : ∀ E, MeasurableSet E → ∀ n, NullMeasurableSet (N n ∩ q n ⁻¹' E) μ ∧ μ (N n ∩ q n ⁻¹' E) = ((μ.restrict (N n)).map (q n)) E := fun E hE n => by
    have a1 : NullMeasurableSet (q n ⁻¹' E) (μ.restrict (N n)) := (hq n).nullMeasurableSet_preimage hE
    refine ⟨?_, ?_⟩
    · rw [inter_comm]
      exact (nullMeasurableSet_restrict (hN n)).1 a1
    · rw [Measure.map_apply_of_aemeasurable (hq n) hE, Measure.restrict_apply₀ a1, inter_comm]
  have total : ∀ {A : Set Y} {W : ℕ → Set Ω}, (∀ᵐ x ∂μ, C x ∈ A ↔ ∃ n, x ∈ N n ∩ W n) → (∀ n, NullMeasurableSet (N n ∩ W n) μ) →
      μ.map C A = ∑' n, μ (N n ∩ W n) := fun {A W} h hW => by
    have e : C ⁻¹' A =ᵐ[μ] ⋃ n, N n ∩ W n := h.mono fun x hx => propext (hx.trans mem_iUnion.symm)
    rw [map_set hC ((NullMeasurableSet.iUnion hW).congr e.symm), measure_congr e]
    exact sum_set hW (hd.mono fun x hx n m a b => hx n m a.1 b.1)
  have e1 : Λ.restrict S = Measure.sum fun n => (μ.restrict (N n)).map (q n) := by
    refine Measure.ext fun E hE => ?_
    rw [Measure.restrict_apply hE, inter_comm, ← hΛ E hE, Measure.sum_apply _ hE, total (W := fun n => q n ⁻¹' E) (h1 E hE) fun n => (part E hE n).1]
    exact tsum_congr fun n => (part E hE n).2
  rw [total h2 hM, e1, lintegral_sum_measure]
  exact tsum_congr fun n => (hn n).trans (lintegral_map' hf.aemeasurable (hq n)).symm

end IGBlueprint.Lib.N11_4Shl
