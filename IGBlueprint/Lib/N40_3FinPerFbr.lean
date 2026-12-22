import IGBlueprint.Lib.N40_3FinPerKer
import IGBlueprint.Lib.N27_1FinCond

/-!
# Node 40.3: the fibres of a run over its state

`sc`, `sd`: a state is read from a point of a standard Borel space. `exists_fib`: the conditional law given this code; its
fibres have a constant state, and null sets of the pair at a fixed state are null in the fibres.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem GivenL)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

/-- The codes of states. -/
abbrev Sc := (ℚ → ℝ) × (ℚ → ℝ) × ℝ × ℝ × (ℕ → ℝ)

def sc (y : St) : Sc := (fun q => y.1 q, fun q => y.2.1 q, y.2.2.1, y.2.2.2.2.w, fun i => pl y.2.2.2.2 i)

def sd (S : List (ℝ × ℤ)) (c : Sc) : St := (dq c.1, dq c.2.1, c.2.2.1, [], wd S c.2.2.2.1 c.2.2.2.2)

theorem measurable_sc : Measurable sc := by
  have hw : Measurable fun z : St => z.2.2.2.2 := measurable_snd.snd.snd.snd
  exact (Measurable.of_eval fun q => measurable_eval_real measurable_fst _).prodMk
    ((Measurable.of_eval fun q => measurable_eval_real measurable_snd.fst _).prodMk
      (measurable_snd.snd.fst.prodMk ((RMk.measurable_cw.comp hw).prodMk
        (Measurable.of_eval fun i => (measurable_pl i).comp hw))))

theorem measurable_sd : Measurable (sd S) := by
  have h2 : ∀ i : ℕ, Measurable fun c : Sc => c.2.2.2.2 i := fun i => (measurable_pi_apply i).comp measurable_snd.snd.snd.snd
  exact (measurable_dq.comp measurable_fst).prodMk ((measurable_dq.comp measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.prodMk (measurable_const.prodMk (measurable_wdS S measurable_snd.snd.snd.fst h2))))

theorem sd_sc {y : St} {e : PlaneRay} (h : Held S j y e) (hX : Continuous e.X) : sd S (sc y) = st0 y :=
  Prod.ext (dq_eq (Held.cont_U h)) (Prod.ext (dq_eq (Held.cont_X h hX)) (Prod.ext rfl (Prod.ext rfl (eq_wd h.shp).symm)))

/-- The fibres of a conditional law have a constant label. -/
theorem fib_const {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] {J : Measure Ω}
    [IsProbabilityMeasure J] {y : Ω → Y} (hy : Measurable y) {κ : Kernel Y Ω} [IsMarkovKernel κ]
    (hκ : GivenL J y id κ) : ∀ᵐ x ∂J, ∀ᵐ x' ∂κ (y x), y x' = y x := by
  have hD : MeasurableSet {z : Y × Ω | y z.2 = z.1}ᶜ :=
    (measurableSet_eq_fun (hy.comp measurable_snd) measurable_fst).compl
  have h1 := hκ.map_eq
  have h2 : (J.map y ⊗ₘ κ) {z : Y × Ω | y z.2 = z.1}ᶜ = 0 := by
    rw [← h1, Measure.map_apply (hy.prodMk measurable_id) hD]
    have : (fun ω => (y ω, id ω)) ⁻¹' {z : Y × Ω | y z.2 = z.1}ᶜ = ∅ := by
      ext ω; simp
    rw [this, measure_empty]
  rw [Measure.compProd_apply hD] at h2
  have h3 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hD)).1 h2
  filter_upwards [ae_of_ae_map hy.aemeasurable h3] with x hx
  exact ae_iff.2 hx

variable {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {Φ : Ω → St × DiskPair}

/-- **The fibres of the run over its state.** -/
theorem exists_fib (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) (hJ : StdAe J) (hΦ : Measurable Φ)
    (h : ∀ M, Nul3 p S j M → ∀ᵐ x ∂J, Φ x ∉ M)
    (hg : ∀ᵐ x ∂J, (∃ e, Held S j (Φ x).1 e ∧ Continuous e.X) ∧ (Φ x).2.1 ∈ N21_3.Cset) :
    ∃ κ : Kernel Sc Ω, IsMarkovKernel κ ∧ Given J (fun x => sc (Φ x).1) id κ ∧
      ∀ᵐ x ∂J, (∀ᵐ x' ∂κ (sc (Φ x).1), sc (Φ x').1 = sc (Φ x).1) ∧
        ∀ N : Set DiskPair, (∀ᵐ d ∂dlaw p (Φ x).1.2.2.2.2, d ∉ N) → ∀ᵐ x' ∂κ (sc (Φ x).1), (Φ x').2 ∉ N := by
  obtain ⟨T, _, _, c, d, hc, hd, hdc⟩ := hJ
  have hne : Nonempty T := ⟨c (nonempty_of_isProbabilityMeasure J).some⟩
  have hy : Measurable fun x => sc (Φ x).1 := measurable_sc.comp hΦ.fst
  obtain ⟨κ, hκM, hκ⟩ := N24_2Fin.exists_givenL_code (P := J) (F := fun x => sc (Φ x).1) (G := id) hy measurable_id hc hd hdc
  refine ⟨κ, hκM, hκ.given, ?_⟩
  -- the triple with the state read from the code
  set Ψ : Ω → St × DiskPair := fun x => (sd S (sc (Φ x).1), (Φ x).2) with hΨ
  have mΨ : Measurable Ψ := (measurable_sd.comp hy).prodMk hΦ.snd
  have hΨe : ∀ᵐ x ∂J, sd S (sc (Φ x).1) = st0 (Φ x).1 := hg.mono fun x ⟨⟨e, h1, h2⟩, _⟩ => sd_sc h1 h2
  have h0 : ∀ y, sc (st0 y) = sc y := fun _ => rfl
  have hN : ∀ M, Nul3 p S j M → ∀ᵐ x ∂J, Ψ x ∉ M := fun M hM => by
    have m0 : Measurable fun z : St × DiskPair => (st0 z.1, z.2) :=
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk
        (measurable_const.prodMk measurable_fst.snd.snd.snd.snd)))).prodMk measurable_snd
    have h1 := h ((fun z : St × DiskPair => (st0 z.1, z.2)) ⁻¹' M) ⟨m0 hM.1, fun y ⟨e, hy⟩ =>
      hM.2 (st0 y) ⟨e, Held.st0 hy⟩⟩
    filter_upwards [h1, hΨe] with x h2 h3 h4
    refine h2 ?_
    show (st0 (Φ x).1, (Φ x).2) ∈ M
    rw [← h3]; exact h4
  set κ' : Kernel St Ω := κ.comap sc measurable_sc with hκ'
  have hκ'M : IsMarkovKernel κ' := by rw [hκ']; infer_instance
  have h1 : GivenL J (fun x => (Ψ x).1) id κ' := hκ.coarsen (K' := κ') (g := sd S) measurable_sd (by
    filter_upwards [hΨe] with x hx
    rw [hκ', Kernel.comap_apply, hx, h0])
  filter_upwards [fib_ac hp hs mΨ hN h1, N27_1Fin.fibre_ae hκ.given hg, fib_const hy hκ, hΨe] with x a1 a2 a3 a4
  refine ⟨a3, fun N hN' => ?_⟩
  have h2 := a1 N (by rw [show (Ψ x).1 = st0 (Φ x).1 from a4]; exact hN')
  have h3 : κ' (Ψ x).1 = κ (sc (Φ x).1) := by
    rw [hκ', Kernel.comap_apply, show (Ψ x).1 = st0 (Φ x).1 from a4, h0]
  rw [h3] at h2
  filter_upwards [h2, a2] with x' b1 b2 using b1 b2.2

end IGBlueprint.Lib.N40_3Fin
