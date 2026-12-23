import IGBlueprint.Lib.N4_1AdaptStop

/-! # Node 4.1, fact 2: the image chain of an evolution is adapted

`main : AdaptedImage`. On a measurable event `G` of full probability the paths are regular, and
`ImageChainWith` is applied to each path up to the stop `exitT`. The clock, the image driver and
the derivatives of the transition map at `min t σ` are read by `measurable_at` with the σ-algebra
of the completed filtration at `t` and the driver stopped at `min t σ`. The image stage is
measurable because its driver at a fixed image time is the image driver at a measurable time (the
inverse clock) and its trace is read from its driver. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_1Adapt

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

/-! ### The inverse of a continuous clock -/

/-- The first time at which the clock reaches `v`, capped at the time `T`. -/
def inv (c : ℝ≥0 → ℝ≥0) (T v : ℝ≥0) : ℝ≥0 := sInf {u | min v (c T) ≤ c u}

theorem inv_spec {c : ℝ≥0 → ℝ≥0} (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0)
    (T v : ℝ≥0) : inv c T v ≤ T ∧ c (inv c T v) = min v (c T) ∧
      ∀ r, inv c T v ≤ r ↔ min v (c T) ≤ c r := by
  set Z := {u | min v (c T) ≤ c u} with hZ
  have hT : T ∈ Z := min_le_right v (c T)
  have hbd : BddBelow Z := ⟨0, fun _ _ => bot_le⟩
  have hZc : IsClosed Z := isClosed_le continuous_const hc
  have hmem : sInf Z ∈ Z := hZc.csInf_mem ⟨T, hT⟩ hbd
  refine ⟨csInf_le hbd hT, le_antisymm ?_ hmem, fun r => ⟨fun h => ?_, fun h => csInf_le hbd h⟩⟩
  · obtain ⟨u, hu, hcu⟩ : min v (c T) ∈ c '' Icc 0 T :=
      intermediate_value_Icc (zero_le (a := T)) hc.continuousOn ⟨by rw [h0]; exact bot_le, min_le_right _ _⟩
    rw [← hcu]
    exact hm (csInf_le hbd (show min v (c T) ≤ c u from hcu.ge))
  · exact (show min v (c T) ≤ c (sInf Z) from hmem).trans (hm h)

/-! ### The proof -/

/-- The empty stage. -/
def stage0 : Stage := ⟨⟨fun _ => 0, fun _ _ _ => 0, 0⟩, fun _ => 0⟩

/-- Regular paths of the evolution. -/
def GoodPath (w : Word) (a : Stage) : Prop := a.toDrive.frozen w ∧ a.generated ∧ a.W 0 = 0

/-- **Fact 2 of node 4.1: the image chain of an evolution is adapted.** -/
theorem main : IGBlueprint.Lib.N4_1Parts.AdaptedImage := by
  intro q N A B l r K hq hN hA hB _ hCh Ω mΩ P F X β hGood
  have hK : 0 < K := zero_lt_one.trans_le hCh.1
  have hE : N4_1Diff.Ev q A.word P F X β :=
    ⟨hGood.evol.1, ⟨hGood.evol.2, trivial⟩, hGood.reg.mono fun ω h => h.2.1⟩
  set FF := InteractingSLE.usualAugmentation F P with hFF
  -- the good event
  have hae : ∀ᵐ ω ∂P, GoodPath A.word (X ω) := by
    filter_upwards [hGood.reg, N4_1Diff.ae_path hE] with ω h1 h2
    exact ⟨h1.1, h1.2, h2.2.2⟩
  set G : Set Ω := (toMeasurable P {ω | ¬ GoodPath A.word (X ω)})ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : P Gᶜ = 0 := by
    rw [hGdef, compl_compl, measure_toMeasurable]; exact ae_iff.1 hae
  have hGg : ∀ ω ∈ G, GoodPath A.word (X ω) := fun ω hω => by
    by_contra hn; exact hω (subset_toMeasurable _ _ hn)
  have hGF : ∀ t, MeasurableSet[FF t] G := fun t => by
    have := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGm.compl hG0 t
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hG0
  -- the stop
  obtain ⟨m, hm⟩ := exists_nat_gt K
  set n : ℝ≥0 := (m : ℝ≥0) with hn
  have hnK : K < n := by rw [hn]; exact_mod_cast hm
  set σ : Ω → ℝ≥0 := exitT N A X n with hσdef
  have hσ : Stops P F σ := stops_exitT hN hA hE hGood.meas (hGood.reg.mono fun ω h => h.2) n
  -- the choice of the image chains
  have hex : ∀ ω, ∃ (b : Stage) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ), ω ∈ G →
      b.life = (s (σ ω) : ℝ≥0∞) ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.generated ∧
        ImageChart N A B l r K (X ω) b (σ ω) s f := fun ω => by
    by_cases hω : ω ∈ G
    · obtain ⟨h1, h2, h3⟩ := hGg ω hω
      obtain ⟨b, s, f, hb1, hb2, hb3, -, hb5, hb6⟩ := hCh.2 (X ω) (σ ω) h1.1 h3
        (N4_3Start.eta_continuous h2) h2 (exitT_le_life X n ω) (trace_exitT hN hA h2 n)
      exact ⟨b, s, f, fun _ => ⟨hb1, hb2, hb3, hb5, hb6⟩⟩
    · exact ⟨stage0, fun _ => 0, fun _ _ => 0, fun h => absurd h hω⟩
  choose b s₀ f₀ hb using hex
  set s : Ω → ℝ≥0 → ℝ≥0 := fun ω => if ω ∈ G then s₀ ω else fun _ => 0 with hs
  set f : Ω → ℝ≥0 → ℂ → ℂ := fun ω => if ω ∈ G then f₀ ω else fun _ _ => 0 with hf
  set Y : Ω → Stage := fun ω => if ω ∈ G then cutB (b ω) else stage0 with hY
  have hsG : ∀ ω ∈ G, s ω = s₀ ω := fun ω hω => by simp only [hs, hω, ite_true]
  have hfG : ∀ ω ∈ G, f ω = f₀ ω := fun ω hω => by simp only [hf, hω, ite_true]
  have hYG : ∀ ω ∈ G, Y ω = cutB (b ω) := fun ω hω => by simp only [hY, hω, ite_true]
  have hsG' : ∀ ω ∉ G, s ω = fun _ => 0 := fun ω hω => by simp only [hs, hω, ite_false]
  have hfG' : ∀ ω ∉ G, f ω = fun _ _ => 0 := fun ω hω => by simp only [hf, hω, ite_false]
  have hYG' : ∀ ω ∉ G, Y ω = stage0 := fun ω hω => by simp only [hY, hω, ite_false]
  have hch : ∀ ω ∈ G, ImageChart N A B l r K (X ω) (b ω) (σ ω) (s ω) (f ω) := fun ω hω => by
    rw [hsG ω hω, hfG ω hω]; exact (hb ω hω).2.2.2.2
  have hlife : ∀ ω ∈ G, (b ω).life = (s ω (σ ω) : ℝ≥0∞) := fun ω hω => by
    rw [hsG ω hω]; exact (hb ω hω).1
  have htop : ∀ ω ∈ G, (b ω).life ≠ ⊤ := fun ω hω => by
    rw [hlife ω hω]; exact ENNReal.coe_ne_top
  -- the closed driver
  set W : ℝ≥0 → Ω → ℝ := fun t => G.indicator fun ω => (X ω).W t with hWdef
  have hWG : ∀ ω ∈ G, ∀ t, W t ω = (X ω).W t := fun ω hω t => indicator_of_mem hω _
  have hWG' : ∀ ω ∉ G, ∀ t, W t ω = 0 := fun ω hω t => indicator_of_notMem hω _
  have hWc : ∀ ω, Continuous (W · ω) := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [hWG ω hω]; exact (hGg ω hω).1.1
    · simp only [hWG' ω hω]; exact continuous_const
  have hW0 : ∀ ω, W 0 ω = 0 := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hWG ω hω]; exact (hGg ω hω).2.2
    · exact hWG' ω hω 0
  have hWF : ∀ t, Measurable[FF t] (W t) := fun t =>
    measurable_closed (F := FF) (W := fun t ω => (X ω).W t) (ζ := fun ω => (X ω).life)
      (N4_1Diff.adaptedBefore_drv hE) (hGF 0) (fun ω hω => (hGg ω hω).1.1)
      (fun ω hω => (hGg ω hω).2.2) (fun ω hω t ht => ((hGg ω hω).1.2.2.2 t ht).1) t
  have hbW : ∀ ω ∈ G, Continuous (b ω).W ∧ (b ω).W 0 = 0 := fun ω hω =>
    ⟨(hb ω hω).2.1, (hb ω hω).2.2.1⟩
  -- the readings for the completed filtration at `t`
  have hread : ∀ t : ℝ≥0,
      Measurable[FF t] (G.indicator fun ω => s ω (min t (σ ω))) ∧
      Measurable[FF t] (G.indicator fun ω => (b ω).W (s ω (min t (σ ω)))) ∧
      Measurable[FF t] (G.indicator fun ω =>
        (deriv (f ω (min t (σ ω))) ((X ω).W (min t (σ ω)))).re) ∧
      Measurable[FF t] (G.indicator fun ω =>
        (iteratedDeriv 2 (f ω (min t (σ ω))) ((X ω).W (min t (σ ω)))).re) := by
    intro t
    have hτ' : IsStoppingTime FF fun ω => ((min t (σ ω) : ℝ≥0) : WithTop ℝ≥0) := by
      have h := (isStoppingTime_const FF t).min hσ
      have e : (fun ω => ((min t (σ ω) : ℝ≥0) : WithTop ℝ≥0)) =
          fun ω => min ((t : ℝ≥0) : WithTop ℝ≥0) ((σ ω : ℝ≥0) : WithTop ℝ≥0) :=
        funext fun ω => WithTop.coe_min _ _
      rw [e]
      exact h
    have hle : hτ'.measurableSpace ≤ FF t := hτ'.measurableSpace_le_of_le_const fun ω =>
      WithTop.coe_le_coe.2 (min_le_left _ _)
    have hτm : Measurable[FF t] fun ω => min t (σ ω) := (hτ'.measurable.untopA).mono hle le_rfl
    refine @measurable_at N A B l r K Ω (FF t) G (fun u ω => W (min u (min t (σ ω))) ω)
      (fun ω => min t (σ ω)) σ X b s f hK hN hA hB (hGF t)
      (fun ω => (hWc ω).comp (continuous_id.min continuous_const))
      (fun ω => by rw [min_eq_left (zero_le (a := min t (σ ω)))]; exact hW0 ω) (fun u => ?_) hτm hch
      (fun ω hω => ⟨(hGg ω hω).1.1, min_le_right _ _, fun u hu => by
        rw [min_eq_left hu]; exact hWG ω hω u⟩) hbW
    have h1 := N4_1Kernel.measurable_stopped (G := FF) (Y := W)
      (fun t => (hWF t).stronglyMeasurable) hWc hτ' u
    exact h1.mono hle le_rfl
  -- the readings for the full σ-algebra at measurable times
  have hWm : ∀ t, Measurable (W t) := fun t => (hWF t).mono (FF.le t) le_rfl
  have hσm : Measurable σ := by
    have h1 := hσ.measurable'.untopA
    exact h1
  have hreadm : ∀ τ : Ω → ℝ≥0, Measurable τ → (∀ ω, τ ω ≤ σ ω) →
      Measurable (G.indicator fun ω => s ω (τ ω)) ∧
      Measurable (G.indicator fun ω => (b ω).W (s ω (τ ω))) := fun τ hτ hτσ => by
    have h := measurable_at (S := σ) (a := X) (b := b) (s := s) (f := f) hK hN hA hB hGm hWc hW0
      hWm hτ hch (fun ω hω => ⟨(hGg ω hω).1.1, hτσ ω, fun u _ => hWG ω hω u⟩) hbW
    exact ⟨h.1, h.2.1⟩
  -- the clock stopped at the end
  set c : Ω → ℝ≥0 → ℝ≥0 := fun ω u => s ω (min u (σ ω)) with hc
  have hcc : ∀ ω, Continuous (c ω) := fun ω => by
    by_cases hω : ω ∈ G
    · exact (hch ω hω).cont.comp_continuous (continuous_id.min continuous_const)
        fun u => mem_Iic.2 (min_le_right _ _)
    · simp only [hc, hsG' ω hω]; exact continuous_const
  have hcm : ∀ ω, Monotone (c ω) := fun ω u v huv => by
    by_cases hω : ω ∈ G
    · exact (hch ω hω).mono.monotoneOn (mem_Iic.2 (min_le_right _ _))
        (mem_Iic.2 (min_le_right _ _)) (min_le_min_right _ huv)
    · simp only [hc, hsG' ω hω]; exact le_rfl
  have hc0 : ∀ ω, c ω 0 = 0 := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [hc, min_eq_left (zero_le (a := σ ω))]; exact (hch ω hω).zero
    · simp only [hc, hsG' ω hω]
  have hcme : ∀ u, Measurable fun ω => c ω u := fun u => by
    have h := (hreadm (fun ω => min u (σ ω)) (measurable_const.min hσm)
      fun ω => min_le_right _ _).1
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω]; simp only [hc, hsG' ω hω]
  have hcσ : ∀ ω, c ω (σ ω) = s ω (σ ω) := fun ω => by simp only [hc, min_self]
  have hsσ : Measurable fun ω => s ω (σ ω) := by
    have h := (hreadm σ hσm fun ω => le_rfl).1
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, hsG' ω hω]
  -- the image stage
  have hYW : ∀ v, Measurable fun ω => (Y ω).W v := fun v => by
    have hI : Measurable fun ω => inv (c ω) (σ ω) v := by
      refine measurable_of_Iic fun r => ?_
      have e : (fun ω => inv (c ω) (σ ω) v) ⁻¹' Iic r =
          {ω | min v (s ω (σ ω)) ≤ c ω r} := by
        ext ω
        rw [mem_preimage, mem_Iic, (inv_spec (hcc ω) (hcm ω) (hc0 ω) (σ ω) v).2.2 r, hcσ ω]
        rfl
      rw [e]
      exact measurableSet_le (measurable_const.min hsσ) (hcme r)
    have hIσ : ∀ ω, inv (c ω) (σ ω) v ≤ σ ω := fun ω =>
      (inv_spec (hcc ω) (hcm ω) (hc0 ω) (σ ω) v).1
    have h := (hreadm _ hI hIσ).2
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · have h2 := (inv_spec (hcc ω) (hcm ω) (hc0 ω) (σ ω) v).2.1
      rw [hcσ ω] at h2
      have h3 : c ω (inv (c ω) (σ ω) v) = s ω (inv (c ω) (σ ω) v) := by
        show s ω (min _ _) = _
        rw [min_eq_left (hIσ ω)]
      rw [indicator_of_mem hω, ← h3, h2, hYG ω hω]
      show (b ω).W (min v (b ω).life.toNNReal) = _
      rw [hlife ω hω, ENNReal.toNNReal_coe]
    · rw [indicator_of_notMem hω, hYG' ω hω]; rfl
  have hYl : Measurable fun ω => (Y ω).life := by
    have h := measurable_coe_nnreal_ennreal.comp hsσ
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [hYG ω hω]; exact hlife ω hω
    · rw [hYG' ω hω, Function.comp_apply, hsG' ω hω]; rfl
  have hYV : ∀ ω, (Y ω).V = fun _ _ _ => 0 := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hYG ω hω]; rfl
    · rw [hYG' ω hω]; rfl
  have hYWc : ∀ ω, Continuous (Y ω).W := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hYG ω hω]; exact continuous_cutB (hbW ω hω).1
    · rw [hYG' ω hω]; exact continuous_const
  have hYη : Measurable fun ω => (Y ω).η := by
    have h1 : Measurable fun ω => StageLaw.ctrace (Y ω).toDrive :=
      N2_3.measurable_ctrace_comp (measurable_pi_iff.2 hYW) hYl
    have h := h1.indicator hGm
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω, hYG ω hω,
        ctrace_cutB (hb ω hω).2.2.2.1 (hbW ω hω).1 (hbW ω hω).2 (htop ω hω)]
      rfl
    · rw [indicator_of_notMem hω, hYG' ω hω]; rfl
  have hYηc : ∀ ω, Continuous (Y ω).η := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hYG ω hω]; exact N4_3Start.eta_continuous (generated_cutB (hb ω hω).2.2.2.1 (htop ω hω))
    · rw [hYG' ω hω]; exact continuous_const
  have hYm : Measurable Y := by
    have hD : Measurable fun ω => (Y ω).toDrive := by
      refine StageLaw.measurable_of_comap ((measurable_pi_iff.2 hYW).prodMk
        (Measurable.prodMk ?_ (hYl.prodMk ?_)))
      · simp only [hYV]; exact measurable_const
      · have e : (fun ω => decide (Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i))) =
            fun _ => true := funext fun ω => decide_eq_true ⟨hYWc ω, fun s i => by
          rw [hYV ω]; exact continuous_const⟩
        rw [e]; exact measurable_const
    refine StageLaw.measurable_of_comap (hD.prodMk (hYη.prodMk ?_))
    have e : (fun ω => decide (Continuous (Y ω).η)) = fun _ => true :=
      funext fun ω => decide_eq_true (hYηc ω)
    rw [e]; exact measurable_const
  have hYu : ∀ ω ∈ G, ∀ u ≤ s ω (σ ω), (Y ω).W u = (b ω).W u := fun ω hω u hu => by
    rw [hYG ω hω]
    exact cutB_W_of_le (by rw [hlife ω hω]; exact_mod_cast hu) (htop ω hω)
  refine ⟨σ, Y, s, f, hσ, ?_, ?_, hYm, ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · filter_upwards [hGae] with ω hω
    exact stopAt_exitT hN hA hCh (hGg ω hω).2.1 (hGg ω hω).1.1 (hGg ω hω).2.2 hnK
  · filter_upwards [hGae] with ω hω
    exact chart_congr (hch ω hω) (hbW ω hω).1 (hYWc ω) (by rw [hYG ω hω]; rfl)
      (by rw [hYG ω hω]; rfl) (hYu ω hω)
  · filter_upwards [hGae] with ω hω
    refine ⟨?_, hYWc ω, ?_⟩
    · rw [hYG ω hω]; exact hlife ω hω
    · rw [hYG ω hω]; exact generated_cutB (hb ω hω).2.2.2.1 (htop ω hω)
  · have h := (hread t).1
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, hsG' ω hω]
  · have h := (hread t).2.1
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
      exact hYu ω hω _ ((hch ω hω).mono.monotoneOn (mem_Iic.2 (min_le_right _ _))
        (mem_Iic.2 (le_refl (σ ω))) (min_le_right _ _))
    · rw [indicator_of_notMem hω, hYG' ω hω]; rfl
  · have h := (hread t).2.2.1
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, hfG' ω hω]; simp
  · have h := (hread t).2.2.2
    convert h using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, hfG' ω hω]; simp

end IGBlueprint.Lib.N4_1Adapt
