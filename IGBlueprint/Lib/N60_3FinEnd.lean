import IGBlueprint.Lib.N60_3FinArc

/-!
# Node 60.3: the ends of an arc of accesses

`end_up`, `end_down`: a continuous function on the line with the limit `p` at infinity comes near `p` at both ends of the interval round
`y₀` on which it is not `p`. `lim_run`: along such an end the times on a curve have a limit time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The interval round `y₀` on which `G ≠ p`. -/
def awayI (G : ℝ → ℂ) (p : ℂ) (y₀ : ℝ) : Set ℝ := {y | ∀ z ∈ uIcc y₀ y, G z ≠ p}

variable {G : ℝ → ℂ} {p : ℂ} {y₀ : ℝ}

theorem away_conn : (awayI G p y₀).OrdConnected := ⟨fun a ha b hb y hy z hz => by
  rcases le_total y₀ y with h | h
  · rw [uIcc_of_le h] at hz
    exact hb z (Icc_subset_uIcc ⟨hz.1, hz.2.trans hy.2⟩)
  · rw [uIcc_of_ge h] at hz
    exact ha z (Icc_subset_uIcc' ⟨hy.1.trans hz.1, hz.2⟩)⟩

theorem away_self (h : G y₀ ≠ p) : y₀ ∈ awayI G p y₀ := fun z hz => by
  rw [uIcc_self] at hz; rw [hz]; exact h

theorem away_ne {y : ℝ} (h : y ∈ awayI G p y₀) : G y ≠ p := h y right_mem_uIcc

theorem end_up (hG : Continuous G) (hlim : Tendsto G atTop (𝓝 p)) (h0 : G y₀ ≠ p) :
    ∃ l : Filter ℝ, l.NeBot ∧ Tendsto G l (𝓝 p) ∧ ∀ y' ∈ awayI G p y₀, ∀ᶠ y in l, y' < y ∧ y ∈ awayI G p y₀ := by
  set Z := {z | y₀ ≤ z ∧ G z = p} with hZ
  by_cases hne : Z.Nonempty
  · have hcl : IsClosed Z := isClosed_Ici.inter (isClosed_singleton.preimage hG)
    have hbd : BddBelow Z := ⟨y₀, fun z hz => hz.1⟩
    obtain ⟨hb1, hb2⟩ := hcl.csInf_mem hne hbd
    set b := sInf Z with hb
    have hyb : y₀ < b := lt_of_le_of_ne hb1 fun e => h0 (e ▸ hb2)
    refine ⟨𝓝[<] b, inferInstance, ?_, fun y' hy' => ?_⟩
    · have := (hG.tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b))
      rwa [hb2] at this
    · have h1 : y' < b := by
        by_contra hn
        exact hy' b (Icc_subset_uIcc ⟨hb1, not_lt.1 hn⟩) hb2
      filter_upwards [Ioo_mem_nhdsLT (max_lt h1 hyb)] with y hy
      refine ⟨(le_max_left _ _).trans_lt hy.1, fun z hz e => ?_⟩
      rw [uIcc_of_le ((le_max_right _ _).trans hy.1.le)] at hz
      exact absurd (csInf_le hbd (show z ∈ Z from ⟨hz.1, e⟩)) (not_le.2 (hz.2.trans_lt hy.2))
  · refine ⟨atTop, inferInstance, hlim, fun y' _ => ?_⟩
    filter_upwards [eventually_gt_atTop y', eventually_ge_atTop y₀] with y hy hy2
    refine ⟨hy, fun z hz e => hne ⟨z, ?_, e⟩⟩
    rw [uIcc_of_le hy2] at hz; exact hz.1

theorem end_down (hG : Continuous G) (hlim : Tendsto G atBot (𝓝 p)) (h0 : G y₀ ≠ p) :
    ∃ l : Filter ℝ, l.NeBot ∧ Tendsto G l (𝓝 p) ∧ ∀ y' ∈ awayI G p y₀, ∀ᶠ y in l, y < y' ∧ y ∈ awayI G p y₀ := by
  have hm : ∀ y, y ∈ awayI (fun y => G (-y)) p (-y₀) ↔ -y ∈ awayI G p y₀ := fun y => by
    constructor
    · intro h z hz
      have := h (-z) (by rw [mem_uIcc] at hz ⊢; rcases hz with h | h; exacts [Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩])
      simpa using this
    · intro h z hz
      exact h (-z) (by rw [mem_uIcc] at hz ⊢; rcases hz with h | h; exacts [Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩])
  obtain ⟨l, hl, hl1, hl2⟩ := end_up (G := fun y => G (-y)) (y₀ := -y₀) (hG.comp continuous_neg) (hlim.comp tendsto_neg_atTop_atBot)
    (by simpa using h0)
  refine ⟨l.map Neg.neg, inferInstance, hl1, fun y' hy' => ?_⟩
  have h1 := hl2 (-y') ((hm _).2 (by simpa using hy'))
  rw [eventually_map]
  filter_upwards [h1] with y hy
  exact ⟨by linarith [hy.1], (hm y).1 hy.2⟩

/-- **The limit time.** -/
theorem lim_run {A : Curve} {Ψ : ℝ → Sph} {q : Sph} {l : Filter ℝ} [l.NeBot] {τ : ℝ → ℝ} {P : Set ℝ} (hP : IsClosed P)
    (h1 : ∀ᶠ y in l, τ y ∈ Icc (0 : ℝ) 1 ∧ A.run (τ y) = Ψ y) (h2 : Tendsto Ψ l (𝓝 q)) (h3 : ∀ᶠ y in l, τ y ∈ P) :
    ∃ t ∈ Icc (0 : ℝ) 1, A.run t = q ∧ t ∈ P := by
  set f := Ultrafilter.of l
  have hf : (f : Filter ℝ) ≤ l := Ultrafilter.of_le l
  obtain ⟨t, ht, hft⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (f.map τ)
    (le_principal_iff.2 (hf (h1.mono fun y h => h.1)))
  have ht1 : Tendsto τ f (𝓝 t) := hft
  refine ⟨t, ht, ?_, hP.mem_of_tendsto ht1 (hf h3)⟩
  have h4 : Tendsto (fun y => A.run (τ y)) f (𝓝 (A.run t)) := ((N17_2Window.continuous_run A).tendsto t).comp ht1
  exact tendsto_nhds_unique h4 ((h2.mono_left hf).congr' (hf (h1.mono fun y h => h.2.symm)))

end IGBlueprint.Lib.N60_3Fin
