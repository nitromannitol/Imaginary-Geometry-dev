import IGBlueprint.Lib.N69_2FinBnkInn

/-!
# Node 69.2, `BankStep`: the facts about the copies hold almost surely

`exists_good`: a set of samples with the contact rule of 65.4 and the facts `GoodE`. `low_good`: the record `LowGood` for each good stem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Carried)
open IGBlueprint.Lib.N65_4Fin (Faced)

variable {K : ℝ} {w : Word} {u : ℂ} {z : ℕ → ℂ} {E : Set (Word × (Stage × HField))}

/-- **A good set of samples.** -/
theorem exists_good {k : ℝ} (hk : flowing k) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧ GoodE E ∧
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray),
      SameField B k P z θ h γ → ∀ᵐ x ∂P, ∀ i j, ∀ w X G, (w, (X, G)) ∈ E →
        let a := Passage.ray B.U (z i) (γ x i) k (θ i)
        let b := Passage.ray B.U (z j) (γ x j) k (θ j)
        ∀ R q x₀ t s ρ σ, Faced k (θ j) (h x) w X G a b R q x₀ t s ρ σ → ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path b t r τ := by
  obtain ⟨E, hE, hf, hg, hh⟩ := N65_4Fin.hold_good hk
  obtain ⟨S, hS, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E', hE', hf', hg'⟩ := N62_8Fin.stageStepD hk S hS
  refine ⟨E ∩ E', hE.inter hE', fun w hw => (hf w hw).and (hf' w hw), fun e he => ⟨(hg e he.1).1, (hg e he.1).2, (hg' e he.2).inj, (hg' e he.2).leaves⟩,
    fun {Ω ι} _ _ B P z θ h γ hF => ?_⟩
  filter_upwards [hh B P z θ h γ hF] with x hx i j w X G hE
  exact hx i j w X G hE.1

/-- **The facts about the copies.** -/
theorem low_good (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hz : denseList hWin z) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    ∀ᵐ g ∂w.field K, ∀ S l, StemGood u (low K w u g) S l → LowGood E K w z (low K w u g) g := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hv : -u⁻¹ ∈ H := N62_7Fin.seed_mem hu
  have hθ : (low K w u 0).θ = Side.right.θ := by show Side.right.θ + π - π = _; ring
  obtain ⟨E, hE, hf, hg, hh⟩ := exists_good hk
  refine ⟨E, hE, ?_⟩
  have h1 := N62_2Fin.ae_wlk (θ := Side.right.θ + π - π) hk hb hv
  rw [← N56_9Fin.out_law] at h1
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h1, N65_4Fin.rayStep K w hK hw z hz, low_stage hK hw hu hE hf, low_near hK hw hu,
    hold_ae (E := E) hK hz hv hh, ownStep hK hw hu, low_germ hK hw hu hz] with g ⟨q, a1⟩ a2 a3 a4 a5 a6 a7 S l hS
  have hst : ∀ i ≤ (low K w u g).index.natAbs, N47_2Fin.Wal.Tri (wlkV K (low K w u g) i .left) (wlkV K (low K w u g) i .right) (chdV (low K w u g) i K) :=
    fun i hi => own_tri rfl (a6 hS.hit i hi)
  have hq : q = realPt (low K w u g).x := a1.finish.symm.trans hS.slit.finish
  refine ⟨hK, fun j => hz.1 (mem_range_self j), hg, rfl, hθ, rfl, rfl, a2, hS.slit, hq ▸ a1, a3 hS.hit, a4 hS.hit, a5, hst, fun i hi s t ht hh => ?_⟩
  exact a7 a2 hS.slit hS.hit i hi s (by cases s; exacts [(hst i hi).sL, (hst i hi).sR]) t ht hh

end IGBlueprint.Lib.N69_2Fin
