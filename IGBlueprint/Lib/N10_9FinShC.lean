import IGBlueprint.Lib.N10_9FinShB

/-!
# Node 10.9: loops of a shield that is not flat

`ty_bad`: loops, closeness to the middle path and small disks at the wall, given that the middle path is far from the walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {p : Profile} {k : ℝ} {e : End} {s : Side}

theorem isOpen_PB (A A' : ℝ) (ρ q : ℕ → ℝ) (δ h : ℝ) (s : Side) (M : Curve) : IsOpen (PB A A' ρ q δ h s M) := by
  refine isOpen_sh _ (((isOpen_LpP _ _ _).union (isOpen_OnP (isOpen_NrP _ _ _))).union ?_)
  have e2 : {y : Tr | ∃ s', ¬ s' = s.opp ∧ y ∈ OnP (DkP A s' q)} = ⋃ s', ⋃ _ : ¬ s' = s.opp, OnP (DkP A s' q) := by
    ext y; simp
  rw [e2]
  exact isOpen_iUnion fun s' => isOpen_iUnion fun _ => isOpen_OnP (isOpen_DkP _ _ _)

theorem not_occ_empty {f : I → Sph} : ¬ Occ f ∅ := fun ⟨_, _, _, _, _, h⟩ => h

/-- **Loops of the shields.** -/
theorem ty_bad (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) (s : Side)
    (hz : e.displacement (p.wall s) ≠ 0) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {Mc : ℕ} (hMc : 0 < Mc) :
    ∃ G L₁ : ℝ, 0 < G ∧ 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ {A δ₂ : ℝ}, 0 < A → 0 < δ₂ → 2 * A + 5 * G + 7 < Mc * L →
    ∃ (ρ q : ℕ → ℝ) (δ : ℝ), (∀ n, 0 < ρ n) ∧ (∀ n, 0 < q n) ∧ 0 < δ ∧ ∀ {A' : ℝ}, A ≤ A' →
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
      Sp P θ (fun (u : Site) X => ¬ Occ (X.old u.1).rep (FW (A + 2 * G + 5) δ₂ (hl e L D u.2)) ∧
        Occ (sv p k s u.1 X).rep (PB A A' ρ q δ (hl e L D u.2) s (X.old u.1))) := by
  obtain ⟨ε, hε, H⟩ := shield_row hk (hp.1 s) s e
  obtain ⟨θ₁, h1, h2, L₁, hL₁, H⟩ := H hθ hθ1 hMc
  obtain ⟨G, hG, HC⟩ := bad_refl hk s (p.wall s) e ε h1
  refine ⟨G, L₁, hG, hL₁, fun L hL {A δ₂} hA hδ₂ hAL => ?_⟩
  obtain ⟨d, hd, hd1, hap⟩ := apt_of (B := A + 2 * G + 4) hδ₂
  obtain ⟨ρ, q, δ, hρ, hq, hδ, hsy, HC⟩ := HC hA le_rfl hd hd1
  refine ⟨ρ, q, δ, hρ, hq, hδ, fun {A'} hA' => ?_⟩
  obtain ⟨D₀, hD₀, H⟩ := H L hL (W := A') (W' := A + 3 * G + 7) (hA.le.trans hA') (by positivity)
  refine ⟨D₀, hD₀, fun D hD P hP => ?_⟩
  refine side_row hp hw hk hP s hθ.le (E := fun i => {x | ¬ Occ x.1.rep (FW (A + 2 * G + 5) δ₂ (hl e L D i)) ∧
    Occ x.2.rep (PB A A' ρ q δ (hl e L D i) s x.1)})
    (fun i => (measurable_fst (measurableSet_occ_rep (isOpen_FW _ _ _))).compl.inter (meas_pb _ _ _ _ _ _ _))
    fun M hM => ?_
  have hn : ∀ j : ℕ, D + j * L - A' + A' ≤ e.sign * hl e L D j := fun j => by rw [hl_sign]; linarith
  set O : ℕ → Set Tr := fun i => if Occ M.rep (FW (A + 2 * G + 5) δ₂ (hl e L D i)) then ∅ else
    PB A A' ρ q δ (hl e L D i) s M with hO
  have hO1 : ∀ i, Occ M.rep (FW (A + 2 * G + 5) δ₂ (hl e L D i)) → O i = ∅ := fun i hi => ite_eq_left hi
  have hO2 : ∀ i, ¬ Occ M.rep (FW (A + 2 * G + 5) δ₂ (hl e L D i)) → O i = PB A A' ρ q δ (hl e L D i) s M := fun i hi =>
    ite_eq_right hi
  have h3 := H D hD M hM (O := O) (fun i => ?_) (fun j x hx => ?_)
    (fun _ b Φ x y hxy d₀ hB T hT hTd => ?_) (fun hz' => absurd hz' hz)
  · refine h3.mono hθ.le le_rfl (.of_forall fun X u h => ?_)
    show Occ _ (O u)
    rw [hO2 u h.1]; exact h.2
  · by_cases hi : Occ M.rep (FW (A + 2 * G + 5) δ₂ (hl e L D i))
    · rw [hO1 i hi]; exact isOpen_empty
    · rw [hO2 i hi]; exact isOpen_PB _ _ _ _ _ _ _ _
  · by_cases hi : Occ M.rep (FW (A + 2 * G + 5) δ₂ (hl e L D j))
    · rw [hO1 j hi] at hx; exact absurd hx (notMem_empty _)
    · rw [hO2 j hi] at hx
      have key : ∀ {K : Set Sph}, (∀ p ∈ K, p ∈ Wd A) → x ∈ sh (hl e L D j) (OnP K) →
          x.1 ∈ e.near (D + j * L - A') ∧ x.2.1 ∈ e.near (D + j * L - A') ∧ x.2.2 ∈ e.near (D + j * L - A') :=
        fun hK h => ⟨near_wd (hn j) (wd_mono hA' (hK _ h.1)), near_wd (hn j) (wd_mono hA' (hK _ h.2.1)),
          near_wd (hn j) (wd_mono hA' (hK _ h.2.2))⟩
      rcases hx with (h | h) | ⟨s', -, h⟩
      · exact ⟨near_wd (hn j) (wd_mono hA' h.1), near_wd (hn j) h.2.2.1, near_wd (hn j) (wd_mono hA' h.2.1)⟩
      · exact key (fun p hp => hp.1) h
      · exact key (fun p hp => hp.1) h
  · by_cases hall : ∀ i ∈ T, ¬ Occ M.rep (FW (A + 2 * G + 5) δ₂ (hl e L D i))
    · refine le_trans (measure_mono ?_) (HC hz b hxy (cb_middle b hM) hB T (h := fun i => lb b (hl e L D i))
        (fun i hi => ?_) (fun i hi => hap (sd b s) ?_) (fun i hi j hj hij => ?_) A')
      · intro c hc i hi
        have := hc i hi
        rwa [hO2 i (hall i hi), Op_bad b hsy] at this
      · have := hTd i hi
        rw [show (eB b e).sign * lb b (hl e L D i) = e.sign * hl e L D i from eB_sign b e _, hl_sign]
        linarith
      · intro h4
        refine hall i hi ((occ_cb b M _).2 ?_)
        rw [Op_FW]
        convert h4 using 2; ring
      · have := hT i hi j hj hij
        rw [abs_lb', show |hl e L D i - hl e L D j| = _ from abs_lb false e _ _, add_sub_add_left_eq_sub]
        linarith
    · push Not at hall
      obtain ⟨i, hi, h4⟩ := hall
      have h5 : {w : Curve | ∀ j ∈ T, Occ (Φ ∘ w.rep) (Op b (O j))} = ∅ := eq_empty_of_forall_notMem fun c hc => by
        have h6 := hc i hi
        rw [hO1 i h4] at h6
        have h7 : Op b (∅ : Set Tr) = ∅ := by cases b <;> rfl
        rw [h7] at h6
        exact not_occ_empty h6
      rw [h5, measure_empty]; exact zero_le

end IGBlueprint.Lib.N10_9Fin
