import IGBlueprint.Lib.N11_4LrcRdd

/-! # Node 11.4: `RedrawFor` from its parts, the middle for junctions with room only

`redrawFor_ofL` is `N11_4Rdd2.redrawFor_of` with `MidPartL` for `MidPart`.
The proofs are the same as there; copy made by a script. -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl

/-- **`RedrawFor` from its parts**, for any condition on the labels which contains `Admissible`. -/
theorem redrawFor_ofL {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A)
    (hR : ∀ {p L A}, Adm p L A → ∀ e, Roomed (A e) p e L)
    (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → DepPart Adm k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartL Adm k p)
    (h₃ : ∀ k p, ordinary k → p.valid → p.one = none → ArrPart Adm k p)
    (h₄ : ∀ k p, ordinary k → p.valid → p.one = none → JoinPart Adm k p)
    (h₅ : ∀ p : Profile, p.valid → p.one = none → RecPart Adm p)
    (h₆ : ∀ k p, ordinary k → p.valid → p.one = none → LivePart Adm k p) : Jn.RedrawFor Adm := by
  intro _ _ k hk p hp hw
  filter_upwards [h₁ k p hk hp hw, h₂ k p hk hp hw, h₃ k p hk hp hw, h₄ k p hk hp hw, h₅ p hp hw, h₆ k p hk hp hw,
    eventually_gt_atTop (0:ℝ)] with L g₁ g₂ g₃ g₄ g₅ g₆ hL
  intro A hA
  obtain ⟨ι, _, J₀, J₁, hB, hRm, htie⟩ := exists_tiedL hL (hAdm hA) (hR hA)
  choose M₁ m₁ Q₁ p₁ H₁ N₁ using fun x => g₁ A hA (J₀ x) (J₁ x) (hB x)
  choose M₂ m₂ Q₂ p₂ H₂ N₂ using fun x => g₂ A hA (J₀ x) (J₁ x) (hB x) (hRm x).1 (hRm x).2
  choose M₃ m₃ Q₃ p₃ H₃ N₃ using fun x => g₃ A hA (J₀ x) (J₁ x) (hB x)
  choose m₄ R₄ Q₄ H₄ using fun x => g₄ A hA (J₀ x) (J₁ x) (hB x)
  obtain ⟨m₅, H₅⟩ := g₅ A hA
  obtain ⟨m₆, H₆⟩ := g₆ A hA
  -- the constants
  set M : ℝ := 1 + ∑ x, (M₁ x + M₂ x + M₃ x) with hMd
  have Mle : ∀ x, M₁ x ≤ M ∧ M₂ x ≤ M ∧ M₃ x ≤ M := fun x => by
    have h := Finset.single_le_sum (f := fun x => M₁ x + M₂ x + M₃ x)
      (fun y _ => by have := p₁ y; have := p₂ y; have := p₃ y; positivity) (Finset.mem_univ x)
    have := p₁ x; have := p₂ x; have := p₃ x
    exact ⟨by linarith, by linarith, by linarith⟩
  have M1 : 1 ≤ M := by
    have : 0 ≤ ∑ x, (M₁ x + M₂ x + M₃ x) :=
      Finset.sum_nonneg fun y _ => by have := p₁ y; have := p₂ y; have := p₃ y; positivity
    linarith
  have M0 : 0 < M := by linarith
  set Dm : ℝ := 40*L + 1 + |m₅| + |m₆| + ∑ x, (|m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|) with hDm
  have sum0 : 0 ≤ ∑ x, (|m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|) := Finset.sum_nonneg fun y _ => by positivity
  have Dle : ∀ x, m₁ x ≤ Dm ∧ m₂ x ≤ Dm ∧ m₃ x ≤ Dm ∧ m₄ x ≤ Dm := fun x => by
    have h := Finset.single_le_sum (f := fun x => |m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|)
      (fun y _ => by positivity) (Finset.mem_univ x)
    have := le_abs_self (m₁ x); have := le_abs_self (m₂ x); have := le_abs_self (m₃ x); have := le_abs_self (m₄ x)
    have := abs_nonneg (m₁ x); have := abs_nonneg (m₂ x); have := abs_nonneg (m₃ x); have := abs_nonneg (m₄ x)
    have := abs_nonneg m₅; have := abs_nonneg m₆
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have D5 : m₅ ≤ Dm := by have := le_abs_self m₅; have := abs_nonneg m₆; linarith
  have D6 : m₆ ≤ Dm := by have := le_abs_self m₆; have := abs_nonneg m₅; linarith
  have D40 : 40*L < Dm := by have := abs_nonneg m₆; have := abs_nonneg m₅; linarith
  -- the pack of a copy
  have hX : ∀ (C : Copy A) (D : ℝ), ∃ X : CPack, C.compatible → Dm ≤ D → p.clearEnds (D - 40*L) →
      (C.mTest L D true false).Nonempty → Serves X C p k L D M ∧ ∃ (x : ι) (D₀ D₁ : ℝ), Tied p L (J₀ x) (J₁ x) C D D₀ D₁ ∧
        ∀ R ε : ℝ, 0 ≤ ε → DepNear (Q₁ x C D) C p k L D (J₀ x) R ε → MidNear (Q₂ x C D) C p L D (J₀ x) D₀ R ε →
          ArrNear (Q₃ x C D) C p L D (J₀ x) D₀ R ε → JoinNear (Q₄ x C D) C L D R →
          ∀ (z t : Output) (b : WalkEnds), ((z.1, b), z.2) ∈ X.T → ((t.1, b), t.2) ∈ X.T → C.matchEnds p L D R z t →
            tv (X.L ((z.1, b), z.2)) (X.L ((t.1, b), t.2)) ≤ Real.exp (3 * M) * |3 * ε| := by
    intro C D
    by_cases h : C.compatible ∧ Dm ≤ D ∧ p.clearEnds (D - 40*L) ∧ (C.mTest L D true false).Nonempty
    · obtain ⟨a, b, c, d⟩ := h
      obtain ⟨x, D₀, D₁, T⟩ := htie C a D c d
      obtain ⟨V, mV, hV⟩ := H₆ C a D (D6.trans b) c
      have hv : (box₀ (J₀ x)).box.valid := by
        have e : (box₀ (J₀ x)).box = ((J₀ x).A.mid (J₀ x).i).B := ((hB x).ends.ok₀.models.midBox (J₀ x).i).box
        rw [e]
        exact ((hB x).ends.ok₀.valid.1 (J₀ x).i).1
      obtain ⟨X, hs, hn⟩ := pack_of_tied M0 hv
        ((H₁ x C D D₀ D₁ ((Dle x).1.trans b) T).mono (p₁ x) (Mle x).1)
        ((H₂ x C D D₀ D₁ ((Dle x).2.1.trans b) T).mono (Mle x).2.1)
        ((H₃ x C D D₀ D₁ ((Dle x).2.2.1.trans b) T).mono (p₃ x) (Mle x).2.2)
        (H₄ x C D D₀ D₁ ((Dle x).2.2.2.trans b) T).1 (H₅ C a D (D5.trans b) c) mV hV
      exact ⟨X, fun _ _ _ _ => ⟨hs, x, D₀, D₁, T, hn⟩⟩
    · exact ⟨{
        β := 0, finβ := inferInstance, E₁ := 0, fin₁ := inferInstance, g₁ := fun _ => 0, R := 0, finR := inferInstance,
        g₂ := fun _ => 0, T₂ := ∅, E₃ := 0, fin₃ := inferInstance, g₃ := fun _ => 0, T₃ := ∅, fO := fun _ => default,
        cr := fun _ => default, gl := fun _ => default, ps := fun _ => default, en := fun _ => fun _ => default, Ch := ∅,
        Y₀ := ∅, Sg := ∅, V := ∅, K := 0, a := 0, m₁ := measurable_const, m₂ := measurable_const, m₃ := measurable_const,
        mT₂ := MeasurableSet.empty, mT₃ := MeasurableSet.empty, mO := measurable_const, mcr := measurable_const,
        mgl := measurable_const, mps := measurable_const, men := measurable_const, mCh := MeasurableSet.empty,
        mY := MeasurableSet.empty, mS := MeasurableSet.empty, mV := MeasurableSet.empty, b₁ := by simp, b₂ := by simp,
        b₃ := by simp, one₁ := by simp, one₃ := by simp }, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose X hX using hX
  -- the kernels
  let G : Copy A → ℝ → N11_4.Data := fun C D =>
    if (C.mTest L D true false).Nonempty then dataOf (X C D) else dataNil
  have e3 : 1 ≤ Real.exp (3 * M) := Real.one_le_exp (by linarith)
  refine ⟨M * M * Real.exp (3 * M), Dm, G, by positivity, D40, fun C hC D hD hcl => ?_, fun ε hε => ?_⟩
  · by_cases hne : (C.mTest L D true false).Nonempty
    · have hG : G C D = dataOf (X C D) := ite_eq_left hne
      obtain ⟨hs, -⟩ := hX C D hC hD hcl hne
      rw [hG]
      refine ⟨hs.law, (X C D).meas_T, fun t ht => ⟨?_, ?_⟩⟩
      · refine ((X C D).mass_le t).trans ?_
        rw [hs.hK]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
      · refine le_trans (le_of_eq ?_) ((X C D).le_mass (by rw [hs.ha]; positivity) ht)
        rw [hs.hK, hs.ha, Real.exp_neg]
        field_simp
    · have hG : G C D = dataNil := ite_eq_right hne
      rw [hG]
      refine ⟨fun w _ => ?_, MeasurableSet.empty, fun t ht => ht.elim⟩
      have h0 : dataNil.B2 (recEnds C p L D w).1 = 0 := rfl
      rw [not_nonempty_iff_eq_empty.1 hne]
      simp [h0]
  · set δ : ℝ := ε / (6 * Real.exp (3 * M)) with hδ
    have δ0 : 0 < δ := by positivity
    have ev : ∀ᶠ R : ℝ in atTop, ∀ x, (∀ (C : Copy A) (D D₀ D₁ : ℝ), m₁ x ≤ D → Tied p L (J₀ x) (J₁ x) C D D₀ D₁ →
          p.clearEnds (D - 2*R) → DepNear (Q₁ x C D) C p k L D (J₀ x) R δ) ∧
        (∀ (C : Copy A) (D D₀ D₁ : ℝ), m₂ x ≤ D → Tied p L (J₀ x) (J₁ x) C D D₀ D₁ →
          p.clearEnds (D - 2*R) → MidNear (Q₂ x C D) C p L D (J₀ x) D₀ R δ) ∧
        (∀ (C : Copy A) (D D₀ D₁ : ℝ), m₃ x ≤ D → Tied p L (J₀ x) (J₁ x) C D D₀ D₁ →
          p.clearEnds (D - 2*R) → ArrNear (Q₃ x C D) C p L D (J₀ x) D₀ R δ) ∧ R₄ x ≤ R :=
      eventually_all.2 fun x => (N₁ x δ δ0).and ((N₂ x δ δ0).and ((N₃ x δ δ0).and (eventually_ge_atTop _)))
    filter_upwards [ev, eventually_ge_atTop (20*L)] with R hR hR20
    intro C hC D hD hcl z t b hz ht hm
    have hcl' : p.clearEnds (D - 40*L) :=
      ⟨lt_of_lt_of_le hcl.1 (by linarith), fun s i => (hcl.2 s i).trans_le (by linarith)⟩
    by_cases hne : (C.mTest L D true false).Nonempty
    · have hG : G C D = dataOf (X C D) := ite_eq_left hne
      rw [hG] at hz ht ⊢
      obtain ⟨-, x, D₀, D₁, T, hn⟩ := hX C D hC hD hcl' hne
      obtain ⟨r1, r2, r3, r4⟩ := hR x
      obtain ⟨d1, d2, d3, d4⟩ := Dle x
      refine (hn R δ δ0.le (r1 C D D₀ D₁ (d1.trans hD) T hcl) (r2 C D D₀ D₁ (d2.trans hD) T hcl)
        (r3 C D D₀ D₁ (d3.trans hD) T hcl) ((H₄ x C D D₀ D₁ (d4.trans hD) T).2 R r4) z t b hz ht hm).trans_lt ?_
      rw [abs_of_pos (by positivity)]
      have : Real.exp (3 * M) * (3 * δ) = ε / 2 := by rw [hδ]; field_simp; norm_num
      rw [this]; linarith
    · have hG : G C D = dataNil := ite_eq_right hne
      rw [hG] at hz
      exact hz.elim

end IGBlueprint.Lib.N11_4Lrc
