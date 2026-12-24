import IGBlueprint.Lib.N11_4SdeStr

/-!
# Node 11.4, the walk side: from the parts to one datum for each copy

`exists_tied`: at each end the labels of a scheme give finitely many junctions, and every copy whose first middle passes its test is
tied to one of them. `quads`: the four parts for `i` give, for each copy, height and side, the references of the walk `i`, with
constants which do not depend on the copy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sde

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo
open Strand (Based Tied)

/-- The junctions of a scheme at one end. -/
theorem exists_tied {p : Profile} {L : ℝ} (hL : 0 < L) {A : Scheme} (hA : AdmUsed p L A) (e : End) :
    ∃ (ι : Type) (_ : Fintype ι) (J : ι → Junction), (∀ x, Based p L A e (J x)) ∧
      ∀ C : Copy A, C.compatible → ∀ D : ℝ, (C.mTest L D false false).Nonempty →
        ∃ (x : ι) (D' : ℝ), Tied C L D e (J x) D' := by
  have hA1 : (A e).valid p e L := hA.1.redraw.1 e
  obtain ⟨Nm, Hm, δm, σm, midm, edgem, midKm, edgeKm, hm, hc⟩ := hA.1.redraw.2 e
  let ι : Type := {q : Fin (A e).m × Fin (A e).w × Fin (A e).m × Fin 2 × Fin 2 //
      (A e).fits q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ min (q.2.2.2.1 : ℕ) q.2.2.2.2 = 0 ∧
        ∃ c, Uses ((A e).mid q.1) e c}
  let J : ι → Junction := fun q =>
    ⟨A e, p, e, L, Nm, Hm, δm, σm, midm, edgem, midKm, edgeKm, q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2⟩
  refine ⟨ι, inferInstance, J, fun q => ⟨⟨hL, hA1, hm, hc,
    ⟨by show (q.1.2.2.2.1 : ℕ) ≤ 1; omega, by show (q.1.2.2.2.2 : ℕ) ≤ 1; omega, q.2.2.1⟩, q.2.1⟩, rfl, rfl, rfl, rfl, q.2.2.2,
    fun s hs => hA.2 e _ _ _ _ _ q.2.1 s hs⟩, fun C hC D hne => ?_⟩
  have deep := R11w.Jn.deep_eq C hL D e
  obtain ⟨x, hx⟩ := hne
  obtain ⟨cu, hcu⟩ := N11_4ProtectedStroke.uses_zoom hx.1 (hx.2 e)
  obtain ⟨h1, h2, h3⟩ := hC e
  set m := min (C.x e) (C.y e) with hm'
  have nn : 0 ≤ (m : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
  have a2 : C.x e - m < 2 := by omega
  have b2 : C.y e - m < 2 := by omega
  refine ⟨⟨(C.i e, C.h e, C.j e, ⟨C.x e - m, a2⟩, ⟨C.y e - m, b2⟩), h3, ?_, cu, hcu⟩, D + m * L,
    ⟨by linarith, rfl, fun s => rfl, ?_, deep, rfl, rfl⟩⟩
  · show min (C.x e - m) (C.y e - m) = 0
    omega
  · show D + (C.x e : ℝ) * L = D + m * L + ((C.x e - m : ℕ) : ℝ) * L
    rw [Nat.cast_sub (by omega : m ≤ C.x e)]
    ring

/-- References which are not used. -/
def quad0 : Quad where
  Q₁ := ⟨0, 0, fun _ => 0, ∅, inferInstance, inferInstance, measurable_const, MeasurableSet.empty⟩
  Q₂ := ⟨0, fun _ => 0, ∅, inferInstance, measurable_const, MeasurableSet.empty⟩
  Q₃ := ⟨0, fun _ => 0, ∅, inferInstance, measurable_const, MeasurableSet.empty⟩
  Q₄ := ⟨fun _ => default, ∅, measurable_const, MeasurableSet.empty⟩
  d := fun _ => 0
  en := fun _ _ => default
  K := 0
  md := measurable_const
  me := measurable_const
  b₁ := by simp
  b₂ := by simp
  b₃ := by simp
  one₁ := by simp
  one₃ := by simp

section mono
variable {A : Scheme} {Φ : Strand A} {M M' : ℝ}

theorem DepHolds.mono {Q : DepData} (h : DepHolds Q Φ M) (hM : 0 < M) (hle : M ≤ M') : DepHolds Q Φ M' :=
  ⟨fun z => (h.bdd z).trans hle, h.mass, h.mem, h.law, fun x hx => (h.low x hx).mono fun _ hy => hy.mono fun _ hq =>
    (one_div_le_one_div_of_le hM hle).trans hq⟩

theorem MidHolds.mono {Q : MidData} (h : MidHolds Q Φ M) (hle : M ≤ M') : MidHolds Q Φ M' :=
  ⟨fun z => (h.bdd z).trans hle, h.law, h.full⟩

theorem ArrHolds.mono {Q : ArrData} (h : ArrHolds Q Φ M) (hM : 0 < M) (hle : M ≤ M') : ArrHolds Q Φ M' :=
  ⟨fun z => (h.bdd z).trans hle, h.mass, h.law, h.full, fun x hx => (h.low x hx).mono fun _ hy => hy.mono fun _ hq =>
    (one_div_le_one_div_of_le hM hle).trans hq⟩

end mono

/-- **The references of the walk `i` for every copy, height and side.** -/
theorem quads {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → AdmUsed p L A) (i : Bool) {k : ℝ}
    {p : Profile} (h₁ : DepPart Adm i k p) (h₂ : MidPart Adm i k p) (h₃ : ArrPart Adm i k p) (h₄ : JoinPart Adm i k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A →
      ∃ (M D₀ : ℝ) (X : Copy A → ℝ → Side → Quad), 1 ≤ M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → (C.mTest L D false false).Nonempty → ∀ s,
          ∃ (J₀ J₁ : Junction) (d₀ d₁ : ℝ), Serves (X C D s) (⟨k, p, L, i, s, C, D, J₀, J₁, d₀, d₁⟩ : Strand A) M) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          (C.mTest L D false false).Nonempty → ∀ s, ∃ (J₀ J₁ : Junction) (d₀ d₁ : ℝ),
            ∀ z ∈ (X C D s).T, ∀ t ∈ (X C D s).T, z.1.2 = t.1.2 →
              (⟨k, p, L, i, s, C, D, J₀, J₁, d₀, d₁⟩ : Strand A).Match R z.1.1 t.1.1 z.2 t.2 →
              tv ((X C D s).L z) ((X C D s).L t) < ε := by
  filter_upwards [h₁, h₂, h₃, h₄, eventually_gt_atTop (0:ℝ)] with L g₁ g₂ g₃ g₄ hL
  intro A hA
  obtain ⟨ι, _, J₀, hB₀, tie₀⟩ := exists_tied hL (hAdm hA) (endA i)
  obtain ⟨ι', _, J₁, hB₁, tie₁⟩ := exists_tied hL (hAdm hA) (endB i)
  have := countable_side
  let κ := (ι × ι') × Side
  have fS : Fintype Side := ⟨{.left, .right}, fun s => by cases s <;> simp⟩
  choose M₁ m₁ Q₁ p₁ H₁ N₁ using fun x : κ => g₁ A hA (J₀ x.1.1) (J₁ x.1.2) (hB₀ _) (hB₁ _) x.2
  choose M₂ m₂ Q₂ p₂ H₂ N₂ using fun x : κ => g₂ A hA (J₀ x.1.1) (J₁ x.1.2) (hB₀ _) (hB₁ _) x.2
  choose M₃ m₃ Q₃ p₃ H₃ N₃ using fun x : κ => g₃ A hA (J₀ x.1.1) (J₁ x.1.2) (hB₀ _) (hB₁ _) x.2
  choose m₄ R₄ Q₄ H₄ using fun x : κ => g₄ A hA (J₀ x.1.1) (J₁ x.1.2) (hB₀ _) (hB₁ _) x.2
  have hv : ∀ e, (A e).valid p e L := (hAdm hA).1.redraw.1
  -- the constants
  set M : ℝ := 1 + ∑ x, (M₁ x + M₂ x + M₃ x) with hMd
  have pos : ∀ x, 0 ≤ M₁ x + M₂ x + M₃ x := fun x => by have := p₁ x; have := p₂ x; have := p₃ x; positivity
  have Mle : ∀ x, M₁ x ≤ M ∧ M₂ x ≤ M ∧ M₃ x ≤ M := fun x => by
    have h := Finset.single_le_sum (f := fun x => M₁ x + M₂ x + M₃ x) (fun y _ => pos y) (Finset.mem_univ x)
    have := p₁ x; have := p₂ x; have := p₃ x
    exact ⟨by linarith, by linarith, by linarith⟩
  have M1 : 1 ≤ M := by
    have : 0 ≤ ∑ x, (M₁ x + M₂ x + M₃ x) := Finset.sum_nonneg fun y _ => pos y
    linarith
  have M0 : 0 < M := by linarith
  set Dm : ℝ := 40*L + 1 + ∑ x, (|m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|) with hDm
  have D40 : 40*L < Dm := by
    have : 0 ≤ ∑ x, (|m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|) := Finset.sum_nonneg fun y _ => by positivity
    linarith
  have Dle : ∀ x, m₁ x ≤ Dm ∧ m₂ x ≤ Dm ∧ m₃ x ≤ Dm ∧ m₄ x ≤ Dm := fun x => by
    have h := Finset.single_le_sum (f := fun x => |m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|)
      (fun y _ => by positivity) (Finset.mem_univ x)
    have := le_abs_self (m₁ x); have := le_abs_self (m₂ x); have := le_abs_self (m₃ x); have := le_abs_self (m₄ x)
    have := abs_nonneg (m₁ x); have := abs_nonneg (m₂ x); have := abs_nonneg (m₃ x); have := abs_nonneg (m₄ x)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- one copy, one height, one side
  have hX : ∀ (C : Copy A) (D : ℝ) (s : Side), ∃ X : Quad, C.compatible → Dm ≤ D → p.clearEnds (D - 40*L) →
      (C.mTest L D false false).Nonempty → ∃ (a : ι) (b : ι') (d₀ d₁ : ℝ),
        let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀ a, J₁ b, d₀, d₁⟩
        let x : κ := ((a, b), s)
        Φ.OK Dm ∧ Serves X Φ M ∧ ∀ R ε : ℝ, 0 ≤ ε → DepNear (Q₁ x C D) Φ R ε → MidNear (Q₂ x C D) Φ R ε →
          ArrNear (Q₃ x C D) Φ R ε → JoinNear (Q₄ x C D) Φ R → ∀ z ∈ X.T, ∀ t ∈ X.T, z.1.2 = t.1.2 →
            Φ.Match R z.1.1 t.1.1 z.2 t.2 → tv (X.L z) (X.L t) ≤ Real.exp (3 * M) * |3 * ε| := by
    intro C D s
    by_cases h : C.compatible ∧ Dm ≤ D ∧ p.clearEnds (D - 40*L) ∧ (C.mTest L D false false).Nonempty
    · obtain ⟨a, b, c, d⟩ := h
      obtain ⟨y, d₀, T₀⟩ := tie₀ C a D d
      obtain ⟨y', d₁, T₁⟩ := tie₁ C a D d
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀ y, J₁ y', d₀, d₁⟩
      let x : κ := ((y, y'), s)
      have ok : ∀ m : ℝ, m ≤ Dm → Φ.OK m := fun m hm => ⟨hm.trans b, a, c, d, T₀, T₁⟩
      have hsub : Φ.mids true ⊆ Φ.mids false := fun z hz => ⟨hz.1, fun e => (((hv e).1 (C.i e)).2.2.2.2.2.2 rfl).2.2.2 _ (hz.2 e)⟩
      obtain ⟨X, hs, hn⟩ := quad_of_strand Φ hv hsub M0
        ((H₁ x C D d₀ d₁ (ok _ (Dle x).1)).mono (p₁ x) (Mle x).1)
        ((H₂ x C D d₀ d₁ (ok _ (Dle x).2.1)).mono (Mle x).2.1)
        ((H₃ x C D d₀ d₁ (ok _ (Dle x).2.2.1)).mono (p₃ x) (Mle x).2.2)
        (H₄ x C D d₀ d₁ (ok _ (Dle x).2.2.2)).1
      exact ⟨X, fun _ _ _ _ => ⟨y, y', d₀, d₁, ok _ le_rfl, hs, hn⟩⟩
    · exact ⟨quad0, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose X hX using hX
  refine ⟨M, Dm, X, M1, D40, fun C hC D hD hcl hne s => ?_, fun ε hε => ?_⟩
  · obtain ⟨a, b, d₀, d₁, -, hs, -⟩ := hX C D s hC hD hcl hne
    exact ⟨_, _, _, _, hs⟩
  · set δ : ℝ := ε / (6 * Real.exp (3 * M)) with hδ
    have δ0 : 0 < δ := by positivity
    have ev : ∀ᶠ R : ℝ in atTop, ∀ x : κ, (∀ (C : Copy A) (D d₀ d₁ : ℝ),
          (⟨k, p, L, i, x.2, C, D, J₀ x.1.1, J₁ x.1.2, d₀, d₁⟩ : Strand A).OK (m₁ x) → p.clearEnds (D - 2*R) →
            DepNear (Q₁ x C D) (⟨k, p, L, i, x.2, C, D, J₀ x.1.1, J₁ x.1.2, d₀, d₁⟩ : Strand A) R δ) ∧
        (∀ (C : Copy A) (D d₀ d₁ : ℝ),
          (⟨k, p, L, i, x.2, C, D, J₀ x.1.1, J₁ x.1.2, d₀, d₁⟩ : Strand A).OK (m₂ x) → p.clearEnds (D - 2*R) →
            MidNear (Q₂ x C D) (⟨k, p, L, i, x.2, C, D, J₀ x.1.1, J₁ x.1.2, d₀, d₁⟩ : Strand A) R δ) ∧
        (∀ (C : Copy A) (D d₀ d₁ : ℝ),
          (⟨k, p, L, i, x.2, C, D, J₀ x.1.1, J₁ x.1.2, d₀, d₁⟩ : Strand A).OK (m₃ x) → p.clearEnds (D - 2*R) →
            ArrNear (Q₃ x C D) (⟨k, p, L, i, x.2, C, D, J₀ x.1.1, J₁ x.1.2, d₀, d₁⟩ : Strand A) R δ) ∧ R₄ x ≤ R :=
      eventually_all.2 fun x => (N₁ x δ δ0).and ((N₂ x δ δ0).and ((N₃ x δ δ0).and (eventually_ge_atTop _)))
    filter_upwards [ev, eventually_ge_atTop (20*L)] with R hR hR20
    intro C hC D hD hcl hne s
    have hcl' : p.clearEnds (D - 40*L) :=
      ⟨lt_of_lt_of_le hcl.1 (by linarith), fun s i => (hcl.2 s i).trans_le (by linarith)⟩
    obtain ⟨a, b, d₀, d₁, ok, -, hn⟩ := hX C D s hC hD hcl' hne
    obtain ⟨r1, r2, r3, r4⟩ := hR ((a, b), s)
    obtain ⟨e1, e2, e3, e4⟩ := Dle ((a, b), s)
    have ok' : ∀ m : ℝ, m ≤ Dm → (⟨k, p, L, i, s, C, D, J₀ a, J₁ b, d₀, d₁⟩ : Strand A).OK m := fun m hm =>
      ⟨hm.trans hD, ok.compat, ok.clear, ok.ne, ok.tied₀, ok.tied₁⟩
    refine ⟨J₀ a, J₁ b, d₀, d₁, fun z hz t ht he hm => ?_⟩
    refine (hn R δ δ0.le (r1 C D d₀ d₁ (ok' _ e1) hcl) (r2 C D d₀ d₁ (ok' _ e2) hcl) (r3 C D d₀ d₁ (ok' _ e3) hcl)
      ((H₄ ((a, b), s) C D d₀ d₁ (ok' _ e4)).2 R r4) z hz t ht he hm).trans_lt ?_
    rw [abs_of_pos (by positivity)]
    have : Real.exp (3 * M) * (3 * δ) = ε / 2 := by rw [hδ]; field_simp; norm_num
    rw [this]; linarith

end IGBlueprint.Lib.N11_4Sde
