import IGBlueprint.Lib.N10_9FinGd

/-!
# Node 10.9: regular bands in space and time

`n10_9`: the assembly. A site is bad only if its row or the row before has a rare pattern of the shields or of the redrawn middle
path near the level of the site, or if the hidden stage is missing; each type has a small probability per site.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **Node 10.9.** -/
theorem n10_9 (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    (e : End) (b q : ℝ) (hb : 0 < b) (hq : 0 < q) (n : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ L₀ R : ℝ, 0 < L₀ ∧ 0 < R ∧ ∀ L : ℝ, L₀ ≤ L → ∀ a : Fin n → ℝ,
      (∀ i, |a i| ≤ B*L) → ∃ T : BandTests, T.view ≤ R*L ∧
        T.valid p e b L a ∧ T.works p k e L q := by
  let κ : Type := Fin n ⊕ Bool
  have hc : 0 < b + 2 := by linarith
  obtain ⟨θ', hθ', -, HU⟩ := sp_fin (Unit ⊕ Unit ⊕ Unit ⊕ Unit) hq
  obtain ⟨G, L₁, hG, hL₁, HS⟩ := shield_all hp hw hk e hθ' hc κ
  obtain ⟨L₂, hL₂, HM⟩ := mid_all hp hw hk e hθ' hc κ
  obtain ⟨L₃, hL₃, HX⟩ := missing_sp p k hp hw hk e hθ'
  obtain ⟨C, c, hC, hc', HT⟩ := missing_tail p k hp hw hk e
  refine ⟨L₁ + L₂ + L₃ + G + 11, 2 * b + B + 5, by positivity, by positivity, fun L hL a ha => ?_⟩
  have hL0 : 0 < L := by linarith
  have hbL : 0 < b * L := by positivity
  have hBL : 0 < B * L := by positivity
  set A := (b + 1) * L + 1 with hA
  have hA0 : 0 < A := by positivity
  let lam : κ → ℝ := fun x => match x with
    | .inl i => a i
    | .inr true => (b + 1 / 2) * L
    | .inr false => -((b + 1 / 2) * L)
  obtain ⟨ρM, δ₂, δM, δ₀, hρM, hδ₂, hδM, hδ₀, HM⟩ := HM L (by linarith) (A := A + G) (by linarith) (by linarith) lam
  obtain ⟨ρS, r, δ₃, hρS, hr, hδ₃, HS⟩ := HS L (by linarith) hA0 (by linarith) hδ₂ lam
  obtain ⟨δ₄, hδ₄, HF⟩ := geo_far A hδ₃
  obtain ⟨D₁, hD₁, HM⟩ := HM (A + L)
  obtain ⟨D₂, hD₂, HS⟩ := HS (A' := A + L) (by linarith)
  obtain ⟨D₃, hD₃, HX⟩ := HX L (by linarith)
  set δ := min (min δ₃ δ₄) (min (min δM δ₀) δ₂) with hδ
  have e3 : δ ≤ δ₃ := (min_le_left _ _).trans (min_le_left _ _)
  have e4 : δ ≤ δ₄ := (min_le_left _ _).trans (min_le_right _ _)
  have em : δ ≤ δM := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e0 : δ ≤ δ₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let Q : Pr := ⟨A, A + L, L / 10, Finset.univ.image lam, ρM, ρS, r, δ⟩
  have hΛ : ∀ ℓ ∈ Q.Λ, ∃ i, lam i = ℓ := fun ℓ hℓ => by
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hℓ; exact ⟨i, h⟩
  have hΛ' : ∀ i, lam i ∈ Q.Λ := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨T, hTV, hTv, hTa⟩ := tests p e hb (by linarith : 10 ≤ L) a Q
    ⟨hA0, by positivity, hρM, hρS, hr, by positivity⟩ hA le_rfl rfl (fun i => hΛ' (.inl i)) (hΛ' (.inr true))
    (hΛ' (.inr false)) (V := (2 * b + B + 5) * L) (by show A + L < _; rw [hA]; linarith) fun ℓ hℓ => by
      obtain ⟨i, rfl⟩ := hΛ ℓ hℓ
      show |lam i| + L / 10 < _
      rcases i with i | _ | _
      · have := ha i
        show |a i| + L / 10 < _
        linarith
      · show |-((b + 1 / 2) * L)| + L / 10 < _
        rw [abs_neg, abs_of_pos (by positivity)]; linarith
      · show |(b + 1 / 2) * L| + L / 10 < _
        rw [abs_of_pos (by positivity)]; linarith
  refine ⟨T, hTV.le, hTv, C, c, D₁ + D₂ + D₃ + 2 * T.view + 1, hC, hc', by linarith, fun D hD P hP => ?_⟩
  have hV0 : 0 < T.view := by rw [hTV]; positivity
  have hPp := hP.1
  have hgood : ∀ᵐ X ∂P, ∀ j : ℤ, (X.old j, (X.visible p k j).2.1) ∈ GP ∧ (X.old (j + 1), (X.visible p k j).2.1) ∈ GP :=
    ae_all_iff.2 fun j => (row_gp hp hw hk hP j).and (mid_gp hp hw hk hP j)
  have hshown : ∀ᵐ X ∂P, ∀ u : Site, T.shown p k e L D u X ↔
      Gd Q (fun s => e.displacement (p.wall s) = 0) (hl e L D u.2) (X.visible p k u.1) := by
    filter_upwards [hgood] with X hX u
    have h1 := hTa (hl e L D u.2) (X.visible p k u.1) (view_half (hX u.1).1 (hX u.1).2)
    rw [← h1, ← hTV]
    exact Iff.rfl
  have hM := HM D (by linarith) P hP
  constructor
  · refine Sp.sparse ?_ hq.le
    refine (HU (μ := P) (U := fun t (u : Site) X => match t with
      | .inl _ => BandTests.missing p k e L D u X
      | .inr (.inl _) => ¬ Mg (A + G) (A + L) (L / 10) δ₂ δM δ₀ ρM lam (hl e L D u.2) (X.visible p k u.1).2.1
          (X.old (u.1 + 1))
      | .inr (.inr (.inl _)) => ¬ Mg (A + G) (A + L) (L / 10) δ₂ δM δ₀ ρM lam (hl e L D u.2)
          (X.visible p k (u.1 - 1)).2.1 (X.old (u.1 - 1 + 1))
      | .inr (.inr (.inr _)) => ¬ Occ (X.old u.1).rep (FW (A + G) δ₂ (hl e L D u.2)) ∧
          ¬ ∀ s, Sgd A (A + L) (L / 10) δ₃ ρS r lam (e.displacement (p.wall s) = 0) (hl e L D u.2) s (X.old u.1)
            (sv p k s u.1 X)) ?_).mono hq.le le_rfl ?_
    · rintro (- | - | - | -)
      · exact HX D (by linarith) P hP
      · exact hM
      · exact hM.comp (f := fun u : Site => (u.1 - 1, u.2)) fun u v h => by
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact Prod.ext (by simpa using h1) h2
      · exact HS D (by linarith) P hP
    · filter_upwards [hgood, hshown] with X hX hsh u hbad
      by_contra hn
      push Not at hn
      have n1 := hn (.inl ())
      have n2 := not_not.1 (hn (.inr (.inl ())))
      have n3 := not_not.1 (hn (.inr (.inr (.inl ()))))
      have n4 := hn (.inr (.inr (.inr ())))
      rw [sub_add_cancel] at n3
      refine hbad.elim (fun h => h ((hsh u).2 ?_)) n1
      have n5 : ∀ s, Sgd A (A + L) (L / 10) δ₃ ρS r lam (e.displacement (p.wall s) = 0) (hl e L D u.2) s (X.old u.1)
            (sv p k s u.1 X) := not_not.1 fun h => n4 ⟨n3.fw, not_forall.1 h⟩
      exact gd_of (Q := Q) n3 n2 (show A ≤ A + G by linarith) hΛ e2 em e0 e3 e4 n5
        fun s t => HF (hX u.1).1 (n5 s).ps t
  · intro u
    refine ⟨?_, HT L D hL0.le (by linarith) P hP u⟩
    have h1 : NullMeasurableSet {X | T.shown p k e L D u X} P :=
      ((visible_aem p k hp hw hk hP u.1).nullMeasurableSet_preimage (measurableSet_gd Q _ (hl e L D u.2))).congr
        (hshown.mono fun X hX => propext (hX u).symm)
    exact h1.compl.union (Mi.site_null hp hw hk hP e L D u)

end IGBlueprint.Lib.N10_9Fin
