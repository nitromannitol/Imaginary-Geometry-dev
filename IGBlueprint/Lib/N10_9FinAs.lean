import IGBlueprint.Lib.N10_9FinAl

/-!
# Node 10.9: all types of failure of the shields

`shield_all`: with one failure probability both shields of a row are good at a site, if the middle path before is far from the walls.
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

variable {p : Profile} {k : ℝ} {e : End}

/-- The shield `S` on the side `s` is good near the level `h`; `z`: it is the wall there. -/
structure Sgd {κ : Type} (A A' g δ₃ : ℝ) (ρS r : ℕ → ℝ) (lam : κ → ℝ) (z : Prop) (h : ℝ) (s : Side) (M S : Curve) : Prop where
  lp : ¬ Occ (zm h S) (LpP A A' ρS)
  rt : ∀ i, ¬ Occ (zm h S) (Rt (lam i) g)
  wl : ¬ Occ (zm h S) (OnP (if z then Wd A \ closure s.physicalRay else DkP A s r))
  ps : ¬ Mt (zm h M) (zm h S) (PrP (A + 1) δ₃)

theorem lp_mono {A A' : ℝ} {ρ ρ' : ℕ → ℝ} (h : ∀ n, ρ n ≤ ρ' n) : LpP A A' ρ ⊆ LpP A A' ρ' := by
  rintro x ⟨a, b, c, n, h3, h4⟩
  exact ⟨a, b, c, n, h3.trans_le (h n), h4⟩

theorem Sgd.mono {κ : Type} {A A' g δ₃ δ₃' : ℝ} {ρS r ρS' r' : ℕ → ℝ} {lam : κ → ℝ} {z : Prop} {h : ℝ} {s : Side}
    {M S : Curve} (H : Sgd A A' g δ₃ ρS r lam z h s M S) (h1 : ∀ n, ρS' n ≤ ρS n) (h2 : ∀ n, r' n ≤ r n) (h3 : δ₃' ≤ δ₃) :
    Sgd A A' g δ₃' ρS' r' lam z h s M S := by
  refine ⟨fun h => H.lp (occ_mono (lp_mono h1) h), H.rt, fun h => H.wl ?_, ?_⟩
  · obtain ⟨t, ht⟩ := occ_onP.1 h
    refine occ_onP.2 ⟨t, ?_⟩
    by_cases hz : z
    · rw [ite_eq_left hz] at ht ⊢; exact ht
    · rw [ite_eq_right hz] at ht ⊢
      exact ⟨ht.1, ht.2.imp fun n hn => hn.trans_le (h2 n)⟩
  · rintro ⟨t, t', b1, b2, b3⟩
    exact H.ps ⟨t, t', b1, b2, b3.trans_le h3⟩

/-- **All types of failure of the shield on one side.** -/
theorem shield_one (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) (s : Side) {θ : ℝ} (hθ : 0 < θ) {c : ℝ}
    (hc : 0 < c) (κ : Type) [Finite κ] : ∃ G L₀ : ℝ, 0 < G ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ {A δ₂ : ℝ}, 0 < A → A ≤ c * L →
    0 < δ₂ → ∀ lam : κ → ℝ, ∃ (ρS r : ℕ → ℝ) (δ₃ : ℝ), (∀ n, 0 < ρS n) ∧ (∀ n, 0 < r n) ∧ 0 < δ₃ ∧ ∀ {A' : ℝ}, A ≤ A' →
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
      Sp P θ (fun (u : Site) X => ¬ Occ (X.old u.1).rep (FW (A + G) δ₂ (hl e L D u.2)) ∧
        ¬ Sgd A A' (L / 10) δ₃ ρS r lam (e.displacement (p.wall s) = 0) (hl e L D u.2) s (X.old u.1) (sv p k s u.1 X)) := by
  obtain ⟨θ', hθ', hθ1, HU⟩ := sp_fin (Unit ⊕ Unit ⊕ κ) hθ
  obtain ⟨Mc, hMc⟩ := exists_nat_gt (2 * c + 2)
  have hMc0 : 0 < Mc := by
    have : (0 : ℝ) < Mc := by linarith
    exact_mod_cast this
  obtain ⟨G₁, L₁, hG₁, hL₁, H1⟩ := ty_clear hp hw hk e s hθ' hθ1 hMc0
  obtain ⟨G₂, L₂, hG₂, hL₂, H2⟩ := ty_ret hp hw hk e s hθ' hθ1
  -- loops and the wall, in one form for both cases
  obtain ⟨G₃, L₃, hG₃, hL₃, H3⟩ : ∃ G L₁ : ℝ, 0 < G ∧ 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ {A δ₂ : ℝ}, 0 < A → 0 < δ₂ →
      2 * A + 5 * G + 7 < Mc * L → ∃ (ρ q : ℕ → ℝ), (∀ n, 0 < ρ n) ∧ (∀ n, 0 < q n) ∧ ∀ {A' : ℝ}, A ≤ A' →
      ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
        Sp P θ' (fun (u : Site) X => ¬ Occ (X.old u.1).rep (FW (A + 2 * G + 5) δ₂ (hl e L D u.2)) ∧
          Occ (zm (hl e L D u.2) (sv p k s u.1 X)) (LpP A A' ρ ∪
            OnP (if e.displacement (p.wall s) = 0 then Wd A \ closure s.physicalRay else DkP A s q))) := by
    by_cases hz : e.displacement (p.wall s) = 0
    · obtain ⟨L₁, hL₁, H⟩ := ty_flat hp hw hk e s hz hθ' hθ1
      refine ⟨1, L₁, one_pos, hL₁, fun L hL {A δ₂} hA _ _ => ⟨fun n => 1 / ((n : ℝ) + 1), fun _ => 1, fun n => by positivity,
        fun _ => one_pos, fun {A'} hA' => ?_⟩⟩
      obtain ⟨D₀, hD₀, H⟩ := H L hL hA hA'
      refine ⟨D₀, hD₀, fun D hD P hP => (H D hD P hP).mono hθ'.le le_rfl (.of_forall fun X u h => ?_)⟩
      have h2 := h.2
      rw [ite_eq_left hz] at h2
      exact h2
    · obtain ⟨G, L₁, hG, hL₁, H⟩ := ty_bad hp hw hk e s hz hθ' hθ1 hMc0
      refine ⟨G, L₁, hG, hL₁, fun L hL {A δ₂} hA hδ₂ hAL => ?_⟩
      obtain ⟨ρ, q, δ, hρ, hq, -, H⟩ := H L hL hA hδ₂ hAL
      refine ⟨ρ, q, hρ, hq, fun {A'} hA' => ?_⟩
      obtain ⟨D₀, hD₀, H⟩ := H hA'
      refine ⟨D₀, hD₀, fun D hD P hP => (H D hD P hP).mono hθ'.le le_rfl (.of_forall fun X u h => ⟨h.1, ?_⟩)⟩
      have h2 := h.2
      rw [ite_eq_right hz, occ_union] at h2
      refine occ_zm.1 (occ_mono ?_ (occ_union.2 h2))
      rintro x (hx | hx)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨s, by cases s <;> decide, hx⟩
  set K := L₁ + L₂ + L₃ + 5 * G₁ + 40 * G₂ + 5 * G₃ + 19 with hK
  refine ⟨2 * G₃ + 5, K, by positivity, by positivity, fun L hL {A δ₂} hA hAc hδ₂ lam => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hMcL : (2 * c + 2) * L < Mc * L := mul_lt_mul_of_pos_right hMc hL0
  obtain ⟨δ₁, D₁, hδ₁, hD₁, H1⟩ := H1 L (by linarith) (A := A + 1 + 1) (d := δ₂ / 2) (by positivity) (by positivity)
    (by linarith)
  obtain ⟨ρ, q, hρ, hq, H3⟩ := H3 L (by linarith) hA hδ₂ (by linarith)
  choose D₂ hD₂ H2 using fun i : κ => H2 L (by linarith) (g := L / 10) (ℓ := lam i) (by linarith) (by linarith)
  obtain ⟨D₄, hD₄⟩ := Finite.exists_le D₂
  refine ⟨ρ, q, min δ₁ (δ₂ / 2), hρ, hq, by positivity, fun {A'} hA' => ?_⟩
  obtain ⟨D₃, hD₃, H3⟩ := H3 hA'
  refine ⟨D₁ + D₃ + |D₄|, by positivity, fun D hD P hP => ?_⟩
  have hPp := hP.1
  have a3 := le_abs_self D₄
  have a4 := abs_nonneg D₄
  refine (HU (μ := P) (U := fun t (u : Site) X => match t with
    | .inl _ => Occ (sv p k s u.1 X).rep (PC (A + 1 + 1) (δ₂ / 2) δ₁ (hl e L D u.2) s (X.old u.1))
    | .inr (.inl _) => ¬ Occ (X.old u.1).rep (FW (A + 2 * G₃ + 5) δ₂ (hl e L D u.2)) ∧
          Occ (zm (hl e L D u.2) (sv p k s u.1 X)) (LpP A A' ρ ∪
            OnP (if e.displacement (p.wall s) = 0 then Wd A \ closure s.physicalRay else DkP A s q))
    | .inr (.inr i) => Occ (sv p k s u.1 X).rep (Rt (hl e L D u.2 + lam i) (L / 10))) ?_).mono hθ.le le_rfl
    (.of_forall fun X u hbad => ?_)
  · rintro (- | - | i)
    · exact H1 D (by linarith) P hP
    · exact H3 D (by linarith) P hP
    · exact H2 i D (by linarith [hD₄ i]) P hP
  · obtain ⟨hfw, hbad⟩ := hbad
    by_contra hn
    push Not at hn
    refine hbad ?_
    have hfw' : ¬ Occ (X.old u.1).rep (FW (A + 2 * G₃ + 5) δ₂ (hl e L D u.2)) := by
      rwa [show A + 2 * G₃ + 5 = A + (2 * G₃ + 5) by ring]
    have h3 : ¬ Occ (zm (hl e L D u.2) (sv p k s u.1 X)) (LpP A A' ρ ∪
            OnP (if e.displacement (p.wall s) = 0 then Wd A \ closure s.physicalRay else DkP A s q)) := fun ho =>
      hn (.inr (.inl ())) ⟨hfw', ho⟩
    rw [occ_union, not_or] at h3
    refine ⟨h3.1, fun i ho => hn (.inr (.inr i)) ?_, h3.2, ?_⟩
    · show Occ _ _
      rw [← sh_rt]; exact ho
    · refine geo_ps (d₃ := δ₂ / 2) (δ₂ := δ₂) (s := s) (by linarith [min_le_right δ₁ (δ₂ / 2)]) (fun ho => hn (.inl ()) ?_) fun ho => hfw' ?_
      · exact occ_mono (PC_mono (min_le_left _ _) _ _) ho
      · refine occ_mono (fun x hx => ?_) ho
        exact ⟨⟨wd_mono (by linarith) hx.1.1, hx.1.2⟩, ⟨wd_mono (by linarith) hx.2.1.1, hx.2.1.2⟩,
          ⟨wd_mono (by linarith) hx.2.2.1, hx.2.2.2⟩⟩

/-- **All types of failure of the shields.** -/
theorem shield_all (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) {θ : ℝ} (hθ : 0 < θ) {c : ℝ}
    (hc : 0 < c) (κ : Type) [Finite κ] : ∃ G L₀ : ℝ, 0 < G ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ {A δ₂ : ℝ}, 0 < A → A ≤ c * L →
    0 < δ₂ → ∀ lam : κ → ℝ, ∃ (ρS r : ℕ → ℝ) (δ₃ : ℝ), (∀ n, 0 < ρS n) ∧ (∀ n, 0 < r n) ∧ 0 < δ₃ ∧ ∀ {A' : ℝ}, A ≤ A' →
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
      Sp P θ (fun (u : Site) X => ¬ Occ (X.old u.1).rep (FW (A + G) δ₂ (hl e L D u.2)) ∧
        ¬ ∀ s, Sgd A A' (L / 10) δ₃ ρS r lam (e.displacement (p.wall s) = 0) (hl e L D u.2) s (X.old u.1)
          (sv p k s u.1 X)) := by
  obtain ⟨θ', hθ', hθ1, HU⟩ := sp_fin Side hθ
  choose G L₀ hG hL₀ H using fun s => shield_one hp hw hk e s hθ' hc κ
  have g1 := hG .left
  have g2 := hG .right
  have l1 := hL₀ .left
  have l2 := hL₀ .right
  refine ⟨G .left + G .right, L₀ .left + L₀ .right, by positivity, by positivity, fun L hL {A δ₂} hA hAc hδ₂ lam => ?_⟩
  choose ρ r δ hρ hr hδ H using fun s => H s L (by cases s <;> linarith) hA hAc hδ₂ lam
  refine ⟨fun n => min (ρ .left n) (ρ .right n), fun n => min (r .left n) (r .right n), min (δ .left) (δ .right),
    fun n => lt_min (hρ _ _) (hρ _ _), fun n => lt_min (hr _ _) (hr _ _), lt_min (hδ _) (hδ _), fun {A'} hA' => ?_⟩
  choose D₀ hD₀ H using fun s => H s hA'
  have d1 := hD₀ .left
  have d2 := hD₀ .right
  refine ⟨D₀ .left + D₀ .right, by positivity, fun D hD P hP => ?_⟩
  have hPp := hP.1
  refine (HU fun s => H s D (by cases s <;> linarith) P hP).mono hθ.le le_rfl (.of_forall fun X u hbad => ?_)
  obtain ⟨h1, h2⟩ := hbad
  push Not at h2
  obtain ⟨s, h2⟩ := h2
  refine ⟨s, fun ho => h1 ?_, fun hs => h2 (hs.mono (fun n => ?_) (fun n => ?_) ?_)⟩
  · have hGs : A + G s ≤ A + (G .left + G .right) := by cases s <;> linarith
    refine occ_mono (fun x hx => ?_) ho
    exact ⟨⟨wd_mono hGs hx.1.1, hx.1.2⟩, ⟨wd_mono hGs hx.2.1.1, hx.2.1.2⟩, ⟨wd_mono hGs hx.2.2.1, hx.2.2.2⟩⟩
  · cases s; exacts [min_le_left _ _, min_le_right _ _]
  · cases s; exacts [min_le_left _ _, min_le_right _ _]
  · cases s; exacts [min_le_left _ _, min_le_right _ _]

end IGBlueprint.Lib.N10_9Fin
