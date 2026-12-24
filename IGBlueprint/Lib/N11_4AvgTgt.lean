import IGBlueprint.Lib.N11_4ArvMeas
import IGBlueprint.Lib.N11_4ArvLft
import IGBlueprint.Lib.N11_4RflPath

/-!
# Node 11.4, the arrival gates: the fixed places near a corner

The members of `midK` keep a positive distance from the line. So the strip of a small height `η` over the line below the level
`20L` belongs to the domain of every key. `corner_place`: near the corner `turn (t exp (20L))` a base point `P`, an arc `B` from
`P` at the height `η` to the level `3L`, an arc `A` from there to the end within `4L`, an arc `V` from `P` to the corner beyond `5L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Avg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv

variable {J : Junction}

theorem turn_near {e : End} {D : ℝ} {z : ℂ} : e.turn (pt z) ∈ e.near (-D) ↔ ‖z‖ < Real.exp D := by
  rw [near_eq_preimage, neg_neg, mem_preimage, show turnHomeo e (e.turn (pt z)) = pt z from (turnHomeo e).symm_apply_apply _]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [← (OnePoint.coe_injective h : w = z)]
    exact mem_ball_zero_iff.1 hw
  · exact fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩

theorem turn_half {e : End} {z : ℂ} : e.turn (pt z) ∈ half ↔ 0 < z.im := by
  rw [turn_mem_half]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [← (OnePoint.coe_injective h : w = z)]
    exact hw
  · exact fun h => ⟨z, h, rfl⟩

theorem turn_cont (e : End) : Continuous fun z : ℂ => e.turn (pt z) := (turnHomeo e).continuous.comp OnePoint.continuous_coe

theorem turn_inj (e : End) {z w : ℂ} (h : e.turn (pt z) = e.turn (pt w)) : z = w :=
  OnePoint.coe_injective ((turnHomeo e).injective h)

/-- The slits keep off the line. -/
theorem slit_height (hJ : J.OK) : ∃ η : ℝ, 0 < η ∧ ∀ k, SlitKey J k → ∀ z : ℂ, J.e.turn (pt z) ∈ k.2.trace → η ≤ z.im := by
  obtain ⟨hK, hM⟩ := hJ.central.midCompact J.i
  set M : Set Sph := {q | ∃ c ∈ J.midK J.i, q ∈ c.trace} with hMd
  have hMc : IsClosed M := N11_4Rfl.isClosed_traces hK
  have hMh : M ⊆ half := fun q ⟨c, hc, hq⟩ => (hM c hc).2.1 hq
  set A : Set ℂ := {z | J.e.turn (pt z) ∈ M} with hA
  have hAc : IsCompact A := by
    have e : A = pt ⁻¹' (turnHomeo J.e ⁻¹' M) := rfl
    rw [e]
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff fun p hp => ?_).2
      (hMc.preimage (turnHomeo J.e).continuous).isCompact
    induction p using OnePoint.rec with
    | infty =>
      have h1 : J.e.turn pole ∈ half := hMh hp
      exact absurd ((turn_mem_half J.e _).1 h1) N17_2Comp.pole_not_mem_half
    | coe z => exact ⟨z, rfl⟩
  have hkA : ∀ k, SlitKey J k → ∀ z : ℂ, J.e.turn (pt z) ∈ k.2.trace → z ∈ A := fun k hk z hz => by
    obtain ⟨c, hc, h⟩ := hk.on_member
    exact ⟨c, hc, h hz⟩
  rcases A.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun k hk z hz => absurd (hkA k hk z hz) (h0 ▸ notMem_empty z)⟩
  · obtain ⟨m, hm, hmin⟩ := hAc.exists_isMinOn h0 continuous_im.continuousOn
    exact ⟨m.im, turn_half.1 (hMh hm), fun k hk z hz => hmin (hkA k hk z hz)⟩

/-- The fixed places near the corner with the sign `t`. -/
structure Place (J : Junction) (t : ℝ) (P : ℂ) (σ : ℝ) (B O A V : Set Sph) (P' : Sph) : Prop where
  ne : P ≠ 0
  pos : 0 < σ
  bclosed : IsClosed B
  oopen : IsOpen O
  sub : B ⊆ O
  bconn : IsPreconnected B
  base : pt P ∈ B
  other : P' ∈ B
  ball : ∀ k, SlitKey J k → pt '' ball P σ ⊆ (acut J k)ᶜ
  off : ∀ k, SlitKey J k → O ⊆ (acut J k)ᶜ
  aconn : IsPreconnected A
  abase : P' ∈ A
  aend : J.e.turn (pt 0) ∈ A
  anear : A ⊆ J.e.near (-(4 * J.L))
  aoff : ∀ k, SlitKey J k → A \ {J.e.turn (pt 0)} ⊆ (acut J k)ᶜ
  vconn : IsPreconnected V
  vbase : pt P ∈ V
  vend : J.e.turn (realPt (t * Real.exp (20 * J.L))) ∈ V
  vfar : V ⊆ (J.e.near (-(5 * J.L)))ᶜ
  voff : ∀ k, SlitKey J k → ∀ p ∈ V, p = J.e.turn (realPt (t * Real.exp (20 * J.L))) ∨ (p ∈ closure half ∧ p ∉ far J ∧ p ∉ k.2.trace)

theorem corner_place (hJ : J.OK) {t : ℝ} (ht : t = 1 ∨ t = -1) : ∃ P σ B O A V P', Place J t P σ B O A V P' := by
  have hL := hJ.pos
  obtain ⟨η₀, hη₀, hslit⟩ := slit_height hJ
  set X := Real.exp (19 * J.L) with hX
  set Y := Real.exp (3 * J.L) with hY
  have hX0 : 0 < X := Real.exp_pos _
  have hY0 : 0 < Y := Real.exp_pos _
  have hYX : Y < X := Real.exp_lt_exp.2 (by linarith)
  have hX20 : X < Real.exp (20 * J.L) := Real.exp_lt_exp.2 (by linarith)
  have hY4 : Y < Real.exp (4 * J.L) := Real.exp_lt_exp.2 (by linarith)
  have hX5 : Real.exp (5 * J.L) < X := Real.exp_lt_exp.2 (by linarith)
  have h420 : Real.exp (4 * J.L) < Real.exp (20 * J.L) := Real.exp_lt_exp.2 (by linarith)
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η < η₀ ∧ Y + 2 * η < Real.exp (4 * J.L) ∧ X + 4 * η < Real.exp (20 * J.L) := by
    refine ⟨min (η₀ / 3) (min ((Real.exp (4 * J.L) - Y) / 3) ((Real.exp (20 * J.L) - X) / 5)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    · linarith [min_le_left (η₀ / 3) (min ((Real.exp (4 * J.L) - Y) / 3) ((Real.exp (20 * J.L) - X) / 5))]
    · linarith [(min_le_right (η₀ / 3) (min ((Real.exp (4 * J.L) - Y) / 3) ((Real.exp (20 * J.L) - X) / 5))).trans (min_le_left _ _)]
    · linarith [(min_le_right (η₀ / 3) (min ((Real.exp (4 * J.L) - Y) / 3) ((Real.exp (20 * J.L) - X) / 5))).trans (min_le_right _ _)]
  have ht1 : |t| = 1 := by rcases ht with rfl | rfl <;> simp
  have hre : ∀ x y : ℝ, |x| ≤ ‖(⟨t * x, y⟩ : ℂ)‖ := fun x y => by
    have := abs_re_le_norm (⟨t * x, y⟩ : ℂ)
    rwa [show (⟨t * x, y⟩ : ℂ).re = t * x from rfl, abs_mul, ht1, one_mul] at this
  have hle : ∀ x y : ℝ, ‖(⟨t * x, y⟩ : ℂ)‖ ≤ |x| + |y| := fun x y => by
    have := norm_le_abs_re_add_abs_im (⟨t * x, y⟩ : ℂ)
    rwa [show (⟨t * x, y⟩ : ℂ).re = t * x from rfl, abs_mul, ht1, one_mul] at this
  -- low points belong to every domain
  have hdom : ∀ k, SlitKey J k → ∀ z : ℂ, 0 < z.im → z.im < η₀ → ‖z‖ < Real.exp (20 * J.L) → J.e.turn (pt z) ∈ (acut J k)ᶜ :=
    fun k hk z hz hz1 hz2 => mem_dom.2 ⟨turn_half.2 hz, fun h => h (turn_near.2 hz2), fun h => absurd (hslit k hk z h) (not_le.2 hz1)⟩
  have hpc : ∀ y : ℝ, Continuous fun x : ℝ => (⟨t * x, y⟩ : ℂ) := fun y => by
    have : (fun x : ℝ => (⟨t * x, y⟩ : ℂ)) = fun x : ℝ => ((t * x : ℝ) : ℂ) + (y : ℂ) * I := funext fun x => by
      apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hpc' : ∀ x : ℝ, Continuous fun y : ℝ => (⟨t * x, y⟩ : ℂ) := fun x => by
    have : (fun y : ℝ => (⟨t * x, y⟩ : ℂ)) = fun y : ℝ => ((t * x : ℝ) : ℂ) + (y : ℂ) * I := funext fun y => by
      apply Complex.ext <;> simp
    rw [this]; fun_prop
  set R : Set ℂ := {z | z.im ∈ Ioo (η / 2) (2 * η) ∧ ‖z‖ < Real.exp (20 * J.L)} with hR
  have hRo : IsOpen R := (isOpen_Ioo.preimage continuous_im).inter (isOpen_lt continuous_norm continuous_const)
  set O : Set Sph := turnHomeo J.e '' (pt '' R) with hO
  have hOo : IsOpen O := (turnHomeo J.e).isOpenMap _ (OnePoint.isOpenMap_coe _ hRo)
  set g : ℝ → Sph := fun x => J.e.turn (pt ⟨t * x, η⟩) with hg
  have hgc : Continuous g := (turn_cont J.e).comp (hpc η)
  have hBO : g '' Icc Y X ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨⟨t * x, η⟩, ⟨⟨by show η / 2 < η; linarith, by show η < 2 * η; linarith⟩, ?_⟩, rfl⟩, rfl⟩
    refine (hle _ _).trans_lt ?_
    rw [abs_of_pos (hY0.trans_le hx.1), abs_of_pos hη]
    linarith [hx.2]
  have hOdom : ∀ k, SlitKey J k → O ⊆ (acut J k)ᶜ := by
    rintro k hk _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hdom k hk z (by linarith [hz.1.1]) (by linarith [hz.1.2]) hz.2
  -- the base point
  have hgX : g X ∈ g '' Icc Y X := ⟨X, ⟨hYX.le, le_rfl⟩, rfl⟩
  obtain ⟨P, hPi, hP⟩ : g X ∈ half := turn_half.2 hη
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hPi
  obtain ⟨σ, hσ, hball⟩ := Metric.isOpen_iff.1 (hOo.preimage OnePoint.continuous_coe) P (by
    show pt P ∈ O
    rw [show pt P = g X from hP]
    exact hBO hgX)
  -- the arc to the end
  set A : Set Sph := (fun c : ℝ => J.e.turn (pt (c * ⟨t * Y, η⟩))) '' Icc 0 1 with hA
  -- the arc to the corner
  set V₁ : Set Sph := (fun y : ℝ => J.e.turn (pt ⟨t * X, y⟩)) '' Icc 0 η with hV₁
  set V₂ : Set Sph := (fun x : ℝ => J.e.turn (pt ⟨t * x, 0⟩)) '' Icc X (Real.exp (20 * J.L)) with hV₂
  have hreal : ∀ x : ℝ, (⟨t * x, 0⟩ : ℂ) = ((t * x : ℝ) : ℂ) := fun x => rfl
  have hcl : ∀ z : ℂ, 0 ≤ z.im → J.e.turn (pt z) ∈ closure half := fun z hz => by
    refine map_mem_closure (turnHomeo J.e).continuous (N6_1.pt_mem_closure_half' hz) fun q hq => (turn_mem_half J.e q).2 hq
  refine ⟨P, σ, g '' Icc Y X, O, A, V₁ ∪ V₂, g Y, ?_⟩
  exact
    { ne := hP0
      pos := hσ
      bclosed := (isCompact_Icc.image hgc).isClosed
      oopen := hOo
      sub := hBO
      bconn := isPreconnected_Icc.image _ hgc.continuousOn
      base := by rw [show pt P = g X from hP]; exact hgX
      other := ⟨Y, ⟨le_rfl, hYX.le⟩, rfl⟩
      ball := fun k hk => by
        rintro _ ⟨y, hy, rfl⟩
        exact hOdom k hk (hball hy)
      off := hOdom
      aconn := isPreconnected_Icc.image _ ((turn_cont J.e).comp (by fun_prop)).continuousOn
      abase := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hg]⟩
      aend := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      anear := by
        rintro _ ⟨c, hc, rfl⟩
        refine turn_near.2 ?_
        rw [norm_mul, norm_real, Real.norm_of_nonneg hc.1]
        refine (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans_lt ((hle _ _).trans_lt ?_)
        rw [abs_of_pos hY0, abs_of_pos hη]; linarith
      aoff := by
        rintro k hk _ ⟨⟨c, hc, rfl⟩, hne⟩
        have hc0 : 0 < c := hc.1.lt_of_ne fun e => hne (by rw [← e]; simp)
        have hi : ((c : ℂ) * ⟨t * Y, η⟩).im = c * η := by rw [im_ofReal_mul]
        refine hdom k hk _ (by rw [hi]; exact mul_pos hc0 hη) (by rw [hi]; nlinarith [hc.2]) ?_
        rw [norm_mul, norm_real, Real.norm_of_nonneg hc.1]
        refine (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans_lt ((hle _ _).trans_lt ?_)
        rw [abs_of_pos hY0, abs_of_pos hη]; linarith
      vconn := by
        refine IsPreconnected.union (J.e.turn (pt ⟨t * X, 0⟩)) ⟨0, ⟨le_rfl, hη.le⟩, rfl⟩ ⟨X, ⟨le_rfl, hX20.le⟩, rfl⟩
          (isPreconnected_Icc.image _ ((turn_cont J.e).comp (hpc' X)).continuousOn)
          (isPreconnected_Icc.image _ ((turn_cont J.e).comp (hpc 0)).continuousOn)
      vbase := by
        rw [show pt P = g X from hP]
        exact Or.inl ⟨η, ⟨hη.le, le_rfl⟩, rfl⟩
      vend := Or.inr ⟨_, ⟨hX20.le, le_rfl⟩, rfl⟩
      vfar := by
        rintro _ (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩) h
        · have := turn_near.1 h
          linarith [hre X y, le_abs_self X]
        · have := turn_near.1 h
          linarith [hre x 0, le_abs_self x, hx.1]
      voff := by
        rintro k hk _ (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
        · refine Or.inr ⟨hcl _ hy.1, fun h => h (turn_near.2 ?_), fun h => ?_⟩
          · refine (hle _ _).trans_lt ?_
            rw [abs_of_pos hX0, abs_of_nonneg hy.1]; linarith [hy.2]
          · have : η₀ ≤ y := hslit k hk _ h
            linarith [hy.2]
        · rcases hx.2.eq_or_lt with e | h
          · refine Or.inl ?_
            rw [e]; rfl
          · refine Or.inr ⟨hcl _ le_rfl, fun h' => h' (turn_near.2 ?_), fun h' => ?_⟩
            · refine (hle _ _).trans_lt ?_
              rw [abs_of_pos (hX0.trans_le hx.1), abs_zero, add_zero]; exact h
            · have : η₀ ≤ 0 := hslit k hk _ h'
              linarith }

end IGBlueprint.Lib.N11_4Avg
