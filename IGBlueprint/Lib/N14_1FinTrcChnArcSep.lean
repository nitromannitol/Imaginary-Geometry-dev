import IGBlueprint.Lib.N14_1FinTrcChnArcSlt

/-!
# A crosscut of the half plane separates

`Cx κ y₁ y₀`: a crosscut with real ends. `sep_real`: a connected set of the closed half plane off the crosscut which contains a real point between
the ends does not contain `∞` and no real point which is not between the ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not crosscut_chart half_cases Ct)

local notation "I" => unitInterval

/-- A crosscut of the half plane with real ends. -/
structure Cx (κ : ℝ → ℂ) (y₁ y₀ : ℝ) : Prop where
  cont : ContinuousOn κ I
  inj : InjOn κ I
  zero : κ 0 = y₁
  one : κ 1 = y₀
  up : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (κ t).im

variable {κ : ℝ → ℂ} {y₁ y₀ r₀ : ℝ} {K : Set Sph}

theorem _root_.IGBlueprint.Lib.N14_1FinTrcFwd.Crs.cx (h : N14_1FinTrcFwd.Crs κ y₁ y₀) : Cx κ y₁ y₀ := ⟨h.cont, h.inj, h.zero, h.one, h.up⟩

theorem Sct.cx {j : Side} (h : Sct j κ y₁ y₀) : Cx κ y₁ y₀ := ⟨h.cont, h.inj, h.zero, h.one, h.up⟩

theorem Cx.rev (h : Cx κ y₁ y₀) : Cx (fun t => κ (1 - t)) y₀ y₁ := by
  have hm : MapsTo (fun s : ℝ => 1 - s) I I := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨h.cont.comp (by fun_prop) hm, fun s hs t ht e => ?_, by simpa using h.one, by simpa using h.zero, fun t ht => h.up _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have := h.inj (hm hs) (hm ht) e; linarith

/-- A real point of the crosscut is an end. -/
theorem Cx.real (h : Cx κ y₁ y₀) {t r : ℝ} (ht : t ∈ I) (e : κ t = r) : (t = 0 ∧ r = y₁) ∨ (t = 1 ∧ r = y₀) := by
  rcases ht.1.eq_or_lt with rfl | h1
  · exact .inl ⟨rfl, Complex.ofReal_injective (e.symm.trans h.zero)⟩
  rcases ht.2.eq_or_lt with rfl | h2
  · exact .inr ⟨rfl, Complex.ofReal_injective (e.symm.trans h.one)⟩
  · have := h.up t ⟨h1, h2⟩; rw [e] at this; simp at this

/-- All real points between the ends are on the boundary of the inner side. -/
theorem crs_sep (h : N14_1FinTrcFwd.Crs κ y₁ y₀) (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hd : ∀ p ∈ K, p ∉ pt '' (κ '' I)) (h0 : realPt 0 ∈ K) :
    pole ∉ K ∧ ∀ r, realPt r ∈ K → r ∈ uIoo y₁ y₀ := by
  obtain ⟨m, s, hs, hm, mp, mc, -, -, mn, mr⟩ := crosscut_chart h
  have hz : (realPt 0 : Sph) = pt 0 := by simp [realPt]
  have hsub := hm.stay hK hKc (fun q hq => mc ▸ hd q hq) h0 (by rw [hz, ← mp]; exact ⟨_, N4_5.pole_mem_closure_half, rfl⟩)
  refine ⟨fun hp => mn (hsub hp), fun r hr => ?_⟩
  have h1 : r ∈ uIcc y₁ y₀ := by
    obtain ⟨p, hp, e⟩ := hsub hr
    rcases half_cases hp with h2 | rfl | ⟨x, rfl⟩
    · exact absurd (e ▸ hm.cht.up h2) (real_not r)
    · rw [mp, ← hz] at e
      rw [← N7_3Fin.realPt_inj e]
      have := h.opp
      rcases le_total y₁ y₀ with h3 | h3
      · rw [uIcc_of_le h3]; constructor <;> nlinarith
      · rw [uIcc_of_ge h3]; constructor <;> nlinarith
    · by_cases hx : 1 ≤ |x|
      · obtain ⟨y, hy, e'⟩ := mr x hx
        rwa [N7_3Fin.realPt_inj (e.symm.trans e')]
      · exact absurd (e ▸ hm.cut x (not_le.1 hx)) (real_not r)
  have n1 : r ≠ y₁ := fun e => hd _ hr ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by rw [h.zero, e]; rfl⟩
  have n2 : r ≠ y₀ := fun e => hd _ hr ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by rw [h.one, e]; rfl⟩
  rcases le_total y₁ y₀ with h3 | h3
  · rw [uIcc_of_le h3] at h1; rw [uIoo_of_le h3]
    exact ⟨lt_of_le_of_ne h1.1 n1.symm, lt_of_le_of_ne h1.2 n2⟩
  · rw [uIcc_of_ge h3] at h1; rw [uIoo_of_ge h3]
    exact ⟨lt_of_le_of_ne h1.1 n2.symm, lt_of_le_of_ne h1.2 n1⟩

/-- **A crosscut separates** the real points between its ends from the other real points and from `∞`. -/
theorem sep_real (h : Cx κ y₁ y₀) (hr₀ : r₀ ∈ uIoo y₁ y₀) (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hd : ∀ p ∈ K, p ∉ pt '' (κ '' I))
    (h0 : realPt r₀ ∈ K) : pole ∉ K ∧ ∀ r, realPt r ∈ K → r ∈ uIoo y₁ y₀ := by
  set T : SphereMap := N17_2Chart.aff 1 (-r₀) with hT
  have hTc : Cht T := (N7_3Fin.Emb.aff one_pos (-r₀)).cht
  have tp : T pole = pole := rfl
  have tz : ∀ z : ℂ, T (pt z) = pt (z - r₀) := fun z => by rw [hT, N17_2Chart.aff_pt]; congr 1; push_cast; ring
  have tr : ∀ r : ℝ, T (realPt r) = realPt (r - r₀) := fun r => by
    show T (pt (r : ℂ)) = pt _; rw [tz]; push_cast; rfl
  have hm : min y₁ y₀ < r₀ ∧ r₀ < max y₁ y₀ := hr₀
  have hC : N14_1FinTrcFwd.Crs (fun t => κ t - r₀) (y₁ - r₀) (y₀ - r₀) := by
    refine ⟨h.cont.sub continuousOn_const, fun s hs t ht e => h.inj hs ht (sub_left_injective e), by simp [h.zero], by simp [h.one],
      fun t ht => by simpa using h.up t ht, ?_⟩
    rcases le_total y₁ y₀ with h3 | h3
    · rw [min_eq_left h3, max_eq_right h3] at hm; nlinarith
    · rw [min_eq_right h3, max_eq_left h3] at hm; nlinarith
  obtain ⟨h1, h2⟩ := crs_sep hC (K := T '' K) (hK.image _ (hTc.cont.mono hKc)) (by rintro _ ⟨p, hp, rfl⟩; exact hTc.maps (hKc hp)) (by
    rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, e⟩
    induction p using OnePoint.rec with
    | infty => exact OnePoint.coe_ne_infty _ (e.trans tp)
    | coe z =>
      have h3 := OnePoint.coe_injective (e.trans (tz z))
      exact hd _ hp ⟨_, ⟨t, ht, rfl⟩, congrArg pt (sub_left_injective h3)⟩) ⟨_, h0, by rw [tr, sub_self]⟩
  refine ⟨fun hp => h1 ⟨_, hp, tp⟩, fun r hr => ?_⟩
  have h3 := h2 (r - r₀) ⟨_, hr, tr r⟩
  have h4 : min (y₁ - r₀) (y₀ - r₀) < r - r₀ ∧ r - r₀ < max (y₁ - r₀) (y₀ - r₀) := h3
  rw [min_sub_sub_right, max_sub_sub_right] at h4
  exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

theorem uIoo_ray {i : Side} {b c r : ℝ} (hb : b ∈ i.ray) (hc : c ∈ i.ray) (hcb : |c| < |b|) : r ∈ uIoo b c ↔ r ∈ i.ray ∧ |c| < |r| ∧ |r| < |b| := by
  have e : r ∈ uIoo b c ↔ min b c < r ∧ r < max b c := Iff.rfl
  rw [e]
  rw [abs_ray hb, abs_ray hc] at *
  constructor
  · intro h
    have hr : r ∈ i.ray := by
      cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hb hc hcb ⊢
      · rw [max_eq_right (by linarith)] at h; linarith
      · rw [min_eq_right (by linarith)] at h; linarith
    refine ⟨hr, ?_⟩
    rw [abs_ray hr]
    cases i <;> simp only [Side.sign] at hcb ⊢
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h; constructor <;> linarith
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at h; constructor <;> linarith
  · rintro ⟨hr, h⟩
    rw [abs_ray hr] at h
    cases i <;> simp only [Side.sign] at hcb h
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; constructor <;> linarith

/-- **Two disjoint crosscuts on one ray are nested**, if the inner ends are nearer than the outer ends. -/
theorem sct_nested {j : Side} {κ₁ κ₂ : ℝ → ℂ} {b₁ c₁ b₂ c₂ : ℝ} (h₁ : Sct j κ₁ b₁ c₁) (h₂ : Sct j κ₂ b₂ c₂) (hd : Disjoint (κ₁ '' I) (κ₂ '' I))
    (hc : |c₁| < |c₂|) (hb : |c₂| < |b₁|) : |b₂| < |b₁| := by
  have hK : IsPreconnected (pt '' (κ₂ '' I)) :=
    (isPreconnected_Icc.image _ h₂.cont).image _ OnePoint.continuous_coe.continuousOn
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, h⟩ := sep_real h₁.cx ((uIoo_ray h₁.out h₁.inn h₁.lt).2 ⟨h₂.inn, hc, hb⟩) hK (by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine N6_1.pt_mem_closure_half' ?_
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [h₂.zero]; simp
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [h₂.one]; simp
    · exact (h₂.up t ⟨h1, h2⟩).le) (by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    exact disjoint_left.1 hd (OnePoint.coe_injective e ▸ hz') hz) ⟨_, ⟨1, i1, rfl⟩, by rw [h₂.one]; rfl⟩
  exact ((uIoo_ray h₁.out h₁.inn h₁.lt).1 (h b₂ ⟨_, ⟨0, i0, rfl⟩, by rw [h₂.zero]; rfl⟩)).2.2

end IGBlueprint.Lib.N14_1FinTrc
