import IGBlueprint.Lib.N11_4TgmAsm

/-! # Node 11.4, `TrimLaneStep`: two chords with the same key

`same_of`: the flanks of two chords with the same key are the same near both ends (`Same`). `base₀_eq`, `base₁_eq`: the sets cut out near the ends are the same.
`match_flk`: flanks which match in order in a window match on the clock from the first end. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x y x₀ : MidChord}

theorem Clock.zero {T T' : ℝ} {φ : ℝ → ℝ} (C : Clock T T' φ) (hT : 0 ≤ T) (hT' : 0 ≤ T') : φ 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨u, hu, e⟩ := C.surj (show (0 : ℝ) ∈ Icc 0 T' from ⟨le_rfl, hT'⟩)
  exact le_antisymm (e ▸ C.mono.monotoneOn h0 hu hu.1) (C.maps h0).1

theorem flip_img (F : ℝ → Sph) (a b : ℝ) : F '' Icc a b = (fun v => F (1 - v)) '' Icc (1 - b) (1 - a) := by
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by show F (1 - (1 - u)) = _; rw [sub_sub_cancel]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩

/-- **The flanks near both ends.** -/
theorem same_of (E : MidChord.Ends J₀ J₁) (hx : HalfFlanks x) (hy : HalfFlanks y) (e : x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw)
    {s α β r τ σ s' α' β' r' τ' σ' : Side → ℝ} (T : ∀ t, Times J₀ J₁ x t (s t) (α t) (β t) (r t) (τ t) (σ t))
    (T' : ∀ t, Times J₀ J₁ y t (s' t) (α' t) (β' t) (r' t) (τ' t) (σ' t)) :
    Same (flk J₀ x) (flk J₀ y) s α β r s' α' β' r' ∧ (∀ t, flk J₀ x t (s t) = flk J₀ y t (s' t)) ∧ ∀ t, flk J₀ x t (r t) = flk J₀ y t (r' t) := by
  have d0 : x.D₀ = y.D₀ := congrArg (fun k => k.1.1) e
  have d1 : x.D₁ = y.D₁ := congrArg (fun k => k.1.2) e
  have n0 : ∀ t, J₀.nearArc (J₀.deep y.D₀) (x.c t) = J₀.nearArc (J₀.deep y.D₀) (y.c t) := fun t => by
    have : J₀.nearArc (J₀.deep x.D₀) (x.c t) = J₀.nearArc (J₀.deep y.D₀) (y.c t) := congrArg (fun k => k.2.1.1 t) e
    rwa [d0] at this
  have n1 : ∀ t, J₁.nearArc (J₁.deep y.D₁) (x.c t) = J₁.nearArc (J₁.deep y.D₁) (y.c t) := fun t => by
    have : J₁.nearArc (J₁.deep x.D₁) (x.c t) = J₁.nearArc (J₁.deep y.D₁) (y.c t) := congrArg (fun k => k.2.2.1 t) e
    rwa [d1] at this
  have A : ∀ t, ∃ φ : ℝ → ℝ, Clock (τ t) (τ' t) φ ∧ (∀ u ∈ Icc 0 (τ t), flk J₀ x t u = flk J₀ y t (φ u)) ∧ φ (s t) = s' t ∧ φ (α t) = α' t := fun t => by
    have h := (T t).low₀
    rw [d0] at h
    obtain ⟨φ, C, P, h1, h2⟩ := clocks (hx t).2 (hy t).2 h (T' t).low₀ (n0 t)
    exact ⟨φ, C, fun u hu => dn_inj J₀ y.D₀ (P u hu), h1, h2⟩
  have B : ∀ t, ∃ φ : ℝ → ℝ, Clock (σ t) (σ' t) φ ∧ (∀ u ∈ Icc 0 (σ t), flk J₀ x t (1 - u) = flk J₀ y t (1 - φ u)) ∧ φ (1 - r t) = 1 - r' t ∧ φ (1 - β t) = 1 - β' t := fun t => by
    have h := (T t).low₁
    rw [d1] at h
    obtain ⟨φ, C, P, h1, h2⟩ := clocks (hx t).2 (hy t).2 h (T' t).low₁ (n1 t)
    have fl : ∀ (z : MidChord) (u : ℝ), flk J₀ z t (1 - u) = up J₁ y.D₁ (path J₁ y.D₁ (z.c t) u) := fun z u => by
      rw [up_path]; unfold flk; rw [← dir_flip E.other, sub_sub_cancel]
    exact ⟨φ, C, fun u hu => by rw [fl, fl, P u hu], h1, h2⟩
  choose φ C P hs hα using A
  choose ψ C' P' hr hβ using B
  have i0 : ∀ t, (0 : ℝ) ∈ Icc 0 (τ t) := fun t => ⟨le_rfl, (T t).low₀.τ0.le⟩
  have i0' : ∀ t, (0 : ℝ) ∈ Icc 0 (σ t) := fun t => ⟨le_rfl, (T t).low₁.τ0.le⟩
  have is : ∀ t, s t ∈ Icc 0 (τ t) := fun t => ⟨(T t).low₀.s0, (T t).low₀.sτ.le⟩
  have iα : ∀ t, α t ∈ Icc 0 (τ t) := fun t => ⟨(T t).low₀.α0.le, (T t).low₀.ατ.le⟩
  have ir : ∀ t, 1 - r t ∈ Icc 0 (σ t) := fun t => ⟨(T t).low₁.s0, (T t).low₁.sτ.le⟩
  have iβ : ∀ t, 1 - β t ∈ Icc 0 (σ t) := fun t => ⟨(T t).low₁.α0.le, (T t).low₁.ατ.le⟩
  have z0 : ∀ t, φ t 0 = 0 := fun t => (C t).zero (T t).low₀.τ0.le (T' t).low₀.τ0.le
  have z1 : ∀ t, ψ t 0 = 0 := fun t => (C' t).zero (T t).low₁.τ0.le (T' t).low₁.τ0.le
  have Q : ∀ t a b, a ∈ Icc 0 (σ t) → b ∈ Icc 0 (σ t) → (fun v => flk J₀ x t (1 - v)) '' Icc a b = (fun v => flk J₀ y t (1 - v)) '' Icc (ψ t a) (ψ t b) :=
    fun t a b ha hb => (C' t).image (F' := fun v => flk J₀ y t (1 - v)) (P' t) ha hb
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t => ?_, fun t => ?_⟩
  · rw [(C t).image (P t) (i0 t) (iα t), z0, hα]
  · rw [(C t).image (P t) (is t) (iα t), hs, hα]
  · rw [P t _ (iα t), hα]
  · rw [flip_img (flk J₀ x t), flip_img (flk J₀ y t), sub_self, Q t _ _ (i0' t) (iβ t), z1, hβ]
  · rw [flip_img (flk J₀ x t), flip_img (flk J₀ y t), Q t _ _ (ir t) (iβ t), hr, hβ]
  · have := P' t _ (iβ t)
    rwa [hβ, sub_sub_cancel, sub_sub_cancel] at this
  · rw [P t _ (is t), hs]
  · have := P' t _ (ir t)
    rwa [hr, sub_sub_cancel, sub_sub_cancel] at this

theorem closing_congr {J : Junction} {t : Side} (c₀ : Curve) (D₀ D : ℝ) {c c' : Curve} (h : cutPoint J.e c = cutPoint J.e c') :
    closing J .redraw c₀ D₀ D t c = closing J .redraw c₀ D₀ D t c' := by unfold closing; rw [h]

section
variable (E : MidChord.Ends J₀ J₁) (hx : HalfFlanks x) (hy : HalfFlanks y) (e : x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw)
  {s α β r τ σ s' α' β' r' τ' σ' : Side → ℝ} (T : ∀ t, Times J₀ J₁ x t (s t) (α t) (β t) (r t) (τ t) (σ t))
  (T' : ∀ t, Times J₀ J₁ y t (s' t) (α' t) (β' t) (r' t) (τ' t) (σ' t))
include E hx hy e T T'

theorem base₀_eq (R : Curve) : base₀ J₀ J₁ x₀ R x = base₀ J₀ J₁ x₀ R y := by
  have d0 : x.D₀ = y.D₀ := congrArg (fun k => k.1.1) e
  have hc : x.cross J₀ .redraw = y.cross J₀ .redraw := congrArg (fun k => k.2.1.2) e
  have hh : x.height₀ J₀ .redraw = y.height₀ J₀ .redraw := by unfold MidChord.height₀; rw [d0]
  have h1 : N11_4Tgb.slitSet J₀ .redraw R x = N11_4Tgb.slitSet J₀ .redraw R y := by unfold N11_4Tgb.slitSet; rw [hc, hh]
  have h2 : ∀ t, closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t) = closing J₀ .redraw (x₀.c t) x₀.D₀ y.D₀ t ((trim J₀ J₁ .redraw y).2.1 t) := fun t => by
    rw [d0]
    refine closing_congr _ _ _ ?_
    rw [((T t).trimmed E hx).2.1, ((T' t).trimmed E hy).2.1]
    exact (same_of E hx hy e T T').2.1 t
  unfold base₀
  rw [h1, iUnion_congr h2, d0]

theorem base₁_eq : base₁ J₀ J₁ x₀ x = base₁ J₀ J₁ x₀ y := by
  have d1 : x.D₁ = y.D₁ := congrArg (fun k => k.1.2) e
  funext t
  unfold base₁
  rw [d1]
  congr 1
  refine closing_congr _ _ _ ?_
  rw [((T t).trimmed E hx).2.2, ((T' t).trimmed E hy).2.2]
  exact (same_of E hx hy e T T').2.2 t

end

/-- **The match on the clock from the first end.** -/
theorem match_flk {Z : Region} {t : Side} (h : OrderedMatch Z (x.c t) (y.c t)) : Match Z (flk J₀ x t) (flk J₀ y t) := by
  obtain ⟨u, hu⟩ := h
  have rn : ∀ (c : Curve) (v : ℝ) (hv : v ∈ I), c.run v = c.rep ⟨v, hv⟩ := fun c v hv => dite_eq_left hv
  set U : ℝ → ℝ := fun v => (u (projIcc 0 1 zero_le_one v) : ℝ) with hU
  have U0 : ∀ v (hv : v ∈ I), U v = (u ⟨v, hv⟩ : ℝ) := fun v hv => by show (u _ : ℝ) = _; rw [projIcc_of_mem zero_le_one hv]
  have UI : ∀ v ∈ I, U v ∈ I := fun v _ => (u _).2
  have Um : StrictMonoOn U I := fun v hv w hw hvw => by rw [U0 v hv, U0 w hw]; exact u.strictMono (show (⟨v, hv⟩ : I) < ⟨w, hw⟩ from hvw)
  have Us : SurjOn U I I := fun w hw => by
    refine ⟨(u.symm ⟨w, hw⟩ : ℝ), (u.symm _).2, ?_⟩
    rw [U0 _ (u.symm _).2]
    show ((u (u.symm ⟨w, hw⟩) : I) : ℝ) = w
    rw [u.apply_symm_apply]
  have key : ∀ v ∈ I, (x.c t).run v ∈ Z ∨ (y.c t).run (U v) ∈ Z → (x.c t).run v = (y.c t).run (U v) := fun v hv hh => by
    have e1 : (y.c t).run (U v) = (y.c t).rep (u ⟨v, hv⟩) := by
      rw [rn _ _ (UI v hv)]; congr 1; exact Subtype.ext (U0 v hv)
    rw [e1, rn _ v hv] at hh ⊢
    exact hu _ hh
  refine ⟨fun v => N11_4Tfa.dir J₀ (U (N11_4Tfa.dir J₀ v)), ?_, fun v hv => dir_mem J₀ (UI _ (dir_mem J₀ hv)), fun w hw => ?_, fun v hv hh => ?_⟩
  · intro v hv w hw hvw
    unfold N11_4Tfa.dir
    split_ifs
    · exact Um hv hw hvw
    · have := Um (flip_mem hw) (flip_mem hv) (by linarith : 1 - w < 1 - v)
      show 1 - U (1 - v) < 1 - U (1 - w)
      linarith
  · obtain ⟨v, hv, e⟩ := Us (dir_mem J₀ hw)
    refine ⟨N11_4Tfa.dir J₀ v, dir_mem J₀ hv, ?_⟩
    show N11_4Tfa.dir J₀ (U (N11_4Tfa.dir J₀ (N11_4Tfa.dir J₀ v))) = w
    rw [dir_dir, e, dir_dir]
  · unfold flk at hh ⊢
    rw [dir_dir] at hh ⊢
    exact key _ (dir_mem J₀ hv) hh

end IGBlueprint.Lib.N11_4Tgm
