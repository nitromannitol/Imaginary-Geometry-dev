import IGBlueprint.Lib.N78_MvkCut

/-!
# Node 78.1, `CutSidesStep`: `PathSides` of a simple line from its parts

`path_of_cuts`: `PathSides` holds for a simple line when it holds for the line stopped at each set of `fam` which it meets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mvk

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

local notation "I" => unitInterval

variable {q : ℝ} {T : Set ℂ} {g : ℂ → ℝ} {Z : Curve}

theorem start_eq (Z : Curve) (C : Set Sph) : (Z.through C).run 0 = Z.run 0 := by
  rw [run_through Z C ⟨le_rfl, zero_le_one⟩, mul_zero]

/-- What the parts of the line give. -/
def Cuts (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (Z : Curve) : Prop := ∀ i, (Z.trace ∩ fam i).Nonempty → PathSides q T g (Z.through (fam i))

theorem side_of_cuts (hq : chi q ≠ 0) (hZ : Z.Simple) (h : Cuts q T g Z) : SideValues q T g Z 0 := by
  intro z₀ hz φ h1 h2 h3 a h4 s t hst hφ τ hτ hτc
  have hon : OnLine φ Z τ s t := ⟨hτc, hτ⟩
  have hφ' : ∀ {s₁ t₁}, s < s₁ → t₁ < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s₁ t₁) := fun a1 a2 =>
    hφ.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo a1.le a2.le)))
  constructor
  · intro hm
    refine glue_one (A := fun k => -lam q - 0 * chi q + 2 * π * chi q * (k : ℝ)) (inj_add hq _) hst fun s₁ t₁ a1 a2 a3 => ?_
    obtain ⟨t', b1, b2⟩ := exists_between a3
    have m1 : t₁ ∈ Ioo s t := ⟨a1.trans a2, a3⟩
    have hv : τ t₁ < 1 := (hm m1 ⟨m1.1.trans b1, b2⟩ b1).trans_le (hτ t' ⟨m1.1.trans b1, b2⟩).2.1.2
    obtain ⟨i, c1, c2⟩ := cut_late hZ hv
    have c0 : 0 < Z.firstTime (fam i) := (hτ t₁ m1).2.1.1.trans_lt c2
    have hsub : Ioo s₁ t₁ ⊆ Ioo s t := Ioo_subset_Ioo a1.le a3.le
    have d1 := line_cut (on_mono hon a1.le a3.le) c0 fun x hx => ((hm (hsub hx) m1 hx.2).trans c2).le
    exact ((h i c1).1 z₀ hz φ h1 h2 h3 a h4 s₁ t₁ a2 (hφ' a1 a3) _ d1.2 d1.1).1
      fun x hx y hy hxy => div_lt_div_of_pos_right (hm (hsub hx) (hsub hy) hxy) c0
  · intro hm
    refine glue_one (A := fun k => lam q - 0 * chi q + 2 * π * chi q * (k : ℝ)) (inj_add hq _) hst fun s₁ t₁ a1 a2 a3 => ?_
    obtain ⟨s', b1, b2⟩ := exists_between a1
    have m1 : s₁ ∈ Ioo s t := ⟨a1, a2.trans a3⟩
    have hv : τ s₁ < 1 := (hm ⟨b1, b2.trans m1.2⟩ m1 b2).trans_le (hτ s' ⟨b1, b2.trans m1.2⟩).2.1.2
    obtain ⟨i, c1, c2⟩ := cut_late hZ hv
    have c0 : 0 < Z.firstTime (fam i) := (hτ s₁ m1).2.1.1.trans_lt c2
    have hsub : Ioo s₁ t₁ ⊆ Ioo s t := Ioo_subset_Ioo a1.le a3.le
    have d1 := line_cut (on_mono hon a1.le a3.le) c0 fun x hx => ((hm m1 (hsub hx) hx.1).trans c2).le
    exact ((h i c1).1 z₀ hz φ h1 h2 h3 a h4 s₁ t₁ a2 (hφ' a1 a3) _ d1.2 d1.1).2
      fun x hx y hy hxy => div_lt_div_of_pos_right (hm (hsub hx) (hsub hy) hxy) c0

section

variable {φ : ℂ → ℂ} {s t : ℝ}

/-- A forward run but for its last part lies on a part of the line. -/
theorem fwd_part {τ : ℝ → ℝ} (h : OnLine φ Z τ s t) (hm : StrictMonoOn τ (Ioo s t)) {t₁ : ℝ} (h1 : s < t₁) (h2 : t₁ < t) :
    0 ≤ τ t₁ ∧ τ t₁ < 1 ∧ ∀ C, τ t₁ < Z.firstTime C → RunsFwd φ (Z.through C) s t₁ := by
  obtain ⟨t', b1, b2⟩ := exists_between h2
  have m1 : t₁ ∈ Ioo s t := ⟨h1, h2⟩
  have m2 : t' ∈ Ioo s t := ⟨h1.trans b1, b2⟩
  have h0 := (h.2 t₁ m1).2.1.1
  refine ⟨h0, (hm m1 m2 b1).trans_le (h.2 t' m2).2.1.2, fun C hC => ?_⟩
  have hsub : Ioo s t₁ ⊆ Ioo s t := Ioo_subset_Ioo le_rfl h2.le
  exact fwd_cut (on_mono h le_rfl h2.le) (hm.mono hsub) (h0.trans_lt hC) fun x hx => ((hm (hsub hx) m1 hx.2).trans hC).le

/-- A backward run but for its first part lies on a part of the line. -/
theorem bwd_part {τ : ℝ → ℝ} (h : OnLine φ Z τ s t) (hm : StrictAntiOn τ (Ioo s t)) {s₁ : ℝ} (h1 : s < s₁) (h2 : s₁ < t) :
    0 ≤ τ s₁ ∧ τ s₁ < 1 ∧ ∀ C, τ s₁ < Z.firstTime C → RunsBwd φ (Z.through C) s₁ t := by
  obtain ⟨s', b1, b2⟩ := exists_between h1
  have m1 : s₁ ∈ Ioo s t := ⟨h1, h2⟩
  have m2 : s' ∈ Ioo s t := ⟨b1, b2.trans h2⟩
  have h0 := (h.2 s₁ m1).2.1.1
  refine ⟨h0, (hm m2 m1 b2).trans_le (h.2 s' m2).2.1.2, fun C hC => ?_⟩
  have hsub : Ioo s₁ t ⊆ Ioo s t := Ioo_subset_Ioo h1.le le_rfl
  exact bwd_cut (on_mono h h1.le le_rfl) (hm.mono hsub) (h0.trans_lt hC) fun x hx => ((hm m1 (hsub hx) hx.1).trans hC).le

theorem cont_sub (hφ : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t)) {s₁ t₁ : ℝ} (h1 : s < s₁) (h2 : t₁ < t) :
    ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s₁ t₁) :=
  hφ.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo h1.le h2.le)))

end

theorem start_of_cuts (hZ : Z.Simple) (h : Cuts q T g Z) : StartTie q T g Z 0 := by
  intro φ a hch s x0 t h1 h2 hφ hx n
  constructor
  · rintro hw ⟨τ, hon, hm⟩
    refine (val_of_parts h1 h2).1 fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨-, b1, b2⟩ := fwd_part hon hm a3 a4
    obtain ⟨i, c1, c2⟩ := cut_late hZ b1
    exact ((h i c1).2.1 φ a hch s₁ x0 t₁ a2 a3 (cont_sub hφ a1 a4) (by rw [start_eq]; exact hx) n).1 (wall_mono hw a1.le le_rfl) (b2 _ c2)
  · rintro ⟨τ, hon, hm⟩ hw
    refine (val_of_parts h1 h2).2 fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨-, b1, b2⟩ := bwd_part hon hm a1 a2
    obtain ⟨i, c1, c2⟩ := cut_late hZ b1
    exact ((h i c1).2.1 φ a hch s₁ x0 t₁ a2 a3 (cont_sub hφ a1 a4) (by rw [start_eq]; exact hx) n).2 (b2 _ c2) (wall_mono hw le_rfl a4.le)

theorem real_not_half (y : ℝ) : pt (y : ℂ) ∉ half := by
  rintro ⟨z, hz, e⟩
  have h : z = (y : ℂ) := OnePoint.coe_injective e
  rw [h] at hz
  exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < ((y : ℂ)).im from hz))

theorem land_of_cuts (hZ : Z.Simple) (h : Cuts q T g Z) {y : ℝ} (hy : y ≠ 0) : LandTie q T g Z 0 y := by
  intro φ a hch s x0 t h1 h2 hφ hx n
  have hc := real_cont hφ h1 h2
  -- the part which stops at the landing point
  have key : ∀ σ ∈ I, Z.run σ = pt (φ (x0 : ℂ)) → (∃ v < σ, ∀ u ∈ Ioo v σ, Z.run u ∈ half) → ∃ i, (Z.trace ∩ fam i).Nonempty ∧ Z.firstTime (fam i) = σ :=
    fun σ hσ e ⟨v, hv, hv'⟩ => cut_at hZ hσ hv (by rw [e, hx]; exact real_not_half y) hv'
  constructor
  · rintro hw ⟨τ, hon, hm⟩
    obtain ⟨σ, hσ, e, h3, h4⟩ := bwd_begin hc h2 hon hm
    obtain ⟨i, c1, c2⟩ := key σ hσ e (half_before h2 hon h3 h4 (Ioo_mem_nhdsGT h2))
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 h2
    have c0 : 0 < Z.firstTime (fam i) := c2 ▸ (hon.2 r hr).2.1.1.trans_lt (h3 r hr)
    exact (((h i c1).2.2 y hy).1 φ a hch s x0 t h1 h2 hφ hx n).1 hw (bwd_cut hon hm c0 fun x hx => c2 ▸ (h3 x hx).le)
  · rintro ⟨τ, hon, hm⟩ hw
    obtain ⟨σ, hσ, e, h3, h4⟩ := fwd_end hc h1 hon hm
    obtain ⟨i, c1, c2⟩ := key σ hσ e (half_before h1 hon h3 h4 (Ioo_mem_nhdsLT h1))
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 h1
    have c0 : 0 < Z.firstTime (fam i) := c2 ▸ (hon.2 r hr).2.1.1.trans_lt (h3 r hr)
    exact (((h i c1).2.2 y hy).1 φ a hch s x0 t h1 h2 hφ hx n).2 (fwd_cut hon hm c0 fun x hx => c2 ▸ (h3 x hx).le) hw

theorem join_of_cuts (hq : chi q ≠ 0) (hZ : Z.Simple) (h : Cuts q T g Z) {y : ℝ} (hy : y ≠ 0) : JoinTie q T g Z Z (pt (y : ℂ)) := by
  intro φ a hch s x0 t h1 h2 hφ hx
  have hc := real_cont hφ h1 h2
  constructor
  · rintro ⟨τ, hon, hm⟩ ⟨τ', hon', hm'⟩
    obtain ⟨σ, hσ, e, h3, -⟩ := fwd_end hc h1 hon hm
    obtain ⟨σ', hσ', e', h3'⟩ := fwd_begin hc h2 hon' hm'
    obtain rfl : σ = σ' := hZ hσ hσ' (e.trans e'.symm)
    refine glue_two (A := fun k => -lam q - 2 * π * chi q * (k : ℝ)) (B := fun k => -lam q - 2 * π * chi q * (k : ℝ)) (inj_sub hq _) h1 h2
      fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨b0, b1, b2⟩ := fwd_part hon' hm' a3 a4
    obtain ⟨i, c1, c2⟩ := cut_late hZ b1
    have h5 : σ < τ' t₁ := h3' t₁ ⟨a3, a4⟩
    exact (((h i c1).2.2 y hy).2 φ a hch s₁ x0 t₁ a2 a3 (cont_sub hφ a1 a4) hx).1
      (fwd_cut (on_mono hon a1.le le_rfl) (hm.mono (Ioo_subset_Ioo a1.le le_rfl)) (b0.trans_lt c2) fun x hx =>
        (((h3 x ⟨a1.trans hx.1, hx.2⟩).trans h5).trans c2).le) (b2 _ c2)
  · rintro ⟨τ, hon, hm⟩ ⟨τ', hon', hm'⟩
    obtain ⟨σ, hσ, e, h3⟩ := bwd_end hc h1 hon hm
    obtain ⟨σ', hσ', e', h3', -⟩ := bwd_begin hc h2 hon' hm'
    obtain rfl : σ = σ' := hZ hσ hσ' (e.trans e'.symm)
    refine glue_two (A := fun k => lam q - 2 * π * chi q * (k : ℝ)) (B := fun k => lam q - 2 * π * chi q * (k : ℝ)) (inj_sub hq _) h1 h2
      fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨b0, b1, b2⟩ := bwd_part hon hm a1 a2
    obtain ⟨i, c1, c2⟩ := cut_late hZ b1
    have h5 : σ < τ s₁ := h3 s₁ ⟨a1, a2⟩
    exact (((h i c1).2.2 y hy).2 φ a hch s₁ x0 t₁ a2 a3 (cont_sub hφ a1 a4) hx).2 (b2 _ c2)
      (bwd_cut (on_mono hon' le_rfl a4.le) (hm'.mono (Ioo_subset_Ioo le_rfl a4.le)) (b0.trans_lt c2) fun x hx =>
        (((h3' x ⟨hx.1, hx.2.trans a4⟩).trans h5).trans c2).le)

/-- **The clauses of a simple line from those of its parts.** -/
theorem path_of_cuts (hq : chi q ≠ 0) (hZ : Z.Simple) (h : Cuts q T g Z) : PathSides q T g Z :=
  ⟨side_of_cuts hq hZ h, start_of_cuts hZ h, fun _ hy => ⟨land_of_cuts hZ h hy, join_of_cuts hq hZ h hy⟩⟩

end IGBlueprint.Lib.N78_Mvk
