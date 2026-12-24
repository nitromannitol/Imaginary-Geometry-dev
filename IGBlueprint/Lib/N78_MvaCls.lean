import IGBlueprint.Lib.N78_MvaTrf

/-!
# Node 78.1: every clause passes from a set to a larger one, the clauses

`Follows.side`, `.start`, `.land`, `.cusp`, `.join`, `.seed`; together `Follows.ray`, `.cont`, `.path`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

variable {q θ : ℝ} {S T : Set ℂ} {g g' : ℂ → ℝ} {c c₁ c₂ : Curve}

theorem inj_add (hq : chi q ≠ 0) (v : ℝ) (k k' : ℤ) (h : v + 2 * π * chi q * (k : ℝ) = v + 2 * π * chi q * (k' : ℝ)) : k = k' := by
  have h1 : 2 * π * chi q ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hq
  exact_mod_cast mul_left_cancel₀ h1 (add_left_cancel h)

theorem inj_sub (hq : chi q ≠ 0) (v : ℝ) (k k' : ℤ) (h : v - 2 * π * chi q * (k : ℝ) = v - 2 * π * chi q * (k' : ℝ)) : k = k' := by
  have h1 : 2 * π * chi q ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hq
  exact_mod_cast mul_left_cancel₀ h1 (sub_right_injective h)

theorem inj_succ (hq : chi q ≠ 0) (v : ℝ) (k k' : ℤ) (h : v - 2 * π * chi q * ((k : ℝ) + 1) = v - 2 * π * chi q * ((k' : ℝ) + 1)) : k = k' := by
  have h1 : 2 * π * chi q ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hq
  exact_mod_cast add_right_cancel (mul_left_cancel₀ h1 (sub_right_injective h))

theorem Follows.side (F : Follows q S T g g') (hq : chi q ≠ 0) (hc : c.finiteTrace ⊆ S) (h : SideValues q S g c θ) : SideValues q T g' c θ := by
  intro z₀ hz φ h1 h2 h3 a h4 s t hst hφ τ hτ hτc
  have hch : IsChart T φ a := ⟨z₀, hz, h1, h2, h3, h4⟩
  have hon : OnLine φ c τ s t := ⟨hτc, hτ⟩
  have key : ∀ s₁ t₁, s < s₁ → s₁ < t₁ → t₁ < t → ∃ ψ b m, Moved q S g g' φ a s₁ t₁ ψ b m :=
    F φ a hch s t hst hφ fun x hx => .inl (on_line hc hon hx)
  have hon' : ∀ {s₁ t₁}, s < s₁ → t₁ < t → OnLine φ c τ s₁ t₁ := fun {s₁ t₁} a1 a2 =>
    ⟨hτc.mono (Ioo_subset_Ioo a1.le a2.le), fun x hx => hτ x ⟨a1.trans hx.1, hx.2.trans a2⟩⟩
  constructor
  · intro hm
    refine glue_one (A := fun k => -lam q - θ * chi q + 2 * π * chi q * (k : ℝ)) (inj_add hq _) hst fun s₁ t₁ a1 a2 a3 => ?_
    obtain ⟨ψ, b, m, M⟩ := key s₁ t₁ a1 a2 a3
    obtain ⟨τ', b1, b2, -⟩ := M.line le_rfl a2 le_rfl (hon' a1 a3)
    obtain ⟨z₁, c0, c1, c2, c3, c4⟩ := M.chart
    obtain ⟨k, hk⟩ := (h z₁ c0 ψ c1 c2 c3 b c4 _ _ (M.lt le_rfl a2 le_rfl) M.bank τ' b1.2 b1.1).1 (b2 (hm.mono (Ioo_subset_Ioo a1.le a3.le)))
    exact ⟨k, M.hasVal le_rfl le_rfl hk⟩
  · intro hm
    refine glue_one (A := fun k => lam q - θ * chi q + 2 * π * chi q * (k : ℝ)) (inj_add hq _) hst fun s₁ t₁ a1 a2 a3 => ?_
    obtain ⟨ψ, b, m, M⟩ := key s₁ t₁ a1 a2 a3
    obtain ⟨τ', b1, -, b2⟩ := M.line le_rfl a2 le_rfl (hon' a1 a3)
    obtain ⟨z₁, c0, c1, c2, c3, c4⟩ := M.chart
    obtain ⟨k, hk⟩ := (h z₁ c0 ψ c1 c2 c3 b c4 _ _ (M.lt le_rfl a2 le_rfl) M.bank τ' b1.2 b1.1).2 (b2 (hm.mono (Ioo_subset_Ioo a1.le a3.le)))
    exact ⟨k, M.hasVal le_rfl le_rfl hk⟩

/-! ### The parts of a run -/

variable {φ : ℂ → ℂ} {a : ℂ → ℝ} {s t : ℝ}

theorem fwd_mono (h : RunsFwd φ c s t) {u v : ℝ} (hu : s ≤ u) (hv : v ≤ t) : RunsFwd φ c u v := by
  obtain ⟨τ, h1, h2⟩ := h
  exact ⟨τ, ⟨h1.1.mono (Ioo_subset_Ioo hu hv), fun x hx => h1.2 x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩⟩, h2.mono (Ioo_subset_Ioo hu hv)⟩

theorem bwd_mono (h : RunsBwd φ c s t) {u v : ℝ} (hu : s ≤ u) (hv : v ≤ t) : RunsBwd φ c u v := by
  obtain ⟨τ, h1, h2⟩ := h
  exact ⟨τ, ⟨h1.1.mono (Ioo_subset_Ioo hu hv), fun x hx => h1.2 x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩⟩, h2.mono (Ioo_subset_Ioo hu hv)⟩

theorem wall_mono {n : ℤ} (h : OnWall φ a s t n) {u v : ℝ} (hu : s ≤ u) (hv : v ≤ t) : OnWall φ a u v n :=
  fun x hx => h x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩

theorem fwd_on (hc : c.finiteTrace ⊆ S) (h : RunsFwd φ c s t) : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0 := by
  obtain ⟨τ, h1, -⟩ := h
  exact fun x hx => .inl (on_line hc h1 hx)

theorem bwd_on (hc : c.finiteTrace ⊆ S) (h : RunsBwd φ c s t) : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0 := by
  obtain ⟨τ, h1, -⟩ := h
  exact fun x hx => .inl (on_line hc h1 hx)

theorem wall_on {n : ℤ} (h : OnWall φ a s t n) : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0 := fun x hx => .inr (h x hx).1

/-- The chart of the smaller set at a point `x0` between two pieces, and the image of the point. -/
theorem Follows.at (F : Follows q S T g g') (hch : IsChart T φ a) {x0 : ℝ} (h1 : s < x0) (h2 : x0 < t) (hφ : ContinuousOn φ (H ∪ bar s t))
    (h : Two S φ s x0 t) {s₁ t₁ : ℝ} (a1 : s < s₁) (a2 : s₁ < x0) (a3 : x0 < t₁) (a4 : t₁ < t) :
    ∃ ψ b m, Moved q S g g' φ a s₁ t₁ ψ b m ∧ ψ ((m x0 : ℝ) : ℂ) = φ (x0 : ℂ) := by
  obtain ⟨ψ, b, m, M⟩ := F φ a hch s t (h1.trans h2) hφ h.all s₁ t₁ a1 (a2.trans a3) a4
  exact ⟨ψ, b, m, M, M.same _ ⟨a2, a3⟩⟩

/-- A value which does not depend on the parts. -/
theorem val_of_parts {x0 w : ℝ} (h1 : s < x0) (h2 : x0 < t) :
    ((∀ s₁ t₁, s < s₁ → s₁ < x0 → x0 < t₁ → t₁ < t → HasVal q g φ a x0 t₁ w) → HasVal q g φ a x0 t w) ∧
    ((∀ s₁ t₁, s < s₁ → s₁ < x0 → x0 < t₁ → t₁ < t → HasVal q g φ a s₁ x0 w) → HasVal q g φ a s x0 w) := by
  obtain ⟨s₀, a1, a2⟩ := exists_between h1
  obtain ⟨t₀, a3, a4⟩ := exists_between h2
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨t₁, b1, b2⟩ := exists_between hx.2
    exact h s₀ t₁ a1 a2 (hx.1.trans b1) b2 x ⟨hx.1, b1⟩
  · obtain ⟨s₁, b1, b2⟩ := exists_between hx.1
    exact h s₁ t₀ b1 (b2.trans hx.2) a3 a4 x ⟨b2, hx.2⟩

theorem start_mem' (c : Curve) {x : ℂ} (h : pt x = c.run 0) : x ∈ c.finiteTrace := ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩

theorem Follows.start (F : Follows q S T g g') (hc : c.finiteTrace ⊆ S) (h : StartTie q S g c θ) : StartTie q T g' c θ := by
  intro φ a hch s x0 t h1 h2 hφ hx n
  have hx' : φ (x0 : ℂ) ∈ S ∨ (φ (x0 : ℂ)).im = 0 := .inl (hc (start_mem' c hx))
  constructor
  · intro hw hr
    refine (val_of_parts h1 h2).1 fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨wall_on hw, hx', fwd_on hc hr⟩ a1 a2 a3 a4
    exact M.hasVal a2.le le_rfl ((h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e ▸ hx) n).1
      (M.wall le_rfl a2 a3.le (wall_mono hw a1.le le_rfl)) (M.fwd a2.le a3 le_rfl (fwd_mono hr le_rfl a4.le)))
  · intro hr hw
    refine (val_of_parts h1 h2).2 fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨bwd_on hc hr, hx', wall_on hw⟩ a1 a2 a3 a4
    exact M.hasVal le_rfl a3.le ((h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e ▸ hx) n).2
      (M.bwd le_rfl a2 a3.le (bwd_mono hr a1.le le_rfl)) (M.wall a2.le a3 le_rfl (wall_mono hw le_rfl a4.le)))

theorem Follows.land (F : Follows q S T g g') (hc : c.finiteTrace ⊆ S) {y : ℝ} (h : LandTie q S g c θ y) : LandTie q T g' c θ y := by
  intro φ a hch s x0 t h1 h2 hφ hx n
  have hx' : φ (x0 : ℂ) ∈ S ∨ (φ (x0 : ℂ)).im = 0 := .inr (by rw [hx]; exact Complex.ofReal_im y)
  constructor
  · intro hw hr
    refine (val_of_parts h1 h2).1 fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨wall_on hw, hx', bwd_on hc hr⟩ a1 a2 a3 a4
    exact M.hasVal a2.le le_rfl ((h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e.trans hx) n).1
      (M.wall le_rfl a2 a3.le (wall_mono hw a1.le le_rfl)) (M.bwd a2.le a3 le_rfl (bwd_mono hr le_rfl a4.le)))
  · intro hr hw
    refine (val_of_parts h1 h2).2 fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨fwd_on hc hr, hx', wall_on hw⟩ a1 a2 a3 a4
    exact M.hasVal le_rfl a3.le ((h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e.trans hx) n).2
      (M.fwd le_rfl a2 a3.le (fwd_mono hr a1.le le_rfl)) (M.wall a2.le a3 le_rfl (wall_mono hw le_rfl a4.le)))

theorem Follows.join (F : Follows q S T g g') (hq : chi q ≠ 0) (hc₁ : c₁.finiteTrace ⊆ S) (hc₂ : c₂.finiteTrace ⊆ S) {z : Sph}
    (hz : ∀ x : ℂ, pt x = z → x ∈ S ∨ x.im = 0) (h : JoinTie q S g c₁ c₂ z) : JoinTie q T g' c₁ c₂ z := by
  intro φ a hch s x0 t h1 h2 hφ hx
  constructor
  · intro hr hr'
    refine glue_two (A := fun k => -lam q - 2 * π * chi q * (k : ℝ)) (B := fun k => -lam q - 2 * π * chi q * (k : ℝ)) (inj_sub hq _) h1 h2
      fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨fwd_on hc₁ hr, hz _ hx, fwd_on hc₂ hr'⟩ a1 a2 a3 a4
    obtain ⟨k, k1, k2⟩ := (h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e ▸ hx)).1
      (M.fwd le_rfl a2 a3.le (fwd_mono hr a1.le le_rfl)) (M.fwd a2.le a3 le_rfl (fwd_mono hr' le_rfl a4.le))
    exact ⟨k, M.hasVal le_rfl a3.le k1, M.hasVal a2.le le_rfl k2⟩
  · intro hr hr'
    refine glue_two (A := fun k => lam q - 2 * π * chi q * (k : ℝ)) (B := fun k => lam q - 2 * π * chi q * (k : ℝ)) (inj_sub hq _) h1 h2
      fun s₁ t₁ a1 a2 a3 a4 => ?_
    obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨bwd_on hc₂ hr, hz _ hx, bwd_on hc₁ hr'⟩ a1 a2 a3 a4
    obtain ⟨k, k1, k2⟩ := (h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e ▸ hx)).2
      (M.bwd le_rfl a2 a3.le (bwd_mono hr a1.le le_rfl)) (M.bwd a2.le a3 le_rfl (bwd_mono hr' le_rfl a4.le))
    exact ⟨k, M.hasVal le_rfl a3.le k1, M.hasVal a2.le le_rfl k2⟩

theorem Follows.cusp (F : Follows q S T g g') (hq : chi q ≠ 0) (hc₁ : c₁.finiteTrace ⊆ S) (hc₂ : c₂.finiteTrace ⊆ S) {z : Sph}
    (hz : ∀ x : ℂ, pt x = z → x ∈ S ∨ x.im = 0) (h : CuspTie q S g c₁ c₂ z) : CuspTie q T g' c₁ c₂ z := by
  intro φ a hch s x0 t h1 h2 hφ hx hr hr'
  refine glue_two (A := fun k => -lam q - 2 * π * chi q * (k : ℝ)) (B := fun k => lam q - 2 * π * chi q * ((k : ℝ) + 1)) (inj_sub hq _) h1 h2
    fun s₁ t₁ a1 a2 a3 a4 => ?_
  obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨fwd_on hc₁ hr, hz _ hx, bwd_on hc₂ hr'⟩ a1 a2 a3 a4
  obtain ⟨k, k1, k2⟩ := h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e ▸ hx)
    (M.fwd le_rfl a2 a3.le (fwd_mono hr a1.le le_rfl)) (M.bwd a2.le a3 le_rfl (bwd_mono hr' le_rfl a4.le))
  exact ⟨k, M.hasVal le_rfl a3.le k1, M.hasVal a2.le le_rfl k2⟩

theorem access_mem {z : Sph} (h : AccessPt c z) {x : ℂ} (hx : pt x = z) : x ∈ c.finiteTrace := by
  show pt x ∈ c.trace
  rw [hx]
  rcases h with ⟨u, v, h1, h2, h3, -, h5, -⟩ | ⟨h1, -⟩
  · exact ⟨v, ⟨h1.trans h2.le, h3⟩, h5⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h1.symm⟩

theorem Follows.seed (F : Follows q S T g g') (hq : chi q ≠ 0) (hc : c.finiteTrace ⊆ S) (h : SeedTie q S g c θ) : SeedTie q T g' c θ := by
  intro φ a hch s x0 t h1 h2 hφ hx hr hr'
  refine glue_two (A := fun k => lam q - θ * chi q - 2 * π * chi q * ((k : ℝ) + 1)) (B := fun k => -lam q - θ * chi q - 2 * π * chi q * (k : ℝ))
    (inj_succ hq _) h1 h2 fun s₁ t₁ a1 a2 a3 a4 => ?_
  obtain ⟨ψ, b, m, M, e⟩ := F.at hch h1 h2 hφ ⟨bwd_on hc hr, .inl (hc (access_mem hx rfl)), fwd_on hc hr'⟩ a1 a2 a3 a4
  obtain ⟨k, k1, k2⟩ := h ψ b M.chart _ _ _ (M.lt le_rfl a2 a3.le) (M.lt a2.le a3 le_rfl) M.bank (e ▸ hx)
    (M.bwd le_rfl a2 a3.le (bwd_mono hr a1.le le_rfl)) (M.fwd a2.le a3 le_rfl (fwd_mono hr' le_rfl a4.le))
  exact ⟨k, M.hasVal le_rfl a3.le k1, M.hasVal a2.le le_rfl k2⟩

/-! ### Line by line -/

theorem Follows.ray (F : Follows q S T g g') (hq : chi q ≠ 0) {z : ℂ} {γ : Ray} (hc : (Ray.limitPath hWin z γ).finiteTrace ⊆ S)
    (h : RaySides q θ z S g γ) : RaySides q θ z T g' γ :=
  ⟨F.side hq hc h.1, F.seed hq hc h.2.1, fun y hy => F.land hc (h.2.2 y hy)⟩

theorem real_pt (y : ℝ) {S : Set ℂ} (x : ℂ) (h : pt x = pt (y : ℂ)) : x ∈ S ∨ x.im = 0 :=
  .inr (by rw [OnePoint.coe_injective h]; exact Complex.ofReal_im y)

theorem Follows.cont (F : Follows q S T g g') (hq : chi q ≠ 0) {z : ℂ} {γ : Ray} (hL : (Ray.limitPath hWin z γ).finiteTrace ⊆ S)
    (hc : c.finiteTrace ⊆ S) (h : ContSides q z S g γ c) : ContSides q z T g' γ c :=
  ⟨F.side hq hc h.1, F.join hq hL hc (fun _ hx => .inl (hL ⟨1, ⟨zero_le_one, le_rfl⟩, hx.symm⟩)) h.2.1, fun y hy =>
    ⟨F.start hc (h.2.2 y hy).1, fun y' hy' => ⟨fun hn => F.land hc (((h.2.2 y hy).2 y' hy').1 hn), F.join hq hc hc (real_pt y') ((h.2.2 y hy).2 y' hy').2⟩⟩⟩

theorem Follows.path (F : Follows q S T g g') (hq : chi q ≠ 0) (hc : c.finiteTrace ⊆ S) (h : PathSides q S g c) : PathSides q T g' c :=
  ⟨F.side hq hc h.1, F.start hc h.2.1, fun y hy => ⟨F.land hc (h.2.2 y hy).1, F.join hq hc hc (real_pt y) (h.2.2 y hy).2⟩⟩

end IGBlueprint.Lib.N78_Mva
