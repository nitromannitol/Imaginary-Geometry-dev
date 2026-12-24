import IGBlueprint.Lib.N11_4TgcLog
import IGBlueprint.Lib.N11_4TgcPst
import IGBlueprint.Lib.N11_4TgcCom

/-! # A chord and its alternative have the same region off the two ends (node 11.4)

`two_regions`: `a` is a strip chord between the flanks of `x` (`Strip`, with the sets `base₀`, `base₁` of `N11_4TgmAsm`). Off a closed level `< 6L` at each end its region is that of
`x.d`. Both are components off the wall, the pieces `[s, r]` of the flanks and something near the ends: for `a` the slit and the closings, for `x.d` the path and the rest of the
flanks. `comp_move` (`N11_4TgcLog`) in both directions; what joins a common point to the wall is given by `end_clear`, `past_clear`, `slit_clear`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm IGBlueprint.Lib.N11_4F

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x x₀ : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {s α β r τ σ : Side → ℝ}

/-- The pieces of the flanks between the cuts, with the wall. -/
def core (J₀ : Junction) (x : MidChord) (s r : Side → ℝ) : Set Sph := halfᶜ ∪ ⋃ t, flk J₀ x t '' Icc (s t) (r t)

theorem half_closed' : IsClosed (halfᶜ : Set Sph) := N17_2Far.isOpen_half.isClosed_compl

theorem image_cl' {d : ChordData} (hd : d.good) {u : Sph} (hu : u ∈ closure half) : d.f u ∈ closure half :=
  closure_mono (show d.f '' half ⊆ half from hd.2.2) (((hd.2.1.2 _ hu).mono subset_closure).mem_closure_image hu)

/-- What the chord has besides them. -/
def endsD (J₀ : Junction) (x : MidChord) (s r : Side → ℝ) : Set Sph := x.P.trace ∩ closure half ∪ ⋃ t, (flk J₀ x t '' Icc 0 (s t) ∪ flk J₀ x t '' Icc (r t) 1)

/-- What the alternative chord has besides them. -/
def endsA (J₀ J₁ : Junction) (x₀ : MidChord) (R : Curve) (x : MidChord) : Set Sph := base₀ J₀ J₁ x₀ R x ∪ ⋃ t, base₁ J₀ J₁ x₀ x t

section
variable (E : MidChord.Ends J₀ J₁) (hfar : J₀.FarArc .redraw) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀)
  (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (T : ∀ t, Times J₀ J₁ x t (s t) (α t) (β t) (r t) (τ t) (σ t))
include E ok hx T

/-- Near the first end: `end_clear` on the clock of `flk`. -/
theorem clear₀ (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) {t : Side} {u : ℝ} (hsu : s t ≤ u) (hu : u ≤ 1) (hh : flk J₀ x t u ∈ half)
    (h15 : flk J₀ x t u ∈ N11_4Tgm.win J₀ x.D₀ 15) :
    On J₀ t ∧ (∀ t', t ≠ t' → ∀ v ∈ Icc 0 (s t'), flk J₀ x t' v ≠ flk J₀ x t u) ∧
      ∀ t' c', flk J₀ x t u ∈ closing J₀ .redraw (x₀.c t') x₀.D₀ x.D₀ t' c' → flk J₀ x t '' Icc 0 u ⊆ N11_4Tgm.win J₀ x.D₀ 5 := by
  obtain ⟨h1, h2, h3⟩ := end_clear E.ok₀ hx hx₀ ok.flanks₀ ok₀.flanks₀ (fun t => (T t).low₀) hsu hu ((dilP_half (Real.exp_pos _) _).2 hh) (mem_win.1 h15)
  refine ⟨h1, fun t' ht v hv e => h2 t' ht v hv (congrArg (dn J₀ x.D₀) e), fun t' c' hp => ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact mem_win.2 (h3 t' c' _ rfl hp v hv)

/-- Near the other end. -/
theorem clear₁ (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) {t : Side} {u : ℝ} (hur : u ≤ r t) (hu : 0 ≤ u) (hh : flk J₀ x t u ∈ half)
    (h15 : flk J₀ x t u ∈ N11_4Tgm.win J₁ x.D₁ 15) :
    On J₁ t ∧ (∀ t', t ≠ t' → ∀ v ∈ Icc (r t') 1, flk J₀ x t' v ≠ flk J₀ x t u) ∧
      ∀ t' c', flk J₀ x t u ∈ closing J₁ .redraw (x₀.c t') x₀.D₁ x.D₁ t' c' → flk J₀ x t '' Icc u 1 ⊆ N11_4Tgm.win J₁ x.D₁ 5 := by
  have e := fun t v => (T t).flk₁ E v
  obtain ⟨h1, h2, h3⟩ := end_clear (t := t) (u := 1 - u) E.ok₁ hx hx₀ ok.flanks₁ ok₀.flanks₁ (fun t => (T t).low₁) (by linarith) (by linarith)
    (by rw [e]; exact (dilP_half (Real.exp_pos _) _).2 hh) (by rw [e]; exact mem_win.1 h15)
  refine ⟨h1, fun t' ht v hv k => h2 t' ht (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (by rw [e, e, k]), fun t' c' hp => ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have := h3 t' c' (flk J₀ x t u) (e t u).symm hp (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [e] at this
  exact mem_win.2 this

/-- The first pieces of the flanks. -/
theorem low_win {t : Side} {v : ℝ} (hv : v ∈ Icc 0 (s t)) : flk J₀ x t v ∈ N11_4Tgm.win J₀ x.D₀ 5 := mem_win.2 ((T t).low₀.near v hv)

theorem high_win {t : Side} {v : ℝ} (hv : v ∈ Icc (r t) 1) : flk J₀ x t v ∈ N11_4Tgm.win J₁ x.D₁ 5 := by
  have := (T t).low₁.near (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [(T t).flk₁ E] at this
  exact mem_win.2 this

theorem flk_zero (t : Side) : flk J₀ x t 0 ∉ half := by
  have h := frm_zero (J := J₀) (hx t).1
  show frm J₀ (x.c t) 0 ∉ half
  rw [h]; exact turn_off' _

/-- **From the alternative chord to the chord.** -/
theorem link_D (hfar : J₀.FarArc .redraw) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) (hP : x.P.trace ∩ closure half ⊆ N11_4Tgm.win J₀ x.D₀ 6) {R : Curve} {V : Set Sph} (hV : endsA J₀ J₁ x₀ R x ⊆ V) :
    ∀ z ∈ endsD J₀ x s r ∩ core J₀ x s r, ∃ S : Set Sph, IsPreconnected S ∧ z ∈ S ∧ (S ∩ halfᶜ).Nonempty ∧ S ⊆ core J₀ x s r ∪ endsA J₀ J₁ x₀ R x ∧ S ⊆ V ∪ halfᶜ := by
  have hL₀ := E.ok₀.pos
  have hL₁ := E.ok₁.pos
  have easy : ∀ z, z ∉ half → ∃ S : Set Sph, IsPreconnected S ∧ z ∈ S ∧ (S ∩ halfᶜ).Nonempty ∧ S ⊆ core J₀ x s r ∪ endsA J₀ J₁ x₀ R x ∧ S ⊆ V ∪ halfᶜ := fun z hz =>
    ⟨halfᶜ, wall_conn, hz, ⟨z, hz, hz⟩, fun p hp => Or.inl (Or.inl hp), subset_union_right⟩
  rintro z ⟨h1, h2⟩
  by_cases hh : z ∈ half
  swap
  · exact easy z hh
  obtain ⟨t, u, hu, rfl⟩ := mem_iUnion.1 (h2.resolve_left fun k => k hh)
  have uI : u ∈ I := ⟨(T t).s0.trans hu.1, hu.2.trans (T t).r1⟩
  rcases h1 with h1 | h1
  · exact (past_clear E hfar ok hx (T t) hu.1 uI.2 hh h1.1 (win_mono hL₀ (by norm_num) (hP h1))).elim
  obtain ⟨t', h1 | h1⟩ := mem_iUnion.1 h1
  · obtain ⟨v, hv, e⟩ := h1
    have h5 := low_win E ok hx T hv
    rw [e] at h5
    obtain ⟨on, k1, -⟩ := clear₀ E ok hx T ok₀ hx₀ hu.1 uI.2 hh (win_mono hL₀ (by norm_num) h5)
    by_cases ht : t = t'
    · subst ht
      have huv := flk_inj J₀ hx t ⟨hv.1, hv.2.trans (T t).low₀.sI.2⟩ uI e
      have hus : u = s t := le_antisymm (huv ▸ hv.2) hu.1
      have C := (T t).clo₀ E ok₀ hx₀ hx on
      rw [← hus] at C
      have sub : closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t) ⊆ endsA J₀ J₁ x₀ R x := fun p hp => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, hp⟩)))
      exact ⟨_, C.path, C.mem, ⟨_, C.tip, turn_off' _⟩, sub.trans subset_union_right, (sub.trans hV).trans subset_union_left⟩
    · exact absurd e (k1 t' ht v hv)
  · obtain ⟨v, hv, e⟩ := h1
    have h5 := high_win E ok hx T hv
    rw [e] at h5
    obtain ⟨on, k1, -⟩ := clear₁ E ok hx T ok₀ hx₀ hu.2 uI.1 hh (win_mono hL₁ (by norm_num) h5)
    by_cases ht : t = t'
    · subst ht
      have huv := flk_inj J₀ hx t ⟨(T t).rI.1.trans hv.1, hv.2⟩ uI e
      have hus : u = r t := le_antisymm hu.2 (huv ▸ hv.1)
      have C := (T t).clo₁ E ok₀ hx₀ hx
      rw [← hus] at C
      have sub : base₁ J₀ J₁ x₀ x t ⊆ endsA J₀ J₁ x₀ R x := fun p hp => Or.inr (mem_iUnion.2 ⟨t, hp⟩)
      exact ⟨_, C.path, C.mem, ⟨_, C.tip, turn_off' _⟩, sub.trans subset_union_right, (sub.trans hV).trans subset_union_left⟩
    · exact absurd e (k1 t' ht v hv)

/-- **From the chord to the alternative chord.** -/
theorem link_A (hfar : J₀.FarArc .redraw) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {R : MidRec → Curve} (C : TrimCompleted J₀ J₁ .redraw phys x₀ R x)
    (h₀ : base₀ J₀ J₁ x₀ (R (trim J₀ J₁ .redraw x)) x ⊆ N11_4Tgm.win J₀ x.D₀ 6) {V : Set Sph} (hV₀ : N11_4Tgm.win J₀ x.D₀ 5 ⊆ V) (hV₁ : N11_4Tgm.win J₁ x.D₁ 5 ⊆ V) :
    ∀ z ∈ endsA J₀ J₁ x₀ (R (trim J₀ J₁ .redraw x)) x ∩ core J₀ x s r, ∃ S : Set Sph, IsPreconnected S ∧ z ∈ S ∧ (S ∩ halfᶜ).Nonempty ∧ S ⊆ core J₀ x s r ∪ endsD J₀ x s r ∧ S ⊆ V ∪ halfᶜ := by
  have hL₀ := E.ok₀.pos
  have hL₁ := E.ok₁.pos
  rintro z ⟨h1, h2⟩
  by_cases hh : z ∈ half
  swap
  · exact ⟨halfᶜ, wall_conn, hh, ⟨z, hh, hh⟩, fun p hp => Or.inl (Or.inl hp), subset_union_right⟩
  obtain ⟨t, u, hu, rfl⟩ := mem_iUnion.1 (h2.resolve_left fun k => k hh)
  have uI : u ∈ I := ⟨(T t).s0.trans hu.1, hu.2.trans (T t).r1⟩
  have all : ∀ v ∈ I, flk J₀ x t v ∈ core J₀ x s r ∪ endsD J₀ x s r := fun v hv => by
    rcases le_total v (s t) with k | k
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨t, Or.inl ⟨v, ⟨hv.1, k⟩, rfl⟩⟩))
    rcases le_total v (r t) with k' | k'
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨t, v, ⟨k, k'⟩, rfl⟩))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨t, Or.inr ⟨v, ⟨k', hv.2⟩, rfl⟩⟩))
  rcases h1 with h1 | h1
  · have h15 := win_mono hL₀ (by norm_num : (6 : ℝ) ≤ 15) (h₀ h1)
    obtain ⟨-, -, k3⟩ := clear₀ E ok hx T ok₀ hx₀ hu.1 uI.2 hh h15
    rcases h1 with (h1 | h1) | h1
    · exact (slit_clear E hfar ok hx (T t) C hu hh h1).elim
    · obtain ⟨t', h1⟩ := mem_iUnion.1 h1
      refine ⟨_, (piece_conn (flk_cont J₀ x t) le_rfl uI.1 uI.2).isConnected.isPreconnected, ⟨u, ⟨uI.1, le_rfl⟩, rfl⟩, ⟨_, ⟨0, ⟨le_rfl, uI.1⟩, rfl⟩, flk_zero E ok hx T t⟩, ?_,
        ((k3 t' _ h1).trans hV₀).trans subset_union_left⟩
      rintro _ ⟨v, hv, rfl⟩
      exact all v ⟨hv.1, hv.2.trans uI.2⟩
    · exact absurd hh h1.1
  · obtain ⟨t', h1⟩ := mem_iUnion.1 h1
    have h15 := win_mono hL₁ (by norm_num : (6 : ℝ) ≤ 15) (((T t').clo₁ E ok₀ hx₀ hx).win h1)
    obtain ⟨-, -, k3⟩ := clear₁ E ok hx T ok₀ hx₀ hu.2 uI.1 hh h15
    unfold base₁ at h1
    split_ifs at h1 with hw
    · exact absurd hh (ray_off t' h1.1)
    · refine ⟨_, (piece_conn (flk_cont J₀ x t) uI.1 uI.2 le_rfl).isConnected.isPreconnected, ⟨u, ⟨le_rfl, uI.2⟩, rfl⟩, ⟨_, ⟨1, ⟨uI.2, le_rfl⟩, rfl⟩, ?_⟩, ?_,
        ((k3 t' _ h1).trans hV₁).trans subset_union_left⟩
      · rw [(T t).goal_one E hx]; exact turn_off' _
      · rintro _ ⟨v, hv, rfl⟩
        exact all v ⟨uI.1.trans hv.1, hv.2⟩

end

end IGBlueprint.Lib.N11_4Tgc
