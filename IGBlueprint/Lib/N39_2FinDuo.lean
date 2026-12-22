import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N29_5FinUnif
import IGBlueprint.Lib.N29_8GeoRun

/-!
# Node 39.2: two ordered lifts with contacts on one side only

`Duo f g`: the lifts `f ≤ g ≤ f + 2πi` of two simple rays from one seed, which share no arc, which meet at arbitrarily small
times, and where `g` does not touch `f + 2πi`. `Duo.adm_inj`: the exponential is injective on the closed region between
`f` and `g`. `Duo.exists_cell`: there is a cell between two contacts. `Duo.cell_start`: no cell starts at the seed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin

/-- Two ordered lifts with contacts on one side only. -/
structure Duo (f g : ℝ → ℂ) : Prop where
  pf : ProperLine f
  pg : ProperLine g
  b1 : Below f g
  b2 : Below g (deck 1 ∘ f)
  ns : NoShare f g
  injf : Function.Injective (Complex.exp ∘ f)
  injg : Function.Injective (Complex.exp ∘ g)
  far : ∀ s t, g t ≠ deck 1 (f s)
  early : ∀ N : ℝ, ∃ s, ∃ t < N, g t = f s

/-- The closed region between two lines. -/
def Mid (f g : ℝ → ℂ) : Set ℂ := {w | w ∉ upSet g ∧ w ∉ downSet f}

theorem deck_neg {n : ℤ} {z w : ℂ} (h : z = deck n w) : w = deck (-n) z := by
  rw [h]; simp only [deck]; push_cast; ring

variable {f g : ℝ → ℂ}

namespace Duo
variable (D : Duo f g)
include D

theorem bb : Below f (deck 1 ∘ f) := D.b1.trans D.b2

theorem p1 : ProperLine (deck 1 ∘ f) := properLine_deck D.pf 1

theorem mid_f (s : ℝ) : f s ∈ Mid f g := ⟨D.b1.down D.pf s, (range_notMem_sides D.pf s).2⟩
theorem mid_g (t : ℝ) : g t ∈ Mid f g := ⟨(range_notMem_sides D.pg t).1, D.b1.up D.pg t⟩

theorem gap_mid : Gap f g ⊆ Mid f g := fun _ hw =>
  ⟨fun h => Set.disjoint_left.1 (disj D.pg) h hw.2, fun h => Set.disjoint_left.1 (disj D.pf) hw.1 h⟩

/-- No point of the closed region is a higher sheet of another one. -/
theorem no_deck {w w' : ℂ} (hw : w ∈ Mid f g) (hw' : w' ∈ Mid f g) {n : ℤ} (hn : 1 ≤ n) : w ≠ deck n w' := by
  intro h
  have h1 : w ∉ downSet (deck n ∘ f) := by
    have := (side_deck D.pf 0 n w').2
    rw [zero_add, deck_zero_comp, ← h] at this
    exact fun h2 => hw'.2 (this.1 h2)
  have h2 : w ∉ downSet (deck 1 ∘ f) := fun h3 => h1 ((below_deck D.pf D.bb hn).1 h3)
  obtain ⟨t, ht⟩ := mem_range_of_notMem D.pg hw.1 fun h3 => h2 (D.b2.1 h3)
  obtain ⟨s, hs⟩ := mem_range_of_notMem D.p1 (ht ▸ D.b2.down D.pg t) h2
  exact D.far s t (ht.trans hs.symm)

/-- **The exponential is injective on the closed region.** -/
theorem adm_inj : InjOn Complex.exp (Mid f g) := by
  intro w hw w' hw' h
  obtain ⟨n, hn⟩ := exp_eq_deck h
  rcases lt_trichotomy n 0 with h1 | h1 | h1
  · exact absurd (deck_neg hn) (D.no_deck hw' hw (by omega))
  · rw [hn, h1]; simp [deck]
  · exact absurd hn (D.no_deck hw hw' h1)

/-- A common point of the two rays is a contact of the lifts. -/
theorem contact {s t : ℝ} (h : Complex.exp (g t) = Complex.exp (f s)) : g t = f s :=
  D.adm_inj (D.mid_g t) (D.mid_f s) h

omit D in
theorem contact_il {s t : ℝ} : lineArc f (N29_8Geo.il s) = lineArc g (N29_8Geo.il t) ↔ f s = g t := by
  rw [lineArc_mid (N29_8Geo.il_mem s), lineArc_mid (N29_8Geo.il_mem t), N29_8Geo.lt_il, N29_8Geo.lt_il]
  exact pk_injective.eq_iff

/-- **No cell starts at the seed.** -/
theorem cell_start {s₀ s₁ t₀ t₁ : ℝ} (C : Cell f g s₀ s₁ t₀ t₁) : 0 < s₀ := by
  refine lt_of_le_of_ne C.s0 fun h0 => ?_
  have h1 : (0 : ℝ) < t₁ := C.t0.trans_lt C.tlt
  set r := min t₁ 1 / 2 with hr
  have hr1 : r ∈ Ioo (0 : ℝ) 1 := by
    have : 0 < min t₁ 1 := lt_min h1 one_pos
    have := min_le_right t₁ 1
    constructor <;> linarith
  have hr2 : r < t₁ := by have := min_le_left t₁ 1; linarith [hr1.1]
  obtain ⟨s, t, ht, hc⟩ := D.early (lt r)
  have ht' : N29_8Geo.il t < t₁ := by
    refine lt_trans ?_ hr2
    rw [← N29_8Geo.il_lt hr1]; exact N29_8Geo.il_mono ht
  have h2 := (contact_il (s := s) (t := t)).2 hc.symm
  have hs := N29_8Geo.il_mem s
  have ht0 := N29_8Geo.il_mem t
  rcases lt_or_ge (N29_8Geo.il s) s₁ with h3 | h3
  · exact C.free _ ⟨h0 ▸ hs.1, h3⟩ _ ⟨ht0.1.le, ht0.2.le⟩ h2
  · rcases h3.eq_or_lt with h4 | h4
    · have := lineArc_injOn D.pg C.t1I ⟨ht0.1.le, ht0.2.le⟩ (by rw [← C.closing, ← h2, h4])
      linarith
    · have := N29_5Fin.contact_lt D.pf D.pg D.b1 C.s1I C.t1I ⟨hs.1.le, hs.2.le⟩ ⟨ht0.1.le, ht0.2.le⟩ C.closing h2 h4
      linarith

/-- The times of the first line at contacts are a compact set. -/
theorem contacts_compact : IsCompact {s | s ∈ Icc (0 : ℝ) 1 ∧ lineArc f s ∈ lineArc g '' Icc 0 1} := by
  have h1 : IsClosed (lineArc g '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn (lineArc_continuousOn D.pg)).isClosed
  have h2 := (lineArc_continuousOn D.pf).preimage_isClosed_of_isClosed isClosed_Icc h1
  exact isCompact_Icc.of_isClosed_subset h2 fun s hs => hs.1

/-- **A cell around a free time between two contacts.** -/
theorem cell_around {u v r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hur : u < r) (hrv : r < v)
    (h1 : lineArc f u ∈ lineArc g '' Icc 0 1) (h2 : lineArc f v ∈ lineArc g '' Icc 0 1)
    (h3 : lineArc f r ∉ lineArc g '' Icc 0 1) : ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ s₁ ≤ v := by
  set K := {s | s ∈ Icc (0 : ℝ) 1 ∧ lineArc f s ∈ lineArc g '' Icc 0 1} with hK
  have hKc := D.contacts_compact
  obtain ⟨s₀, ⟨hs₀, hs₀r⟩, hmax⟩ := (hKc.inter_right (isClosed_Iic (a := r))).exists_isGreatest ⟨u, ⟨hu, h1⟩, hur.le⟩
  obtain ⟨s₁, ⟨hs₁, hs₁r⟩, hmin⟩ := (hKc.inter_right (isClosed_Ici (a := r))).exists_isLeast ⟨v, ⟨hv, h2⟩, hrv.le⟩
  have hrK : r ∉ K := fun h => h3 h.2
  have l0 : s₀ < r := lt_of_le_of_ne hs₀r fun h => hrK (h ▸ hs₀)
  have l1 : r < s₁ := lt_of_le_of_ne hs₁r fun h => hrK (h ▸ hs₁)
  obtain ⟨hI0, t₀, ht₀, e0⟩ := hs₀
  obtain ⟨hI1, t₁, ht₁, e1⟩ := hs₁
  refine ⟨s₀, s₁, t₀, t₁, ⟨hI0.1, l0.trans l1, hI1.2, ht₀.1,
    N29_5Fin.contact_lt D.pf D.pg D.b1 hI0 ht₀ hI1 ht₁ e0.symm e1.symm (l0.trans l1), ht₁.2, e0.symm, e1.symm, ?_⟩,
    hmin ⟨⟨hv, h2⟩, hrv.le⟩⟩
  intro s hs t ht he
  have hsK : s ∈ K := ⟨⟨hI0.1.trans hs.1.le, hs.2.le.trans hI1.2⟩, t, ht, he.symm⟩
  rcases le_total s r with h | h
  · exact absurd (hmax ⟨hsK, h⟩) (not_le.2 hs.1)
  · exact absurd (hmin ⟨hsK, h⟩) (not_le.2 hs.2)

/-- **There is a cell which is closed at a finite time.** -/
theorem exists_cell : ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ s₁ < 1 := by
  obtain ⟨s, t, -, h1⟩ := D.early 0
  obtain ⟨s', t', ht, h2⟩ := D.early t
  have e1 := (contact_il (s := s) (t := t)).2 h1.symm
  have e2 := (contact_il (s := s') (t := t')).2 h2.symm
  have I := fun x => (⟨(N29_8Geo.il_mem x).1.le, (N29_8Geo.il_mem x).2.le⟩ : N29_8Geo.il x ∈ Icc (0 : ℝ) 1)
  have hlt : N29_8Geo.il s' < N29_8Geo.il s := by
    refine lt_of_not_ge fun h => ?_
    rcases h.eq_or_lt with h | h
    · have := N29_8Geo.il_mono.injective h
      rw [← this, ← h1] at h2
      exact ht.ne (D.pg.inj h2)
    · have := N29_5Fin.contact_lt D.pf D.pg D.b1 (I _) (I _) (I _) (I _) e1 e2 h
      exact absurd (N29_8Geo.il_mono.lt_iff_lt.1 this) (not_lt.2 ht.le)
  have hss := N29_8Geo.il_mono.lt_iff_lt.1 hlt
  -- a free time
  obtain ⟨r, hr, hrg⟩ : ∃ r ∈ Icc s' s, f r ∉ range g := by
    by_contra hcon
    push Not at hcon
    have hsub : ∀ x ∈ Icc (N29_8Geo.il s') (N29_8Geo.il s), lineArc f x ∈ lineArc g '' Icc (0 : ℝ) 1 := by
      intro x hx
      have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨(N29_8Geo.il_mem s').1.trans_le hx.1, hx.2.trans_lt (N29_8Geo.il_mem s).2⟩
      have hx2 : lt x ∈ Icc s' s := by
        rw [← N29_8Geo.il_lt hx1] at hx
        exact ⟨N29_8Geo.il_mono.le_iff_le.1 hx.1, N29_8Geo.il_mono.le_iff_le.1 hx.2⟩
      obtain ⟨y, hy⟩ := hcon _ hx2
      refine ⟨N29_8Geo.il y, I y, ?_⟩
      rw [lineArc_mid (N29_8Geo.il_mem y), N29_8Geo.lt_il, lineArc_mid hx1, hy]
    have hns : NoShare g f := fun x y x' y' h h' e => D.ns x' y' x y h' h e.symm
    exact hns.false_of_sub D.pg D.pf (N29_8Geo.il_mem s') (N29_8Geo.il_mem s) hlt (by
      rintro _ ⟨x, hx, rfl⟩; exact hsub x hx)
  have hr' : lineArc f (N29_8Geo.il r) ∉ lineArc g '' Icc 0 1 := by
    rintro ⟨x, hx, he⟩
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hx (he ▸ lineArc_mem (N29_8Geo.il_mem r))
    rw [lineArc_mid hx1, lineArc_mid (N29_8Geo.il_mem r), N29_8Geo.lt_il] at he
    exact hrg ⟨_, pk_injective he⟩
  have ne : ∀ x y, f x = g y → r ≠ x := fun x y h e => hrg ⟨y, by rw [e, h]⟩
  obtain ⟨s₀, s₁, t₀, t₁, C, h3⟩ := D.cell_around (I s') (I s)
    (N29_8Geo.il_mono (lt_of_le_of_ne hr.1 (ne s' t' h2.symm).symm))
    (N29_8Geo.il_mono (lt_of_le_of_ne hr.2 (ne s t h1.symm))) ⟨_, I t', e2.symm⟩ ⟨_, I t, e1.symm⟩ hr'
  exact ⟨s₀, s₁, t₀, t₁, C, h3.trans_lt (N29_8Geo.il_mem s).2⟩

end Duo
end IGBlueprint.Lib.N39_2Fin
