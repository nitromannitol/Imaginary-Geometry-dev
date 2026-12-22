import IGBlueprint.Lib.N34_5FinAsmS
import IGBlueprint.Lib.N29_7FinWall
import IGBlueprint.Lib.RadialHolo

/-!
# Node 34.5, step `PinStep`: pieces

The chart of the disk at a mark is read from the unit disk by `mob`. Then the argument of the difference quotient of the normalized
map `F` has two canonical values, the one at the centre and the one read from the ray through a boundary arc. Their difference is the
integer of the mark. For two marks with close levels the transition map is close to the identity off the driving point (`Near`), so
some boundary arc is common to both disks, and the two rays have the same argument there (`BankSame`).

* `FlowPiece`: short radial transitions are close to the identity off the driving point.
* `DiskPiece`: the data `Dsk` of a mark, from the identification of its marks.
* `BankPiece`: two rays of one field have the same argument along a common arc.
* `CorePiece`: the integers of two marks with close levels.
* `pinStep_of`: the step from these pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N29_7Fin (LiftOK)

namespace Pin

/-- The argument of a secant of the projected chart. -/
def phs (l : Lens) (x y : ℂ) : ℝ := l.turn x y + expTurn (l.liftMap x) (l.liftMap y)

/-- The chart of the half-plane from the unit disk which sends `0` to `ζ` and `cis v` to infinity. -/
def mob (v : ℝ) (ζ ω : ℂ) : ℂ := star ζ + (ζ - star ζ) / (1 - cis (-v) * ω)

/-- The transition map `g` is close to the identity on the closed unit disk off the point `c`. -/
structure Near (g : ℂ → ℂ) (c : ℂ) (ε η : ℝ) : Prop where
  zero : g 0 = 0
  maps : ∀ z ∈ D, g z ∈ D
  close : ∀ z, ‖z‖ ≤ 1 → ε < ‖z - c‖ → ‖g z - z‖ ≤ η
  lip : ∀ z z', ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → ε < ‖z - c‖ → ε < ‖z' - c‖ → ‖(g z - g z') - (z - z')‖ ≤ η * ‖z - z'‖
  circ : ∀ z, ‖z‖ = 1 → ε < ‖z - c‖ → ‖g z‖ = 1

/-- **The disk of a mark**: `F` is the normalized map of the disk, `w` and `v` are the lifts of the two ends. -/
structure Dsk (l : Lens) (z u : ℂ) (F : ℂ → ℂ) (w v : ℝ) (g : ℤ) (ζ : ℂ) : Prop where
  ok : LiftOK l
  turn : PairLift (closure H \ {0}) l.liftMap l.turn
  up : ζ ∈ H
  val : ∀ ω ∈ D, Complex.exp (l.liftMap (mob v ζ ω)) + z = F ω + u
  ends : cis v * ζ = cis w * star ζ
  gap : w - v ∈ Ioo 0 fullTurn
  turns : v + g*fullTurn = (l.liftMap ζ).im + l.argument ζ + π/2

/-- Along a common boundary arc the arguments differ by the difference of the two indices. -/
def BankSame (z₁ z₂ : ℂ) (l₁ l₂ : Lens) (G₁ G₂ : ℤ) : Prop :=
  ∀ (x₁ x₂ : ℝ → ℝ) (t r : ℝ) (e : Side), 0 < r → ContinuousOn x₁ (Ioo (t-r) (t+r)) → ContinuousOn x₂ (Ioo (t-r) (t+r)) →
    StrictMonoOn x₁ (Ioo (t-r) (t+r)) → StrictMonoOn x₂ (Ioo (t-r) (t+r)) →
    (∀ s ∈ Ioo (t-r) (t+r), x₁ s ∈ e.ray ∧ x₂ s ∈ e.ray ∧
      Complex.exp (l₁.liftMap (x₁ s)) + z₁ = Complex.exp (l₂.liftMap (x₂ s)) + z₂) →
    ∃ᶠ s in 𝓝[≠] t, phs l₂ (x₂ t) (x₂ s) - phs l₁ (x₁ t) (x₁ s) = (G₂ - G₁ : ℤ) * fullTurn

def FlowPiece : Prop := ∀ w₀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, ∀ (W : Angle) (T : ℝ≥0), Continuous W → (T : ℝ) ≤ δ →
  (∀ r ≤ T, |W r - w₀| ≤ δ) → Near (radialInv W T) (cis w₀) ε η

def DiskPiece : Prop := ∀ k u q L R c e j i, Geo k q L R c → Fine k u q L R c e → c.through (q j) < c.through u →
  TurnOf (lns k (L j) (R j) (q j) u) (q j) u (e.v (e.A (c.through (q j)))) i →
  ∃ ζ, Dsk (lns k (L j) (R j) (q j) u) (q j) u (localCoord (e.f (e.A (c.through (q j))))) (e.w (e.A (c.through (q j))))
    (e.v (e.A (c.through (q j)))) i ζ

def BankPiece : Prop := ∀ k u q L R, Base k u q L R → ∀ i j, ∀ᵐ h ∂plaw (sd k), h ∈ act k u q i → h ∈ act k u q j →
  (len k u q L R i h).atWalls k (wal L R i h) .right → (len k u q L R j h).atWalls k (wal L R j h) .right →
  BankSame (q i) (q j) (len k u q L R i h) (len k u q L R j h) (L i h).groundIndex (L j h).groundIndex

def CorePiece : Prop := ∀ w₀ v₀ : ℝ, w₀ - v₀ ∈ Icc 0 fullTurn → ∃ δ > 0, ∃ ε > 0, ∃ η > 0,
  ∀ l₁ l₂ z₁ z₂ u F₁ F₂ w₁ v₁ w₂ v₂ g₁ g₂ ζ₁ ζ₂ G₁ G₂ g, Dsk l₁ z₁ u F₁ w₁ v₁ g₁ ζ₁ → Dsk l₂ z₂ u F₂ w₂ v₂ g₂ ζ₂ →
    |w₁ - w₀| ≤ δ → |v₁ - v₀| ≤ δ → |w₂ - w₀| ≤ δ → |v₂ - v₀| ≤ δ → Near g (cis w₀) ε η → (∀ ω ∈ D, F₂ ω = F₁ (g ω)) →
    BankSame z₁ z₂ l₁ l₂ G₁ G₂ → G₂ - G₁ = g₂ - g₁

theorem near_id (c : ℂ) {ε η : ℝ} (hη : 0 < η) : Near (fun z => z) c ε η where
  zero := rfl
  maps := fun _ h => h
  close := fun z _ _ => by simpa using hη.le
  lip := fun z z' _ _ _ _ => by simpa using mul_nonneg hη.le (norm_nonneg _)
  circ := fun _ h _ => h

/-- A function on a dense set of levels which is constant near each level is constant. -/
theorem const_of_local {ι : Type} {s : ι → ℝ} (hs : DenseRange s) {N : ι → ℤ}
    (h : ∀ a : ℝ, ∃ δ > 0, ∀ i j, |s i - a| < δ → |s j - a| < δ → N i = N j) (i j : ι) : N i = N j := by
  choose δ hδ hN using h
  have hex : ∀ a, ∃ i, |s i - a| < δ a := fun a => by
    obtain ⟨i, hi⟩ := hs.exists_dist_lt a (hδ a)
    exact ⟨i, by rwa [dist_comm, Real.dist_eq] at hi⟩
  choose m hm using hex
  have hl : IsLocallyConstant fun a => N (m a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    filter_upwards [Metric.ball_mem_nhds a (hδ a)] with b hb
    rw [Metric.mem_ball, Real.dist_eq] at hb
    obtain ⟨i, hi⟩ := hs.exists_mem_open (isOpen_lt (f := fun x => |x - a|) (g := fun _ => δ a) (by fun_prop) continuous_const |>.inter
      (isOpen_lt (f := fun x => |x - b|) (g := fun _ => δ b) (by fun_prop) continuous_const)) ⟨b, hb, by simpa using hδ b⟩
    exact (hN b _ i (hm b) hi.2).trans (hN a i _ hi.1 (hm a))
  have h1 : ∀ i, N i = N (m (s i)) := fun i => hN (s i) i _ (by simpa using hδ (s i)) (hm _)
  rw [h1 i, h1 j]
  exact hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

section Asm

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ}

/-- The levels of the marks before the target are dense. -/
theorem dense_levels {L R : ℕ → Ray} {c : Contour} {e : Inward} (hG : Geo k q L R c)
    (hF : Fine k u q L R c e) : DenseRange fun i : {i // c.through (q i) < c.through u} => e.A (c.through (q i)) := by
  obtain ⟨_, _, _, F, _, _⟩ := hG.world
  obtain ⟨hI, -, hp, -⟩ := hF.contour
  intro a
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨V', hV', hVo, ha⟩ := mem_nhds_iff.1 hV
  have ha' : a ∈ e.A '' e.I := by rw [hp.2.2.2.2.2.2.1]; trivial
  obtain ⟨t, ht, rfl⟩ := ha'
  have hn : e.A ⁻¹' V' ∩ e.I ∈ 𝓝 t := inter_mem
    ((hp.2.2.2.2.1.continuousAt (hp.1.mem_nhds ht)).preimage_mem_nhds (hVo.mem_nhds ha)) (hp.1.mem_nhds ht)
  obtain ⟨O, hO, hOo, htO⟩ := mem_nhds_iff.1 hn
  obtain ⟨_, h1, _, ⟨i, rfl⟩, rfl⟩ := F.thru.dense.inter_open_nonempty O hOo ⟨t, htO⟩
  have h2 := hO h1
  have h3 : c.through (q i) < c.through u := by
    have := h2.2
    rw [hI] at this; exact this
  exact ⟨_, hV' h2.1, ⟨i, h3⟩, rfl⟩

/-- The integers of the marks of one field. -/
theorem marks {L R : ℕ → Ray} {c : Contour} {e : Inward} {g : ℕ → ℤ} (h1 : FlowPiece) (h4 : CorePiece)
    (hG : Geo k q L R c) (hF : Fine k u q L R c e)
    (hD : ∀ i, c.through (q i) < c.through u → ∃ ζ, Dsk (lns k (L i) (R i) (q i) u) (q i) u
      (localCoord (e.f (e.A (c.through (q i))))) (e.w (e.A (c.through (q i)))) (e.v (e.A (c.through (q i)))) (g i) ζ)
    (hB : ∀ i j, c.through (q i) < c.through u → c.through (q j) < c.through u →
      BankSame (q i) (q j) (lns k (L i) (R i) (q i) u) (lns k (L j) (R j) (q j) u) (L i).groundIndex (L j).groundIndex)
    {i₀ j₀ : ℕ} (hi₀ : c.through (q i₀) < c.through u) (hj₀ : c.through (q j₀) < c.through u) :
    (L i₀).groundIndex - (L j₀).groundIndex = g i₀ - g j₀ := by
  set s : {i // c.through (q i) < c.through u} → ℝ := fun i => e.A (c.through (q i)) with hs
  obtain ⟨-, -, hp, ⟨hw, hv, hgap⟩, -, -, hfl⟩ := hF.contour
  rw [continuousOn_univ] at hw hv
  have hloc : ∀ a : ℝ, ∃ δ > 0, ∀ i j, |s i - a| < δ → |s j - a| < δ →
      (L i).groundIndex - g i = (L j).groundIndex - g j := by
    intro a
    obtain ⟨δ, hδ, ε, hε, η, hη, hcore⟩ := h4 _ _ (hgap a (mem_univ _)).1
    obtain ⟨δ', hδ', hflow⟩ := h1 (e.w a) ε η hε hη
    obtain ⟨r₁, hr₁, hw'⟩ := Metric.continuousAt_iff.1 hw.continuousAt (min δ δ') (lt_min hδ hδ')
    obtain ⟨r₂, hr₂, hv'⟩ := Metric.continuousAt_iff.1 hv.continuousAt δ hδ
    simp only [Real.dist_eq] at hw' hv'
    refine ⟨min (min r₁ r₂) (δ'/2), lt_min (lt_min hr₁ hr₂) (half_pos hδ'), ?_⟩
    have key : ∀ i j, |s i - a| < min (min r₁ r₂) (δ'/2) → |s j - a| < min (min r₁ r₂) (δ'/2) → s i ≤ s j →
        (L i).groundIndex - g i = (L j).groundIndex - g j := by
      intro i j hi hj hij
      obtain ⟨ζ₁, d₁⟩ := hD i i.2
      obtain ⟨ζ₂, d₂⟩ := hD j j.2
      have hi1 := (hi.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hi2 := (hi.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hi3 := (hi.trans_le (min_le_right _ _))
      have hj1 := (hj.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hj2 := (hj.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hj3 := (hj.trans_le (min_le_right _ _))
      obtain ⟨T, hT1, hT2⟩ : ∃ T, Near T (cis (e.w a)) ε η ∧
          ∀ ω ∈ D, localCoord (e.f (s j)) ω = localCoord (e.f (s i)) (T ω) := by
        rcases hij.eq_or_lt with h5 | h5
        · exact ⟨fun z => z, near_id _ hη, fun ω _ => by rw [h5]⟩
        · refine ⟨(e.future (s i) 0).inv (s j - s i).toNNReal, ?_, fun ω hω => hfl _ _ h5 ω hω⟩
          have h6 : ((s j - s i).toNNReal : ℝ) = s j - s i := Real.coe_toNNReal _ (sub_nonneg.2 hij)
          refine hflow _ _ ?_ ?_ fun r hr => ?_
          · show Continuous fun t : ℝ≥0 => e.w (s i + t) + ((0 : ℤ) : ℝ) * fullTurn
            fun_prop
          · rw [h6]; rw [abs_lt] at hi3 hj3; linarith [hi3.1, hj3.2]
          · have h7 : (r : ℝ) ≤ s j - s i := h6 ▸ NNReal.coe_le_coe.2 hr
            have h8 : |s i + r - a| < r₁ := by
              rw [abs_lt] at hi1 hj1 ⊢
              exact ⟨by linarith [hi1.1, r.2], by linarith [hj1.2]⟩
            have h9 := hw' h8
            show |e.w (s i + r) + ((0 : ℤ) : ℝ) * fullTurn - _| ≤ _
            rw [Int.cast_zero, zero_mul, add_zero]
            exact (h9.trans_le (min_le_right _ _)).le
      have h10 := hcore _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ ((hw' hi1).trans_le (min_le_left _ _)).le (hv' hi2).le
        ((hw' hj1).trans_le (min_le_left _ _)).le (hv' hj2).le hT1 hT2 (hB i j i.2 j.2)
      omega
    intro i j hi hj
    rcases le_total (s i) (s j) with h5 | h5
    · exact key i j hi hj h5
    · exact (key j i hj hi h5).symm
  have h5 : (L i₀).groundIndex - g i₀ = (L j₀).groundIndex - g j₀ :=
    const_of_local (dense_levels hG hF) hloc ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩
  omega

/-- **The step from the pieces.** -/
theorem pinStep_of (h1 : FlowPiece) (h2 : DiskPiece) (h3 : BankPiece) (h4 : CorePiece) : PinStep := by
  intro k u q L R e g S i₀ j₀
  filter_upwards [S.geo, S.fine, S.turn, ae_all_iff.2 fun i => ae_all_iff.2 fun j => h3 k u q L R S.toBase i j]
    with h hG hF hT hB hi₀ hj₀
  have hD : ∀ i, (ctr k h).through (q i) < (ctr k h).through u → ∃ ζ, Dsk (lns k (L i h) (R i h) (q i) u) (q i) u
      (localCoord ((e h).f ((e h).A ((ctr k h).through (q i))))) ((e h).w ((e h).A ((ctr k h).through (q i))))
      ((e h).v ((e h).A ((ctr k h).through (q i)))) (g i h) ζ := fun i hi =>
    h2 k u q (L · h) (R · h) (ctr k h) (e h) i (g i h) hG hF hi (hT i hi)
  have hB' : ∀ i j, (ctr k h).through (q i) < (ctr k h).through u → (ctr k h).through (q j) < (ctr k h).through u →
      BankSame (q i) (q j) (lns k (L i h) (R i h) (q i) u) (lns k (L j h) (R j h) (q j) u) (L i h).groundIndex
        (L j h).groundIndex := fun i j hi hj => hB i j hi hj (hF.ident i hi).1 (hF.ident j hj).1
  have h5 := marks (L := (L · h)) (R := (R · h)) (c := ctr k h) (e := e h) (g := (g · h)) h1 h4 hG hF hD hB'
    (i₀ := i₀) (j₀ := j₀) hi₀ hj₀
  exact h5

end Asm

end Pin

end IGBlueprint.Lib.N34_5Fin
