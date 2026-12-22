import IGBlueprint.Lib.N29_12FinShift

/-!
# Node 29.12: the flow path with itself

`stretch`: the times before `T` as the whole line. `self_allowed`: a crossing of a flow path with
itself is between two lifts of index `i ≠ 0`, `|i| r < period`. `part_two`: the second conclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-- The times before `T` as the whole line. -/
def stretch (T x : ℝ) : ℝ := T * Real.sigmoid x

variable {T : ℝ}

theorem stretch_cont (T : ℝ) : Continuous (stretch T) := continuous_const.mul continuous_sigmoid

theorem stretch_mono (hT : 0 < T) : StrictMono (stretch T) := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.sigmoid_strictMono h) hT

theorem stretch_mem (hT : 0 < T) (x : ℝ) : stretch T x ∈ Ioo 0 T :=
  ⟨mul_pos hT (Real.sigmoid_pos x), by
    have := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one x) hT
    rwa [mul_one] at this⟩

theorem exists_stretch (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T) : ∃ x, stretch T x = t := by
  have h1 : t / T ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact ⟨div_pos ht.1 hT, (div_lt_one hT).2 ht.2⟩
  obtain ⟨x, hx⟩ := h1
  exact ⟨x, by unfold stretch; rw [hx]; field_simp⟩

theorem germ_stretch (hT : 0 < T) (u : ℝ → ℂ) (x : ℝ) :
    Germ (ex fun r => u (stretch T r)) (ex u) x (stretch T x) :=
  ⟨1, one_pos, stretch T, rfl, (stretch_cont T).continuousOn, (stretch_mono hT).strictMonoOn _,
    fun _ _ => rfl⟩

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {φ θ : ℝ}
  {w : ℂ} {U : Window} {h : Fld U}

theorem Fl.stretch {u : ℝ → ℂ} (hT : 0 < T) {x : ℝ} (hu : Fl hk hG F φ w p h u (stretch T x)) :
    Fl hk hG F φ w p h (fun r => u (N29_12Fin.stretch T r)) x := by
  obtain ⟨L, g, j, s, s', a1, a2, a3, a4, a5, a6, a7, a8⟩ := hu
  exact ⟨L, g, j, s, s', a1, a2, a3, a4, a5, a6, a7, (germ_stretch hT u x).trans a8⟩

/-- A flow path before `T` in a window where the field is a good plane field. -/
theorem Fl.plane {u : ℝ → ℂ} (hT : 0 < T) {N : Window} (hN : N ≤ U) {H : PlaneField}
    (hf : fieldCongr p.r (restrictField N h) (restrictField N H))
    (hu : ∀ t > 0, Fl hk hG F φ w p h u t) (hx : ∀ t ∈ Icc 0 T, Complex.exp (u t) ∈ points N) :
    ∃ j : ℤ, ∀ x, Fl hk hG F (φ + j * p.r / p.σ) w p H (fun r => u (N29_12Fin.stretch T r)) x := by
  obtain ⟨j, hj⟩ := hf
  refine ⟨-j, fun x => ?_⟩
  have h1 := stretch_mem hT x
  exact Fl.stretch hT ((hu _ h1.1).transfer hN hj (hx _ ⟨h1.1.le, h1.2.le⟩))

theorem window_of (hU : IsOpen (points U)) {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected K)
    (hKU : K ⊆ points U) : ∃ c, K ⊆ points (cw c) ∧ IsConnected (points (cw c)) ∧
      insideCompactly (cw c) U := by
  obtain ⟨c, h1, h2, h3⟩ := exists_cw hK hc hU hKU
  exact ⟨c, h1, h2, compact_cw c, h3⟩

/-- The logarithms of a crossing of a flow path with itself. -/
theorem self_allowed (hp : p.good) {a : OffRay} (hc : Continuous a.u)
    (hU : range a.pos ⊆ points U) (hu : ∀ t > 0, Fl hk hG F φ w p h a.u t)
    (hn : ∀ c, (points (cw c)).Nonempty → insideCompactly (cw c) U → ∃ H, Pln hk hG F φ w Φ S θ H ∧
      fieldCongr p.r (restrictField (cw c) h) (restrictField (cw c) H)) :
    ∀ z ∈ a.passage.selfCrossings, ∃ j : ℤ, j ≠ 0 ∧ a.u z.1 = deck j (a.u z.2) ∧
      |(j : ℝ)| * p.r < period p.q := by
  rintro ⟨s, t⟩ ⟨hcr, hst⟩
  have hst : s < t := hst
  have hs0 : 0 < s := by
    obtain ⟨-, ⟨⟨d, hd, hI, -⟩, -, -⟩, -⟩ := hcr
    exact hI ⟨by linarith, by linarith⟩
  have hT : 0 < t + 1 := by linarith
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hc
  obtain ⟨c, h1, -, h3⟩ := window_of U.isOpen (K := a.pos '' Icc 0 (t + 1))
    (isCompact_Icc.image hpc) ((isConnected_Icc hT.le).image _ hpc.continuousOn)
    ((image_subset_range _ _).trans hU)
  obtain ⟨H, hH, hf⟩ := hn c ⟨_, h1 ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩ h3
  obtain ⟨j, hj⟩ := Fl.plane hT (subset_closure.trans h3.2) hf hu fun q hq => h1 ⟨q, hq, rfl⟩
  obtain ⟨x, hx⟩ := exists_stretch hT (t := s) ⟨hs0, by linarith⟩
  obtain ⟨y, hy⟩ := exists_stretch hT (t := t) ⟨by linarith, by linarith⟩
  have h4 : XP (ex a.u) (ex a.u) s t := XP.of_cross hcr
  have g1 := germ_stretch hT a.u x
  have g2 := germ_stretch hT a.u y
  rw [hx] at g1
  rw [hy] at g2
  obtain ⟨i, i1, i2, i3⟩ := pln_self hp hH (hc.comp (stretch_cont _)) hj (h4.germ (Germ.symm g1) (Germ.symm g2))
  refine ⟨i, i1, ?_, i3⟩
  have i2' : a.u (stretch (t + 1) x) = deck i (a.u (stretch (t + 1) y)) := i2
  rwa [hx, hy] at i2'

theorem allowed_empty (hp : p.good) {a : OffRay} (ha : ∀ z ∈ a.passage.selfCrossings, ∃ j : ℤ,
    j ≠ 0 ∧ a.u z.1 = deck j (a.u z.2) ∧ |(j : ℝ)| * p.r < period p.q) (hA : 0 ≤ p.A) :
    a.passage.selfCrossings = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨j, h1, -, h3⟩ := ha z hz
  have h4 : (1 : ℝ) ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h1
  have h5 := r_pos hp
  have h6 : period p.q ≤ p.r := by
    unfold Seed.A at hA
    have h7 : p.σ ≤ p.r / fullTurn := by linarith
    have h8 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    rw [le_div_iff₀ h8] at h7
    have h9 : period p.q = p.σ * fullTurn := by
      unfold period fullTurn Seed.σ; ring
    rw [h9]; exact h7
  nlinarith

end IGBlueprint.Lib.N29_12Fin
