import IGBlueprint.Lib.N72_3FinRooRay
import IGBlueprint.Lib.N72_3FinCfgSep
import IGBlueprint.Lib.N29_9FinSame
import IGBlueprint.Lib.N77_2FinCuts

/-!
# Node 72.3, `CfgStep`: the past and the walls

`Cg`: the data of a collision at the time `s` in the logarithmic plane; the later path `Y` is in the left half-plane `Hl`, one turn is a deck translation there too, and `E` is
the chart of the domain of the past. `x₀`, `y₀`: the tip on the walls. `NV`: the upper wall before `x₀` is new. `y₁`: the last new time of the lower wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below lineArc lt lineArc_mid pk pk_injective deck_add)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N77_2Fin (contact_order proper_deck deck_cancel)

/-- The left half-plane; the boundary point of `x` turns. -/
def Hl : Set ℂ := {z | z.re < 0}
def ax (x : ℝ) : ℂ := deck 0 ((fullTurn * x : ℝ) * Complex.I)

theorem ax_re (x : ℝ) : (ax x).re = 0 := by simp [ax, deck]
theorem ax_im (x : ℝ) : (ax x).im = fullTurn * x := by simp [ax, deck]
theorem deck_re (n : ℤ) (z : ℂ) : (deck n z).re = z.re := by simp [deck]
theorem deck_im (n : ℤ) (z : ℂ) : (deck n z).im = z.im + fullTurn * n := by simp [deck]
theorem deck_cont (n : ℤ) : Continuous (deck n) := by unfold deck; fun_prop
theorem deck_inj (n : ℤ) : Injective (deck n) := fun z w h => by simpa [deck] using h
theorem ft_pos : 0 < fullTurn := by unfold fullTurn; positivity
theorem ax_deck (n : ℤ) (x : ℝ) : deck n (ax x) = ax (x + n) := by
  apply Complex.ext
  · rw [deck_re, ax_re, ax_re]
  · rw [deck_im, ax_im, ax_im]; ring
theorem ax_inj : Injective ax := fun x y h => by
  have := congrArg Complex.im h
  rw [ax_im, ax_im] at this
  exact mul_left_cancel₀ ft_pos.ne' this
theorem ax_zero : ax 0 = 0 := by simp [ax, deck]
theorem ax_cont : Continuous ax := by unfold ax deck; fun_prop
theorem ax_of {z : ℂ} (h : z.re = 0) : ∃ x, z = ax x := ⟨z.im / fullTurn, Complex.ext (by rw [ax_re, h]) (by rw [ax_im]; field_simp [ft_pos.ne'])⟩
theorem dk (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := deck_add m n z

/-- **The data of a collision.** -/
structure Cg (e : Prop) (a b : Passage) (T : Set Lens) (d : InwardLift) (s : ℝ) (E : ℂ → ℂ) (Y : ℝ → ℂ) : Prop where
  sf : Sf e a b T d
  cL : Continuous d.L
  lo : Tendsto (Complex.re ∘ d.L) atBot atTop
  hi : Tendsto (Complex.re ∘ d.L) atTop atBot
  cE : ContinuousOn E {z | z.re ≤ 0}
  hol : DifferentiableOn ℂ E Hl
  inj : ∀ z ∈ Hl, ∀ w : ℂ, w.re ≤ 0 → E z = E w → z = w
  per : ∀ (z : ℂ) (n : ℤ), E (deck n z) = deck n (E z)
  cY : Continuous Y
  Ys : Y s = 0
  Yre : ∀ t, (Y t).re ≤ 0
  tim : ∀ t ≥ s, E (Y t) = d.L t
  out : ∀ z ∈ Hl, ∀ (j : ℤ), ∀ t ≤ s, E z ≠ deck j (d.L t)
  max : ∀ G : Set ℂ, IsPreconnected G → (∀ z ∈ G, ∀ (j : ℤ), ∀ t ≤ s, z ≠ deck j (d.L t)) → (G ∩ E '' Hl).Nonempty → G ⊆ E '' Hl
  acc : ∀ (φ : ℂ → ℂ) (ε : ℝ) (u : ℂ), 0 < ε → ContinuousOn φ (H ∩ ball 0 ε) → MapsTo φ (H ∩ ball 0 ε) (E '' Hl) → Tendsto φ (𝓝[H] 0) (𝓝 u) →
    ∃ v : ℂ, v.re ≤ 0 ∧ E v = u ∧ ∃ g : ℂ → ℂ, (∀ z ∈ H ∩ ball 0 ε, g z ∈ Hl ∧ E (g z) = φ z) ∧ Tendsto g (𝓝[H] 0) (𝓝 v)
  top : Tendsto (fun t => (Y t).re) atTop atBot
  high : ∀ M, ∃ R, ∀ z : ℂ, z.re ≤ 0 → (E z).re < R → z.re < M
  rim : ∀ (x : ℝ) (j : ℤ), x ∈ Icc ((j:ℝ) - 1) j → ∃ t ≤ s, E (ax x) = deck j (d.L t)
  ret : ∀ t > s, ∀ n : ℤ, Y t ≠ ax n
  neg : ∀ ε > 0, ∃ t ∈ Ioo s (s + ε), ∃ x < 0, Y t = ax x
  pos : ∀ ε > 0, ¬ {x : ℝ | 0 < x ∧ ∃ t ∈ Ioo s (s + ε), Y t = ax x}.Countable

/-- The point is on the past. -/
def Old (d : InwardLift) (s : ℝ) (z : ℂ) : Prop := ∃ t ≤ s, d.L t = z

/-- The sheets `J` of the past. -/
def Pj (d : InwardLift) (s : ℝ) (J : Set ℤ) : Set ℂ := {z | ∃ j ∈ J, ∃ t ≤ s, z = deck j (d.L t)}

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ}

namespace Cg

variable (h : Cg e a b T d s E Y)
include h

theorem closed_im {S : Set ℝ} (hS : IsClosed S) : IsClosed (d.L '' S) := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨h.cL, ?_⟩).isClosedMap S hS
  have h1 : Tendsto (fun s => ‖d.L s‖) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.sup ?_ ?_
    · exact tendsto_atTop_mono (fun s => (le_abs_self _).trans (Complex.abs_re_le_norm _)) h.lo
    · exact tendsto_atTop_mono (fun s => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) (tendsto_neg_atBot_atTop.comp h.hi)
  rw [← Metric.cobounded_eq_cocompact (α := ℂ)]; exact tendsto_norm_atTop_iff_cobounded.1 h1

/-- The times at which the path is in a vertical strip are bounded. -/
theorem strip_bdd (A B : ℝ) : ∃ M, ∀ t, (d.L t).re ∈ Icc A B → |t| ≤ M ∧ |(d.L t).im| ≤ M := by
  obtain ⟨t₁, h1⟩ := (h.lo.eventually (eventually_gt_atTop B)).exists_forall_of_atBot
  obtain ⟨t₂, h2⟩ := (h.hi.eventually (eventually_lt_atBot A)).exists_forall_of_atTop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_bound_of_continuousOn (Complex.continuous_im.comp h.cL).continuousOn
  refine ⟨Max.max C (Max.max |t₁| |t₂|), fun t ht => ?_⟩
  have h3 : t ∈ Icc t₁ t₂ := ⟨(not_le.1 fun h4 => absurd (h1 t h4) (not_lt.2 ht.2)).le, (not_le.1 fun h4 => absurd (h2 t h4) (not_lt.2 ht.1)).le⟩
  exact ⟨(abs_le_max_abs_abs h3.1 h3.2).trans (le_max_right _ _), (hC t h3).trans (le_max_left _ _)⟩

/-- **The sheets of the past are closed.** -/
theorem closed_P (J : Set ℤ) : IsClosed (Pj d s J) := by
  have e1 : Pj d s J = ⋃ j : J, deck j '' (d.L '' Iic s) := by
    ext z
    simp only [Pj, mem_iUnion, mem_image, mem_setOf_eq, mem_Iic]
    constructor
    · rintro ⟨j, hj, t, ht, rfl⟩; exact ⟨⟨j, hj⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, _, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨j, hj, t, ht, rfl⟩
  rw [e1]
  refine LocallyFinite.isClosed_iUnion (fun z => ?_) fun j => ?_
  · obtain ⟨M, hM⟩ := h.strip_bdd (z.re - 1) (z.re + 1)
    refine ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((M + |z.im| + 1) / fullTurn)
    have hf : Finite {j : ℤ | |j| ≤ N} := (Set.finite_Icc (-(N:ℤ)) N).subset fun j hj => abs_le.1 hj
    refine Set.Finite.preimage (Subtype.val_injective.injOn) (s := {j : ℤ | |j| ≤ N}) hf |>.subset ?_
    rintro ⟨j, hj⟩ ⟨_, ⟨_, ⟨t, -, rfl⟩, rfl⟩, h2⟩
    rw [mem_ball, dist_eq_norm] at h2
    have h3 := (Complex.abs_re_le_norm _).trans_lt h2
    have h4 := (Complex.abs_im_le_norm _).trans_lt h2
    rw [Complex.sub_re, deck_re, abs_lt] at h3
    rw [Complex.sub_im, deck_im] at h4
    have h5 := (hM t ⟨by linarith [h3.1], by linarith [h3.2]⟩).2
    show |j| ≤ (N : ℤ)
    have h6 : (|j| : ℝ) ≤ N := by
      have h7 : fullTurn * |(j : ℝ)| ≤ M + |z.im| + 1 := by
        conv_lhs => rw [← abs_of_pos ft_pos, ← abs_mul]
        have : fullTurn * j = ((d.L t).im + fullTurn * j - z.im) - (d.L t).im + z.im := by ring
        rw [this]
        calc _ ≤ |((d.L t).im + fullTurn * j - z.im) - (d.L t).im| + |z.im| := abs_add_le _ _
          _ ≤ (|(d.L t).im + fullTurn * j - z.im| + |(d.L t).im|) + |z.im| := by gcongr; exact abs_sub _ _
          _ ≤ _ := by linarith
      have h8 : |(j : ℝ)| ≤ (M + |z.im| + 1) / fullTurn := by rw [le_div_iff₀ ft_pos]; linarith
      exact h8.trans hN.le
    exact_mod_cast h6
  · have : IsClosedMap (deck j) := (Homeomorph.addRight (fullTurn * (j : ℤ) * Complex.I : ℂ)).isClosedMap
    exact this _ (h.closed_im isClosed_Iic)

/-! ### The band -/

theorem bd (t : ℝ) : d.L t ∈ Bd a b := h.sf.band t
theorem bdT (t : ℝ) (j : ℤ) : deck (-j) (deck j (d.L t)) ∈ Bd a b := by rw [deck_cancel]; exact h.bd t

theorem sheets {u : ℂ} {j : ℤ} (hj : 1 ≤ j) (h0 : u ∈ Bd a b) (h1 : deck j u ∈ Bd a b) : (∀ i, 0 ≤ i → i < j → deck i u ∈ range a.pos) ∧
    ∀ i, 0 < i → i ≤ j → deck i u ∈ range b.pos := by
  have h2 : ∀ i, 0 ≤ i → i ≤ j → deck i u ∈ Bd a b := fun i a1 a2 => between h.sf.str (i := 0) (by rw [dz]; exact h0) h1 a1 a2
  have h3 : ∀ i, 0 ≤ i → i < j → deck i u ∈ range a.pos ∧ deck (i + 1) u ∈ range b.pos := fun i a1 a2 => by
    have := two_near h.sf.str (h2 i a1 a2.le) (by rw [dk, add_comm]; exact h2 (i + 1) (by omega) (by omega))
    rwa [dk, add_comm 1 i] at this
  refine ⟨fun i a1 a2 => (h3 i a1 a2).1, fun i a1 a2 => ?_⟩
  have := (h3 (i - 1) (by omega) (by omega)).2
  rwa [sub_add_cancel] at this

theorem below1 : Below a.pos b.pos := h.sf.str.h1
theorem below2 : Below b.pos (deck 1 ∘ a.pos) := h.sf.str.h2
theorem la : ProperLine a.pos := h.sf.str.la
theorem lb : ProperLine b.pos := h.sf.str.lc
theorem la1 : ProperLine (deck 1 ∘ a.pos) := proper_deck h.la 1

/-- The order of the contacts with the next sheet. -/
theorem ord1 {x x' y y' : ℝ} (e1 : b.pos x = deck 1 (a.pos y)) (e2 : b.pos x' = deck 1 (a.pos y')) (hx : x < x') : y < y' :=
  contact_order h.lb h.la1 h.below2 e1 e2 hx

/-! ### The tip -/

/-- **The tip is on the upper wall and one sheet above the lower wall.** -/
theorem tip : ∃ x₀ y₀, d.L s = b.pos x₀ ∧ b.pos x₀ = deck 1 (a.pos y₀) ∧ Old d s (a.pos y₀) := by
  obtain ⟨t, ht, e1⟩ := h.rim 0 1 (by norm_num)
  have h2 : d.L s = deck 1 (d.L t) := by rw [← e1, ax_zero, ← h.Ys, h.tim s le_rfl]
  obtain ⟨⟨y, hy⟩, x, hx⟩ := two_near h.sf.str (h.bd t) (h2 ▸ h.bd s)
  exact ⟨x, y, h2.trans hx.symm, by rw [hx, hy], t, ht, hy.symm⟩

variable {x₀ y₀ : ℝ} (hx₀ : d.L s = b.pos x₀) (hy₀ : b.pos x₀ = deck 1 (a.pos y₀))
include hx₀

theorem pk_ne {t : ℝ} {u : ℂ} (hu : d.L t ≠ u) : pk (d.L t) ≠ pk u := fun e => hu (pk_injective e)

/-- **The tip is not a contact of the two walls.** -/
theorem tip_free : d.L s ∉ range a.pos := by
  rintro ⟨y, hy⟩
  obtain ⟨σ, hσ, rfl⟩ := N29_5Fin.exists_lt y
  obtain ⟨τ, hτ, rfl⟩ := N29_5Fin.exists_lt x₀
  have hσI := Ioo_subset_Icc_self hσ
  have hτI := Ioo_subset_Icc_self hτ
  have e1 : lineArc a.pos σ = pk (d.L s) := by rw [lineArc_mid hσ, hy]
  have e2 : lineArc a.pos σ = lineArc b.pos τ := by rw [e1, lineArc_mid hτ, hx₀]
  have hcon : ∀ t, d.L t = d.L s → t = s := fun t ht => h.sf.con (d.L s) ⟨⟨_, hy⟩, _, hx₀.symm⟩ 0 t s (by rw [dz, ht]) (by rw [dz])
  have hB : ∀ (c : Bool) (x : ℝ), (c = true → x < lt τ) → (c = false → lt τ < x) → pk (b.pos x) ∈ Sd a b c σ τ := fun c x h1 h2 => by
    obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt x
    refine Or.inr (Or.inr ⟨r, ?_, lineArc_mid hr⟩)
    cases c
    · exact ⟨((N29_5Fin.lt_strictMono.lt_iff_lt hτ hr).1 (h2 rfl)).le, hr.2.le⟩
    · exact ⟨hr.1.le, ((N29_5Fin.lt_strictMono.lt_iff_lt hr hτ).1 (h1 rfl)).le⟩
  have hR : ∀ t ∈ Iio s, pk (d.L t) ∈ Sd a b false σ τ := by
    refine path_sep h.sf.str hσI hτI e2 isPreconnected_Iio h.cL.continuousOn (fun t _ => h.bd t) (fun t ht => ?_) false ?_
    · rw [e1]; exact h.pk_ne hx₀ fun e => ht.ne (hcon t e)
    · obtain ⟨t, ht, e⟩ := h.sf.bkc (lt τ) (lt τ + 1) (by linarith) s hx₀
      exact ⟨t, ht, by rw [e]; exact hB false _ (by simp) fun _ => by linarith⟩
  have hL : ∀ t ∈ Ioi s, pk (d.L t) ∈ Sd a b true σ τ := by
    refine path_sep h.sf.str hσI hτI e2 isPreconnected_Ioi h.cL.continuousOn (fun t _ => h.bd t) (fun t ht => ?_) true ?_
    · rw [e1]; exact h.pk_ne hx₀ fun e => (ne_of_gt ht) (hcon t e)
    · obtain ⟨t, e⟩ := h.sf.wall (b.pos (lt τ - 1)) (Or.inr ⟨_, rfl⟩)
      have h1 := hB true (lt τ - 1) (fun _ => by linarith) (by simp)
      have h2 : b.pos (lt τ - 1) ≠ b.pos (lt τ) := fun e => by have := h.lb.inj e; linarith
      refine ⟨t, ?_, by rw [e]; exact h1⟩
      rcases lt_trichotomy t s with h3 | h3 | h3
      · have h4 := sd_inter h.sf.str hσI hτI e2 h1 (e ▸ hR t h3)
        rw [e1, hx₀] at h4
        exact absurd (pk_injective h4) h2
      · exact absurd (by rw [← e, h3, hx₀]) h2
      · exact h3
  have h1 : ∀ᶠ t in 𝓝 s, -fullTurn < (Y t).im := by
    have : Tendsto (fun t => (Y t).im) (𝓝 s) (𝓝 (Y s).im) := (Complex.continuous_im.comp h.cY).tendsto s
    rw [h.Ys] at this
    exact this.eventually (lt_mem_nhds (by have := ft_pos; simpa using this))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨t, ht, x, hx, e3⟩ := h.neg ε hε
  have h3 := h2 (show dist t s < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  rw [e3, ax_im] at h3
  obtain ⟨t', ht', e4⟩ := h.rim x 0 ⟨by push_cast; nlinarith [ft_pos], by exact_mod_cast hx.le⟩
  rw [dz, ← e3, h.tim t ht.1.le] at e4
  rcases ht'.eq_or_lt with h5 | h5
  · exact ht.1.ne' (hcon t (h5 ▸ e4))
  · have h6 := sd_inter h.sf.str hσI hτI e2 (hL t ht.1) (e4 ▸ hR t' h5)
    rw [e1] at h6
    exact ht.1.ne' (hcon t (pk_injective h6))

end Cg

end IGBlueprint.Lib.N72_3Fin.Cfg
