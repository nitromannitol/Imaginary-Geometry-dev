import IGBlueprint.Lib.N79_1Foe2Lim

/-!
# Node 79.1, `EdgeStep`: no singular term

`ed t`: the largest start which has met the driver up to the time `t`. `sing t = U x t - ∫ G`: the singular term. It increases, it is continuous, and its increments are at most
those of `ed` (`sing_ed`). The values of `ed` are starts which meet the driver while all larger ones do not (`Ex`). If these are a null set, `sing` is constant,
and `U x` solves the equation (`no_sing`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N79_1Fol

variable {w q : ℝ → ℝ} {T x y z α s t r : ℝ}

/-- The start `y` has not met the driver up to `t`. -/
def Free (w : ℝ → ℝ) (T α y t : ℝ) : Prop := ∀ r ∈ Icc 0 t, w r < U w T α y r

/-- The starts which meet the driver at a time at which all larger ones are free. -/
def Ex (w : ℝ → ℝ) (T α x z : ℝ) : Set ℝ := {y | y ∈ Ioo x z ∧ ∃ t ∈ Icc 0 T, ¬Free w T α y t ∧ ∀ y' ∈ Ioc y z, Free w T α y' t}

/-- The largest start which has met the driver. -/
def ed (w : ℝ → ℝ) (T α x z t : ℝ) : ℝ := sSup (insert x {y | y ∈ Icc x z ∧ ¬Free w T α y t})

/-- The singular term. -/
def sing (w : ℝ → ℝ) (T α x t : ℝ) : ℝ := U w T α x t - ∫ r in (0:ℝ)..t, G w T α x r

namespace Top

variable (h : Top w q z T α)

include h

theorem free_mono (hy : y ≤ z) (ht : t ∈ Icc 0 T) (hf : Free w T α y t) : ∃ η > 0, ∀ r ∈ Icc 0 t, w r + η ≤ U w T α y r := by
  refine (isCompact_Icc (a := (0:ℝ)) (b := t)).induction_on (p := fun S => ∃ η > 0, ∀ r ∈ S, r ∈ Icc 0 t → w r + η ≤ U w T α y r) ⟨1, one_pos, fun _ h => absurd h (notMem_empty _)⟩
    (fun S S' hS ⟨η, h1, h2⟩ => ⟨η, h1, fun r hr => h2 r (hS hr)⟩) (fun S S' ⟨η, h1, h2⟩ ⟨η', h1', h2'⟩ => ⟨min η η', lt_min h1 h1', fun r hr hr' => ?_⟩) (fun r hr => ?_)
    |>.imp fun η hη => ⟨hη.1, fun r hr => hη.2 r hr hr⟩
  · rcases hr with hr | hr
    · linarith [h2 r hr hr', min_le_left η η']
    · linarith [h2' r hr hr', min_le_right η η']
  · have h1 := hf r hr
    have h2 := h.U_lsc hy ⟨hr.1, hr.2.trans ht.2⟩ (g := fun u => w u + (U w T α y r - w r) / 2) (h.cw.add continuous_const) (by linarith)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h2, (U w T α y r - w r) / 2, by linarith, fun u hu hu' => (hu ⟨hu'.1, hu'.2.trans ht.2⟩).le⟩

/-- A free start: the limit is one of the clamped solutions. -/
theorem free_sol (hy : y ≤ z) (ht : t ∈ Icc 0 T) (hf : Free w T α y t) : ∃ n, ∀ r ∈ Icc 0 t, U w T α y r = Y w T α n y r ∧ e α n ≤ U w T α y r - w r := by
  obtain ⟨η, hη, h1⟩ := h.free_mono hy ht hf
  obtain ⟨n₀, hn₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).induction_on (p := fun S => ∃ n₀ : ℕ, ∀ r ∈ S, r ∈ Icc 0 t → w r + η / 2 ≤ Y w T α n₀ y r) ⟨0, fun _ h => absurd h (notMem_empty _)⟩
    (fun S S' hS ⟨n, h2⟩ => ⟨n, fun r hr => h2 r (hS hr)⟩) (fun S S' ⟨n, h2⟩ ⟨n', h2'⟩ => ⟨max n n', fun r hr hr' => by
      have hm := h.Y_mono hy (t := r) ⟨hr'.1, hr'.2.trans ht.2⟩
      rcases hr with hr | hr
      · exact (h2 r hr hr').trans (hm (le_max_left _ _))
      · exact (h2' r hr hr').trans (hm (le_max_right _ _))⟩) (fun r hr => by
      have h2 := h1 r hr
      obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show w r + η / 2 < U w T α y r by linarith)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt (h.cw.add continuous_const) (h.Y_sol n y).cont).mem_nhds hn), n, fun u hu _ => le_of_lt hu⟩)
  obtain ⟨n₁, hn₁⟩ := ((e_lim α).eventually (gt_mem_nhds (half_pos hη))).exists
  set n := max n₀ n₁
  have hsub : ∀ r ∈ Icc 0 t, r ∈ Icc 0 T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hb : ∀ r ∈ Icc 0 t, e α n ≤ Y w T α n y r - w r := fun r hr => by
    linarith [hn₀ r hr hr, h.Y_mono hy (hsub r hr) (le_max_left n₀ n₁), e_anti h.pos (le_max_right n₀ n₁)]
  have hbu : ∀ r ∈ Icc 0 t, ∀ m, Y w T α n y r - w r ≤ 2 * π - e α m := fun r hr m => by
    linarith [h.Y_le hy (hsub r hr) n, (h.band r (hsub r hr)).2, e_le h.pos m]
  have heq : ∀ m, n ≤ m → ∀ r ∈ Icc 0 t, Y w T α m y r = Y w T α n y r := fun m hm => by
    have s1 : Sol w (e α m) t y (Y w T α m y) := ⟨(h.Y_sol m y).cont, fun r hr => (h.Y_sol m y).eq r (hsub r hr)⟩
    have s2 : Sol w (e α m) t y (Y w T α n y) := ⟨(h.Y_sol n y).cont, fun r hr => by
      rw [(h.Y_sol n y).eq r (hsub r hr)]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hr.1] at hu
      have hu' : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hr.2⟩
      show fld w (e α n) u _ = fld w (e α m) u _
      rw [fld_eq ⟨hb u hu', hbu u hu' n⟩, fld_eq ⟨(e_anti h.pos hm).trans (hb u hu'), hbu u hu' m⟩]⟩
    exact fun r hr => le_antisymm (sol_le h.cw ht.1 (e_pos h.pos m) (h.elt m) s1 s2 le_rfl r hr) (sol_le h.cw ht.1 (e_pos h.pos m) (h.elt m) s2 s1 le_rfl r hr)
  have hU : ∀ r ∈ Icc 0 t, U w T α y r = Y w T α n y r := fun r hr =>
    tendsto_nhds_unique (h.lim hy (hsub r hr)) (tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop n] with m hm; exact (heq m hm r hr).symm))
  exact ⟨n, fun r hr => ⟨hU r hr, by rw [hU r hr]; exact hb r hr⟩⟩

/-- A free start solves the equation. -/
theorem free_incr (hy : y ≤ z) (ht : t ∈ Icc 0 T) (hf : Free w T α y t) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ t) :
    U w T α y r - U w T α y s = ∫ u in s..r, G w T α y u := by
  obtain ⟨n, hn⟩ := h.free_sol hy ht hf
  rw [(hn r ⟨hs.trans hsr, hr⟩).1, (hn s ⟨hs, hsr.trans hr⟩).1, (h.Y_sol n y).incr h.cw (e_pos h.pos n) (h.elt n) hs hsr (hr.trans ht.2)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hsr] at hu
  have hu' : u ∈ Icc 0 t := ⟨hs.trans hu.1, hu.2.trans hr⟩
  have hu2 : u ∈ Icc 0 T := ⟨hu'.1, hu'.2.trans ht.2⟩
  show fld w (e α n) u _ = Real.cot _
  rw [← (hn u hu').1, fld_eq ⟨(hn u hu').2, by linarith [h.U_le hy hu2, (h.band u hu2).2, e_le h.pos n]⟩]

theorem free_top (t : ℝ) (ht : t ≤ T) : Free w T α z t := fun r hr => by
  have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht⟩
  have h1 : q r ≤ Y w T α 0 z r := sol_le h.cw h.hT (e_pos h.pos 0) (h.elt 0) (h.sol (e_le h.pos 0)) (h.Y_sol 0 z) le_rfl r hr'
  linarith [h.Y_le_U le_rfl hr' 0, (h.band r hr').1, h.pos]

variable (hx : x < z) (h0 : w 0 ≤ x)

include hx

omit h in
theorem ed_bdd (t : ℝ) : BddAbove (insert x {y | y ∈ Icc x z ∧ ¬Free w T α y t}) :=
  ⟨z, by rintro y (rfl | hy); exacts [hx.le, hy.1.2]⟩

omit h in
theorem le_ed (t : ℝ) : x ≤ ed w T α x z t := le_csSup (ed_bdd hx t) (mem_insert _ _)

omit h in
theorem ed_le (t : ℝ) : ed w T α x z t ≤ z := csSup_le (insert_nonempty _ _) (by rintro y (rfl | hy); exacts [hx.le, hy.1.2])

omit h in
theorem free_of_ed (hy : ed w T α x z t < y) (hy' : y ≤ z) : Free w T α y t := by
  by_contra hn
  exact absurd (le_csSup (ed_bdd hx t) (mem_insert_of_mem _ ⟨⟨(le_ed hx t).trans hy.le, hy'⟩, hn⟩)) (not_le.2 hy)

theorem ed_dead (ht : t ∈ Icc 0 T) : ed w T α x z t = x ∨ ¬Free w T α (ed w T α x z t) t := by
  by_contra hn
  obtain ⟨h1, h2⟩ := not_or.1 hn
  obtain ⟨η, hη, h3⟩ := h.free_mono (ed_le hx t) ht (not_not.1 h2)
  have hlt : x < ed w T α x z t := lt_of_le_of_ne (le_ed hx t) (Ne.symm h1)
  obtain ⟨y, hy, hy'⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) (show max x (ed w T α x z t - η) < sSup (insert x {y | y ∈ Icc x z ∧ ¬Free w T α y t}) from
    max_lt hlt (sub_lt_self _ hη))
  rcases hy with rfl | hy
  · exact absurd hy' (not_lt.2 (le_max_left _ _))
  · refine hy.2 fun r hr => ?_
    have h4 := h.U_dist (le_csSup (ed_bdd hx t) (mem_insert_of_mem _ hy)) (ed_le hx t) (t := r) ⟨hr.1, hr.2.trans ht.2⟩
    have h5 := h3 r hr
    have h6 := (le_max_right _ _).trans_lt hy'
    change U w T α (ed w T α x z t) r - U w T α y r ≤ ed w T α x z t - y at h4
    linarith

theorem ed_lt (ht : t ∈ Icc 0 T) : ed w T α x z t < z := by
  refine lt_of_le_of_ne (ed_le hx t) fun he => ?_
  rcases h.ed_dead hx ht with h1 | h1
  · exact hx.ne (h1.symm.trans he)
  · rw [he] at h1; exact h1 (h.free_top t ht.2)

theorem ed_range (ht : t ∈ Icc 0 T) : ed w T α x z t ∈ insert x (Ex w T α x z) := by
  rcases h.ed_dead hx ht with h1 | h1
  · exact Or.inl h1
  · rcases (le_ed (w := w) (T := T) (α := α) hx t).eq_or_lt with h2 | h2
    · exact Or.inl h2.symm
    · exact Or.inr ⟨⟨h2, h.ed_lt hx ht⟩, t, ht, h1, fun y' hy' => free_of_ed hx hy'.1 hy'.2⟩

omit hx in
theorem sing_sub (hx : x ≤ z) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) :
    sing w T α x r - sing w T α x s = U w T α x r - U w T α x s - ∫ u in s..r, G w T α x u := by
  have i1 := (h.fatou hx le_rfl hs (hsr.trans hr)).2.1
  have i2 := (h.fatou hx hs hsr hr).2.1
  unfold sing
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]; ring

omit hx in
theorem sing_mono (hx : x ≤ z) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) : sing w T α x s ≤ sing w T α x r := by
  have h1 := h.sing_sub hx hs hsr hr
  have h2 := (h.fatou hx hs hsr hr).2.2
  linarith

include h0

/-- The increment of the singular term is at most the distance to a free start. -/
theorem sing_free (hy : y ∈ Ioc x z) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) (hf : Free w T α y r) :
    sing w T α x r - sing w T α x s ≤ U w T α y s - U w T α x s := by
  have hr' : r ∈ Icc 0 T := ⟨hs.trans hsr, hr⟩
  obtain ⟨hpos, i1, -⟩ := h.fatou hx.le hs hsr hr
  have i2 := (h.fatou hy.2 hs hsr hr).2.1
  have h1 := h.free_incr hy.2 hr' hf hs hsr le_rfl
  have h2 : ∫ u in s..r, G w T α y u ≤ ∫ u in s..r, G w T α x u := by
    refine intervalIntegral.integral_mono_ae_restrict hsr i2 i1 ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hpos, ae_restrict_mem measurableSet_Ioc] with u hu hu'
    have hu2 : u ∈ Icc 0 T := ⟨hs.trans hu'.1.le, hu'.2.trans hr⟩
    have h3 := h.U_mono hy.1.le hy.2 hu2
    have h4 := h.U_le hy.2 hu2
    have h5 := (h.band u hu2).2
    exact antitoneOn_cot_half' ⟨by linarith, by linarith [h.pos]⟩ ⟨by linarith, by linarith [h.pos]⟩ (by linarith)
  have h6 := h.U_mono hy.1.le hy.2 hr'
  rw [h.sing_sub hx.le hs hsr hr]
  linarith

/-- The distance to a start above the edge. -/
theorem dist_ed (hs : s ∈ Icc 0 T) (hy : ed w T α x z s ≤ y) (hy' : y ≤ z) : U w T α y s - U w T α x s ≤ y - ed w T α x z s := by
  have hxy : x ≤ y := (le_ed hx s).trans hy
  rcases h.ed_dead hx hs with h1 | h1
  · rw [h1]; exact h.U_dist hxy hy' hs
  · obtain ⟨r, hr, h2⟩ : ∃ r ∈ Icc 0 s, U w T α (ed w T α x z s) r ≤ w r := by
      unfold Free at h1; push Not at h1; exact h1
    have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hs.2⟩
    have h3 := h.U_ge hx.le h0 hr'
    have h4 := h.U_contr hxy hy' hr.1 hr.2 hs.2
    have h5 := h.U_dist hy hy' hr'
    linarith

/-- **The singular term grows at most as the edge.** -/
theorem sing_ed (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) : sing w T α x r - sing w T α x s ≤ ed w T α x z r - ed w T α x z s := by
  have hr' : r ∈ Icc 0 T := ⟨hs.trans hsr, hr⟩
  have hlt := h.ed_lt hx hr'
  have hmono : ed w T α x z s ≤ ed w T α x z r := by
    refine csSup_le_csSup (ed_bdd hx r) (insert_nonempty _ _) (insert_subset_insert fun y hy => ⟨hy.1, fun hf => hy.2 fun u hu => hf u ⟨hu.1, hu.2.trans hsr⟩⟩)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set y := min z (ed w T α x z r + η)
  have h1 : ed w T α x z r < y := lt_min hlt (lt_add_of_pos_right _ hη)
  have h2 := h.sing_free hx h0 (y := y) ⟨(le_ed hx r).trans_lt h1, min_le_left _ _⟩ hs hsr hr (free_of_ed hx h1 (min_le_left _ _))
  have h3 := h.dist_ed hx h0 (y := y) ⟨hs, hsr.trans hr⟩ (hmono.trans h1.le) (min_le_left _ _)
  linarith [min_le_right z (ed w T α x z r + η)]

theorem sing_cont : ContinuousOn (sing w T α x) (Icc 0 T) := by
  intro t ht
  refine Metric.continuousWithinAt_iff'.2 fun η hη => ?_
  have hlt := h.ed_lt hx ht
  -- to the right
  set y := min z (ed w T α x z t + η / 2)
  have h1 : ed w T α x z t < y := lt_min hlt (by linarith)
  have hyz : y ≤ z := min_le_left _ _
  have hf : Free w T α y t := free_of_ed hx h1 hyz
  have h2 := h.U_lsc hyz ht h.cw (hf t ⟨ht.1, le_rfl⟩)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  -- to the left
  have hi := (h.fatou hx.le le_rfl h.hT le_rfl).2.1
  have hI : ContinuousWithinAt (fun u => ∫ r in (0:ℝ)..u, G w T α x r) (Icc 0 T) t := by
    have h4 := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le h.hT] at h4
    exact h4 t ht
  have h5 := h.U_lsc hx.le ht (g := fun _ => U w T α x t - η / 2) continuous_const (by linarith)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ), Metric.continuousWithinAt_iff'.1 hI (η / 2) (half_pos hη), mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin]
    with r hr1 hr2 hr3 hr
  rcases le_total t r with htr | hrt
  · have h6 : Free w T α y r := fun u hu => by
      rcases le_total u t with hut | hut
      · exact hf u ⟨hu.1, hut⟩
      · refine h3 ?_ ⟨hu.1, hu.2.trans hr.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)] at hr1
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hu.2]
    have h7 := h.sing_free hx h0 ⟨(le_ed hx t).trans_lt h1, hyz⟩ ht.1 htr hr.2 h6
    have h8 := h.dist_ed hx h0 ht h1.le hyz
    have h9 := h.sing_mono hx.le ht.1 htr hr.2
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [min_le_right z (ed w T α x z t + η / 2)]
  · have h9 := h.sing_mono hx.le hr.1 hrt ht.2
    have h10 := hr3 hr
    rw [Real.dist_eq] at hr2
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]
    unfold sing
    linarith [(abs_lt.1 hr2).2]

/-- **If the exceptional starts are null, there is no singular term.** -/
theorem no_sing (hE : volume (Ex w T α x z) = 0) (ht : t ∈ Icc 0 T) : U w T α x t = x + ∫ r in (0:ℝ)..t, G w T α x r := by
  have h00 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, h.hT⟩
  have hz : sing w T α x 0 = x := by unfold sing; rw [h.U_zero hx.le]; simp
  suffices h1 : sing w T α x t = sing w T α x 0 by
    rw [hz] at h1; unfold sing at h1; linarith
  by_contra hne
  have hlt : sing w T α x 0 < sing w T α x t := lt_of_le_of_ne (h.sing_mono hx.le le_rfl ht.1 ht.2) (Ne.symm hne)
  have hd : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, |sing w T α x s - sing w T α x r| ≤ |ed w T α x z s - ed w T α x z r| := by
    have key : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, s ≤ r → |sing w T α x s - sing w T α x r| ≤ |ed w T α x z s - ed w T α x z r| := fun s hs r hr hsr => by
      have h2 := h.sing_mono hx.le hs.1 hsr hr.2
      have h3 := h.sing_ed hx h0 hs.1 hsr hr.2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2), abs_sub_comm]
      exact h3.trans (le_abs_self _)
    intro s hs r hr
    rcases le_total s r with hsr | hsr
    · exact key s hs r hr hsr
    · rw [abs_sub_comm, abs_sub_comm (ed w T α x z s)]; exact key r hr s hs hsr
  set R := ed w T α x z '' Icc 0 T with hR
  have hR0 : volume R = 0 := by
    refine measure_mono_null (t := insert x (Ex w T α x z)) ?_ (measure_union_null (measure_singleton x) hE)
    rintro _ ⟨s, hs, rfl⟩
    exact h.ed_range hx hs
  set M : ℝ → ℝ := fun y => sing w T α x (Function.invFunOn (ed w T α x z) (Icc 0 T) y) with hM
  have hinv : ∀ y ∈ R, Function.invFunOn (ed w T α x z) (Icc 0 T) y ∈ Icc 0 T ∧ ed w T α x z (Function.invFunOn (ed w T α x z) (Icc 0 T) y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hL : LipschitzOnWith 1 M R := LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
    have h2 := hd _ (hinv y hy).1 _ (hinv y' hy').1
    rw [(hinv y hy).2, (hinv y' hy').2] at h2
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact h2
  have h3 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hR0, mul_zero] at h3
  have h4 : Icc (sing w T α x 0) (sing w T α x t) ⊆ M '' R := by
    refine (intermediate_value_Icc ht.1 ((h.sing_cont hx h0).mono (Icc_subset_Icc_right ht.2))).trans ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hsR : ed w T α x z s ∈ R := ⟨s, hs', rfl⟩
    refine ⟨_, hsR, ?_⟩
    have h5 := hd _ (hinv _ hsR).1 s hs'
    rw [(hinv _ hsR).2, sub_self, abs_zero] at h5
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)
  have h5 := (measure_mono h4).trans h3
  rw [Real.volume_Icc] at h5
  exact absurd (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)) (not_lt.2 h5)

end Top

end IGBlueprint.Lib.N79_1Foe2
