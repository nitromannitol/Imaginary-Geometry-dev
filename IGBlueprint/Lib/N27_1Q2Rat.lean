import IGBlueprint.Lib.N27_1Q2Map

/-!
# Node 27.1, piece Q2: limits, isolated points and disjoint pasts at rational times

Each condition on a continuous path which enters a trial is read at rational times: eventual and frequent
conditions beside a time (`left_ev`, `left_fr`, `right_ev`), isolated points (`iso_rat`), disjoint pasts
(`disj_rat`), a past inside an open set (`past_rat`), a straight arc (`straight_rat`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q2

open IGBlueprint IGBlueprint.Lib

/-- the scale `1/(n+1)` -/
def sc (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem sc_pos (n : ℕ) : 0 < sc n := by unfold sc; positivity

theorem exists_sc {ε : ℝ} (hε : 0 < ε) : ∃ n, sc n < ε := exists_nat_one_div_lt hε

section Values

variable {E : Type} [TopologicalSpace E] {f : ℝ → E} {W : Set ℝ} {C : Set E} {t : ℝ}

/-- A closed condition at the rational times of an open set passes to its closure. -/
theorem rat_mem (hW : IsOpen W) (hC : IsClosed C) (h : ∀ r : ℚ, (r : ℝ) ∈ W → f r ∈ C) (ht : t ∈ closure W)
    (hf : ContinuousWithinAt f W t) : f t ∈ C := by
  have h1 : W ⊆ closure (W ∩ range ((↑) : ℚ → ℝ)) :=
    Dense.open_subset_closure_inter Rat.denseRange_cast hW
  have h2 : t ∈ closure (W ∩ range ((↑) : ℚ → ℝ)) := closure_minimal h1 isClosed_closure ht
  refine closure_minimal ?_ hC ((hf.mono inter_subset_left).mem_closure_image h2)
  rintro _ ⟨_, ⟨h3, ⟨r, rfl⟩⟩, rfl⟩
  exact h r h3

theorem rat_open (hW : IsOpen W) (hf : ContinuousOn f W) (hC : IsOpen C) (ht : t ∈ W) (h : f t ∈ C) :
    ∃ r : ℚ, (r : ℝ) ∈ W ∧ f r ∈ C :=
  Rat.denseRange_cast.exists_mem_open (hf.isOpen_inter_preimage hW hC) ⟨t, ht, h⟩

theorem left_iff {q : ℝ → Prop} : (∀ᶠ u in 𝓝[<] t, q u) ↔ ∃ n, ∀ u, t - sc n < u → u < t → q u := by
  constructor
  · intro h
    obtain ⟨l, hl, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h
    obtain ⟨n, hn⟩ := exists_sc (sub_pos.2 (show l < t from hl))
    exact ⟨n, fun u h2 h3 => h1 ⟨by linarith, h3⟩⟩
  · rintro ⟨n, h⟩
    exact mem_of_superset (Ioo_mem_nhdsLT (show t - sc n < t by linarith [sc_pos n])) fun u hu => h u hu.1 hu.2

theorem right_iff {q : ℝ → Prop} : (∀ᶠ u in 𝓝[>] t, q u) ↔ ∃ n, ∀ u, t < u → u < t + sc n → q u := by
  constructor
  · intro h
    obtain ⟨l, hl, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
    obtain ⟨n, hn⟩ := exists_sc (sub_pos.2 (show t < l from hl))
    exact ⟨n, fun u h2 h3 => h1 ⟨h2, by linarith⟩⟩
  · rintro ⟨n, h⟩
    exact mem_of_superset (Ioo_mem_nhdsGT (show t < t + sc n by linarith [sc_pos n])) fun u hu => h u hu.1 hu.2

theorem left_ev (hf : ∃ c < t, ContinuousOn f (Ioo c t)) (hC : IsClosed C) :
    (∀ᶠ u in 𝓝[<] t, f u ∈ C) ↔ ∃ n, ∀ r : ℚ, t - sc n < r → (r : ℝ) < t → f r ∈ C := by
  rw [left_iff]
  constructor
  · rintro ⟨n, h⟩; exact ⟨n, fun r => h r⟩
  · rintro ⟨n, h⟩
    obtain ⟨c, hc, hf⟩ := hf
    obtain ⟨m, hm⟩ := exists_sc (lt_min (sc_pos n) (sub_pos.2 hc))
    have h1 := hm.trans_le (min_le_left _ _)
    have h2 := hm.trans_le (min_le_right _ _)
    have h3 : Ioo (t - sc m) t ⊆ Ioo c t := Ioo_subset_Ioo_left (by linarith)
    exact ⟨m, fun u hu hu' => rat_mem isOpen_Ioo hC (fun r hr => h r (by linarith [hr.1]) hr.2)
      (subset_closure ⟨hu, hu'⟩) ((hf.mono h3) u ⟨hu, hu'⟩)⟩

theorem right_ev (hf : ∃ c > t, ContinuousOn f (Ioo t c)) (hC : IsClosed C) :
    (∀ᶠ u in 𝓝[>] t, f u ∈ C) ↔ ∃ n, ∀ r : ℚ, t < r → (r : ℝ) < t + sc n → f r ∈ C := by
  rw [right_iff]
  constructor
  · rintro ⟨n, h⟩; exact ⟨n, fun r => h r⟩
  · rintro ⟨n, h⟩
    obtain ⟨c, hc, hf⟩ := hf
    obtain ⟨m, hm⟩ := exists_sc (lt_min (sc_pos n) (sub_pos.2 hc))
    have h1 := hm.trans_le (min_le_left _ _)
    have h2 := hm.trans_le (min_le_right _ _)
    have h3 : Ioo t (t + sc m) ⊆ Ioo t c := Ioo_subset_Ioo_right (by linarith)
    exact ⟨m, fun u hu hu' => rat_mem isOpen_Ioo hC (fun r hr => h r hr.1 (by linarith [hr.2]))
      (subset_closure ⟨hu, hu'⟩) ((hf.mono h3) u ⟨hu, hu'⟩)⟩

theorem left_fr (hf : ∃ c < t, ContinuousOn f (Ioo c t)) (hC : IsOpen C) :
    (∃ᶠ u in 𝓝[<] t, f u ∈ C) ↔ ∀ n, ∃ r : ℚ, t - sc n < r ∧ (r : ℝ) < t ∧ f r ∈ C := by
  have h1 := left_ev hf hC.isClosed_compl
  have h2 : (∃ᶠ u in 𝓝[<] t, f u ∈ C) ↔ ¬ ∀ᶠ u in 𝓝[<] t, f u ∈ Cᶜ := Iff.rfl
  rw [h2, h1]
  simp only [mem_compl_iff]
  push Not
  exact Iff.rfl

end Values

section Paths

variable {α β : ℝ → ℂ} {q s t : ℝ}

theorem iso_rat {T : ℝ} (hc : ContinuousOn α (Iic T)) :
    (∀ N ∈ 𝓝 s, α s ∉ closure (α '' (Iic T \ N))) ↔
      ∀ n, ∃ m, ∀ r : ℚ, (r : ℝ) < T → sc n < |(r : ℝ) - s| → sc m ≤ ‖α r - α s‖ := by
  constructor
  · intro h n
    have h1 := h (closedBall s (sc n)) (closedBall_mem_nhds _ (sc_pos n))
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ h1
    obtain ⟨m, hm⟩ := exists_sc hε
    refine ⟨m, fun r hr hr' => ?_⟩
    by_contra h3
    have h5 : α r ∈ ball (α s) ε := by
      rw [mem_ball, dist_eq_norm]; exact (not_le.1 h3).trans hm
    refine h2 h5 (subset_closure ⟨r, ⟨hr.le, fun h4 => ?_⟩, rfl⟩)
    rw [mem_closedBall, Real.dist_eq] at h4; linarith
  · intro h N hN hcl
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨n, hn⟩ := exists_sc hε
    obtain ⟨m, hm⟩ := h n
    have hK : IsClosed {w : ℂ | sc m ≤ ‖w - α s‖} :=
      isClosed_le continuous_const (by fun_prop)
    have h2 : α '' (Iic T \ N) ⊆ {w : ℂ | sc m ≤ ‖w - α s‖} := by
      rintro _ ⟨u, ⟨hu, huN⟩, rfl⟩
      have h3 : sc n < |u - s| := by
        by_contra h4
        refine huN (h1 ?_)
        rw [mem_ball, Real.dist_eq]; exact (not_lt.1 h4).trans_lt hn
      set W : Set ℝ := Iio T ∩ {r | sc n < |r - s|} with hW
      have hWo : IsOpen W := isOpen_Iio.inter (isOpen_lt continuous_const (by fun_prop))
      have hWc : u ∈ closure W := by
        have h5 : u ∈ closure (Iio T) := by rw [closure_Iio]; exact hu
        exact mem_closure_iff.2 fun O hO huO => by
          obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h5 (O ∩ {r | sc n < |r - s|})
            (hO.inter (isOpen_lt continuous_const (by fun_prop))) ⟨huO, h3⟩
          exact ⟨y, hy.1, hy', hy.2⟩
      exact rat_mem hWo hK (fun r hr => hm r hr.1 hr.2) hWc
        ((hc u hu).mono fun r hr => (show r < T from hr.1).le)
    have h3 := closure_minimal h2 hK hcl
    have h4 : sc m ≤ ‖α s - α s‖ := h3
    rw [sub_self, norm_zero] at h4
    linarith [sc_pos m]

theorem disj_rat (hα : ContinuousOn α (Iic q)) (hβ : ContinuousOn β (Iic t)) :
    Disjoint (β '' Iio t) (α '' Iic q) ↔ ∀ n : ℕ, ∃ m, ∀ r r' : ℚ, t - n < r → (r : ℝ) < t - sc n →
      q - n < r' → (r' : ℝ) < q → sc m ≤ ‖β r - α r'‖ := by
  constructor
  · intro h n
    have hK : IsCompact (Icc (t - n) (t - sc n) ×ˢ Icc (q - n) q) := isCompact_Icc.prod isCompact_Icc
    have h1 : Icc (t - n) (t - sc n) ⊆ Iio t := fun u hu => by
      show u < t
      linarith [hu.2, sc_pos n]
    have hc : ContinuousOn (fun y : ℝ × ℝ => ‖β y.1 - α y.2‖) (Icc (t - n) (t - sc n) ×ˢ Icc (q - n) q) :=
      ((hβ.comp continuousOn_fst fun y hy => (show y.1 < t from h1 hy.1).le).sub
        (hα.comp continuousOn_snd fun y hy => hy.2.2)).norm
    obtain ⟨c, hc0, h2⟩ := hK.exists_forall_le' hc (a := 0) fun y hy => norm_pos_iff.2 (sub_ne_zero.2 fun h3 =>
      disjoint_left.1 h ⟨y.1, h1 hy.1, rfl⟩ ⟨y.2, hy.2.2, h3.symm⟩)
    obtain ⟨m, hm⟩ := exists_sc hc0
    exact ⟨m, fun r r' h3 h4 h5 h6 => hm.le.trans (h2 (r, r') ⟨⟨h3.le, h4.le⟩, h5.le, h6.le⟩)⟩
  · intro h
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h1⟩
    have hu : u < t := hu
    have hv : v ≤ q := hv
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t - n < u ∧ u < t - sc n ∧ q - n < v := by
      obtain ⟨a, ha⟩ := exists_nat_gt (t - u)
      obtain ⟨b, hb⟩ := exists_nat_gt (q - v)
      obtain ⟨c, hc⟩ := exists_sc (sub_pos.2 hu)
      refine ⟨max a (max b c), ?_, ?_, ?_⟩
      · have : (a : ℝ) ≤ max a (max b c) := by exact_mod_cast le_max_left _ _
        push_cast at this ⊢; linarith
      · have h2 : (c : ℝ) ≤ (max a (max b c) : ℕ) := by
          exact_mod_cast (le_max_right b c).trans (le_max_right _ _)
        have h3 : sc (max a (max b c)) ≤ sc c := by
          unfold sc; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · have : (b : ℝ) ≤ (max a (max b c) : ℕ) := by
          exact_mod_cast (le_max_left b c).trans (le_max_right _ _)
        linarith
    obtain ⟨m, hm⟩ := h n
    have h2 : ∀ r : ℚ, t - n < r → (r : ℝ) < t - sc n → sc m ≤ ‖β r - α v‖ := fun r h3 h4 =>
      rat_mem (f := α) (C := {w | sc m ≤ ‖β r - w‖}) (W := Ioo (q - n) q) isOpen_Ioo
        (isClosed_le continuous_const (by fun_prop)) (fun r' h5 => hm r r' h3 h4 h5.1 h5.2)
        (by rw [closure_Ioo (by linarith)]; exact ⟨hn.2.2.le, hv⟩) ((hα v hv).mono fun y hy => hy.2.le)
    have h3 : sc m ≤ ‖β u - α v‖ :=
      rat_mem (f := β) (C := {w | sc m ≤ ‖w - α v‖}) (W := Ioo (t - n) (t - sc n)) isOpen_Ioo
        (isClosed_le continuous_const (by fun_prop)) (fun r h5 => h2 r h5.1 h5.2)
        (subset_closure ⟨hn.1, hn.2.1⟩) ((hβ u hu.le).mono fun y hy =>
          (show y ≤ t by linarith [hy.2, sc_pos n]))
    rw [h1, sub_self, norm_zero] at h3
    linarith [sc_pos m]

/-- the points at distance at least `sc m` from the complement of `O` -/
def core (O : Set ℂ) (m : ℕ) : Set ℂ := {w | ∀ v : ↥Oᶜ, sc m ≤ ‖w - v‖}

theorem isClosed_core (O : Set ℂ) (m : ℕ) : IsClosed (core O m) :=
  isClosed_all fun _ => isClosed_le continuous_const (by fun_prop)

theorem core_sub (O : Set ℂ) (m : ℕ) : core O m ⊆ O := fun w hw => by
  by_contra h
  have := hw ⟨w, h⟩
  rw [sub_self, norm_zero] at this
  linarith [sc_pos m]

theorem past_rat {z : ℂ} {O : Set ℂ} (hO : IsOpen O) (hb : Tendsto β atBot (𝓝 z)) (hβ : ContinuousOn β (Iic t)) :
    closure (β '' Iic t) ⊆ O ↔ ∃ m, ∀ r : ℚ, (r : ℝ) < t → β r ∈ core O m := by
  constructor
  · intro h
    have hbd : Bornology.IsBounded (β '' Iic t) := by
      obtain ⟨c, hc⟩ := eventually_atBot.1 (hb.eventually (ball_mem_nhds z one_pos))
      refine ((isBounded_ball (x := z) (r := 1)).union
        (isCompact_Icc.image_of_continuousOn (hβ.mono (Icc_subset_Iic_self (a := c)))).isBounded).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total u c with h1 | h1
      · exact Or.inl (hc u h1)
      · exact Or.inr ⟨u, ⟨h1, hu⟩, rfl⟩
    obtain ⟨δ, hδ, h1⟩ := hbd.isCompact_closure.exists_thickening_subset_open hO h
    obtain ⟨m, hm⟩ := exists_sc hδ
    refine ⟨m, fun r hr v => ?_⟩
    by_contra h2
    refine v.2 (h1 (mem_thickening_iff.2 ⟨β r, subset_closure ⟨r, hr.le, rfl⟩, ?_⟩))
    rw [dist_comm, dist_eq_norm]
    exact (not_le.1 h2).trans hm
  · rintro ⟨m, h⟩
    refine (closure_minimal ?_ (isClosed_core O m)).trans (core_sub O m)
    rintro _ ⟨u, hu, rfl⟩
    exact rat_mem isOpen_Iio (isClosed_core O m) (fun r hr => h r hr)
      (by rw [closure_Iio]; exact hu) ((hβ u hu).mono Iio_subset_Iic_self)

/-- The arc is real and increasing near `s`. -/
theorem straight_rat {g : ℝ → ℂ} (hg : ∃ δ > 0, ContinuousOn g (Ioo (s - δ) (s + δ))) :
    (∃ N ∈ 𝓝 s, StrictMonoOn (fun u => (g u).re) N ∧ ∀ u ∈ N, (g u).im = 0) ↔
      ∃ n, (∀ r : ℚ, s - sc n < r → (r : ℝ) < s + sc n → (g r).im = 0) ∧
        ∀ r r' : ℚ, s - sc n < r → r < r' → (r' : ℝ) < s + sc n → (g r).re < (g r').re := by
  constructor
  · rintro ⟨N, hN, h1, h2⟩
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨n, hn⟩ := exists_sc hε
    have h4 : ∀ u, s - sc n < u → u < s + sc n → u ∈ N := fun u h5 h6 => h3 (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    refine ⟨n, fun r h5 h6 => h2 _ (h4 _ h5 h6), fun r r' h5 h6 h7 => ?_⟩
    have h8 : (r : ℝ) < r' := by exact_mod_cast h6
    exact h1 (h4 _ h5 (h8.trans h7)) (h4 _ (h5.trans h8) h7) h8
  · rintro ⟨n, h1, h2⟩
    obtain ⟨δ, hδ, hg⟩ := hg
    obtain ⟨m, hm⟩ := exists_sc (lt_min (sc_pos n) hδ)
    have k1 := hm.trans_le (min_le_left _ _)
    have k2 := hm.trans_le (min_le_right _ _)
    set W := Ioo (s - sc m) (s + sc m) with hW
    have hgW : ContinuousOn g W := hg.mono (Ioo_subset_Ioo (by linarith) (by linarith))
    have hre : ContinuousOn (fun u => (g u).re) W := Complex.continuous_re.comp_continuousOn hgW
    refine ⟨W, Ioo_mem_nhds (by linarith [sc_pos m]) (by linarith [sc_pos m]), fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn huv
      obtain ⟨r', hr1', hr2'⟩ := exists_rat_btwn hr2
      have hrr : r < r' := by exact_mod_cast hr1'
      have a1 : (g u).re ≤ (g r).re := by
        refine rat_mem (f := fun u => (g u).re) (C := Iic (g r).re) (W := Ioo (s - sc m) r) isOpen_Ioo isClosed_Iic
          (fun p hp => ?_) (subset_closure ⟨hu.1, hr1⟩)
          ((hre u hu).mono fun y hy => ⟨hy.1, by linarith [hy.2, hv.2]⟩)
        exact (h2 p r (by linarith [hp.1]) (by exact_mod_cast hp.2) (by linarith [hv.2])).le
      have a2 : (g r').re ≤ (g v).re := by
        refine rat_mem (f := fun u => (g u).re) (C := Ici (g r').re) (W := Ioo r' (s + sc m)) isOpen_Ioo isClosed_Ici
          (fun p hp => ?_) (subset_closure ⟨hr2', hv.2⟩)
          ((hre v hv).mono fun y hy => ⟨by linarith [hy.1, hu.1], hy.2⟩)
        exact (h2 r' p (by linarith [hu.1]) (by exact_mod_cast hp.1) (by linarith [hp.2])).le
      have a3 := h2 r r' (by linarith [hu.1]) hrr (by linarith [hv.2])
      exact a1.trans_lt (a3.trans_le a2)
    · exact rat_mem (f := fun u => (g u).im) (C := {0}) isOpen_Ioo isClosed_singleton
        (fun r hr => h1 r (by linarith [hr.1]) (by linarith [hr.2])) (subset_closure hu)
        (Complex.continuous_im.comp_continuousOn hgW u hu)

end Paths

end IGBlueprint.Lib.N27_1Q2
