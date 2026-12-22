import IGBlueprint.S29LiftsData

/-! Node 34.3: a countable description of the two sides of a proper log line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint

def ratPt (p : ℚ × ℚ) : ℂ := ((p.1:ℝ):ℂ) + ((p.2:ℝ):ℂ) * Complex.I

/-- The points `u + r v`, `r ∈ T`, stay away from the sampled line. -/
def Clear (Λ : ℚ → ℂ) (u v : ℂ) (T : Set ℚ) : Prop :=
  ∃ k : ℕ, ∀ q : ℚ, ∀ r ∈ T, 1 / ((k:ℝ) + 1) ≤ ‖Λ q - (u + ((r:ℝ):ℂ) * v)‖

def Seg (Λ : ℚ → ℂ) (p p' : ℚ × ℚ) : Prop :=
  Clear Λ (ratPt p) (ratPt p' - ratPt p) {r | 0 ≤ r ∧ r ≤ 1}

def Walk (Λ : ℚ → ℂ) : ℚ × ℚ → List (ℚ × ℚ) → ℚ × ℚ → Prop
  | p, [], e => p = e
  | p, x :: L, e => Seg Λ p x ∧ Walk Λ x L e

/-- A rational polygon from `w` to the imaginary axis, followed by the vertical ray
in the direction `d`, avoids the sampled line. -/
def Escapes (Λ : ℚ → ℂ) (d : ℝ) (w : ℚ × ℚ) : Prop :=
  ∃ y : ℚ, ∃ L : List (ℚ × ℚ), Walk Λ w L (0, y) ∧
    Clear Λ (ratPt (0, y)) ((d:ℂ) * Complex.I) {r | 0 ≤ r}

section Measurable

variable {α : Type} [MeasurableSpace α] {Λ : ℚ → α → ℂ}

lemma measurableSet_clear (hΛ : ∀ q, Measurable (Λ q)) (u v : ℂ) (T : Set ℚ) :
    MeasurableSet {a | Clear (fun q => Λ q a) u v T} := by
  have e : {a | Clear (fun q => Λ q a) u v T} =
      ⋃ k : ℕ, ⋂ q : ℚ, ⋂ r ∈ T, {a | 1 / ((k:ℝ) + 1) ≤ ‖Λ q a - (u + ((r:ℝ):ℂ) * v)‖} := by
    ext a
    simp only [Clear, mem_setOf_eq, mem_iUnion, mem_iInter]
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun q =>
    MeasurableSet.biInter (to_countable T) fun r _ => ?_
  exact measurableSet_le measurable_const ((hΛ q).sub_const _).norm

lemma measurableSet_walk (hΛ : ∀ q, Measurable (Λ q)) (L : List (ℚ × ℚ)) (p e : ℚ × ℚ) :
    MeasurableSet {a | Walk (fun q => Λ q a) p L e} := by
  induction L generalizing p with
  | nil => exact MeasurableSet.const (p = e)
  | cons x L ih => exact (measurableSet_clear hΛ _ _ _).inter (ih x)

lemma measurableSet_escapes (hΛ : ∀ q, Measurable (Λ q)) (d : ℝ) (w : ℚ × ℚ) :
    MeasurableSet {a | Escapes (fun q => Λ q a) d w} := by
  have e : {a | Escapes (fun q => Λ q a) d w} = ⋃ y : ℚ, ⋃ L : List (ℚ × ℚ),
      ({a | Walk (fun q => Λ q a) w L (0, y)} ∩
        {a | Clear (fun q => Λ q a) (ratPt (0, y)) ((d:ℂ) * Complex.I) {r | 0 ≤ r}}) := by
    ext a
    simp only [Escapes, mem_setOf_eq, mem_iUnion, mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun L =>
    (measurableSet_walk hΛ L w _).inter (measurableSet_clear hΛ _ _ _)

end Measurable

/-- A continuous line whose real part runs from one end to the other. -/
structure ProperPath (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  bot : Tendsto (fun t => (f t).re) atBot atBot
  top : Tendsto (fun t => (f t).re) atTop atTop

variable {f : ℝ → ℂ} {Λ : ℚ → ℂ}

lemma ProperPath.tendsto_norm (hf : ProperPath f) : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
    cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · refine tendsto_atTop_mono (fun t => ?_) (tendsto_neg_atBot_atTop.comp hf.bot)
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  · refine tendsto_atTop_mono (fun t => ?_) hf.top
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

lemma ProperPath.isClosed_range (hf : ProperPath f) : IsClosed (range f) :=
  (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, hf.tendsto_norm⟩).isClosedMap.isClosed_range

lemma ProperPath.add (hf : ProperPath f) (c : ℂ) : ProperPath fun t => f t + c := by
  refine ⟨hf.cont.add continuous_const, ?_, ?_⟩
  · simp only [Complex.add_re]
    exact tendsto_atBot_add_const_right _ _ hf.bot
  · simp only [Complex.add_re]
    exact tendsto_atTop_add_const_right _ _ hf.top

/-- The parameter set is dense enough to see every point of the piece. -/
lemma clear_iff_disjoint (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) {u v : ℂ}
    {T : Set ℚ} {P : Set ℝ} (hP : IsClosed P)
    (hT : ∀ r ∈ T, (r:ℝ) ∈ P) (hd : P ⊆ closure ((fun r : ℚ => (r:ℝ)) '' T))
    (hc : IsCompact P ∨ (v.re = 0 ∧ IsClosed ((fun r : ℝ => u + (r:ℂ) * v) '' P))) :
    Clear Λ u v T ↔ Disjoint ((fun r : ℝ => u + (r:ℂ) * v) '' P) (range f) := by
  have hg : Continuous fun r : ℝ => u + (r:ℂ) * v :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  constructor
  · rintro ⟨k, hk⟩
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht⟩
    have h1 : ∀ x : ℝ, ∀ y ∈ (fun r : ℚ => (r:ℝ)) '' T,
        1 / ((k:ℝ) + 1) ≤ ‖f x - (u + (y:ℂ) * v)‖ := by
      intro x y ⟨r, hr, e⟩
      subst e
      have hcl : IsClosed {x : ℝ | 1 / ((k:ℝ) + 1) ≤ ‖f x - (u + (((r:ℝ)):ℂ) * v)‖} :=
        isClosed_le continuous_const (hf.cont.sub continuous_const).norm
      have : closure (range fun q : ℚ => (q:ℝ)) ⊆
          {x : ℝ | 1 / ((k:ℝ) + 1) ≤ ‖f x - (u + (((r:ℝ)):ℂ) * v)‖} := by
        refine closure_minimal ?_ hcl
        rintro _ ⟨q, rfl⟩
        show _ ≤ ‖f q - _‖
        rw [← hΛ]
        exact hk q r hr
      exact this (by rw [Rat.denseRange_cast.closure_range]; exact mem_univ x)
    have h2 : 1 / ((k:ℝ) + 1) ≤ ‖f t - (u + (s:ℂ) * v)‖ := by
      have hcl : IsClosed {y : ℝ | 1 / ((k:ℝ) + 1) ≤ ‖f t - (u + (y:ℂ) * v)‖} :=
        isClosed_le continuous_const (continuous_const.sub hg).norm
      exact closure_minimal (fun y hy => h1 t y hy) hcl (hd hs)
    rw [ht, sub_self, norm_zero] at h2
    exact absurd h2 (not_le.2 (by positivity))
  · intro hdis
    have key : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ P, ∀ t, δ ≤ ‖f t - (u + (s:ℂ) * v)‖ := by
      set I := (fun r : ℝ => u + (r:ℂ) * v) '' P with hI
      have main : ∀ (A B : Set ℂ), IsCompact A → IsClosed B → Disjoint A B →
          ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y := by
        intro A B hA hB hAB
        obtain ⟨δ, hδ, h⟩ := hAB.exists_thickenings hA hB
        refine ⟨δ, hδ, fun x hx y hy => not_lt.1 fun hlt => ?_⟩
        exact disjoint_left.1 h (Metric.self_subset_thickening hδ A hx)
          (Metric.mem_thickening_iff.2 ⟨y, hy, hlt⟩)
      rcases hc with hc | ⟨hv, hIc⟩
      · obtain ⟨δ, hδ, h⟩ := main I (range f) (hc.image hg) hf.isClosed_range hdis
        refine ⟨δ, hδ, fun s hs t => ?_⟩
        rw [← dist_eq_norm, dist_comm]
        exact h _ (mem_image_of_mem _ hs) _ (mem_range_self t)
      · set K := range f ∩ {z : ℂ | |z.re - u.re| ≤ 1} with hK
        have hKc : IsCompact K := by
          have h1 : IsCompact (f ⁻¹' {z : ℂ | |z.re - u.re| ≤ 1}) := by
            have hcl : IsClosed (f ⁻¹' {z : ℂ | |z.re - u.re| ≤ 1}) :=
              (isClosed_le (Complex.continuous_re.sub continuous_const).abs
                continuous_const).preimage hf.cont
            have e1 : ∀ᶠ t in atTop, u.re + 1 < (f t).re := hf.top.eventually_gt_atTop _
            have e2 : ∀ᶠ t in atBot, (f t).re < u.re - 1 := hf.bot.eventually_lt_atBot _
            obtain ⟨b, hb⟩ := eventually_atTop.1 e1
            obtain ⟨a, ha⟩ := eventually_atBot.1 e2
            refine (isCompact_Icc (a := a) (b := b)).of_isClosed_subset hcl fun t ht => ?_
            have ht' := abs_le.1 (show |(f t).re - u.re| ≤ 1 from ht)
            constructor
            · by_contra h
              have := ha t (not_le.1 h).le
              linarith [ht'.1]
            · by_contra h
              have := hb t (not_le.1 h).le
              linarith [ht'.2]
          have e : K = f '' (f ⁻¹' {z : ℂ | |z.re - u.re| ≤ 1}) := by
            rw [hK, image_preimage_eq_range_inter]
          rw [e]
          exact h1.image hf.cont
        obtain ⟨δ, hδ, h⟩ := main K I hKc hIc (hdis.symm.mono_left inter_subset_left)
        refine ⟨min δ 1, lt_min hδ one_pos, fun s hs t => ?_⟩
        by_cases ht : |(f t).re - u.re| ≤ 1
        · rw [← dist_eq_norm]
          exact (min_le_left _ _).trans (h _ ⟨mem_range_self t, ht⟩ _ (mem_image_of_mem _ hs))
        · refine (min_le_right _ _).trans ((not_le.1 ht).le.trans ?_)
          have e : (f t - (u + (s:ℂ) * v)).re = (f t).re - u.re := by
            simp [hv]
          rw [← e]
          exact Complex.abs_re_le_norm _
    obtain ⟨δ, hδ, h⟩ := key
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨k, fun q r hr => hk.le.trans (by rw [hΛ]; exact h _ (hT r hr) _)⟩

lemma Icc_subset_closure_rat :
    Icc (0:ℝ) 1 ⊆ closure ((fun r : ℚ => (r:ℝ)) '' {r : ℚ | 0 ≤ r ∧ r ≤ 1}) := by
  have h : Ioo (0:ℝ) 1 ⊆ closure ((fun r : ℚ => (r:ℝ)) '' {r : ℚ | 0 ≤ r ∧ r ≤ 1}) := by
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (closure_mono ?_)
    rintro _ ⟨h1, r, rfl⟩
    exact ⟨r, ⟨by exact_mod_cast h1.1.le, by exact_mod_cast h1.2.le⟩, rfl⟩
  rw [← closure_Ioo (zero_ne_one' ℝ)]
  exact closure_minimal h isClosed_closure

lemma Ici_subset_closure_rat :
    Ici (0:ℝ) ⊆ closure ((fun r : ℚ => (r:ℝ)) '' {r : ℚ | 0 ≤ r}) := by
  have h : Ioi (0:ℝ) ⊆ closure ((fun r : ℚ => (r:ℝ)) '' {r : ℚ | 0 ≤ r}) := by
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioi).trans (closure_mono ?_)
    rintro _ ⟨h1, r, rfl⟩
    exact ⟨r, by exact_mod_cast (show (0:ℝ) < (r:ℝ) from h1).le, rfl⟩
  rw [← closure_Ioi (0:ℝ)]
  exact closure_minimal h isClosed_closure

lemma seg_iff (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) (p p' : ℚ × ℚ) :
    Seg Λ p p' ↔ segment ℝ (ratPt p) (ratPt p') ⊆ (range f)ᶜ := by
  unfold Seg
  have e : segment ℝ (ratPt p) (ratPt p') =
      (fun r : ℝ => ratPt p + (r:ℂ) * (ratPt p' - ratPt p)) '' Icc 0 1 := by
    rw [segment_eq_image']
    refine image_congr fun r _ => ?_
    rw [Complex.real_smul]
  rw [clear_iff_disjoint hf hΛ (P := Icc (0:ℝ) 1) isClosed_Icc ?_ Icc_subset_closure_rat
    (Or.inl isCompact_Icc), ← e, subset_compl_iff_disjoint_right]
  rintro r ⟨h0, h1⟩
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- The vertical ray from `(0, y)` upwards (`d = 1`) or downwards (`d = -1`). -/
def vray (d : ℝ) (y : ℚ) : Set ℂ :=
  (fun r : ℝ => ratPt (0, y) + (r:ℂ) * ((d:ℂ) * Complex.I)) '' Ici 0

lemma vray_eq (d : ℝ) (y : ℚ) (hd : d ≠ 0) :
    vray d y = {z : ℂ | z.re = 0 ∧ 0 ≤ (z.im - y) / d} := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨by simp [ratPt], ?_⟩
    have : ((ratPt (0, y) + (r:ℂ) * ((d:ℂ) * Complex.I)).im - y) / d = r := by
      simp [ratPt, hd]
    rw [this]
    exact hr
  · rintro ⟨h0, h1⟩
    refine ⟨(z.im - y) / d, h1, ?_⟩
    apply Complex.ext
    · simp [ratPt, h0]
    · simp only [ratPt, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Rat.cast_zero, Complex.mul_re]
      push_cast
      field_simp
      ring

lemma ray_iff (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) {d : ℝ} (hd : d ≠ 0) (y : ℚ) :
    Clear Λ (ratPt (0, y)) ((d:ℂ) * Complex.I) {r | 0 ≤ r} ↔ vray d y ⊆ (range f)ᶜ := by
  rw [subset_compl_iff_disjoint_right]
  refine clear_iff_disjoint hf hΛ (P := Ici (0:ℝ)) isClosed_Ici
    (fun r (hr : 0 ≤ r) => show (0:ℝ) ≤ (r:ℝ) by exact_mod_cast hr)
    Ici_subset_closure_rat (Or.inr ⟨by simp, ?_⟩)
  change IsClosed (vray d y)
  rw [vray_eq d y hd]
  exact (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const ((Complex.continuous_im.sub continuous_const).div_const _))

lemma ball_ratPt (U : Set ℂ) (hU : IsOpen U) (hne : U ≠ univ) {z : ℂ} (hz : z ∈ U) :
    ∃ v : ℚ × ℚ, z ∈ Metric.ball (ratPt v) (Metric.infDist (ratPt v) Uᶜ) := by
  have hc : Uᶜ.Nonempty := nonempty_compl.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
  have hdense : DenseRange ratPt := by
    have h1 : DenseRange fun p : ℚ × ℚ => ((p.1:ℝ), (p.2:ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h2 : Function.Surjective fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ) * Complex.I :=
      fun w => ⟨(w.re, w.im), Complex.re_add_im w⟩
    exact h2.denseRange.comp h1 (by fun_prop)
  obtain ⟨v, hv⟩ := hdense.exists_dist_lt z (half_pos hε)
  refine ⟨v, Metric.mem_ball.2 (hv.trans_le ?_)⟩
  refine (Metric.le_infDist hc).2 fun w hw => ?_
  have h1 : ε ≤ dist w z := not_lt.1 fun h => hw (hball h)
  have h2 := dist_triangle w (ratPt v) z
  rw [dist_comm (ratPt v) z, dist_comm (ratPt v) w] at *
  linarith

lemma walk_snoc {Λ : ℚ → ℂ} {e x : ℚ × ℚ} (h : Seg Λ e x) :
    ∀ (L : List (ℚ × ℚ)) (p : ℚ × ℚ), Walk Λ p L e → Walk Λ p (L ++ [x]) x
  | [], p, hp => by
      have hpe : p = e := hp
      subst hpe
      exact ⟨h, rfl⟩
  | y :: L, p, hp => ⟨hp.1, walk_snoc h L y hp.2⟩

/-- Every rational point of a component is joined to the base point by a rational polygon. -/
lemma exists_walk (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) (w e : ℚ × ℚ)
    (he : ratPt e ∈ connectedComponentIn (range f)ᶜ (ratPt w)) : ∃ L, Walk Λ w L e := by
  set U := (range f)ᶜ with hUd
  set C := connectedComponentIn U (ratPt w) with hCd
  have hU : IsOpen U := hf.isClosed_range.isOpen_compl
  have hne : U ≠ univ := fun h => by
    have h1 : f 0 ∈ U := h ▸ mem_univ _
    exact h1 (mem_range_self 0)
  have hUc : Uᶜ.Nonempty := nonempty_compl.2 hne
  have hwU : ratPt w ∈ U := by
    by_contra h
    rw [hCd, connectedComponentIn_eq_empty h] at he
    exact he
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  set B : ℚ × ℚ → Set ℂ := fun v => Metric.ball (ratPt v) (Metric.infDist (ratPt v) Uᶜ) with hB
  have hBU : ∀ v, B v ⊆ U := by
    intro v z hz
    by_contra h
    have := Metric.infDist_le_dist_of_mem (x := ratPt v) (show z ∈ Uᶜ from h)
    rw [dist_comm] at this
    exact not_lt.2 this (Metric.mem_ball.1 hz)
  have hBo : ∀ v, IsOpen (B v) := fun v => Metric.isOpen_ball
  have hcen : ∀ v, ratPt v ∈ U → ratPt v ∈ B v := fun v hv => by
    refine Metric.mem_ball_self ?_
    exact (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h => h hv)
  have hstep : ∀ v m : ℚ × ℚ, ratPt v ∈ U → ratPt m ∈ B v → Seg Λ v m ∧ Seg Λ m v := by
    intro v m hv hm
    have h1 : segment ℝ (ratPt v) (ratPt m) ⊆ U :=
      ((convex_ball _ _).segment_subset (hcen v hv) hm).trans (hBU v)
    refine ⟨(seg_iff hf hΛ v m).2 h1, (seg_iff hf hΛ m v).2 ?_⟩
    rw [segment_symm]
    exact h1
  set R : Set (ℚ × ℚ) := {v | ratPt v ∈ U ∧ ∃ L, Walk Λ w L v} with hR
  have hRs : ∀ v ∈ R, ∀ m : ℚ × ℚ, ratPt m ∈ U → Seg Λ v m → m ∈ R := by
    rintro v ⟨_, L, hL⟩ m hm hs
    exact ⟨hm, _, walk_snoc hs L w hL⟩
  set O := ⋃ v ∈ R, B v with hO
  set O' := ⋃ v ∈ {v : ℚ × ℚ | ratPt v ∈ U ∧ v ∉ R}, B v with hO'
  have hwR : w ∈ R := ⟨hwU, [], rfl⟩
  have hsub : C ⊆ O := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (show IsOpen O from isOpen_biUnion fun v _ => hBo v)
      (show IsOpen O' from isOpen_biUnion fun v _ => hBo v)
      ?_ ?_ ?_
    · rw [disjoint_left]
      intro z hz hz'
      simp only [hO, mem_iUnion] at hz
      simp only [hO', mem_iUnion] at hz'
      obtain ⟨v, hv, hzv⟩ := hz
      obtain ⟨v', ⟨hv'U, hv'R⟩, hzv'⟩ := hz'
      obtain ⟨m, hm⟩ : ∃ m : ℚ × ℚ, ratPt m ∈ B v ∩ B v' := by
        have hdense : DenseRange ratPt := by
          have h1 : DenseRange fun p : ℚ × ℚ => ((p.1:ℝ), (p.2:ℝ)) :=
            Rat.denseRange_cast.prodMap Rat.denseRange_cast
          have h2 : Function.Surjective fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ) * Complex.I :=
            fun x => ⟨(x.re, x.im), Complex.re_add_im x⟩
          exact h2.denseRange.comp h1 (by fun_prop)
        exact hdense.exists_mem_open (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨z, hzv, hzv'⟩
      have hmU : ratPt m ∈ U := hBU v hm.1
      have hmR : m ∈ R := hRs v hv m hmU (hstep v m hv.1 hm.1).1
      exact hv'R (hRs m hmR v' hv'U (hstep v' m hv'U hm.2).2)
    · intro z hz
      obtain ⟨v, hv⟩ := ball_ratPt U hU hne (hCU hz)
      have hvU : ratPt v ∈ U := by
        by_contra h
        have h0 : Metric.infDist (ratPt v) Uᶜ = 0 := Metric.infDist_zero_of_mem h
        rw [h0, Metric.ball_zero] at hv
        exact hv
      by_cases hvR : v ∈ R
      · exact Or.inl (mem_biUnion hvR hv)
      · exact Or.inr (mem_biUnion (show v ∈ {v : ℚ × ℚ | ratPt v ∈ U ∧ v ∉ R} from ⟨hvU, hvR⟩) hv)
    · exact ⟨ratPt w, mem_connectedComponentIn hwU, mem_biUnion hwR (hcen w hwU)⟩
  have h1 := hsub he
  simp only [hO, mem_iUnion] at h1
  obtain ⟨v, hv, hev⟩ := h1
  have heU : ratPt e ∈ U := hCU he
  exact (hRs v hv e heU (hstep v e hv.1 hev).1).2

lemma walk_component (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) :
    ∀ (L : List (ℚ × ℚ)) (p e : ℚ × ℚ), Walk Λ p L e → ratPt p ∈ (range f)ᶜ →
      ratPt e ∈ connectedComponentIn (range f)ᶜ (ratPt p)
  | [], p, e, h, hp => by
      have hpe : p = e := h
      subst hpe
      exact mem_connectedComponentIn hp
  | x :: L, p, e, h, hp => by
      have hs := (seg_iff hf hΛ p x).1 h.1
      have hx : ratPt x ∈ (range f)ᶜ := hs (right_mem_segment ℝ _ _)
      have h1 : ratPt x ∈ connectedComponentIn (range f)ᶜ (ratPt p) :=
        (convex_segment _ _).isPreconnected.subset_connectedComponentIn
          (left_mem_segment ℝ _ _) hs (right_mem_segment ℝ _ _)
      rw [connectedComponentIn_eq h1]
      exact walk_component hf hΛ L x e h.2 hx

/-- The vertical ray test decides membership in the far component. -/
lemma escapes_iff (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) {d : ℝ} (hd : d ≠ 0)
    {l : Filter ℝ} [l.NeBot] (w : ℚ × ℚ)
    (hl : ∀ y : ℚ, ∀ᶠ (s:ℝ) in l, (s:ℂ) * Complex.I ∈ vray d y)
    (hup : ∀ Y : ℝ → Prop, (∀ᶠ s in l, Y s) → ∃ y : ℚ, ∀ s : ℝ, 0 ≤ (s - y) / d → Y s) :
    Escapes Λ d w ↔
      ∀ᶠ s : ℝ in l, ratPt w ∈ connectedComponentIn (range f)ᶜ ((s:ℂ) * Complex.I) := by
  have hax : ∀ y : ℚ, ratPt (0, y) = ((y:ℝ):ℂ) * Complex.I := fun y => by simp [ratPt]
  have hconv : ∀ y : ℚ, IsPreconnected (vray d y) := fun y =>
    isPreconnected_Ici.image _ (by fun_prop)
  have hbase : ∀ y : ℚ, ratPt (0, y) ∈ vray d y := fun y =>
    ⟨0, self_mem_Ici, by simp⟩
  constructor
  · rintro ⟨y, L, hw, hr⟩
    have hr' := (ray_iff hf hΛ hd y).1 hr
    have hwU : ratPt w ∈ (range f)ᶜ := by
      cases L with
      | nil =>
        have hwe : w = (0, y) := hw
        exact hwe ▸ hr' (hbase y)
      | cons x L => exact (seg_iff hf hΛ w x).1 hw.1 (left_mem_segment ℝ _ _)
    have h1 := walk_component hf hΛ L w _ hw hwU
    refine (hl y).mono fun s hs => ?_
    have h2 : (s:ℂ) * Complex.I ∈ connectedComponentIn (range f)ᶜ (ratPt (0, y)) :=
      (hconv y).subset_connectedComponentIn (hbase y) hr' hs
    rw [← connectedComponentIn_eq h1] at h2
    rw [← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn hwU
  · intro h
    obtain ⟨y, hy⟩ := hup _ h
    have hwU : ∀ s : ℝ, ratPt w ∈ connectedComponentIn (range f)ᶜ ((s:ℂ) * Complex.I) →
        (s:ℂ) * Complex.I ∈ connectedComponentIn (range f)ᶜ (ratPt w) ∧
          (s:ℂ) * Complex.I ∈ (range f)ᶜ := by
      intro s hs
      have hsU : (s:ℂ) * Complex.I ∈ (range f)ᶜ := by
        by_contra hc
        rw [connectedComponentIn_eq_empty hc] at hs
        exact hs
      rw [← connectedComponentIn_eq hs]
      exact ⟨mem_connectedComponentIn hsU, hsU⟩
    have hray : vray d y ⊆ (range f)ᶜ := by
      rw [vray_eq d y hd]
      rintro z ⟨h0, h1⟩
      have ez : z = ((z.im:ℝ):ℂ) * Complex.I := by
        apply Complex.ext <;> simp [h0]
      rw [ez]
      exact (hwU _ (hy _ h1)).2
    have h0 : ratPt (0, y) ∈ connectedComponentIn (range f)ᶜ (ratPt w) := by
      rw [hax]
      exact (hwU _ (hy _ (by simp))).1
    obtain ⟨L, hL⟩ := exists_walk hf hΛ w (0, y) h0
    exact ⟨y, L, hL, (ray_iff hf hΛ hd y).2 hray⟩

lemma escapes_above (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) (w : ℚ × ℚ) :
    Escapes Λ 1 w ↔
      ∀ᶠ s : ℝ in atTop, ratPt w ∈ connectedComponentIn (range f)ᶜ ((s:ℂ) * Complex.I) := by
  refine escapes_iff hf hΛ one_ne_zero w (fun y => ?_) (fun Y hY => ?_)
  · refine (eventually_ge_atTop (y:ℝ)).mono fun s hs => ?_
    rw [vray_eq 1 y one_ne_zero]
    refine ⟨by simp, ?_⟩
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, div_one]
    linarith
  · obtain ⟨b, hb⟩ := eventually_atTop.1 hY
    obtain ⟨y, hy⟩ := exists_rat_gt b
    refine ⟨y, fun s hs => hb s ?_⟩
    rw [div_one] at hs
    linarith

lemma escapes_below (hf : ProperPath f) (hΛ : ∀ q : ℚ, Λ q = f q) (w : ℚ × ℚ) :
    Escapes Λ (-1) w ↔
      ∀ᶠ s : ℝ in atBot, ratPt w ∈ connectedComponentIn (range f)ᶜ ((s:ℂ) * Complex.I) := by
  have h0 : (-1:ℝ) ≠ 0 := by norm_num
  refine escapes_iff hf hΛ h0 w (fun y => ?_) (fun Y hY => ?_)
  · refine (eventually_le_atBot (y:ℝ)).mono fun s hs => ?_
    rw [vray_eq (-1) y h0]
    refine ⟨by simp, ?_⟩
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, div_neg, div_one]
    linarith
  · obtain ⟨b, hb⟩ := eventually_atBot.1 hY
    obtain ⟨y, hy⟩ := exists_rat_lt b
    refine ⟨y, fun s hs => hb s ?_⟩
    rw [div_neg, div_one] at hs
    linarith

end IGBlueprint.Lib.N34_3
