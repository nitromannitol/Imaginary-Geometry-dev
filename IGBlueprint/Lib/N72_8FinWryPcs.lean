import IGBlueprint.Lib.N72_8FinWryDat

/-!
# Node 72.8, `ChartRay`: a run along a list, covered by finitely many pieces

`Pc … s`: the piece with the rational data `s`. `Cov`: a rational time interval is covered by finitely many pieces, each along a path of a list. This has only countably many conditions,
so it is measurable in all data (`meas_cov`); `cov_of`: it holds as soon as each time of the interval has a run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N72_8Fin.Wry

/-- The rational data of a piece: `a, b` for the first path, `p, m, q` for the second one. -/
abbrev Dt := ℚ × ℚ × ℚ × ℚ × ℚ

/-- The piece `s` of `x` runs along `y`. -/
def Pc (F : ℂ → ℂ) (K : Set ℂ) (x : ℝ → ℂ) (I : Set ℝ) (y : ℝ → ℂ) (J : Set ℝ) (s : Dt) : Prop :=
  (s.2.1 : ℝ) ∈ I ∧ (s.2.2.2.2 : ℝ) ∈ J ∧ s.2.2.1 < s.2.2.2.1 ∧ s.2.2.2.1 < s.2.2.2.2 ∧ Injq x s.1 s.2.1 ∧ Injq y s.2.2.1 s.2.2.2.2 ∧
    (∀ t : ℚ, s.1 ≤ t → t ≤ s.2.1 → x t ∈ K ∧ Near y s.2.2.1 s.2.2.2.2 (F (x t))) ∧ Near y s.2.2.1 s.2.2.2.1 (F (x s.1)) ∧ Near y s.2.2.2.1 s.2.2.2.2 (F (x s.2.1))

/-- The interval from `a` to `b` is covered by finitely many pieces. -/
def Cov (F : ℂ → ℂ) (K : Set ℂ) (x : ℝ → ℂ) (I : Set ℝ) (y : ℕ → ℝ → ℂ) (J : ℕ → Set ℝ) (a b : ℚ) : Prop :=
  ∃ S : Finset (ℕ × Dt), (∀ τ ∈ Icc (a : ℝ) b, ∃ s ∈ S, (s.2.1 : ℝ) < τ ∧ τ < s.2.2.1) ∧ ∀ s ∈ S, Pc F K x I (y s.1) (J s.1) s.2

variable {F F' : ℂ → ℂ} {K : Set ℂ} {x x' : ℝ → ℂ} {I : Set ℝ} {y y' : ℕ → ℝ → ℂ} {J : ℕ → Set ℝ} {a b : ℚ} {τ : ℝ}

theorem runq_of_pc {z : ℝ → ℂ} {M : Set ℝ} {s : Dt} (h : Pc F K x I z M s) (h1 : (s.1 : ℝ) < τ) (h2 : τ < s.2.1) : Runq F K x I z M τ :=
  ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, h1, h2, h⟩

theorem cov_of (h : ∀ τ ∈ Icc (a : ℝ) b, ∃ j, Runq F K x I (y j) (J j) τ) : Cov F K x I y J a b := by
  choose! j a' b' p m q h1 h2 h3 using h
  obtain ⟨t, ht1, ht2, ht3⟩ := isCompact_Icc.elim_finite_subcover_image (b := Icc (a : ℝ) b) (c := fun τ => Ioo (a' τ : ℝ) (b' τ))
    (fun _ _ => isOpen_Ioo) fun τ hτ => mem_iUnion₂.2 ⟨τ, hτ, h1 τ hτ, h2 τ hτ⟩
  refine ⟨ht2.toFinset.image fun τ => (j τ, a' τ, b' τ, p τ, m τ, q τ), fun τ hτ => ?_, fun s hs => ?_⟩
  · obtain ⟨σ, hσ, h4⟩ := mem_iUnion₂.1 (ht3 hτ)
    exact ⟨_, Finset.mem_image_of_mem _ (ht2.mem_toFinset.2 hσ), h4.1, h4.2⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hs
    exact h3 σ (ht1 (ht2.mem_toFinset.1 hσ))

theorem near_congr {z z' : ℝ → ℂ} {p q : ℚ} {w : ℂ} (h : ∀ t : ℚ, t ≤ q → z t = z' t) (hn : Near z p q w) : Near z' p q w := fun n => by
  obtain ⟨s, h1, h2, h3⟩ := hn n
  exact ⟨s, h1, h2, h s h2 ▸ h3⟩

theorem injq_congr {z z' : ℝ → ℂ} {p q : ℚ} (h : ∀ t : ℚ, t ≤ q → z t = z' t) (hn : Injq z p q) : Injq z' p q := fun n => by
  obtain ⟨m, hm⟩ := hn n
  refine ⟨m, fun s t h1 h2 h3 h4 h5 => ?_⟩
  rw [← h s h2, ← h t h4]; exact hm s t h1 h2 h3 h4 h5

/-- Only the values on the live times and on `K` count. -/
theorem pc_congr {z z' : ℝ → ℂ} {M : Set ℝ} {s : Dt} (hF : EqOn F F' K) (hI : ∀ t ∈ I, ∀ s ≤ t, s ∈ I) (hM : ∀ t ∈ M, ∀ s ≤ t, s ∈ M) (hx : EqOn x x' I) (hz : EqOn z z' M)
    (hs : s.1 ≤ s.2.1) (h : Pc F K x I z M s) : Pc F' K x' I z' M s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ex : ∀ t : ℚ, t ≤ s.2.1 → x t = x' t := fun t ht => hx (hI _ h1 _ (by exact_mod_cast ht))
  have ez : ∀ t : ℚ, t ≤ s.2.2.2.2 → z t = z' t := fun t ht => hz (hM _ h2 _ (by exact_mod_cast ht))
  have eF : ∀ t : ℚ, s.1 ≤ t → t ≤ s.2.1 → F (x t) = F' (x' t) := fun t k1 k2 => by rw [← ex t k2]; exact hF (h7 t k1 k2).1
  refine ⟨h1, h2, h3, h4, injq_congr ex h5, injq_congr ez h6, fun t k1 k2 => ⟨ex t k2 ▸ (h7 t k1 k2).1, eF t k1 k2 ▸ near_congr ez (h7 t k1 k2).2⟩, ?_, ?_⟩
  · rw [← eF _ le_rfl hs]; exact near_congr (fun t ht => ez t (ht.trans h4.le)) h8
  · rw [← eF _ hs le_rfl]; exact near_congr ez h9

theorem cov_congr (hF : EqOn F F' K) (hI : ∀ t ∈ I, ∀ s ≤ t, s ∈ I) (hJ : ∀ j, ∀ t ∈ J j, ∀ s ≤ t, s ∈ J j) (hx : EqOn x x' I) (hy : ∀ j, EqOn (y j) (y' j) (J j))
    (h : Cov F K x I y J a b) : Cov F' K x' I y' J a b := by
  obtain ⟨S, h1, h2⟩ := h
  refine ⟨S.filter fun s => s.2.1 ≤ s.2.2.1, fun τ hτ => ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs, h3, h4⟩ := h1 τ hτ
    exact ⟨s, Finset.mem_filter.2 ⟨hs, by exact_mod_cast (h3.trans h4).le⟩, h3, h4⟩
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hs
    exact pc_congr hF hI (hJ _) hx (hy _) h4 (h2 s h3)

section
variable {W : Type} [MeasurableSpace W] {G : W → ℂ → ℂ} {X : ℝ → W → ℂ} {L : ℝ → Set W} {Y : ℕ → ℝ → W → ℂ} {M : ℕ → ℝ → Set W}

theorem meas_pc (hG : Measurable fun p : W × ℂ => G p.1 p.2) (hK : IsClosed K) (hX : ∀ t, Measurable (X t)) (hL : ∀ t, MeasurableSet (L t))
    {Z : ℝ → W → ℂ} {N : ℝ → Set W} (hZ : ∀ t, Measurable (Z t)) (hN : ∀ t, MeasurableSet (N t)) (s : Dt) :
    MeasurableSet {w | Pc (G w) K (fun t => X t w) {t | w ∈ L t} (fun t => Z t w) {t | w ∈ N t} s} := by
  have hV : ∀ t, Measurable fun w => G w (X t w) := fun t => hG.comp (measurable_id.prodMk (hX t))
  refine (hL _).inter ((hN _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((meas_injq hX _ _).inter ((meas_injq hZ _ _).inter
    (MeasurableSet.inter ?_ ((meas_near hZ (hV _) _ _).inter (meas_near hZ (hV _) _ _))))))))
  have e : {w | ∀ t : ℚ, s.1 ≤ t → t ≤ s.2.1 → X t w ∈ K ∧ Near (fun t => Z t w) s.2.2.1 s.2.2.2.2 (G w (X t w))} =
      ⋂ t : ℚ, ⋂ _ : s.1 ≤ t, ⋂ _ : t ≤ s.2.1, (X t ⁻¹' K ∩ {w | Near (fun t => Z t w) s.2.2.1 s.2.2.2.2 (G w (X t w))}) := by
    ext w; simp
  exact (e ▸ MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (hX t hK.measurableSet).inter (meas_near hZ (hV t) _ _) :
    MeasurableSet {w | ∀ t : ℚ, s.1 ≤ t → t ≤ s.2.1 → X t w ∈ K ∧ Near (fun t => Z t w) s.2.2.1 s.2.2.2.2 (G w (X t w))})

/-- **The cover by finitely many pieces is measurable in all data.** -/
theorem meas_cov (hG : Measurable fun p : W × ℂ => G p.1 p.2) (hK : IsClosed K) (hX : ∀ t, Measurable (X t)) (hL : ∀ t, MeasurableSet (L t))
    (hY : ∀ j t, Measurable (Y j t)) (hM : ∀ j t, MeasurableSet (M j t)) (a b : ℚ) :
    MeasurableSet {w | Cov (G w) K (fun t => X t w) {t | w ∈ L t} (fun j t => Y j t w) (fun j => {t | w ∈ M j t}) a b} := by
  have e : {w | Cov (G w) K (fun t => X t w) {t | w ∈ L t} (fun j t => Y j t w) (fun j => {t | w ∈ M j t}) a b} =
      ⋃ S : Finset (ℕ × Dt), {w | ∀ τ ∈ Icc (a : ℝ) b, ∃ s ∈ S, (s.2.1 : ℝ) < τ ∧ τ < s.2.2.1} ∩
        ⋂ s ∈ S, {w | Pc (G w) K (fun t => X t w) {t | w ∈ L t} (fun t => Y s.1 t w) {t | w ∈ M s.1 t} s.2} := by
    ext w; simp only [Cov, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
  rw [e]
  exact MeasurableSet.iUnion fun S => (MeasurableSet.const _).inter (S.measurableSet_biInter fun s _ => meas_pc hG hK hX hL (hY _) (hM _) _)
end

end IGBlueprint.Lib.N72_8Fin.Wry
