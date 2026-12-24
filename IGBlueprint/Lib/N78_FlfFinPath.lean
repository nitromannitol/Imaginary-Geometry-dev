import IGBlueprint.Lib.N78_FlfFinLog
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N77_2FinCrv
import IGBlueprint.Lib.N78_TipFacts
import IGBlueprint.Lib.N24_5K

/-!
# 78.1, the lift of the first path: the line of the path and the two banks of its stub

`exists_line`: the path is read by its line, as a function of its own time. `Setup`: a marked cut with a stub of the path, with a tip which is
visited once. `banks`: the logarithm of the strip reading along the two banks of the stub is the line of the path, on two neighbouring turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

/-- The path as a function of its time is the exponential of its line; the stub is its initial piece. -/
theorem exists_line {a : Passage} {A : Curve} (hc : Cuts a.pos) (hA : a.lifts A) (hg : stubGeometry A) (s : ℝ) :
    (∃ σ : ℝ → ℝ, ContinuousOn σ (Ioo 0 1) ∧ StrictMonoOn σ (Ioo 0 1) ∧ (∀ x, ∃ τ ∈ Ioo (0:ℝ) 1, σ τ = x) ∧
      ∀ τ ∈ Ioo (0:ℝ) 1, A.run τ = pt (exp (a.pos (σ τ)))) ∧
    A.part 0 ((coordinateRay A).capTime A s) = orderedPrefix A s ∧ A.run 0 = pt 0 := by
  obtain ⟨e, c, hB, -, h2, h3⟩ := stub_of_lift hc hA
  obtain ⟨g, t, p, -⟩ := hB.chosen h3
  have he : (coordinateRay A).η = e.η :=
    IGBlueprint.Lib.N24_5.eta_eq_of_path (e := coordinateRay A) g hB.gen t hB.top (p.trans h3.symm)
  obtain ⟨κ, hκ⟩ := exists_kap g t
  have hcap : ∀ u, (coordinateRay A).capTime A u = κ u := fun u => by
    have := hκ.capTime_eq u
    rwa [p] at this
  have hrun : ∀ u, A.run (κ u) = pt (exp (a.pos (c u))) := fun u => by
    have h4 := hκ.run u
    rw [p, show (coordinateRay' A).η = e.η from he, h2] at h4
    exact h4
  set inv : ℝ → ℝ := Function.invFun κ with hinv
  have hki : ∀ w ∈ Ioo (0:ℝ) 1, κ (inv w) = w := fun w hw => Function.invFun_eq (hκ.onto w hw)
  have hik : ∀ u, inv (κ u) = u := fun u => hκ.mono.injective (hki _ (hκ.mem u))
  have him : StrictMonoOn inv (Ioo 0 1) := fun x hx y hy hxy => by
    rw [← hki x hx, ← hki y hy] at hxy
    exact hκ.mono.lt_iff_lt.1 hxy
  have hiu : inv '' Ioo 0 1 = univ := eq_univ_of_forall fun u => ⟨κ u, hκ.mem u, hik u⟩
  have hic : ContinuousOn inv (Ioo 0 1) := fun x hx =>
    (him.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hx) (hiu ▸ univ_mem)).continuousWithinAt
  refine ⟨⟨c ∘ inv, c.toHomeomorph.continuous.comp_continuousOn hic, fun x hx y hy h => c.strictMono (him hx hy h),
    fun x => ⟨κ (c.symm x), hκ.mem _, ?_⟩, fun τ hτ => ?_⟩, ?_, ?_⟩
  · show c (inv (κ (c.symm x))) = x
    rw [hik]; exact c.apply_symm_apply x
  · have := hrun (inv τ)
    rwa [hki τ hτ] at this
  · have := hκ.part_eq s
    rw [p] at this
    rw [hcap]; exact this
  · have := hκ.run0
    rwa [p] at this

/-- A marked cut whose stub is a piece of the path `A`, with a tip which is visited once. -/
structure Setup (I : AnnularCut) (A : Curve) (f : ℝ → ℂ) (σ : ℝ → ℝ) (t₁ : ℝ) : Prop where
  marked : I.marked
  sep : I.separated
  cuts : Cuts f
  mem : t₁ ∈ Ioo (0:ℝ) 1
  cont : ContinuousOn σ (Ioo 0 1)
  mono : StrictMonoOn σ (Ioo 0 1)
  onto : ∀ x, ∃ τ ∈ Ioo (0:ℝ) 1, σ τ = x
  run : ∀ τ ∈ Ioo (0:ℝ) 1, A.run τ = pt (exp (f (σ τ)))
  zero : A.run 0 = pt 0
  stub : ∀ v ∈ Icc (0:ℝ) 1, I.stub.run v = A.run (t₁ * v)
  tip : I.stub.finish = A.run t₁
  single : ∀ τ ∈ Icc (0:ℝ) 1, A.run τ = A.run t₁ → τ = t₁

/-- The readings of the two banks, as in `stubMark`. -/
structure Marks (I : AnnularCut) (m₁ m₂ : ℝ → ℝ) : Prop where
  c1 : ContinuousOn m₁ (Icc I.driver I.force)
  a1 : AntitoneOn m₁ (Icc I.driver I.force)
  e1 : m₁ I.driver = 1
  r1 : ∀ y ∈ Icc I.driver I.force, m₁ y ∈ Icc (0:ℝ) 1 ∧ I.logPoint (y * Complex.I) = I.stub.run (m₁ y)
  c2 : ContinuousOn m₂ (Icc I.force (I.driver + fullTurn))
  a2 : MonotoneOn m₂ (Icc I.force (I.driver + fullTurn))
  e2 : m₂ (I.driver + fullTurn) = 1
  r2 : ∀ y ∈ Icc I.force (I.driver + fullTurn), m₂ y ∈ Icc (0:ℝ) 1 ∧ I.logPoint (y * Complex.I) = I.stub.run (m₂ y)

theorem exists_marks {I : AnnularCut} (h : I.stubMark) : ∃ m₁ m₂, Marks I m₁ m₂ := by
  obtain ⟨m₁, m₂, ⟨a, b, c, d⟩, ⟨a', b', c', d'⟩, -⟩ := h
  exact ⟨m₁, m₂, a, b, c, d, a', b', c', d'⟩

theorem deck_axis (n : ℤ) (y : ℝ) : deck n ((y:ℂ) * Complex.I) = ((y + fullTurn * n : ℝ) : ℂ) * Complex.I := by
  simp only [deck]; push_cast; ring

variable {I : AnnularCut} {A : Curve} {f : ℝ → ℂ} {σ : ℝ → ℝ} {t₁ : ℝ} {m₁ m₂ : ℝ → ℝ}

theorem Setup.lt (H : Setup I A f σ t₁) : I.driver < I.force ∧ I.force < I.driver + fullTurn :=
  ⟨sub_pos.1 H.sep.1, by linarith [H.sep.2]⟩

theorem Setup.mul_mem (H : Setup I A f σ t₁) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) : t₁ * v ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos H.mem.1 hv.1, (mul_le_of_le_one_right H.mem.1.le hv.2).trans_lt H.mem.2⟩

theorem Setup.injTime (H : Setup I A f σ t₁) {τ τ' : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) (h' : τ' ∈ Ioo (0:ℝ) 1)
    (e : f (σ τ) = f (σ τ')) : τ = τ' := H.mono.injOn h h' (H.cuts.line.inj e)

/-- The tip is read only at the driver and its translates. -/
theorem Setup.tip_height (H : Setup I A f σ t₁) (K : Marks I m₁ m₂) {y : ℝ} (hy : I.logPoint (y * Complex.I) = A.run t₁) :
    ∃ k : ℤ, y = I.driver + fullTurn * k := by
  obtain ⟨hdf, hfd⟩ := H.lt
  have hT : 0 < fullTurn := N79_1Pos.turn_pos
  have h1 : ∀ v ∈ Icc (0:ℝ) 1, I.stub.run v = A.run t₁ → v = 1 := fun v hv e => by
    have h2 := H.single (t₁ * v) ⟨mul_nonneg H.mem.1.le hv.1, (mul_le_of_le_one_right H.mem.1.le hv.2).trans H.mem.2.le⟩
      ((H.stub v hv).symm.trans e)
    exact mul_left_cancel₀ H.mem.1.ne' (h2.trans (mul_one _).symm)
  set k : ℤ := toIcoDiv hT I.driver y
  set y' : ℝ := toIcoMod hT I.driver y with hy'
  have hyk : y = y' + fullTurn * k := by
    have := toIcoMod_add_toIcoDiv_zsmul hT I.driver y
    rw [zsmul_eq_mul, mul_comm] at this
    exact this.symm
  have hmem : y' ∈ Ico I.driver (I.driver + fullTurn) := toIcoMod_mem_Ico hT I.driver y
  have hr : I.logPoint (y' * Complex.I) = A.run t₁ := by
    rw [← hy, hyk, ← deck_axis, logPoint_deck]
  refine ⟨k, ?_⟩
  suffices h : y' = I.driver by rw [hyk, h]
  by_contra hne
  have hlt : I.driver < y' := lt_of_le_of_ne hmem.1 (Ne.symm hne)
  rcases le_total y' I.force with hle | hle
  · have h2 := K.r1 y' ⟨hmem.1, hle⟩
    have h3 := h1 _ h2.1 (h2.2.symm.trans hr)
    refine QMeas.inner_not_const I H.marked hlt fun z hz => ?_
    have hzI : z ∈ Icc I.driver I.force := ⟨hz.1, hz.2.trans hle⟩
    have h4 : m₁ z = 1 := le_antisymm (K.r1 z hzI).1.2 (h3 ▸ K.a1 hzI ⟨hmem.1, hle⟩ hz.2)
    rw [(K.r1 z hzI).2, h4, (K.r1 I.driver ⟨le_rfl, hdf.le⟩).2, K.e1]
  · have h2 := K.r2 y' ⟨hle, hmem.2.le⟩
    have h3 := h1 _ h2.1 (h2.2.symm.trans hr)
    refine QMeas.inner_not_const I H.marked hmem.2 fun z hz => ?_
    have hzI : z ∈ Icc I.force (I.driver + fullTurn) := ⟨hle.trans hz.1, hz.2⟩
    have h4 : m₂ z = 1 := le_antisymm (K.r2 z hzI).1.2 (h3 ▸ K.a2 ⟨hle, hmem.2.le⟩ hzI hz.1)
    rw [(K.r2 z hzI).2, h4, h2.2, h3]

/-- **The banks.** Off the point 0 the logarithm of the reading along the first bank is the line on the turn `n`, along the second bank the line on
the turn `n + 1`. -/
theorem Setup.banks (H : Setup I A f σ t₁) (K : Marks I m₁ m₂) {Λ : ℂ → ℂ} (hΛ : ContinuousOn Λ (Fine I))
    (hΛe : ∀ w ∈ Fine I, exp (Λ w) = value (I.logPoint w)) (hΛd : ∀ w ∈ Fine I, ∀ n : ℤ, Λ (deck n w) = deck n (Λ w)) :
    ∃ n : ℤ, Λ (I.driver * Complex.I) = deck n (f (σ t₁)) ∧
      (∀ y ∈ Icc I.driver I.force, I.logPoint (y * Complex.I) ≠ pt 0 →
        0 < m₁ y ∧ (y:ℂ) * Complex.I ∈ Fine I ∧ Λ (y * Complex.I) = deck n (f (σ (t₁ * m₁ y)))) ∧
      ∀ y ∈ Icc I.force (I.driver + fullTurn), I.logPoint (y * Complex.I) ≠ pt 0 →
        0 < m₂ y ∧ (y:ℂ) * Complex.I ∈ Fine I ∧ Λ (y * Complex.I) = deck (n + 1) (f (σ (t₁ * m₂ y))) := by
  obtain ⟨hdf, hfd⟩ := H.lt
  have hm : 0 < I.modulus := H.marked.2.2.2.1
  have hax : Continuous fun y : ℝ => (y:ℂ) * Complex.I := by fun_prop
  have hre : ∀ y : ℝ, ((y:ℂ) * Complex.I).re ∈ Icc 0 I.modulus := fun y => by simp [hm.le]
  have hs0 : I.stub.run 0 = pt 0 := by rw [H.stub 0 ⟨le_rfl, zero_le_one⟩, mul_zero, H.zero]
  -- one bank up to a point which is not read as 0
  have key : ∀ {S : Set ℝ} {m : ℝ → ℝ}, IsPreconnected S → ContinuousOn m S →
      (∀ y ∈ S, m y ∈ Ioc (0:ℝ) 1 ∧ I.logPoint (y * Complex.I) = I.stub.run (m y)) →
      (∀ y ∈ S, (y:ℂ) * Complex.I ∈ Fine I) ∧ ∃ n : ℤ, ∀ y ∈ S, Λ (y * Complex.I) = deck n (f (σ (t₁ * m y))) := by
    intro S m hS hmc hmr
    refine along hΛ hΛe hS (α := fun y => f (σ (t₁ * m y))) hax.continuousOn
      (H.cuts.line.cont.comp_continuousOn (H.cont.comp (continuousOn_const.mul hmc) fun y hy => H.mul_mem (hmr y hy).1))
      (fun y _ => hre y) fun y hy => ?_
    rw [(hmr y hy).2, H.stub _ (Ioc_subset_Icc_self (hmr y hy).1), H.run _ (H.mul_mem (hmr y hy).1)]
  have hd : (I.driver : ℂ) * Complex.I ∈ Fine I ∧ ∃ n : ℤ, Λ (I.driver * Complex.I) = deck n (f (σ t₁)) := by
    obtain ⟨h1, n, h2⟩ := key (S := {I.driver}) (m := m₁) isPreconnected_singleton (continuousOn_singleton _ _) (by
      rintro y rfl
      rw [K.e1]
      exact ⟨⟨one_pos, le_rfl⟩, by rw [← K.e1]; exact (K.r1 _ ⟨le_rfl, hdf.le⟩).2⟩)
    refine ⟨h1 _ rfl, n, ?_⟩
    have := h2 _ rfl
    rwa [K.e1, mul_one] at this
  obtain ⟨hdF, n, hn⟩ := hd
  refine ⟨n, hn, fun y hy h0 => ?_, fun y hy h0 => ?_⟩
  · have hpos : 0 < m₁ y := lt_of_le_of_ne (K.r1 y hy).1.1 fun h => h0 (by rw [(K.r1 y hy).2, ← h, hs0])
    have hsub : ∀ z ∈ Icc I.driver y, z ∈ Icc I.driver I.force := fun z hz => ⟨hz.1, hz.2.trans hy.2⟩
    obtain ⟨h1, k, h2⟩ := key (S := Icc I.driver y) (m := m₁) isPreconnected_Icc (K.c1.mono hsub) fun z hz =>
      ⟨⟨hpos.trans_le (K.a1 (hsub z hz) hy hz.2), (K.r1 z (hsub z hz)).1.2⟩, (K.r1 z (hsub z hz)).2⟩
    have h3 := h2 I.driver ⟨le_rfl, hy.1⟩
    rw [K.e1, mul_one, hn] at h3
    exact ⟨hpos, h1 y ⟨hy.1, le_rfl⟩, by rw [deck_inj_int h3]; exact h2 y ⟨hy.1, le_rfl⟩⟩
  · have hpos : 0 < m₂ y := lt_of_le_of_ne (K.r2 y hy).1.1 fun h => h0 (by rw [(K.r2 y hy).2, ← h, hs0])
    have hsub : ∀ z ∈ Icc y (I.driver + fullTurn), z ∈ Icc I.force (I.driver + fullTurn) := fun z hz => ⟨hy.1.trans hz.1, hz.2⟩
    obtain ⟨h1, k, h2⟩ := key (S := Icc y (I.driver + fullTurn)) (m := m₂) isPreconnected_Icc (K.c2.mono hsub) fun z hz =>
      ⟨⟨hpos.trans_le (K.a2 hy (hsub z hz) hz.1), (K.r2 z (hsub z hz)).1.2⟩, (K.r2 z (hsub z hz)).2⟩
    have h3 := h2 (I.driver + fullTurn) ⟨hy.2, le_rfl⟩
    have h4 : ((I.driver + fullTurn : ℝ) : ℂ) * Complex.I = deck 1 (I.driver * Complex.I) := by
      rw [deck_axis]; simp
    rw [K.e2, mul_one, h4, hΛd _ hdF, hn, deck_deck] at h3
    refine ⟨hpos, h1 y ⟨le_rfl, hy.2⟩, ?_⟩
    rw [add_comm n 1, deck_inj_int h3]; exact h2 y ⟨le_rfl, hy.2⟩

end IGBlueprint.Lib.N78_FlfFin
