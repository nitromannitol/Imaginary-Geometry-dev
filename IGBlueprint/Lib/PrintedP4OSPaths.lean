import IGBlueprint.Lib.N30_1FinRuleTurn
import IGBlueprint.Lib.N28_4FinGerm
import IGBlueprint.Lib.N28_4FinBase

/-!
# The pair rule for whole rays, in another coordinate

The pair rule is local, so it holds for two paths which agree on every compact part with paths obeying it. It also
survives a reparametrisation of time and the map `w ↦ (w - z₀)⁻¹`. The exceptional contact points are at most one.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedPaths

open Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib.N30_1Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin

/-- The contacts of `x` with `y` at which no flattening of `y` shows `x` on one side. -/
def BadPts (x y : ℝ → ℂ) : Set ℂ :=
  {p | ∃ s t, x s = y t ∧ x s = p ∧ ¬∃ F : ℂ ≃ₜ ℂ, Flat F y t ∧ NoSwitch (fun u => (F (x u)).im) s}

lemma pairRule_of_bad {x y : ℝ → ℂ}
    (conv : ∀ J : Set ℝ, J.OrdConnected → {s | ∃ t ∈ J, Germ x y s t}.OrdConnected)
    (run : ∀ a b c d : ℝ, a < b → c < d → x '' Icc a b ⊆ y '' Icc c d → InjOn y (Icc c d) →
      ∃ s ∈ Icc a b, ∃ t ∈ Icc c d, Germ x y s t)
    (bad : (BadPts x y).Finite) : PairRule x y :=
  ⟨conv, run, BadPts x y, bad, fun s t hst hs => by
    by_contra h
    exact hs ⟨s, t, hst, rfl, h⟩⟩

/-- Crossing at most once leaves at most one exceptional point. -/
lemma badPts_subsingleton {x y : ℝ → ℂ} (hy : ∀ t, LocArc y t)
    (h : {q : ℝ × ℝ | XP y x q.1 q.2}.Subsingleton) : (BadPts x y).Subsingleton := by
  have key : ∀ p ∈ BadPts x y, ∃ q ∈ {q : ℝ × ℝ | XP y x q.1 q.2}, p = x q.2 := by
    rintro p ⟨s, t, hst, rfl, hn⟩
    obtain ⟨f, hf⟩ := exists_flat (hy t)
    refine ⟨(t, s), ?_, rfl⟩
    by_contra hx
    refine hn ⟨f.F, ⟨hf.2.1, ?_⟩, noSwitch_of_not_xp hst hf hx⟩
    obtain ⟨N, hN, -, h0⟩ := hf.2.2
    filter_upwards [hN] with u hu using h0 u hu
  intro p hp p' hp'
  obtain ⟨q, hq, rfl⟩ := key p hp
  obtain ⟨q', hq', rfl⟩ := key p' hp'
  rw [h hq hq']

/-! ### Another time -/

/-- `a` runs through the open set `A` increasingly, with inverse `a'`. -/
structure Clock (a a' : ℝ → ℝ) (A : Set ℝ) : Prop where
  cont : Continuous a
  mono : StrictMono a
  range : range a = A
  isOpen : IsOpen A
  inv : ∀ r, a' (a r) = r
  cont' : ContinuousOn a' A

variable {a a' b b' : ℝ → ℝ} {A B : Set ℝ}

lemma Clock.mem (h : Clock a a' A) (r : ℝ) : a r ∈ A := h.range ▸ mem_range_self r

lemma Clock.right (h : Clock a a' A) {s : ℝ} (hs : s ∈ A) : a (a' s) = s := by
  rw [← h.range] at hs
  obtain ⟨r, rfl⟩ := hs
  rw [h.inv]

lemma Clock.mono' (h : Clock a a' A) : StrictMonoOn a' A := fun s hs t ht hst => by
  rw [← h.mono.lt_iff_lt, h.right hs, h.right ht]
  exact hst

lemma germ_congr {x y x' y' : ℝ → ℂ} {s t : ℝ} (hx : x =ᶠ[𝓝 s] x') (hy : y =ᶠ[𝓝 t] y')
    (h : Germ x y s t) : Germ x' y' s t := by
  obtain ⟨ε, hε, σ, hσt, hf⟩ := h
  have hs : s ∈ Icc (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
  have hσ : ContinuousAt σ s := hf.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have h1 : ∀ᶠ r in 𝓝 s, x r = x' r ∧ y (σ r) = y' (σ r) :=
    hx.and ((hσ.tendsto.mono_right (by rw [hσt])).eventually hy)
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
  set e := min ε (d / 2) with he
  have he0 : 0 < e := lt_min hε (half_pos hd)
  have hsub : Icc (s - e) (s + e) ⊆ Icc (s - ε) (s + ε) :=
    Icc_subset_Icc (by linarith [min_le_left ε (d / 2)]) (by linarith [min_le_left ε (d / 2)])
  refine ⟨e, he0, σ, hσt, hf.cont.mono hsub, hf.mono.mono hsub, fun r hr => ?_⟩
  have hr' : dist r s < d := by
    have : e ≤ d / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨h1, h2⟩ := hd' hr'
  rw [← h2, hf.pos r (hsub hr), h1]

lemma germ_comp {x y : ℝ → ℂ} {s t : ℝ} (ha : Continuous a) (ham : StrictMono a) (hb : Clock b b' B)
    (h : Germ x y (a s) (b t)) : Germ (x ∘ a) (y ∘ b) s t := by
  obtain ⟨ε, hε, σ, hσt, hf⟩ := h
  have hσ : ContinuousAt σ (a s) := hf.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have h1 : ∀ᶠ r in 𝓝 s, a r ∈ Ioo (a s - ε) (a s + ε) ∧ σ (a r) ∈ B := by
    refine (ha.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and ?_
    exact (hσ.comp ha.continuousAt).eventually (hb.isOpen.mem_nhds (show σ (a s) ∈ B from hσt ▸ hb.mem t))
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
  have hmem : ∀ r ∈ Icc (s - d / 2) (s + d / 2), a r ∈ Icc (a s - ε) (a s + ε) ∧ σ (a r) ∈ B := fun r hr => by
    have := hd' (y := r) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    exact ⟨Ioo_subset_Icc_self this.1, this.2⟩
  refine ⟨d / 2, half_pos hd, fun r => b' (σ (a r)), ?_, ?_, ?_, fun r hr => ?_⟩
  · show b' (σ (a s)) = t
    rw [hσt, hb.inv]
  · exact hb.cont'.comp (hf.cont.comp ha.continuousOn fun r hr => (hmem r hr).1) fun r hr => (hmem r hr).2
  · intro r hr r' hr' hlt
    exact hb.mono' (hmem r hr).2 (hmem r' hr').2 (hf.mono (hmem r hr).1 (hmem r' hr').1 (ham hlt))
  · show y (b (b' (σ (a r)))) = x (a r)
    rw [hb.right (hmem r hr).2, hf.pos _ (hmem r hr).1]

lemma noSwitch_comp {f : ℝ → ℝ} {r : ℝ} (ha : Continuous a) (ham : StrictMono a) (h : NoSwitch f (a r)) :
    NoSwitch (f ∘ a) r := by
  have hl : Tendsto a (𝓝[<] r) (𝓝[<] (a r)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ha.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun v hv => ham hv)
  have hg : Tendsto a (𝓝[>] r) (𝓝[>] (a r)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ha.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun v hv => ham hv)
  exact ⟨fun c => h.1 ⟨hl.frequently c.1, hg.frequently c.2⟩, fun c => h.2 ⟨hl.frequently c.1, hg.frequently c.2⟩⟩

lemma noSwitch_congr {f g : ℝ → ℝ} {r : ℝ} (e : f =ᶠ[𝓝 r] g) (h : NoSwitch f r) : NoSwitch g r := by
  have key : ∀ (l : Filter ℝ), l ≤ 𝓝 r → ∀ p : ℝ → Prop, (∃ᶠ v in l, p (g v)) → ∃ᶠ v in l, p (f v) :=
    fun l hl p c => (c.and_eventually (e.filter_mono hl)).mono fun v hv => by rw [hv.2]; exact hv.1
  exact ⟨fun c => h.1 ⟨key _ nhdsWithin_le_nhds (0 < ·) c.1, key _ nhdsWithin_le_nhds (· < 0) c.2⟩,
    fun c => h.2 ⟨key _ nhdsWithin_le_nhds (· < 0) c.1, key _ nhdsWithin_le_nhds (0 < ·) c.2⟩⟩

/-- **The pair rule for whole lives.** `f` and `g` are followed for the times of `A` and of `B`, and agree on every
initial part with paths obeying the pair rule. -/
theorem pairRule_life {f g : ℝ → ℂ} (ha : Clock a a' A) (hb : Clock b b' B)
    (h : ∀ S ∈ A, ∀ T ∈ B, ∃ x y : ℝ → ℂ, PairRule x y ∧ (BadPts x y).Subsingleton ∧
      EqOn x f (Iic S) ∧ EqOn y g (Iic T)) : PairRule (f ∘ a) (g ∘ b) := by
  have up : ∀ (C : Set ℝ), IsOpen C → ∀ s ∈ C, ∃ S ∈ C, s < S := fun C hC s hs => by
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (hC.mem_nhds hs) ⟨s + 1, by linarith⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hu
    exact ⟨m, hsub ⟨hm1.le, hm2⟩, hm1⟩
  have near : ∀ {x f : ℝ → ℂ} {a : ℝ → ℝ} {S : ℝ}, Continuous a → EqOn x f (Iic S) → ∀ s, a s < S →
      (x ∘ a) =ᶠ[𝓝 s] (f ∘ a) := fun ha e s hs =>
    (ha.continuousAt.eventually (Iio_mem_nhds hs)).mono fun r hr => e (show _ ≤ _ from le_of_lt hr)
  have near' : ∀ {x f : ℝ → ℂ} {S : ℝ}, EqOn x f (Iic S) → ∀ s, s < S → x =ᶠ[𝓝 s] f := fun e s hs =>
    Filter.eventually_of_mem (Iio_mem_nhds hs) fun r hr => e (mem_Iic.2 (mem_Iio.1 hr).le)
  have pull : ∀ {x y : ℝ → ℂ} {S T : ℝ}, EqOn x f (Iic S) → EqOn y g (Iic T) → ∀ s t, a s < S → b t < T →
      Germ x y (a s) (b t) → Germ (f ∘ a) (g ∘ b) s t := fun ex ey s t hs ht hg =>
    germ_congr (near ha.cont ex s hs) (near hb.cont ey t ht) (germ_comp ha.cont ha.mono hb hg)
  have push : ∀ {x y : ℝ → ℂ} {S T : ℝ}, EqOn x f (Iic S) → EqOn y g (Iic T) → ∀ s t, a s < S → b t < T →
      Germ (f ∘ a) (g ∘ b) s t → Germ x y (a s) (b t) := by
    intro x y S T ex ey s t hs ht hg
    have h1 : Germ (x ∘ a) (y ∘ b) s t :=
      germ_congr (near ha.cont ex s hs).symm (near hb.cont ey t ht).symm hg
    have h2 := germ_comp (x := x ∘ a) (y := y ∘ b) (a := a') (s := a s) (t := b t) (b := b') (b' := b)
      (B := univ)
    -- the inverse clocks, on the ranges
    obtain ⟨ε, hε, σ, hσt, hf⟩ := h1
    have hsA : s ∈ Icc (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    have hA : ∀ᶠ r in 𝓝 (a s), r ∈ A ∧ a' r ∈ Ioo (s - ε) (s + ε) := by
      refine (show ∀ᶠ r in 𝓝 (a s), r ∈ A from ha.isOpen.mem_nhds (ha.mem s)).and ((ha.cont'.continuousAt (ha.isOpen.mem_nhds (ha.mem s))).eventually ?_)
      rw [ha.inv]
      exact Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 hA
    have hmem : ∀ r ∈ Icc (a s - d / 2) (a s + d / 2), r ∈ A ∧ a' r ∈ Icc (s - ε) (s + ε) := fun r hr => by
      have := hd' (y := r) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      exact ⟨this.1, Ioo_subset_Icc_self this.2⟩
    refine ⟨d / 2, half_pos hd, fun r => b (σ (a' r)), ?_, ?_, ?_, fun r hr => ?_⟩
    · show b (σ (a' (a s))) = b t
      rw [ha.inv, hσt]
    · exact hb.cont.comp_continuousOn (hf.cont.comp (ha.cont'.mono fun r hr => (hmem r hr).1)
        fun r hr => (hmem r hr).2)
    · intro r hr r' hr' hlt
      exact hb.mono (hf.mono (hmem r hr).2 (hmem r' hr').2 (ha.mono' (hmem r hr).1 (hmem r' hr').1 hlt))
    · have := hf.pos _ (hmem r hr).2
      simp only [Function.comp_apply] at this ⊢
      rw [this, ha.right (hmem r hr).1]
  refine pairRule_of_bad (fun J hJ => ⟨fun s1 h1 s2 h2 s hs => ?_⟩) (fun c d e k hcd hek hsub hinj => ?_) ?_
  · obtain ⟨t1, ht1, g1⟩ := h1
    obtain ⟨t2, ht2, g2⟩ := h2
    obtain ⟨S, hS, hsS⟩ := up A ha.isOpen _ (ha.mem s2)
    obtain ⟨T, hT, htT⟩ := up B hb.isOpen _ (hb.mem (max t1 t2))
    obtain ⟨x, y, hp, -, ex, ey⟩ := h S hS T hT
    have l1 : a s1 < S := (ha.mono.monotone (hs.1.trans hs.2)).trans_lt hsS
    have l : a s < S := (ha.mono.monotone hs.2).trans_lt hsS
    have m1 : b t1 < T := (hb.mono.monotone (le_max_left _ _)).trans_lt htT
    have m2 : b t2 < T := (hb.mono.monotone (le_max_right _ _)).trans_lt htT
    set J' := b '' (J ∩ Iic (max t1 t2)) with hJ'
    have hJo : J'.OrdConnected := by
      have : IsPreconnected (J ∩ Iic (max t1 t2)) := (hJ.inter ordConnected_Iic).isPreconnected
      exact (this.image b hb.cont.continuousOn).ordConnected
    have mem : ∀ t ∈ J, t ≤ max t1 t2 → b t ∈ J' := fun t ht hle => mem_image_of_mem b ⟨ht, hle⟩
    have key := (hp.conv J' hJo).out
      (show a s1 ∈ {s | ∃ t ∈ J', Germ x y s t} from
        ⟨b t1, mem t1 ht1 (le_max_left _ _), push ex ey s1 t1 l1 m1 g1⟩)
      (show a s2 ∈ {s | ∃ t ∈ J', Germ x y s t} from
        ⟨b t2, mem t2 ht2 (le_max_right _ _), push ex ey s2 t2 hsS m2 g2⟩)
      ⟨ha.mono.monotone hs.1, ha.mono.monotone hs.2⟩
    obtain ⟨_, ⟨t, ⟨ht, hle⟩, rfl⟩, gg⟩ := key
    exact ⟨t, ht, pull ex ey s t l ((hb.mono.monotone hle).trans_lt htT) gg⟩
  · obtain ⟨S, hS, hsS⟩ := up A ha.isOpen _ (ha.mem d)
    obtain ⟨T, hT, htT⟩ := up B hb.isOpen _ (hb.mem k)
    obtain ⟨x, y, hp, -, ex, ey⟩ := h S hS T hT
    have lx : ∀ r ∈ Icc (a c) (a d), x r = f r := fun r hr => ex (show r ≤ S from hr.2.trans hsS.le)
    have ly : ∀ r ∈ Icc (b e) (b k), y r = g r := fun r hr => ey (show r ≤ T from hr.2.trans htT.le)
    have img : ∀ {a a' : ℝ → ℝ} {A : Set ℝ}, Clock a a' A → ∀ c d, c ≤ d → a '' Icc c d = Icc (a c) (a d) :=
      fun {a a' A} ha c d hcd => Subset.antisymm ha.mono.monotone.image_Icc_subset
        (intermediate_value_Icc hcd ha.cont.continuousOn)
    have s1 : x '' Icc (a c) (a d) ⊆ y '' Icc (b e) (b k) := by
      rw [image_congr lx, image_congr ly, ← img ha c d hcd.le, ← img hb e k hek.le, ← image_comp,
        ← image_comp]
      exact hsub
    have s2 : InjOn y (Icc (b e) (b k)) := by
      intro r hr r' hr' he
      rw [ly r hr, ly r' hr'] at he
      rw [← img hb e k hek.le] at hr hr'
      obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨q', hq', rfl⟩ := hr'
      rw [hinj hq hq' he]
    obtain ⟨s, hs, t, ht, gg⟩ := hp.run _ _ _ _ (ha.mono hcd) (hb.mono hek) s1 s2
    rw [← img ha c d hcd.le] at hs
    rw [← img hb e k hek.le] at ht
    obtain ⟨s', hs', rfl⟩ := hs
    obtain ⟨t', ht', rfl⟩ := ht
    exact ⟨s', hs', t', ht', pull ex ey s' t' ((ha.mono.monotone hs'.2).trans_lt hsS)
      ((hb.mono.monotone ht'.2).trans_lt htT) gg⟩
  · refine (show (BadPts (f ∘ a) (g ∘ b)).Subsingleton from ?_).finite
    rintro p ⟨s, t, hst, rfl, hn⟩ p' ⟨s', t', hst', rfl, hn'⟩
    obtain ⟨S, hS, hsS⟩ := up A ha.isOpen _ (ha.mem (max s s'))
    obtain ⟨T, hT, htT⟩ := up B hb.isOpen _ (hb.mem (max t t'))
    obtain ⟨x, y, hp, hb1, ex, ey⟩ := h S hS T hT
    have key : ∀ s t, a s < S → b t < T → f (a s) = g (b t) →
        (¬∃ F : ℂ ≃ₜ ℂ, Flat F (g ∘ b) t ∧ NoSwitch (fun u => (F ((f ∘ a) u)).im) s) → f (a s) ∈ BadPts x y := by
      intro s t hs ht he hn
      have e1 : x (a s) = f (a s) := ex (show a s ≤ S from hs.le)
      refine ⟨a s, b t, by rw [e1, ey (show b t ≤ T from ht.le), he], e1, fun ⟨F, hF, hns⟩ => hn ⟨F, ⟨?_, ?_⟩, ?_⟩⟩
      · have := hF.1
        rwa [ey (show b t ≤ T from ht.le)] at this
      · exact (near hb.cont ey t ht).mp ((hb.cont.tendsto t).eventually hF.2 |>.mono fun u h1 h2 => by
          rw [← h2]; exact h1)
      · refine noSwitch_congr ?_ (noSwitch_comp ha.cont ha.mono hns)
        exact (near ha.cont ex s hs).mono fun u hu => by
          show (F ((x ∘ a) u)).im = (F ((f ∘ a) u)).im
          rw [hu]
    have l : ∀ u, u = s ∨ u = s' → a u < S := fun u hu =>
      (ha.mono.monotone (by rcases hu with rfl | rfl <;> simp)).trans_lt hsS
    have m : ∀ u, u = t ∨ u = t' → b u < T := fun u hu =>
      (hb.mono.monotone (by rcases hu with rfl | rfl <;> simp)).trans_lt htT
    exact hb1 (key s t (l _ (Or.inl rfl)) (m _ (Or.inl rfl)) hst hn)
      (key s' t' (l _ (Or.inr rfl)) (m _ (Or.inr rfl)) hst' hn')

/-! ### Another coordinate in the plane -/

/-- Near a point, `w ↦ (w - z₀)⁻¹` is a homeomorphism of the whole plane. -/
lemma exists_homeo_near_inv {p z₀ : ℂ} (hp : p ≠ z₀) : ∃ H : ℂ ≃ₜ ℂ, ∀ᶠ w in 𝓝 p, H w = (w - z₀)⁻¹ := by
  have h0 : p - z₀ ≠ 0 := sub_ne_zero.2 hp
  set D : ℂ := -((p - z₀) ^ 2)⁻¹ with hD
  have hD0 : D ≠ 0 := neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ h0))
  have hd : HasStrictDerivAt (fun w : ℂ => (w - z₀)⁻¹) D p := by
    have := (hasStrictDerivAt_inv h0).comp p ((hasStrictDerivAt_id p).sub_const z₀)
    rw [mul_one] at this
    exact this
  set L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 D hD0) with hL
  have hd' : HasStrictFDerivAt (fun w : ℂ => (w - z₀)⁻¹) (L : ℂ →L[ℂ] ℂ) p := by
    have e : (L : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ D := by
      ext
      simp [hL]
    rw [e]
    exact hd.hasStrictFDerivAt
  set N := ‖(L.symm : ℂ →L[ℂ] ℂ)‖₊ with hN
  have hN0 : 0 < N := by
    rw [hN, pos_iff_ne_zero, Ne, nnnorm_eq_zero]
    intro h
    have : (L.symm : ℂ →L[ℂ] ℂ) 1 = 0 := by rw [h]; rfl
    exact one_ne_zero (L.symm.injective (this.trans (map_zero L.symm).symm))
  set C := lipschitzExtensionConstant ℂ with hC
  have hC0 : 0 < C := lipschitzExtensionConstant_pos ℂ
  set c : NNReal := (2 * C * N)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (mul_pos (mul_pos two_pos hC0) hN0)
  obtain ⟨s, hs, happ⟩ := hd'.approximates_deriv_on_nhds (c := c) (Or.inr hc0)
  have hlip := happ.lipschitzOnWith
  obtain ⟨g, hg, heq⟩ := hlip.extend_finite_dimension
  have happ' : ApproximatesLinearOn (fun w => L w + g w) (L : ℂ →L[ℂ] ℂ) univ (C * c) := by
    refine LipschitzOnWith.approximatesLinearOn ?_
    have : (fun w => L w + g w) - ⇑(L : ℂ →L[ℂ] ℂ) = g := by
      funext w
      simp
    rw [this]
    exact hg.lipschitzOnWith
  have hsmall : Subsingleton ℂ ∨ C * c < N⁻¹ := by
    refine Or.inr ?_
    have e : C * c = N⁻¹ / 2 := by
      rw [hc, mul_inv, mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_comm C (2 : NNReal)⁻¹,
        mul_assoc (2 : NNReal)⁻¹ C, mul_inv_cancel₀ hC0.ne', mul_one, mul_comm]
    rw [e]
    exact NNReal.half_lt_self (inv_ne_zero hN0.ne')
  refine ⟨happ'.toHomeomorph _ hsmall, ?_⟩
  filter_upwards [hs] with w hw
  show L w + g w = (w - z₀)⁻¹
  rw [← heq hw]
  simp

/-- The pair rule in the coordinate `w ↦ (w - z₀)⁻¹`, for paths which miss `z₀`. -/
theorem pairRule_inv {x y : ℝ → ℂ} {z₀ : ℂ} (h : PairRule x y) (hx : Continuous x) (hy : Continuous y)
    (hx0 : ∀ s, x s ≠ z₀) : PairRule (fun s => (x s - z₀)⁻¹) (fun s => (y s - z₀)⁻¹) := by
  have inj : Function.Injective (fun w : ℂ => (w - z₀)⁻¹) := fun u v e => sub_left_injective (inv_injective e)
  have germ : ∀ s t, Germ (fun s => (x s - z₀)⁻¹) (fun s => (y s - z₀)⁻¹) s t ↔ Germ x y s t := by
    intro s t
    constructor
    · rintro ⟨ε, hε, σ, h0, hf⟩
      exact ⟨ε, hε, σ, h0, hf.cont, hf.mono, fun r hr => inj (hf.pos r hr)⟩
    · rintro ⟨ε, hε, σ, h0, hf⟩
      exact ⟨ε, hε, σ, h0, hf.cont, hf.mono, fun r hr => by simp only [hf.pos r hr]⟩
  obtain ⟨Bad, hBad, hturn⟩ := h.turn
  refine ⟨fun J hJ => ?_, fun a b c d hab hcd hsub hinj => ?_, (fun w => (w - z₀)⁻¹) '' Bad, hBad.image _,
    fun s t hst hs => ?_⟩
  · simp only [germ]
    exact h.conv J hJ
  · have hsub' : x '' Icc a b ⊆ y '' Icc c d := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨q, hq, e⟩ := hsub ⟨r, hr, rfl⟩
      exact ⟨q, hq, inj e⟩
    obtain ⟨s, hs, t, ht, g⟩ := h.run a b c d hab hcd hsub' fun u hu v hv e =>
      hinj hu hv (by simp only [e])
    exact ⟨s, hs, t, ht, (germ s t).2 g⟩
  · have e : x s = y t := inj hst
    obtain ⟨F, hF, hns⟩ := hturn s t e fun c => hs ⟨_, c, rfl⟩
    obtain ⟨H, hH⟩ := exists_homeo_near_inv (hx0 s)
    have hHs : H (x s) = (x s - z₀)⁻¹ := hH.self_of_nhds
    have h1 : ∀ᶠ u in 𝓝 t, H (y u) = (y u - z₀)⁻¹ := hy.continuousAt.eventually (e ▸ hH)
    have h2 : ∀ᶠ u in 𝓝 s, H (x u) = (x u - z₀)⁻¹ := hx.continuousAt.eventually hH
    refine ⟨H.symm.trans F, ⟨?_, ?_⟩, ?_⟩
    · show F (H.symm ((y t - z₀)⁻¹)) = 0
      rw [← e, ← hHs, H.symm_apply_apply, e, hF.1]
    · filter_upwards [hF.2, h1] with u hu hu'
      show (F (H.symm ((y u - z₀)⁻¹))).im = 0
      rw [← hu', H.symm_apply_apply, hu]
    · refine noSwitch_congr (h2.mono fun u hu => ?_) hns
      show (F (x u)).im = (F (H.symm ((x u - z₀)⁻¹))).im
      rw [← hu, H.symm_apply_apply]

end IGBlueprint.PrintedIV.OneSidedPaths
