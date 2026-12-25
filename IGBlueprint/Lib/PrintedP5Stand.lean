import IGBlueprint.Lib.PrintedP5JumpLine
import IGBlueprint.Lib.PrintedP5Near
import IGBlueprint.Lib.PrintedP5Differ
import IGBlueprint.Lib.PrintedP5Free

/-!
# IG IV, Theorem 1.7: the mean of the line at one stopping time

`Jumps … S N`: the functions of the rays of two samples with the same line up to the size `S` differ at the line by `N P`.
There is only one such `N` (`Jumps.unique`), and the integers add up (`Jumps.add`).

`Stand` adds to a sample a function `V₀`: the mean of the line stopped at the size `T`. It has the values of the rays at
common banks. The places at which both stopped lines are one simple arc are dense, and there the functions `V₀` of two
samples differ by the same `N P` (`free_places`). So `N` is read from the means alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)

/-- If `S` lies on an arc near the arc, and contains the arc, then so does any set between the arc and `S`. -/
theorem Own.arcAt {x : ℝ → ℂ} {a b m : ℝ} {S K : Set ℂ} (h : Own x a b S) (hc : ContinuousOn x (Icc a b))
    (hi : InjOn x (Icc a b)) (hK : x '' Icc a b ⊆ K) (hS : K ⊆ S) (hm : m ∈ Ioo a b) : ArcAt K x m := by
  obtain ⟨O, hO, h1, h2⟩ := h
  refine ⟨a, b, hm, hc, hi, ?_⟩
  filter_upwards [hO.mem_nhds (h1 (mem_image_of_mem x hm))] with y hy
  exact ⟨fun h3 => image_mono Ioo_subset_Icc_self (h2 ⟨hS h3, hy⟩), fun h3 => hK h3⟩

section Clock

variable {a a' : OffRay} {S : ℝ}

theorem offTime_pos (ha : Arcy a) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) : 0 < offTime a S := by
  have h := (offTime_least ha.1 hs).1
  refine h.1.lt_of_ne fun h0 => hS.ne ?_
  rw [← h.2, ← h0, size_start ha.1]

/-- The clock of the second line at a time inside the first. -/
theorem clock_mem (ha : Arcy a) (ha' : Arcy a') (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (he : offStopped a S = offStopped a' S) {t : ℝ} (ht : t ∈ Ioo 0 (offTime a S)) :
    offTime a' (a.size t) ∈ Ioo 0 (offTime a' S) ∧ a'.size (offTime a' (a.size t)) = a.size t := by
  have hs' := reached_of_eq ha.1 hS hs he
  have h1 : 0 < a.size t := (size_start ha.1).symm.trans_lt (size_lt ha le_rfl ht.1)
  have h2 : a.size t < S := (size_lt ha ht.1.le ht.2).trans_eq (offTime_least ha.1 hs).1.2
  have h3 := time_mem ha' hs' ⟨h1.le, h2.le⟩
  refine ⟨⟨h3.1.1.lt_of_ne fun h => ?_, h3.1.2.lt_of_ne fun h => ?_⟩, h3.2⟩
  · rw [← h, size_start ha'.1] at h3
    exact h1.ne h3.2
  · rw [h, (offTime_least ha'.1 hs').1.2] at h3
    exact h2.ne h3.2.symm

/-- Lines which are the same up to a size are the same up to each smaller size. -/
theorem stopped_mono (ha : Arcy a) (ha' : Arcy a') (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) (hS : 0 < S)
    (he : offStopped a S = offStopped a' S) {q : ℝ} (hq : 0 ≤ q) (hqS : q ≤ S) : offStopped a q = offStopped a' q := by
  obtain ⟨cut, -, h⟩ := exists_cut hq
  rw [h a ha.1 S hqS hs, h a' ha'.1 S hqS (reached_of_eq ha.1 hS hs he), he]

end Clock

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {w : ℂ}
  {U : Window} {h h' h'' : Fld U} {a a' a'' : OffRay} {K K' K'' : Lbl → Set ℂ} {V V' V'' : Lbl → ℂ → ℝ} {S T T' : ℝ}
  {V₀ V₀' : ℂ → ℝ}

/-- The functions of the rays which cover the two lines at the points of one size below `S` differ there by `N P`. -/
def Jumps (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h h' : Fld U) (a a' : OffRay) (K : Lbl → Set ℂ) (V V' : Lbl → ℂ → ℝ) (S : ℝ) (N : ℤ) : Prop :=
  ∀ t ∈ Ioo 0 (offTime a S), ∀ α α', Sees hk hG F φ w h a.u t α → Sees hk hG F φ w h' a'.u (offTime a' (a.size t)) α' →
    Tendsto (fun z => V α z - V' α' z) (𝓝[(K α)ᶜ] (Complex.exp (a.u t))) (𝓝 (N * (sd p.q).r))

theorem Jumps.mono {N : ℤ} (H : Jumps hk hG F φ w h h' a a' K V V' S N) (ha : Arcy a)
    (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) {q : ℝ} (hq : 0 ≤ q) (hqS : q ≤ S) :
    Jumps hk hG F φ w h h' a a' K V V' q N := fun t ht =>
  H t ⟨ht.1, ht.2.trans_le (time_mem ha hs ⟨hq, hqS⟩).1.2⟩

/-- The ray of the second sample, seen on the path of the first. -/
theorem sees_move (ha : Arcy a) (ha' : Arcy a') (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (he : offStopped a S = offStopped a' S) {t : ℝ} (ht : t ∈ Ioo 0 (offTime a S)) {α : Lbl}
    (H : Sees hk hG F φ w h' a'.u (offTime a' (a.size t)) α) : Sees hk hG F φ w h' a.u t α := by
  obtain ⟨g, v, H⟩ := H
  exact ⟨g, v, H.move (follow ha ha' hS hs he) ht⟩

theorem Jumps.unique {N N' : ℤ} (H : Jumps hk hG F φ w h h' a a' K V V' S N)
    (H' : Jumps hk hG F φ w h h' a a' K V V' S N') (s : Sample hk hG F φ w h K V) (c : ClearLine hk hG F φ w h a)
    (c' : ClearLine hk hG F φ w h' a') (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (he : offStopped a S = offStopped a' S) : N = N' := by
  have h0 := offTime_pos c.arcy hS hs
  have ht : offTime a S / 2 ∈ Ioo 0 (offTime a S) := ⟨by linarith, by linarith⟩
  obtain ⟨α, hα⟩ := c.sees _ ht.1
  obtain ⟨α', hα'⟩ := c'.sees _ (clock_mem c.arcy c'.arcy hS hs he ht).1.1
  have := (s.arc hα).neBot
  have h1 := tendsto_nhds_unique (H _ ht α α' hα hα') (H' _ ht α α' hα hα')
  exact Int.cast_injective (mul_right_cancel₀ (N21_2.seed_r_pos (good hk)).ne' h1)

theorem Jumps.add {N N' : ℤ} (H : Jumps hk hG F φ w h h' a a' K V V' S N)
    (H' : Jumps hk hG F φ w h' h'' a' a'' K' V' V'' S N') (s : Sample hk hG F φ w h K V)
    (s' : Sample hk hG F φ w h' K' V') (c : ClearLine hk hG F φ w h a) (c' : ClearLine hk hG F φ w h' a')
    (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) (he : offStopped a S = offStopped a' S) :
    Jumps hk hG F φ w h h'' a a'' K V V'' S (N + N') := fun t ht α α'' hα hα'' => by
  have hθ := clock_mem c.arcy c'.arcy hS hs he ht
  obtain ⟨α', hα'⟩ := c'.sees _ hθ.1.1
  have h1 := H t ht α α' hα hα'
  have h2 := H' _ hθ.1 α' α'' hα' (by rwa [hθ.2])
  have hpt : Complex.exp (a'.u (offTime a' (a.size t))) = Complex.exp (a.u t) :=
    congrArg Complex.exp ((follow c.arcy c'.arcy hS hs he).pos t (Ioo_subset_Icc_self ht))
  have e : 𝓝[(K' α')ᶜ] (Complex.exp (a.u t)) = 𝓝[(K α)ᶜ] (Complex.exp (a.u t)) :=
    off_congr ((s'.arc (sees_move c.arcy c'.arcy hS hs he ht hα')).same (s.arc hα))
  rw [hpt, e] at h2
  have h3 := h1.add h2
  rw [← add_mul, ← Int.cast_add] at h3
  exact h3.congr fun z => by ring

/-- A sample with its line `a`, and a function `V₀` with the values of the rays at the line stopped at the size `T`. -/
structure Stand (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : Fld U) (a : OffRay) (T : ℝ) (K : Lbl → Set ℂ) (V : Lbl → ℂ → ℝ) (V₀ : ℂ → ℝ) : Prop where
  sample : Sample hk hG F φ w h K V
  clear : ClearLine hk hG F φ w h a
  pos : 0 < T
  reach : ∃ t : ℝ, 0 ≤ t ∧ a.size t = T
  common : ∀ α : Lbl, α.good w U → ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
    (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ offSet (offStopped a T) ∩ K α) →
    MapsTo f (halfDisk R) ((points U \ offSet (offStopped a T)) ∩ (points U \ K α)) →
      ∀ y ∈ Ioo (-R) R, Tendsto (fun x => V₀ (f x) - V α (f x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

theorem Stand.closed (s : Stand hk hG F φ w h a T K V V₀) : IsClosed (offSet (offStopped a T)) := by
  rw [offSet_stopped s.clear.arcy.1]
  exact (isCompact_Icc.image (Complex.continuous_exp.comp s.clear.arcy.1)).isClosed

/-- **Free places.** Two samples have the same line up to the size `S`, and their means are taken at sizes `T`, `T'` not
below `S`. Near each time there is an interval of times at which the two means differ by `N P`. -/
theorem free_places (s : Stand hk hG F φ w h a T K V V₀) (s' : Stand hk hG F φ w h' a' T' K' V' V₀') (hS : 0 < S)
    (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) (he : offStopped a S = offStopped a' S) (hT : S ≤ T) (hT' : S ≤ T') {N : ℤ}
    (H : Jumps hk hG F φ w h h' a a' K V V' S N) {t d : ℝ} (ht : t ∈ Ioo 0 (offTime a S)) (hd : 0 < d) :
    ∃ b c, b < c ∧ Icc b c ⊆ Ioo (t - d) (t + d) ∩ Ioo 0 (offTime a S) ∧ ∀ m ∈ Ioo b c,
      FreeAt (points U) (Complex.exp (a.u m)) (offSet (offStopped a T)) (offSet (offStopped a' T')) V₀ V₀'
        (N * (sd p.q).r) := by
  have ha := s.clear.arcy
  have ha' := s'.clear.arcy
  set x : ℝ → ℂ := fun m => Complex.exp (a.u m) with hx
  have hxc : Continuous x := Complex.continuous_exp.comp ha.1
  have hxc' : Continuous fun m => Complex.exp (a'.u m) := Complex.continuous_exp.comp ha'.1
  obtain ⟨e, he0, -, hi⟩ := ha.2 t ht.1
  -- a short arc round `t`
  obtain ⟨r, hr, hr1⟩ := exists_between (lt_min he0 (lt_min hd (lt_min ht.1 (sub_pos.2 ht.2))))
  have r1 := hr1.trans_le (min_le_left _ _)
  have r2 := hr1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have r3 := hr1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r4 := hr1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hi' : InjOn x (Icc (t - r) (t + r)) := InjOn.mono (Icc_subset_Icc (by linarith) (by linarith)) hi
  -- both stopped lines are thin
  have k1 : offSet (offStopped a T) = x '' Icc 0 (offTime a T) := offSet_stopped ha.1 T
  have k2 : offSet (offStopped a' T') = (fun m => Complex.exp (a'.u m)) '' Icc 0 (offTime a' T') := offSet_stopped ha'.1 T'
  have hthin : Thin x (offSet (offStopped a T) ∪ offSet (offStopped a' T')) := by
    rw [k1, k2]
    exact (thin_line hxc hxc ha.2 _).union hxc (thin_line hxc hxc' ha'.2 _)
  obtain ⟨b, c, hb, hbc, hc, hown⟩ := hthin (t - r) (t + r) (by linarith) hi'
  have hsub : ∀ m ∈ Icc b c, m ∈ Ioo (t - d) (t + d) ∩ Ioo 0 (offTime a S) := fun m hm =>
    ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, by linarith [hm.1], by linarith [hm.2]⟩
  have hibc : InjOn x (Icc b c) := hi'.mono (Icc_subset_Icc hb.le hc.le)
  have hf := follow ha ha' hS hs he
  have hfT := (time_mem ha s.reach ⟨hS.le, hT⟩).1.2
  have hfT' := (time_mem ha' s'.reach ⟨hS.le, hT'⟩).1.2
  have g1 : x '' Icc b c ⊆ offSet (offStopped a T) := by
    rw [k1]
    exact image_mono fun m hm => ⟨(hsub m hm).2.1.le, (hsub m hm).2.2.le.trans hfT⟩
  have g2 : x '' Icc b c ⊆ offSet (offStopped a' T') := by
    rw [k2]
    rintro _ ⟨m, hm, rfl⟩
    have h1 := clock_mem ha ha' hS hs he (hsub m hm).2
    exact ⟨_, ⟨h1.1.1.le, h1.1.2.le.trans hfT'⟩, congrArg Complex.exp (hf.pos m (Ioo_subset_Icc_self (hsub m hm).2))⟩
  refine ⟨b, c, hbc, hsub, fun m hm => ?_⟩
  have hmS := (hsub m (Ioo_subset_Icc_self hm)).2
  have A : ArcAt (offSet (offStopped a T)) x m := hown.arcAt hxc.continuousOn hibc g1 subset_union_left hm
  have A' : ArcAt (offSet (offStopped a' T')) x m := hown.arcAt hxc.continuousOn hibc g2 subset_union_right hm
  obtain ⟨α, hα⟩ := s.clear.sees m hmS.1
  obtain ⟨α', hα'⟩ := s'.clear.sees _ (clock_mem ha ha' hS hs he hmS).1.1
  have hU : x m ∈ points U := s.clear.inU m
  have hUn : points U ∈ 𝓝 (x m) := U.isOpen.mem_nhds hU
  have B := s.sample.arc hα
  have B' := s'.sample.arc (sees_move ha ha' hS hs he hmS hα')
  have c1 := common_at hUn A B (s.common α hα.good)
  have c2 := common_at hUn A' B' (s'.common α' hα'.good)
  have c3 := H m hmS α α' hα hα'
  have e1 : 𝓝[(offSet (offStopped a T) ∪ offSet (offStopped a' T'))ᶜ] (x m) = 𝓝[(offSet (offStopped a T))ᶜ] (x m) :=
    off_congr ((A.same A').mono fun y hy => ⟨fun h1 => h1.elim id hy.2, Or.inl⟩)
  have e2 : 𝓝[(offSet (offStopped a' T'))ᶜ] (x m) = 𝓝[(offSet (offStopped a T))ᶜ] (x m) := off_congr (A'.same A)
  have e3 : 𝓝[(K α)ᶜ] (x m) = 𝓝[(offSet (offStopped a T))ᶜ] (x m) := off_congr (B.same A)
  rw [e2] at c2
  have c3' : Tendsto (fun z => V α z - V' α' z) (𝓝[(offSet (offStopped a T))ᶜ] (x m)) (𝓝 (N * (sd p.q).r)) := e3 ▸ c3
  refine ⟨hU, ?_, ?_⟩
  · rw [e1]
    exact A.neBot
  · rw [e1]
    have h1 := (c1.add c3').sub c2
    rw [zero_add, sub_zero] at h1
    exact h1.congr fun z => by ring

end IGBlueprint.PrintedP5
