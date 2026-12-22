import IGBlueprint.Lib.N29_13FinLoop
import IGBlueprint.Lib.N29_13FinFam

/-!
# Node 29.13: the phase of ordinary rays along a loop in the log plane

`ℓ` is a logarithm of the secants of `z` on `[a, b]`. `Ph`: the passage `c` follows `exp ∘ z` near the time `t`, and its
argument is the argument read from `ℓ`, up to `N` turns. `exists_ph`: there is such an `N`. `Ph.near`: `N` is locally
constant. `ph_unique`: two passages with a matched past or future have the same `N`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N27_1Fin (argOf_im)
open IGBlueprint.Lib.N27_1Q5 (argOf_expTurn expTurn_cont)

variable {z : ℝ → ℂ} {ℓ : ℝ × ℝ → ℂ} {a b : ℝ} {c c' : Passage} {k t v v' : ℝ} {N N' : ℤ}

/-- The argument of the secants of `exp ∘ z`. -/
def yarg (z : ℝ → ℂ) (ℓ : ℝ × ℝ → ℂ) (r r' : ℝ) : ℝ := (ℓ (r, r')).im + expTurn (z r) (z r')

/-- The passage `c` follows `exp ∘ z` at time `t` with the phase `N`. -/
def Ph (z : ℝ → ℂ) (ℓ : ℝ × ℝ → ℂ) (a b : ℝ) (c : Passage) (t v : ℝ) (N : ℤ) : Prop :=
  ∃ δ > 0, ∃ σ : ℝ → ℝ, σ t = v ∧ Fol (ex z) c.pos (t - δ) (t + δ) σ ∧
    ∀ r r', a ≤ r → r < r' → r' ≤ b → r ∈ Icc (t - δ) (t + δ) → r' ∈ Icc (t - δ) (t + δ) →
      c.arg (σ r) (σ r') = yarg z ℓ r r' + fullTurn * N

theorem dd_exp_mul {u w : ℂ} (h : u ≠ w) :
    (w - u) * N4_2.dd Complex.exp u w = Complex.exp w - Complex.exp u := by
  unfold N4_2.dd
  rw [ite_eq_right h]
  have := sub_ne_zero.2 h
  field_simp
  ring

theorem exists_ph (hab : a < b) (hz : ContinuousAt z t) (hc : ContinuousOn z (Icc a b)) (ht : t ∈ Icc a b)
    (hℓ : ContinuousOn ℓ (Dom a b)) (heℓ : ∀ q ∈ Dom a b, Complex.exp (ℓ q) = z q.2 - z q.1)
    (hca : c.localArc v) (hg : Germ (ex z) c.pos t v) : ∃ N, Ph z ℓ a b c t v N := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := hg
  obtain ⟨d, hd, -, -, -, hs1, hs2⟩ := hca
  have hσc : ContinuousAt σ t := hσ.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have e1 : ∀ᶠ r in 𝓝 t, σ r ∈ Icc (v - d) (v + d) :=
    hσc.eventually (by rw [h0]; exact Icc_mem_nhds (by linarith) (by linarith))
  have e2 : ∀ᶠ r in 𝓝 t, z r ∈ ball (z t) 1 := hz.eventually (ball_mem_nhds _ one_pos)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e2)
  set δ := min (min ε (η / 2)) ((b - a) / 4) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε (by linarith)) (by linarith)
  have hδ1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ (b - a) / 4 := min_le_right _ _
  have hσ' : Fol (ex z) c.pos (t - δ) (t + δ) σ := hσ.mono' (by linarith) (by linarith)
  have hnear : ∀ r ∈ Icc (t - δ) (t + δ), σ r ∈ Icc (v - d) (v + d) ∧ z r ∈ ball (z t) 1 := fun r hr =>
    hball r (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  set J := Icc a b ∩ Icc (t - δ) (t + δ) with hJ
  set S := secantDomain J with hS
  have hconv : Convex ℝ S := convex_secant ((convex_Icc _ _).inter (convex_Icc _ _))
  have hdom : ∀ q ∈ S, q ∈ Dom a b := fun q ⟨h1, h2, h3⟩ =>
    ⟨h1.1.1, h3, h2.1.2, by linarith [h1.2.1, h2.2.2]⟩
  have hne : S.Nonempty := by
    rcases lt_or_ge t b with h | h
    · exact ⟨(t, min b (t + δ)), ⟨ht, by linarith, by linarith⟩, ⟨⟨le_min hab.le (by linarith [ht.1]), min_le_left _ _⟩,
        le_min (by linarith) (by linarith), min_le_right _ _⟩, lt_min h (by linarith)⟩
    · have htb : t = b := le_antisymm ht.2 h
      exact ⟨(t - δ, t), ⟨⟨by linarith, by linarith⟩, le_rfl, by linarith⟩, ⟨ht, by linarith, by linarith⟩,
        by show t - δ < t; linarith⟩
  have him : ∀ q ∈ S, |(z q.2 - z q.1).im| < π := fun q ⟨h1, h2, h3⟩ => by
    have d1 := (hnear _ h1.2).2
    have d2 := (hnear _ h2.2).2
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    rw [← dist_eq_norm]
    have := dist_triangle_right (z q.2) (z q.1) (z t)
    rw [mem_ball] at d1 d2
    linarith [Real.pi_gt_three]
  have hmaps : ∀ q ∈ S, (σ q.1, σ q.2) ∈ secantDomain (Icc (v - d) (v + d)) := fun q ⟨h1, h2, h3⟩ =>
    ⟨(hnear _ h1.2).1, (hnear _ h2.2).1, hσ'.mono h1.2 h2.2 h3⟩
  have c1 : ContinuousOn (fun q : ℝ × ℝ => σ q.1) S := hσ'.cont.comp continuousOn_fst fun q hq => hq.1.2
  have c2 : ContinuousOn (fun q : ℝ × ℝ => σ q.2) S := hσ'.cont.comp continuousOn_snd fun q hq => hq.2.1.2
  have c3 : ContinuousOn (fun q : ℝ × ℝ => z q.1) S := hc.comp continuousOn_fst fun q hq => hq.1.1
  have c4 : ContinuousOn (fun q : ℝ × ℝ => z q.2) S := hc.comp continuousOn_snd fun q hq => hq.2.1.1
  obtain ⟨N, hN⟩ := lift_const (f := fun q => c.arg (σ q.1) (σ q.2)) (g := fun q => yarg z ℓ q.1 q.2)
    (B := fun q => ex z q.2 - ex z q.1) hconv.isPreconnected hne
    (hs1.comp (c1.prodMk c2) hmaps)
    ((Complex.continuous_im.comp_continuousOn (hℓ.mono hdom)).add (expTurn_cont c3 c4 him))
    (fun q hq => by
      have := hs2 _ (hmaps q hq)
      rwa [hσ'.pos _ hq.1.2, hσ'.pos _ hq.2.1.2] at this)
    (fun q hq => by
      have h1 := argOf_im (heℓ q (hdom q hq))
      have h2 := N32_1Fin.argOf_mul h1 (argOf_expTurn (him q hq))
      have hne' : z q.1 ≠ z q.2 := fun h => h1.1 (sub_eq_zero.2 h.symm)
      rwa [dd_exp_mul hne'] at h2)
  exact ⟨N, δ, hδ0, σ, h0, hσ', fun r r' h1 h2 h3 h4 h5 =>
    hN (r, r') ⟨⟨⟨h1, h2.le.trans h3⟩, h4⟩, ⟨⟨h1.trans h2.le, h3⟩, h5⟩, h2⟩⟩

/-- The phase is locally constant, with the same passage. -/
theorem Ph.near (h : Ph z ℓ a b c t v N) {p : ℝ → Prop} (hp : ∀ᶠ r in 𝓝 v, p r) :
    ∀ᶠ t' in 𝓝 t, ∃ v', p v' ∧ Ph z ℓ a b c t' v' N := by
  obtain ⟨δ, hδ, σ, h0, hσ, hN⟩ := h
  have hσc : ContinuousAt σ t := hσ.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hσc.eventually (h0.symm ▸ hp), Ioo_mem_nhds (show t - δ / 2 < t by linarith)
    (show t < t + δ / 2 by linarith)] with t' h1 h2
  have hs : ∀ r ∈ Icc (t' - δ / 2) (t' + δ / 2), r ∈ Icc (t - δ) (t + δ) := fun r hr =>
    ⟨by linarith [hr.1, h2.1], by linarith [hr.2, h2.2]⟩
  exact ⟨σ t', h1, δ / 2, by linarith, σ, rfl, hσ.mono' (by linarith [h2.1]) (by linarith [h2.2]),
    fun r r' a1 a2 a3 a4 a5 => hN r r' a1 a2 a3 (hs r a4) (hs r' a5)⟩

theorem Ph.germ (h : Ph z ℓ a b c t v N) : Germ (ex z) c.pos t v := by
  obtain ⟨δ, hδ, σ, h0, hσ, -⟩ := h
  exact ⟨δ, hδ, σ, h0, hσ⟩

/-- Heights which agree on short secants give equal phases. -/
theorem ph_unique (hk : chi k ≠ 0) (hab : a < b) (ht : t ∈ Icc a b) (h : Ph z ℓ a b c t v N)
    (h' : Ph z ℓ a b c' t v' N') (ho : c.offset = c'.offset) (hi : c.matchedIn c' k v v')
    (hu : c.matchedOut c' k v v') : N = N' := by
  obtain ⟨δ, hδ, σ, h0, hσ, hN⟩ := h
  obtain ⟨δ', hδ', σ', h0', hσ', hN'⟩ := h'
  have hσc : ContinuousAt σ t := hσ.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hσc' : ContinuousAt σ' t := hσ'.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  -- one short secant with equal heights is enough
  have fin : ∀ r r', a ≤ r → r < r' → r' ≤ b → r ∈ Icc (t - δ) (t + δ) → r' ∈ Icc (t - δ) (t + δ) →
      r ∈ Icc (t - δ') (t + δ') → r' ∈ Icc (t - δ') (t + δ') →
      c.offset + chi k * c.arg (σ r) (σ r') = c'.offset + chi k * c'.arg (σ' r) (σ' r') → N = N' := by
    intro r r' a1 a2 a3 a4 a5 a6 a7 he
    rw [hN r r' a1 a2 a3 a4 a5, hN' r r' a1 a2 a3 a6 a7, ho] at he
    have h1 := mul_left_cancel₀ hk (add_left_cancel he)
    have h2 : fullTurn * (N : ℝ) = fullTurn * N' := by linarith
    have h3 : fullTurn ≠ 0 := by unfold fullTurn; positivity
    exact_mod_cast mul_left_cancel₀ h3 h2
  have near : ∀ (J : Set ℝ) (I I' : Set ℝ), J ⊆ Icc a b → (∀ ε > 0, ∃ r ∈ J, ∃ r' ∈ J, r < r' ∧ |r - t| < ε ∧ |r' - t| < ε) →
      (∀ᶠ r in 𝓝 t, r ∈ J → σ r ∈ I ∧ σ' r ∈ I') →
      (∀ᶠ q in 𝓝 ((v, v'), (v, v')), q.1.1 ∈ I → q.1.2 ∈ I' → q.2.1 ∈ I → q.2.2 ∈ I' →
        q.1.1 < q.2.1 → q.1.2 < q.2.2 → c.pos q.1.1 = c'.pos q.1.2 → c.pos q.2.1 = c'.pos q.2.2 →
        c.offset + chi k * c.arg q.1.1 q.2.1 = c'.offset + chi k * c'.arg q.1.2 q.2.2) → N = N' := by
    intro J I I' hJ hex hI hq
    have hT : Tendsto (fun x : ℝ × ℝ => ((σ x.1, σ' x.1), (σ x.2, σ' x.2))) (𝓝 (t, t)) (𝓝 ((v, v'), (v, v'))) := by
      have f1 : Tendsto (fun x : ℝ × ℝ => x.1) (𝓝 (t, t)) (𝓝 t) := continuous_fst.tendsto (t, t)
      have f2 : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 (t, t)) (𝓝 t) := continuous_snd.tendsto (t, t)
      rw [ContinuousAt, h0] at hσc
      rw [ContinuousAt, h0'] at hσc'
      exact ((hσc.comp f1).prodMk_nhds (hσc'.comp f1)).prodMk_nhds ((hσc.comp f2).prodMk_nhds (hσc'.comp f2))
    have hw : ∀ᶠ r in 𝓝 t, r ∈ Icc (t - δ) (t + δ) ∧ r ∈ Icc (t - δ') (t + δ') :=
      inter_mem (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
    have h1 := (hT.eventually hq).and ((hI.and hw).prod_nhds (hI.and hw))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨r, hr, r', hr', hlt, e1, e2⟩ := hex ε hε
    obtain ⟨b1, ⟨b2, b3⟩, b4, b5⟩ := hball (r, r') (by
      rw [mem_ball, Prod.dist_eq]; exact max_lt e1 e2)
    exact fin r r' (hJ hr).1 hlt (hJ hr').2 b3.1 b5.1 b3.2 b5.2 (b1 (b2 hr).1 (b2 hr).2 (b4 hr').1 (b4 hr').2
      (hσ.mono b3.1 b5.1 hlt) (hσ'.mono b3.2 b5.2 hlt) ((hσ.pos _ b3.1).trans (hσ'.pos _ b3.2).symm)
      ((hσ.pos _ b5.1).trans (hσ'.pos _ b5.2).symm))
  have mt : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have mt' : t ∈ Icc (t - δ') (t + δ') := ⟨by linarith, by linarith⟩
  have hw : ∀ᶠ r in 𝓝 t, r ∈ Icc (t - δ) (t + δ) ∧ r ∈ Icc (t - δ') (t + δ') :=
    inter_mem (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  rcases lt_or_ge t b with hlt | hge
  · obtain ⟨u, -, u', -, h1, h2, -, h3⟩ := hu
    have h4 := h3 v ⟨le_rfl, h1.le⟩ v' ⟨le_rfl, h2.le⟩ (by
      rw [← h0, ← h0', hσ.pos t mt, hσ'.pos t mt'])
    refine near (Icc t b) (Icc v u) (Icc v' u') (Icc_subset_Icc_left ht.1) (fun ε hε => ?_) ?_ h4
    · have e0 : 0 < min ε (b - t) := lt_min hε (by linarith)
      have e1 := min_le_left ε (b - t)
      have e2 := min_le_right ε (b - t)
      exact ⟨t, ⟨le_rfl, ht.2⟩, t + min ε (b - t) / 2, ⟨by linarith, by linarith⟩, by linarith, by simpa using hε,
        by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith⟩
    · filter_upwards [hw, hσc.eventually (Iio_mem_nhds (h0.symm ▸ h1)),
        hσc'.eventually (Iio_mem_nhds (h0'.symm ▸ h2))] with r g1 g2 g3 g4
      exact ⟨⟨h0 ▸ hσ.mono.monotoneOn mt g1.1 g4.1, le_of_lt g2⟩,
        ⟨h0' ▸ hσ'.mono.monotoneOn mt' g1.2 g4.1, le_of_lt g3⟩⟩
  · have hta : a < t := hab.trans_le hge
    obtain ⟨u, -, u', -, h1, h2, -, h3⟩ := hi
    have h4 := h3 v ⟨h1.le, le_rfl⟩ v' ⟨h2.le, le_rfl⟩ (by
      rw [← h0, ← h0', hσ.pos t mt, hσ'.pos t mt'])
    refine near (Icc a t) (Icc u v) (Icc u' v') (Icc_subset_Icc_right ht.2) (fun ε hε => ?_) ?_ h4
    · have e0 : 0 < min ε (t - a) := lt_min hε (by linarith)
      have e1 := min_le_left ε (t - a)
      have e2 := min_le_right ε (t - a)
      refine ⟨t - min ε (t - a) / 2, ⟨by linarith, by linarith⟩, t, ⟨ht.1, le_rfl⟩, by linarith, ?_, by simpa using hε⟩
      rw [show t - min ε (t - a) / 2 - t = -(min ε (t - a) / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
    · filter_upwards [hw, hσc.eventually (Ioi_mem_nhds (h0.symm ▸ h1)),
        hσc'.eventually (Ioi_mem_nhds (h0'.symm ▸ h2))] with r g1 g2 g3 g4
      exact ⟨⟨le_of_lt g2, h0 ▸ hσ.mono.monotoneOn g1.1 mt g4.2⟩,
        ⟨le_of_lt g3, h0' ▸ hσ'.mono.monotoneOn g1.2 mt' g4.2⟩⟩

/-- Fresh visits are fresh for a short time. -/
theorem fresh_near (hp : IsPath c) (hf : c.fresh v) : ∀ᶠ r in 𝓝 v, c.fresh r := by
  obtain ⟨⟨d, hd, hI, hc, hi, -⟩, -, hN⟩ := hf
  have h1 := hN (Ioo (v - d) (v + d)) (Ioo_mem_nhds (by linarith) (by linarith))
  have hcv : ContinuousAt c.pos v := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hcv.eventually (isClosed_closure.isOpen_compl.mem_nhds h1),
    Ioo_mem_nhds (show v - d < v by linarith) (show v < v + d by linarith)] with r h2 h3
  have hr : r ∈ Icc (v - d) (v + d) := Ioo_subset_Icc_self h3
  refine ⟨hp.arc r (hI hr), ⟨hI hr, self_mem_Iic⟩, fun M hM hcl => ?_⟩
  obtain ⟨M', hM', hMo, hrM⟩ := _root_.mem_nhds_iff.1 hM
  have hsub : c.pos '' ((c.I ∩ Iic r) \ M) ⊆
      c.pos '' ((c.I ∩ Iic v) \ Ioo (v - d) (v + d)) ∪ c.pos '' (Icc (v - d) r \ M') := by
    rintro _ ⟨q, ⟨⟨q1, q2⟩, q3⟩, rfl⟩
    rcases le_or_gt q (v - d) with h | h
    · exact Or.inl ⟨q, ⟨⟨q1, h.trans (by linarith)⟩, fun h' => absurd h'.1 (not_lt.2 h)⟩, rfl⟩
    · exact Or.inr ⟨q, ⟨⟨h.le, q2⟩, fun h' => q3 (hM' h')⟩, rfl⟩
  have hcpt : IsCompact (Icc (v - d) r \ M') := isCompact_Icc.diff hMo
  have hs : Icc (v - d) r \ M' ⊆ Icc (v - d) (v + d) := diff_subset.trans (Icc_subset_Icc_right hr.2)
  have h4 := closure_mono hsub hcl
  rw [closure_union, (hcpt.image_of_continuousOn (hc.mono hs)).isClosed.closure_eq] at h4
  rcases h4 with h4 | ⟨q, hq, he⟩
  · exact h2 h4
  · exact hq.2 ((hi (hs hq) hr he).symm ▸ hrM)

end IGBlueprint.Lib.N29_13Fin
