import IGBlueprint.Lib.N27_5CrossDefs
import IGBlueprint.Lib.N27_5SplitEntries
import IGBlueprint.Lib.N27_5_SameSide
import IGBlueprint.Lib.N27_5_BankStep
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_5Germ

/-!
The choice of helpers near a visit of one ray to a fresh point of the
other. The two helpers are confined to small disks at the places where
the two rays last enter a disk around the meeting, so their pasts are
disjoint; the first meeting of the two helpers is then a first contact,
and it happens before the helper times that read the prescribed visit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-! ### Facts about one arc -/

theorem ordConnected_arc {U : Set ℂ} {a : Passage} (hA : N27_3.Arc U a) : OrdConnected a.I :=
  ⟨fun _ _ y hy _ hz => hA.down y hy hz.2⟩

/-- Times near a fresh time are fresh. -/
theorem fresh_near {U : Set ℂ} {a : Passage} {s : ℝ} (hA : N27_3.Arc U a) (hf : a.fresh s) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc (s - d) (s + d), y ∈ a.I ∧ a.fresh y := by
  obtain ⟨⟨d, hd, hsub, hc, hi, -⟩, -, hN⟩ := hf
  have h := hN (Ioo (s - d) (s + d)) (Ioo_mem_nhds (by linarith) (by linarith))
  rw [Metric.mem_closure_iff] at h
  push Not at h
  obtain ⟨r, hr, hfar⟩ := h
  have hsI : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have hcs : ContinuousAt a.pos s := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.1 hcs (r / 2) (by positivity)
  set e : ℝ := min d η / 2 with he
  have he0 : 0 < e := by
    have := lt_min hd hη
    rw [he]; positivity
  have hed : e < d := by
    have := min_le_left d η
    rw [he]; linarith
  have heη : e < η := by
    have := min_le_right d η
    rw [he]; linarith
  refine ⟨e, he0, fun y hy => ?_⟩
  have hyd : y ∈ Ioo (s - d) (s + d) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hyI : y ∈ a.I := hsub (Ioo_subset_Icc_self hyd)
  have hys : dist (a.pos y) (a.pos s) < r / 2 := by
    apply hclose
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨hyI, hA.loc y hyI, ⟨hyI, le_refl y⟩, fun N hNy hc' => ?_⟩
  set K : Set ℝ := Icc (s - d) y \ interior N with hK
  have hKsub : K ⊆ Icc (s - d) (s + d) := fun t ht => ⟨ht.1.1, ht.1.2.trans hyd.2.le⟩
  have hKc : IsCompact (a.pos '' K) :=
    (isCompact_Icc.diff isOpen_interior).image_of_continuousOn (hc.mono hKsub)
  have hyK : a.pos y ∉ a.pos '' K := by
    rintro ⟨t, ht, hty⟩
    have : t = y := hi (hKsub ht) (Ioo_subset_Icc_self hyd) hty
    exact ht.2 (this ▸ mem_interior_iff_mem_nhds.2 hNy)
  set F : Set ℂ := {w | r / 2 ≤ dist w (a.pos y)} with hF
  have hFc : IsClosed F := isClosed_le continuous_const (by fun_prop)
  have hsubF : a.pos '' ((a.I ∩ Iic y) \ N) ⊆ F ∪ a.pos '' K := by
    rintro w ⟨t, ⟨⟨htI, hty⟩, htN⟩, rfl⟩
    rcases le_or_gt t (s - d) with ht | ht
    · left
      have h1 : r ≤ dist (a.pos s) (a.pos t) :=
        hfar _ ⟨t, ⟨⟨htI, mem_Iic.2 (by linarith)⟩, fun h => by linarith [h.1]⟩, rfl⟩
      have h2 := dist_triangle (a.pos s) (a.pos y) (a.pos t)
      rw [dist_comm (a.pos s) (a.pos y), dist_comm (a.pos y) (a.pos t)] at h2
      show r / 2 ≤ dist (a.pos t) (a.pos y)
      linarith
    · right
      exact ⟨t, ⟨⟨ht.le, hty⟩, fun h => htN (interior_subset h)⟩, rfl⟩
  rcases closure_minimal hsubF (hFc.union hKc.isClosed) hc' with h1 | h1
  · have : r / 2 ≤ dist (a.pos y) (a.pos y) := h1
    rw [dist_self] at this
    linarith
  · exact hyK h1

/-- An arc contained in a simple arc lifts to the times of the latter. -/
theorem lift_of_subset {a b : ℝ → ℂ} {u s m t : ℝ} (hmt : m ≤ t)
    (ha : ContinuousOn a (Icc u s)) (hai : InjOn a (Icc u s))
    (hb : ContinuousOn b (Icc m t)) (hbi : InjOn b (Icc m t))
    (hsub : a '' Icc u s ⊆ b '' Icc m t) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc u s) ∧ InjOn φ (Icc u s) ∧
      MapsTo φ (Icc u s) (Icc m t) ∧ ∀ x ∈ Icc u s, b (φ x) = a x := by
  set g : ℂ → ℝ := Function.invFunOn b (Icc m t) with hg
  have hbg : ∀ w ∈ b '' Icc m t, b (g w) = w := fun w hw => Function.invFunOn_eq hw
  have hgm : ∀ w ∈ b '' Icc m t, g w ∈ Icc m t := fun w hw => Function.invFunOn_mem hw
  have hgb : ∀ x ∈ Icc m t, g (b x) = x := fun x hx =>
    hbi (hgm _ (mem_image_of_mem b hx)) hx (hbg _ (mem_image_of_mem b hx))
  have hgc : ContinuousOn g (b '' Icc m t) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨b '' (Icc m t ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn
        (hb.mono inter_subset_left)).isClosed, ?_⟩
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, ⟨hgm w h2, h1⟩, hbg w h2⟩, h2⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, h2⟩
      exact ⟨by rwa [mem_preimage, hgb x hx], h2⟩
  have hmaps : MapsTo a (Icc u s) (b '' Icc m t) := fun x hx => hsub (mem_image_of_mem a hx)
  refine ⟨fun x => g (a x), hgc.comp ha hmaps, fun x hx y hy he => hai hx hy ?_,
    fun x hx => hgm _ (hmaps hx), fun x hx => hbg _ (hmaps hx)⟩
  have he' : g (a x) = g (a y) := he
  rw [← hbg _ (hmaps hx), ← hbg _ (hmaps hy), he']

/-- A past arm ending at a meeting does not lie on the other past arm,
when the first ray did not arrive along the second. -/
theorem not_subset_of_not_sameIn {U V : Set ℂ} {a b : Passage} {s t l m : ℝ}
    (hA : N27_3.Arc U a) (hB : N27_3.Arc V b) (hl : l < s) (hm : m < t)
    (haI : Icc l s ⊆ a.I) (hbI : Icc m t ⊆ b.I)
    (hai : InjOn a.pos (Icc l s)) (hbi : InjOn b.pos (Icc m t))
    (hst : a.pos s = b.pos t) (hns : ¬ a.sameIn b s t) :
    ∀ u ∈ Ioo l s, ¬ a.pos '' Icc u s ⊆ b.pos '' Icc m t := by
  intro u hu hsub
  have hus : u < s := hu.2
  have hIu : Icc u s ⊆ Icc l s := Icc_subset_Icc hu.1.le le_rfl
  have hac : ContinuousOn a.pos (Icc u s) := hA.cont.mono (hIu.trans haI)
  have hbc : ContinuousOn b.pos (Icc m t) := hB.cont.mono hbI
  obtain ⟨φ, hφc, hφi, hφm, hφp⟩ :=
    lift_of_subset hm.le hac (hai.mono hIu) hbc hbi hsub
  have hsI : s ∈ Icc u s := right_mem_Icc.2 hus.le
  have huI : u ∈ Icc u s := left_mem_Icc.2 hus.le
  have hφs : φ s = t :=
    hbi (hφm hsI) (right_mem_Icc.2 hm.le) (by rw [hφp s hsI, hst])
  have hmono : StrictMonoOn φ (Icc u s) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' hus.le hφi with h | h
    · exact h
    · have := h huI hsI hus
      rw [hφs] at this
      exact absurd (hφm huI).2 (not_le.2 this)
  have hφu : φ u < t := hφs ▸ hmono huI hsI hus
  have hcorr : N27_3.Corr a b u s (φ u) t φ := by
    refine ⟨hmono, hφc, rfl, hφs, ?_, fun x hx => (hφp x hx).symm⟩
    have := intermediate_value_Icc hus.le hφc
    rwa [hφs] at this
  have hpiece := N27_3.piece_eq_of_corr hus hφu hcorr hac
    (hbc.mono (Icc_subset_Icc (hφm huI).1 le_rfl))
  exact hns ⟨u, (hIu.trans haI) huI, φ u, hbI (hφm huI), hus, hφu, hpiece⟩

/-! ### Reading through a correspondence -/

theorem convex_secantDomain_Ioo (l r : ℝ) : Convex ℝ (secantDomain (Ioo l r)) := by
  have h : secantDomain (Ioo l r)
      = (Ioo l r ×ˢ Ioo l r) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
    ext p
    simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
  rw [h]
  exact ((convex_Ioo l r).prod (convex_Ioo l r)).inter
    (convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ) - (LinearMap.snd ℝ ℝ ℝ)).isLinear 0)

/-- A continuous function with integer values that vanishes somewhere on a
preconnected set vanishes on it. -/
theorem zero_of_int {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g S) (hint : ∀ p ∈ S, ∃ n : ℤ, g p = n) {p₀ p : ℝ × ℝ}
    (h₀ : p₀ ∈ S) (h0 : g p₀ = 0) (hp : p ∈ S) : g p = 0 := by
  obtain ⟨n, hn⟩ := hint p hp
  have key : ∀ c : ℝ, c = 1 / 2 ∨ c = -(1 / 2) → c ∉ g '' S := by
    rintro c hc ⟨q, hq, hqc⟩
    obtain ⟨m, hm⟩ := hint q hq
    rw [hm] at hqc
    have h2 : ((2 * m : ℤ) : ℝ) = 1 ∨ ((2 * m : ℤ) : ℝ) = -1 := by
      rcases hc with h | h
      · left; push_cast; linarith
      · right; push_cast; linarith
    rcases h2 with h2 | h2
    · have : (2 * m : ℤ) = 1 := by exact_mod_cast h2
      omega
    · have : (2 * m : ℤ) = -1 := by exact_mod_cast h2
      omega
  rcases lt_trichotomy n 0 with h | h | h
  · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact absurd (hS.intermediate_value hp h₀ hg
      (show -(1 / 2) ∈ Icc (g p) (g p₀) by rw [hn, h0]; constructor <;> linarith))
      (key _ (Or.inr rfl))
  · rw [hn, h, Int.cast_zero]
  · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    exact absurd (hS.intermediate_value h₀ hp hg
      (show (1 / 2 : ℝ) ∈ Icc (g p₀) (g p) by rw [hn, h0]; constructor <;> linarith))
      (key _ (Or.inl rfl))

/-- A correspondence with the secant condition reads the same data. -/
theorem sameRead_of_corr {a b : Passage} {k s u t w x : ℝ} {φ : ℝ → ℝ} {U V : Set ℂ}
    (hk : flowing k) (hA : N27_3.Arc U a) (hB : N27_3.Arc V b)
    (h : N27_3.Corr a b s u t w φ) (hma : N27_3.Moving a s u) (hmb : N27_3.Moving b t w)
    (hg : N27_3.Good a b k s u φ s) (hx : x ∈ Ioo s u) : SameRead k a b x (φ x) := by
  have hsu : s < u := hx.1.trans hx.2
  have hxI : x ∈ Icc s u := Ioo_subset_Icc_self hx
  have hgx : N27_3.Good a b k s u φ x :=
    N27_3.good_const hsu h hma hmb (left_mem_Icc.2 hsu.le) hxI hg
  obtain ⟨d1, hd1, hsub1, -, -, hl1⟩ := hma x hxI
  obtain ⟨d2, hd2, -, -, -, hl2⟩ := hmb (φ x) (h.maps hsu.le hxI)
  have hcx : ContinuousAt φ x := h.cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨η1, hη1, hφη⟩ := Metric.continuousAt_iff.1 hcx d2 hd2
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hgx
  set η : ℝ := min d1 (min η1 (min (x - s) (min (u - x) ε))) / 2 with hη
  have hm0 : 0 < min d1 (min η1 (min (x - s) (min (u - x) ε))) :=
    lt_min hd1 (lt_min hη1 (lt_min (sub_pos.2 hx.1) (lt_min (sub_pos.2 hx.2) hε)))
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηd : η < d1 := by
    have := min_le_left d1 (min η1 (min (x - s) (min (u - x) ε)))
    rw [hη]; linarith
  have hη1' : η < η1 := by
    have := (min_le_right d1 (min η1 (min (x - s) (min (u - x) ε)))).trans (min_le_left _ _)
    rw [hη]; linarith
  have hηs : η < x - s := by
    have := ((min_le_right d1 (min η1 (min (x - s) (min (u - x) ε)))).trans
      (min_le_right _ _)).trans (min_le_left _ _)
    rw [hη]; linarith
  have hηu : η < u - x := by
    have := (((min_le_right d1 (min η1 (min (x - s) (min (u - x) ε)))).trans
      (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [hη]; linarith
  have hηε : η < ε := by
    have := (((min_le_right d1 (min η1 (min (x - s) (min (u - x) ε)))).trans
      (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [hη]; linarith
  set J : Set ℝ := Ioo (x - η) (x + η) with hJ
  have hJs : J ⊆ Icc s u := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hJd : J ⊆ Icc (x - d1) (x + d1) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hJφ : ∀ y ∈ J, φ y ∈ Icc (φ x - d2) (φ x + d2) := by
    intro y hy
    have h1 : dist y x < η1 := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 := hφη h1
    rw [Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hJm : StrictMonoOn φ J := h.mono.mono hJs
  have hJc : ContinuousOn φ J := h.cont.mono hJs
  have hpos : ∀ y ∈ J, b.pos (φ y) = a.pos y := fun y hy => (h.pos y (hJs hy)).symm
  have hmapsS : MapsTo (fun p : ℝ × ℝ => (p.1, p.2)) (secantDomain J)
      (secantDomain (Icc (x - d1) (x + d1))) := fun p hp => ⟨hJd hp.1, hJd hp.2.1, hp.2.2⟩
  have hmapsφ : MapsTo (fun p : ℝ × ℝ => (φ p.1, φ p.2)) (secantDomain J)
      (secantDomain (Icc (φ x - d2) (φ x + d2))) := fun p hp =>
    ⟨hJφ _ hp.1, hJφ _ hp.2.1, hJm hp.1 hp.2.1 hp.2.2⟩
  have hchi : chi k ≠ 0 := (chi_pos' hk).ne'
  have hft : fullTurn ≠ 0 := by
    unfold fullTurn
    exact mul_ne_zero two_ne_zero Real.pi_ne_zero
  set D : ℝ × ℝ → ℝ := fun p =>
    a.offset + chi k * a.arg p.1 p.2 - (b.offset + chi k * b.arg (φ p.1) (φ p.2)) with hD
  have hDc : ContinuousOn D (secantDomain J) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => a.arg p.1 p.2) (secantDomain J) :=
      hl1.1.comp continuousOn_id hmapsS
    have h2 : ContinuousOn (fun p : ℝ × ℝ => b.arg (φ p.1) (φ p.2)) (secantDomain J) := by
      refine hl2.1.comp ?_ hmapsφ
      exact (hJc.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hJc.comp continuousOn_snd fun p hp => hp.2.1)
    exact (continuousOn_const.add (continuousOn_const.mul h1)).sub
      (continuousOn_const.add (continuousOn_const.mul h2))
  have hturn : ∀ p ∈ secantDomain J, ∃ n : ℤ, b.arg (φ p.1) (φ p.2) = a.arg p.1 p.2 + n * fullTurn := by
    intro p hp
    have A := hl1.2 p (hmapsS hp)
    have B := hl2.2 (φ p.1, φ p.2) (hmapsφ hp)
    dsimp only at B
    rw [hpos _ hp.1, hpos _ hp.2.1] at B
    exact argOf_sub B A
  set p₀ : ℝ × ℝ := (x - η / 2, x + η / 2) with hp₀
  have h1J : x - η / 2 ∈ J := ⟨by linarith, by linarith⟩
  have h2J : x + η / 2 ∈ J := ⟨by linarith, by linarith⟩
  have h12 : x - η / 2 < x + η / 2 := by linarith
  have hp₀S : p₀ ∈ secantDomain J := ⟨h1J, h2J, h12⟩
  have hD0 : D p₀ = 0 := by
    have hball : p₀ ∈ ball (x, x) ε := by
      rw [← ball_prod_same]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> simp only [hp₀] <;> linarith
      · rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> simp only [hp₀] <;> linarith
    have := hgood p₀ hball (hJs h1J) (hJs h2J) h12
    exact sub_eq_zero.2 this
  have hzero : ∀ p ∈ secantDomain J, D p = 0 := by
    intro p hp
    obtain ⟨n₀, hn₀⟩ := hturn p₀ hp₀S
    have hoff : a.offset - b.offset = chi k * (n₀ * fullTurn) := by
      have := hD0
      simp only [hD] at this
      rw [show φ p₀.1 = φ p₀.1 from rfl, hn₀] at this
      linear_combination this
    have hval : ∀ q ∈ secantDomain J, ∃ n : ℤ, D q / (chi k * fullTurn) = n := by
      intro q hq
      obtain ⟨n, hn⟩ := hturn q hq
      refine ⟨n₀ - n, ?_⟩
      rw [div_eq_iff (mul_ne_zero hchi hft)]
      simp only [hD]
      rw [hn]
      push_cast
      linear_combination hoff
    have := zero_of_int (convex_secantDomain_Ioo _ _).isPreconnected (hDc.div_const _) hval
      hp₀S (by rw [hD0, zero_div]) hp
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h (mul_ne_zero hchi hft)
  refine ⟨ordConnected_arc hA, hA.cont, ordConnected_arc hB, hB.cont, J,
    Ioo_mem_nhds (by linarith) (by linarith), fun y hy => hsub1 (hJd hy), φ, rfl, ?_, hJm, hJc,
    hpos, fun i hi j hj hij => ?_⟩
  · intro y hy
    obtain ⟨d, hd, hsub, -⟩ := hmb (φ y) (h.maps hsu.le (hJs hy))
    exact hsub ⟨by linarith, by linarith⟩
  · have := hzero (i, j) ⟨hi, hj, hij⟩
    exact sub_eq_zero.1 this

/-! ### The helper of one ray -/

theorem side_helper {k : ℝ} (hk : flowing k) {U : Set ℂ} {a : Passage} (hA : N27_3.Arc U a)
    {e : ℕ → Passage} (hE : ∀ p, N27_3.Arc U (e p))
    (hrow : ∀ r u v, r < u → u < v → a.freshInterval r v →
      ∀ O ∈ 𝓝 (a.pos r), ∃ p : ℕ, a.confinedHelper (e p) k r u v O)
    {V : Window} {l0 x s ra r0 δ : ℝ} {N : Set ℝ} (hfr : a.freshInterval l0 r0)
    (hl0 : l0 < x) (hxs : x < s) (hsr : s < ra) (hr0 : ra < r0) (hN : Icc l0 r0 ⊆ N)
    (hx : a.pos x ∉ points V) (hV : MapsTo a.pos (Ioc x ra) (points V)) (hδ : 0 < δ) :
    ∃ (p : ℕ) (l r S : ℝ), N27_3.ClearArm V (e p) l r ∧ Shadow k a (e p) s l r S N ∧
      (e p).earlier l ⊆ closedBall (a.pos x) δ ∧
      (e p).pos '' Icc l r ⊆ a.pos '' Icc x ra := by
  have hxI : Icc l0 r0 ⊆ a.I := hfr.2.1
  have hcx : ContinuousAt a.pos x :=
    (hA.cont.mono hxI).continuousAt (Icc_mem_nhds hl0 (by linarith))
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.1 hcx δ hδ
  set x' : ℝ := x + min η (s - x) / 2 with hx'
  set x1 : ℝ := x - min η (x - l0) / 2 with hx1
  have hm1 : 0 < min η (s - x) := lt_min hη (sub_pos.2 hxs)
  have hm2 : 0 < min η (x - l0) := lt_min hη (sub_pos.2 hl0)
  have hxx' : x < x' := by rw [hx']; linarith
  have hx's : x' < s := by
    have := min_le_right η (s - x)
    rw [hx']; linarith
  have hx'η : x' - x < η := by
    have := min_le_left η (s - x)
    rw [hx']; linarith
  have hx1x : x1 < x := by rw [hx1]; linarith
  have hl0x1 : l0 < x1 := by
    have := min_le_right η (x - l0)
    rw [hx1]; linarith
  have hx1η : x - x1 < η := by
    have := min_le_left η (x - l0)
    rw [hx1]; linarith
  have hnear : ∀ z ∈ Icc x1 x', dist (a.pos z) (a.pos x) < δ := by
    intro z hz
    apply hclose
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set v : ℝ := (ra + r0) / 2 with hv
  have hrav : ra < v := by rw [hv]; linarith
  have hvr0 : v < r0 := by rw [hv]; linarith
  have hfr1 : a.freshInterval x1 v :=
    ⟨by linarith, (Icc_subset_Icc hl0x1.le hvr0.le).trans hxI,
      fun y hy => hfr.2.2 y (Icc_subset_Icc hl0x1.le hvr0.le hy)⟩
  have hO : ball (a.pos x) δ ∈ 𝓝 (a.pos x1) :=
    isOpen_ball.mem_nhds (hnear x1 ⟨le_rfl, by linarith⟩)
  obtain ⟨p, sm, hsm, t, htI, w, hwI, htw, hearly, hagree, hfresh, -⟩ :=
    hrow x1 x v hx1x (by linarith) hfr1 _ hO
  have hsmv : sm < v := by linarith [hsm.2]
  have hsmI : Icc sm v ⊆ Icc l0 r0 := Icc_subset_Icc (by linarith [hsm.1]) hvr0.le
  have hac : ContinuousOn a.pos (Icc sm v) := hA.cont.mono (hsmI.trans hxI)
  have hai : InjOn a.pos (Icc sm v) :=
    N27_3.injOn_of_fresh (hsmI.trans hxI) fun y hy => hfr.2.2 y (hsmI hy)
  have hbI : Icc t w ⊆ (e p).I := hfresh.2.1
  have hbc : ContinuousOn (e p).pos (Icc t w) := (hE p).cont.mono hbI
  have hmb : N27_3.Moving (e p) t w := fun y hy => (hE p).loc y (hbI hy)
  have hma : N27_3.Moving a sm v := fun y hy => hA.loc y ((hsmI.trans hxI) hy)
  obtain ⟨φ, hφ, hgood⟩ := N27_3.corr_of_agreesOn hsmv htw hac hai hbc hmb hagree
  have hxm : x ∈ Icc sm v := ⟨hsm.2.le, by linarith⟩
  have hx'm : x' ∈ Icc sm v := ⟨by linarith [hsm.2], by linarith⟩
  have hsm' : s ∈ Icc sm v := ⟨by linarith [hsm.2], by linarith⟩
  have hram : ra ∈ Icc sm v := ⟨by linarith [hsm.2], hrav.le⟩
  have hmaps := hφ.maps hsmv.le
  have hlS : φ x' < φ s := hφ.mono hx'm hsm' hx's
  have hSr : φ s < φ ra := hφ.mono hsm' hram hsr
  have hlr : Icc (φ x') (φ ra) ⊆ Icc t w := Icc_subset_Icc (hmaps hx'm).1 (hmaps hram).2
  have hback : ∀ i ∈ Icc t w, ∃ z ∈ Icc sm v, φ z = i := fun i hi => hφ.onto hi
  have himg : ∀ i ∈ Icc (φ x') (φ ra), ∃ z ∈ Icc x' ra, φ z = i ∧ (e p).pos i = a.pos z := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := hback i (hlr hi)
    refine ⟨z, ⟨?_, ?_⟩, rfl, (hφ.pos z hz).symm⟩
    · exact (hφ.mono.le_iff_le hx'm hz).1 hi.1
    · exact (hφ.mono.le_iff_le hz hram).1 hi.2
  refine ⟨p, φ x', φ ra, φ s, ⟨⟨hlS.trans hSr, hlr.trans hbI, fun y hy => hfresh.2.2 y (hlr hy)⟩,
    ?_, φ x, hbI (hmaps hxm), hφ.mono hxm hx'm hxx', ?_⟩, ⟨⟨hlS, hSr⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨z, hz, -, he⟩ := himg i hi
    rw [he]
    exact hV ⟨lt_of_lt_of_le hxx' hz.1, hz.2⟩
  · rw [← hφ.pos x hxm]
    exact hx
  · exact sameRead_of_corr hk hA (hE p) hφ hma hmb hgood
      ⟨by linarith [hsm.2], by linarith⟩
  · intro i hi
    obtain ⟨z, hz, rfl, -⟩ := himg i (Ioo_subset_Icc_self hi)
    have hzm : z ∈ Icc sm v := ⟨le_trans hx'm.1 hz.1, hz.2.trans hrav.le⟩
    have h1 : x' < z := (hφ.mono.lt_iff_lt hx'm hzm).1 hi.1
    have h2 : z < ra := (hφ.mono.lt_iff_lt hzm hram).1 hi.2
    refine ⟨z, hN ⟨by linarith, by linarith⟩, ?_⟩
    exact sameRead_of_corr hk hA (hE p) hφ hma hmb hgood
      ⟨by linarith [hsm.2], by linarith⟩
  · refine closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨τ, ⟨hτI, hτ⟩, rfl⟩
    rcases le_or_gt τ t with h | h
    · exact ball_subset_closedBall (hearly (subset_closure ⟨τ, ⟨hτI, h⟩, rfl⟩))
    · have hτw : τ ∈ Icc t w := ⟨h.le, le_trans hτ (hmaps hx'm).2⟩
      obtain ⟨z, hz, rfl⟩ := hback τ hτw
      have hzx' : z ≤ x' := (hφ.mono.le_iff_le hz hx'm).1 hτ
      rw [← hφ.pos z hz]
      exact ball_subset_closedBall (hnear z ⟨by linarith [hz.1, hsm.1], hzx'⟩)
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨z, hz, -, he⟩ := himg i hi
    exact ⟨z, ⟨by linarith [hz.1], hz.2⟩, he.symm⟩

/-! ### No shared piece backwards, and the contact -/

/-- After a meeting of two clear arms the first leaves the second, when
they share no piece read backwards along the second. -/
theorem exists_departure {U V : Set ℂ} {u v : Passage} (hU : N27_3.Arc U u)
    (hV : N27_3.Arc V v) {S W r m : ℝ} (hSr : S < r) (hmW : m < W)
    (huI : Icc S r ⊆ u.I) (hvI : Icc m W ⊆ v.I)
    (hui : InjOn u.pos (Icc S r)) (hvi : InjOn v.pos (Icc m W))
    (hmeet : u.pos S = v.pos W)
    (hex : ¬ ∃ u' ∈ u.I, ∃ v' ∈ v.I, S < u' ∧ v' < W ∧ u.piece S u' = v.piece W v') :
    ∃ T ∈ Ioo S r, u.pos T ∉ v.pos '' Icc m W := by
  by_contra hcon
  push Not at hcon
  set T : ℝ := (S + r) / 2 with hT
  have hST : S < T := by rw [hT]; linarith
  have hTr : T < r := by rw [hT]; linarith
  have hsubT : Icc S T ⊆ Icc S r := Icc_subset_Icc le_rfl hTr.le
  have huc : ContinuousOn u.pos (Icc S T) := hU.cont.mono (hsubT.trans huI)
  have hvc : ContinuousOn v.pos (Icc m W) := hV.cont.mono hvI
  have hsub : u.pos '' Icc S T ⊆ v.pos '' Icc m W := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hy.1.eq_or_lt with h | h
    · rw [← h, hmeet]
      exact mem_image_of_mem _ (right_mem_Icc.2 hmW.le)
    · exact hcon y ⟨h, lt_of_le_of_lt hy.2 hTr⟩
  obtain ⟨φ, hφc, hφi, hφm, hφp⟩ := lift_of_subset hmW.le huc (hui.mono hsubT) hvc hvi hsub
  have hSI : S ∈ Icc S T := left_mem_Icc.2 hST.le
  have hTI : T ∈ Icc S T := right_mem_Icc.2 hST.le
  have hφS : φ S = W :=
    hvi (hφm hSI) (right_mem_Icc.2 hmW.le) (by rw [hφp S hSI, hmeet])
  have hanti : StrictAntiOn φ (Icc S T) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' hST.le hφi with h | h
    · have := h hSI hTI hST
      rw [hφS] at this
      exact absurd (hφm hTI).2 (not_le.2 this)
    · exact h
  have hφT : φ T < W := hφS ▸ hanti hSI hTI hST
  set vr : Passage := ⟨Neg.neg ⁻¹' v.I, fun y => v.pos (-y), v.arg, v.offset⟩ with hvr
  have hcorr : N27_3.Corr u vr S T (-W) (-φ T) (fun y => -φ y) := by
    refine ⟨fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy), hφc.neg, by rw [hφS], rfl,
      ?_, fun x hx => ?_⟩
    · have h2 : Icc (-W) (-φ T) ⊆ (fun y => -φ y) '' Icc S T := by
        have := intermediate_value_Icc hST.le hφc.neg
        simpa only [Pi.neg_apply, hφS] using this
      exact h2
    · show u.pos x = v.pos (- -φ x)
      rw [neg_neg, hφp x hx]
  have hvrc : ContinuousOn vr.pos (Icc (-W) (-φ T)) := by
    refine hvc.comp continuousOn_neg fun y hy => ⟨?_, by linarith [hy.1]⟩
    linarith [hy.2, (hφm hTI).1]
  have hpiece := N27_3.piece_eq_of_corr hST (neg_lt_neg hφT) hcorr huc hvrc
  have hrev : vr.piece (-W) (-φ T) = v.piece W (φ T) := by
    unfold Passage.piece
    congr 1
    funext y
    show pt (v.pos (-(-W + (-φ T - -W) * y))) = pt (v.pos (W + (φ T - W) * y))
    congr 2
    ring
  rw [hrev] at hpiece
  exact hex ⟨T, (hsubT.trans huI) hTI, φ T, hvI (hφm hTI), hST, hφT, hpiece⟩

/-- Two helpers with disjoint pasts that meet again have a first contact. -/
theorem contact {U V : Set ℂ} {u v : Passage} (hU : N27_3.Arc U u) (hV : N27_3.Arc V v)
    {O : Window} {l r m n T S W : ℝ} (hc : N27_3.ClearPair O u v l r m n)
    (hdis : Disjoint (u.earlier l) (v.earlier m))
    (hlS : l < S) (hST : S < T) (hTr : T < r) (hmW : m < W) (hWn : W < n)
    (hmeet : u.pos S = v.pos W) (hout : u.pos T ∉ v.pos '' Icc m W) :
    ∃ s₀ t₀ : ℝ, t₀ ≤ W ∧ s₀ ∈ Ioo l T ∧ t₀ ∈ Ioo m n ∧ u.firstAt v T s₀ t₀ := by
  obtain ⟨⟨hfu, -, -⟩, ⟨hfv, -, -⟩, huv, hvu⟩ := hc
  have huI : Icc l r ⊆ u.I := hfu.2.1
  have hvI : Icc m n ⊆ v.I := hfv.2.1
  have hlT : Icc l T ⊆ Icc l r := Icc_subset_Icc le_rfl hTr.le
  have hmWn : Icc m W ⊆ Icc m n := Icc_subset_Icc le_rfl hWn.le
  have hui : InjOn u.pos (Icc l r) := N27_3.injOn_of_fresh huI hfu.2.2
  have huc : ContinuousOn u.pos (Icc l r) := hU.cont.mono huI
  have hvc : ContinuousOn v.pos (Icc m n) := hV.cont.mono hvI
  set C : Set ℝ := Icc m W ∩ v.pos ⁻¹' (u.pos '' Icc l T) with hC
  have hCne : C.Nonempty :=
    ⟨W, right_mem_Icc.2 hmW.le, S, ⟨hlS.le, hST.le⟩, hmeet⟩
  have hCc : IsClosed C :=
    (hvc.mono hmWn).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (huc.mono hlT)).isClosed
  have hCb : BddBelow C := ⟨m, fun y hy => hy.1.1⟩
  have h0 : sInf C ∈ C := hCc.csInf_mem hCne hCb
  set t₀ : ℝ := sInf C with ht₀
  obtain ⟨⟨hmt, htW⟩, s₀, hs₀, hs₀e⟩ := h0
  have hmem_v : ∀ y ∈ Icc m n, v.pos y ∈ v.pos '' Icc m n := fun y hy => mem_image_of_mem _ hy
  have hlI : l ∈ u.I := huI (left_mem_Icc.2 hfu.1.le)
  have hmI : m ∈ v.I := hvI (left_mem_Icc.2 hfv.1.le)
  have htn : t₀ ∈ Icc m n := ⟨hmt, htW.trans hWn.le⟩
  have hsl : l < s₀ := by
    refine lt_of_le_of_ne hs₀.1 fun h => ?_
    refine disjoint_left.1 hvu (hmem_v t₀ htn) ?_
    rw [← hs₀e, ← h]
    exact subset_closure ⟨l, ⟨hlI, le_refl l⟩, rfl⟩
  have hsT : s₀ < T := by
    refine lt_of_le_of_ne hs₀.2 fun h => hout ?_
    rw [← h, hs₀e]
    exact mem_image_of_mem _ ⟨hmt, htW⟩
  have hsr : s₀ ∈ Icc l r := hlT hs₀
  have hmt' : m < t₀ := by
    refine lt_of_le_of_ne hmt fun h => ?_
    refine disjoint_left.1 huv (mem_image_of_mem u.pos hsr) ?_
    rw [hs₀e, ← h]
    exact subset_closure ⟨m, ⟨hmI, le_refl m⟩, rfl⟩
  have htn' : t₀ < n := lt_of_le_of_lt htW hWn
  have hne_early : u.pos s₀ ∉ u.earlier l := by
    intro h
    exact disjoint_left.1 hvu (hmem_v t₀ htn) (hs₀e ▸ h)
  refine ⟨s₀, t₀, htW, ⟨hsl, hsT⟩, ⟨hmt', htn'⟩, hU.down r (huI (right_mem_Icc.2 hfu.1.le)) hTr.le,
    hsT, ?_, hfv.2.2 t₀ htn, hs₀e, ?_⟩
  · refine ⟨hU.loc s₀ (huI hsr), ⟨huI hsr, hsT.le⟩, fun N hN hcl => ?_⟩
    set K : Set ℝ := Icc l T \ interior N with hK
    have hKc : IsCompact (u.pos '' K) :=
      (isCompact_Icc.diff isOpen_interior).image_of_continuousOn
        (huc.mono (diff_subset.trans hlT))
    have hsub : u.pos '' ((u.I ∩ Iic T) \ N) ⊆ u.earlier l ∪ u.pos '' K := by
      rintro _ ⟨y, ⟨⟨hyI, hyT⟩, hyN⟩, rfl⟩
      rcases le_or_gt y l with h | h
      · exact Or.inl (subset_closure ⟨y, ⟨hyI, h⟩, rfl⟩)
      · exact Or.inr ⟨y, ⟨⟨h.le, hyT⟩, fun hi => hyN (interior_subset hi)⟩, rfl⟩
    have hcl' : IsClosed (u.earlier l ∪ u.pos '' K) :=
      IsClosed.union (by exact isClosed_closure) hKc.isClosed
    rcases closure_minimal hsub hcl' hcl with h | ⟨y, hy, hye⟩
    · exact hne_early h
    · have : y = s₀ := hui (hlT hy.1) hsr hye
      exact hy.2 (this ▸ mem_interior_iff_mem_nhds.2 hN)
  · rw [disjoint_left]
    rintro _ ⟨τ, ⟨hτI, hτ⟩, rfl⟩ ⟨σ, ⟨hσI, hσ⟩, hστ⟩
    rcases le_or_gt τ m with hτm | hτm
    · have hv' : v.pos τ ∈ v.earlier m := subset_closure ⟨τ, ⟨hτI, hτm⟩, rfl⟩
      rcases le_or_gt σ l with hσl | hσl
      · exact disjoint_left.1 hdis (subset_closure ⟨σ, ⟨hσI, hσl⟩, rfl⟩) (hστ ▸ hv')
      · exact disjoint_left.1 huv
          (mem_image_of_mem u.pos (hlT ⟨hσl.le, hσ⟩)) (hστ ▸ hv')
    · have hτn : τ ∈ Icc m n := ⟨hτm.le, (le_of_lt hτ).trans htn.2⟩
      rcases le_or_gt σ l with hσl | hσl
      · exact disjoint_left.1 hvu (hmem_v τ hτn)
          (hστ ▸ subset_closure ⟨σ, ⟨hσI, hσl⟩, rfl⟩)
      · have hτC : τ ∈ C := ⟨⟨hτm.le, (le_of_lt hτ).trans htW⟩, σ, ⟨hσl.le, hσ⟩, hστ⟩
        exact absurd (csInf_le hCb hτC) (not_le.2 hτ)

/-! ### The selection -/

theorem select_pair {k : ℝ} (hk : flowing k) {U₀ : Set ℂ} {D : Window} {a b : Passage}
    (hA : N27_3.Arc U₀ a) (hB : N27_3.Arc U₀ b) {e f : ℕ → Passage}
    (hE : ∀ p, N27_3.Arc U₀ (e p)) (hF : ∀ q, N27_3.Arc U₀ (f q))
    (hrowa : ∀ r u v, r < u → u < v → a.freshInterval r v →
      ∀ O ∈ 𝓝 (a.pos r), ∃ p : ℕ, a.confinedHelper (e p) k r u v O)
    (hrowb : ∀ r u v, r < u → u < v → b.freshInterval r v →
      ∀ O ∈ 𝓝 (b.pos r), ∃ q : ℕ, b.confinedHelper (f q) k r u v O)
    (hex : ∀ p q S W, (e p).freshAt (f q) S W → (e p).pos S ∈ points D →
      ¬ ∃ u' ∈ (e p).I, ∃ v' ∈ (f q).I, S < u' ∧ v' < W ∧ (e p).piece S u' = (f q).piece W v')
    {Vs : ℕ → Window}
    (hsplit : ∀ (a b : ℝ → ℂ) (l s m t : ℝ), l < s → m < t →
      ContinuousOn a (Icc l s) → InjOn a (Icc l s) →
      ContinuousOn b (Icc m t) → InjOn b (Icc m t) →
      a s = b t → a s ∈ points D →
      (∀ u ∈ Ioo l s, ¬ a '' Icc u s ⊆ b '' Icc m t) →
      ∃ i x y, x ∈ Ioo l s ∧ y ∈ Ioo m t ∧ a x ≠ b y ∧
        a x ∉ points (Vs i) ∧ b y ∉ points (Vs i) ∧
        MapsTo a (Ioc x s) (points (Vs i)) ∧ MapsTo b (Ioc y t) (points (Vs i)))
    {s t : ℝ} (hfr : a.freshAt b s t) (hsD : a.pos s ∈ points D) (hns : ¬ a.sameIn b s t)
    {N M : Set ℝ} (hN : N ∈ 𝓝 s) (hM : M ∈ 𝓝 t) :
    ∃ p q i : ℕ, TrialPair k (Vs i) a b (e p) (f q) s t N M := by
  obtain ⟨hfa, hfb, hst⟩ := hfr
  have key : ∀ (c : Passage), N27_3.Arc U₀ c → ∀ s : ℝ, c.fresh s → ∀ N ∈ 𝓝 s,
      ∃ l0 r0 : ℝ, l0 < s ∧ s < r0 ∧ c.freshInterval l0 r0 ∧ Icc l0 r0 ⊆ N := by
    intro c hC s hf N hN
    obtain ⟨d, hd, hdf⟩ := fresh_near hC hf
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    have hm : 0 < min d (ε / 2) := lt_min hd (by positivity)
    have h1 := min_le_left d (ε / 2)
    have h2 := min_le_right d (ε / 2)
    have hsub : Icc (s - min d (ε / 2)) (s + min d (ε / 2)) ⊆ Icc (s - d) (s + d) :=
      Icc_subset_Icc (by linarith) (by linarith)
    refine ⟨s - min d (ε / 2), s + min d (ε / 2), by linarith, by linarith,
      ⟨by linarith, fun y hy => (hdf y (hsub hy)).1, fun y hy => (hdf y (hsub hy)).2⟩,
      fun y hy => hεN ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨l0, r0, hl0, hr0, hfr0, hN0⟩ := key a hA s hfa N hN
  obtain ⟨m0, n0, hm0, hn0, hfr1, hM0⟩ := key b hB t hfb M hM
  have hsubs : Icc l0 s ⊆ Icc l0 r0 := Icc_subset_Icc le_rfl hr0.le
  have hsubt : Icc m0 t ⊆ Icc m0 n0 := Icc_subset_Icc le_rfl hn0.le
  have haI : Icc l0 s ⊆ a.I := hsubs.trans hfr0.2.1
  have hbI : Icc m0 t ⊆ b.I := hsubt.trans hfr1.2.1
  have hai : InjOn a.pos (Icc l0 s) :=
    N27_3.injOn_of_fresh haI fun y hy => hfr0.2.2 y (hsubs hy)
  have hbi : InjOn b.pos (Icc m0 t) :=
    N27_3.injOn_of_fresh hbI fun y hy => hfr1.2.2 y (hsubt hy)
  obtain ⟨i, x, y, hx, hy, hxy, hxV, hyV, haV, hbV⟩ :=
    hsplit a.pos b.pos l0 s m0 t hl0 hm0 (hA.cont.mono haI) hai (hB.cont.mono hbI) hbi hst hsD
      (not_subset_of_not_sameIn hA hB hl0 hm0 haI hbI hai hbi hst hns)
  have ext : ∀ (c : Passage), N27_3.Arc U₀ c → ∀ x s r0 l0 : ℝ, l0 < x → x < s → s < r0 →
      c.freshInterval l0 r0 → MapsTo c.pos (Ioc x s) (points (Vs i)) →
      ∃ ra : ℝ, s < ra ∧ ra < r0 ∧ MapsTo c.pos (Ioc x ra) (points (Vs i)) := by
    intro c hC x s r0 l0 hlx hxs hsr hfr hV
    have hsV : c.pos s ∈ points (Vs i) := hV ⟨hxs, le_rfl⟩
    have hcs : ContinuousAt c.pos s :=
      (hC.cont.mono hfr.2.1).continuousAt (Icc_mem_nhds (hlx.trans hxs) hsr)
    obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1
      (hcs.preimage_mem_nhds ((Vs i).isOpen.mem_nhds hsV))
    have hm : 0 < min η (r0 - s) := lt_min hη (sub_pos.2 hsr)
    have h1 := min_le_left η (r0 - s)
    have h2 := min_le_right η (r0 - s)
    refine ⟨s + min η (r0 - s) / 2, by linarith, by linarith, fun z hz => ?_⟩
    rcases le_or_gt z s with h | h
    · exact hV ⟨hz.1, h⟩
    · refine hηV ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hz.2]⟩
  obtain ⟨ra, hsra, hra0, haV'⟩ := ext a hA x s r0 l0 hx.1 hx.2 hr0 hfr0 haV
  obtain ⟨rb, htrb, hrb0, hbV'⟩ := ext b hB y t n0 m0 hy.1 hy.2 hn0 hfr1 hbV
  have far : ∀ (c : Passage), N27_3.Arc U₀ c → ∀ x ra r0 l0 : ℝ, l0 < x → ra < r0 →
      c.freshInterval l0 r0 → MapsTo c.pos (Ioc x ra) (points (Vs i)) →
      ∀ z : ℂ, z ∉ points (Vs i) → c.pos x ≠ z →
      ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ c.pos '' Icc x ra, ε ≤ dist w z := by
    intro c hC x ra r0 l0 hlx hr hfr hV z hz hne
    have hK : IsCompact (c.pos '' Icc x ra) :=
      isCompact_Icc.image_of_continuousOn
        (hC.cont.mono ((Icc_subset_Icc hlx.le hr.le).trans hfr.2.1))
    have hzK : z ∉ c.pos '' Icc x ra := by
      rintro ⟨w, hw, rfl⟩
      rcases hw.1.eq_or_lt with h | h
      · exact hne (by rw [h])
      · exact hz (hV ⟨h, hw.2⟩)
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hzK)
    refine ⟨ε, hε, fun w hw => not_lt.1 fun h => hεK (mem_ball.2 h) hw⟩
  obtain ⟨ε1, hε1, hfar1⟩ := far a hA x ra r0 l0 hx.1 hra0 hfr0 haV' (b.pos y) hyV hxy
  obtain ⟨ε2, hε2, hfar2⟩ := far b hB y rb n0 m0 hy.1 hrb0 hfr1 hbV' (a.pos x) hxV hxy.symm
  have hd3 : 0 < dist (a.pos x) (b.pos y) := dist_pos.2 hxy
  set δ : ℝ := min (dist (a.pos x) (b.pos y) / 3) (min (ε1 / 2) (ε2 / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ dist (a.pos x) (b.pos y) / 3 := min_le_left _ _
  have hδ2 : δ ≤ ε1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨p, l, r, S, hca, hsha, hea, hia⟩ :=
    side_helper hk hA hE hrowa hfr0 hx.1 hx.2 hsra hra0 hN0 hxV haV' hδ0
  obtain ⟨q, m, n, W, hcb, hshb, heb, hib⟩ :=
    side_helper hk hB hF hrowb hfr1 hy.1 hy.2 htrb hrb0 hM0 hyV hbV' hδ0
  have hd1 : Disjoint ((e p).pos '' Icc l r) ((f q).earlier m) := by
    rw [disjoint_left]
    intro w hw hw'
    have h1 := hfar1 w (hia hw)
    have h2 := mem_closedBall.1 (heb hw')
    linarith
  have hd2 : Disjoint ((f q).pos '' Icc m n) ((e p).earlier l) := by
    rw [disjoint_left]
    intro w hw hw'
    have h1 := hfar2 w (hib hw)
    have h2 := mem_closedBall.1 (hea hw')
    linarith
  have hd0 : Disjoint ((e p).earlier l) ((f q).earlier m) := by
    rw [disjoint_left]
    intro w hw hw'
    have h1 := mem_closedBall.1 (hea hw)
    have h2 := mem_closedBall.1 (heb hw')
    have h3 := dist_triangle_left (a.pos x) (b.pos y) w
    linarith
  have hcl : N27_3.ClearPair (Vs i) (e p) (f q) l r m n := ⟨hca, hcb, hd1, hd2⟩
  have hlS : l < S := hsha.1.1
  have hSr : S < r := hsha.1.2
  have hmW : m < W := hshb.1.1
  have hWn : W < n := hshb.1.2
  have hSpos : (e p).pos S = a.pos s := by
    obtain ⟨-, -, -, -, J, hJ, -, g, hg, -, -, -, hpos, -⟩ := hsha.2.1
    rw [← hg]
    exact hpos s (mem_of_mem_nhds hJ)
  have hWpos : (f q).pos W = b.pos t := by
    obtain ⟨-, -, -, -, J, hJ, -, g, hg, -, -, -, hpos, -⟩ := hshb.2.1
    rw [← hg]
    exact hpos t (mem_of_mem_nhds hJ)
  have hmeet : (e p).pos S = (f q).pos W := by rw [hSpos, hWpos, hst]
  have hfu := hca.1
  have hfv := hcb.1
  have hSr' : Icc S r ⊆ Icc l r := Icc_subset_Icc hlS.le le_rfl
  have hmW' : Icc m W ⊆ Icc m n := Icc_subset_Icc le_rfl hWn.le
  have huI : Icc S r ⊆ (e p).I := hSr'.trans hfu.2.1
  have hvI : Icc m W ⊆ (f q).I := hmW'.trans hfv.2.1
  obtain ⟨T, hT, hout⟩ := exists_departure (hE p) (hF q) hSr hmW huI hvI
    (N27_3.injOn_of_fresh huI fun z hz => hfu.2.2 z (hSr' hz))
    (N27_3.injOn_of_fresh hvI fun z hz => hfv.2.2 z (hmW' hz)) hmeet
    (hex p q S W ⟨hfu.2.2 S ⟨hlS.le, hSr.le⟩, hfv.2.2 W ⟨hmW.le, hWn.le⟩, hmeet⟩
      (hSpos ▸ hsD))
  obtain ⟨s₀, t₀, htW, hs₀, ht₀, hfirst⟩ :=
    contact (hE p) (hF q) hcl hd0 hlS hT.1 hT.2 hmW hWn hmeet hout
  exact ⟨p, q, i, l, r, m, n, T, S, W, s₀, t₀, hcl, hsha, hshb, hT.1, hT.2, htW, hs₀, ht₀,
    hfirst, hout⟩

theorem nearSelection {k : ℝ} (hk : flowing k) (hB : Banks k) (hs : ShortHelpers k) :
    NearSelection k := by
  intro X _ μ U D h z θ γ hU hD hDU hf hdense
  obtain ⟨Vs, hVs, hsplit⟩ := splitEntries hD
  refine ⟨Vs, hVs, ?_⟩
  have hDU' : points D ⊆ points U := subset_closure.trans hDU.2
  have harcs : ∀ᵐ x ∂μ, ∀ (i : Fin 2) (n : ℕ), N27_3.Arc (points U)
      (Passage.ray U (z (i,n)) (γ x (i,n)) k (θ i)) := by
    rw [ae_all_iff]
    intro i
    have ho : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ (fun n => z (i,n))
        (fun _ : ℕ => θ i) h (fun x n => γ x (i,n)) :=
      family_select hf (fun n : ℕ => (i, n)) (fun _ _ e => (Prod.mk.inj e).2)
    have h1 : ∀ᵐ x ∂μ, ∀ n, (∀ m, γ x (i,n) m ∈ N20_0.planeCont ∧
        Tendsto (γ x (i,n) m).η atBot (𝓝 0)) ∧
        Ray.consistent (exhauster (around U (z (i,n)))) (γ x (i,n)) := by
      rw [ae_all_iff]
      intro n
      obtain ⟨a1, a2, -⟩ := N27_1.LabelRegular ho n
      exact a1.and a2
    filter_upwards [h1, N27_1.FamilyLog ho] with x hx hr n
    exact N27_3.arc_ray (hr n) (hx n).2 (N27_1.LabelRegular ho n).2.2 (hx n).1
  have hrows : ∀ᵐ x ∂μ, ∀ i : Fin 2,
      let c := fun n => Passage.ray U (z (i,n)) (γ x (i,n)) k (θ i)
      ∀ r u v, r < u → u < v → (c 0).freshInterval r v →
        ∀ O ∈ 𝓝 ((c 0).pos r), ∃ n : ℕ, n ≠ 0 ∧ (c 0).confinedHelper (c n) k r u v O := by
    rw [ae_all_iff]
    intro i
    exact row_helpers hs μ U h z θ γ hf i (hdense i)
  have hbank : ∀ᵐ x ∂μ, ∀ p q : ℕ,
      let u := Passage.ray U (z (0,p)) (γ x (0,p)) k (θ 0)
      let v := Passage.ray U (z (1,q)) (γ x (1,q)) k (θ 1)
      ∀ S W, u.freshAt v S W → u.pos S ∈ points D →
        ¬ ∃ u' ∈ u.I, ∃ v' ∈ v.I, S < u' ∧ v' < W ∧ u.piece S u' = v.piece W v' := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    let g : Fin 2 × ℕ → Fin 2 × ℕ := fun y => (y.1, Equiv.swap 0 (![p,q] y.1) y.2)
    have hginj : Function.Injective g := by
      rintro ⟨i, n⟩ ⟨j, m⟩ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl : i = j := e1
      exact Prod.ext rfl ((Equiv.swap 0 (![p,q] i)).injective e2)
    have hF : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ (fun y => z (g y))
        (fun y => θ y.1) h (fun x y => γ x (g y)) := family_select hf g hginj
    have h0 : g (0,0) = (0,p) := Prod.ext rfl (Equiv.swap_apply_left 0 p)
    have h1 : g (1,0) = (1,q) := Prod.ext rfl (Equiv.swap_apply_left 0 q)
    have hstep := bank_step hk hB μ U D h (fun y => z (g y)) θ (fun x y => γ x (g y)) hU hDU' hF
    filter_upwards [hstep] with x hx
    simp only [h0, h1] at hx
    intro u v S W hfr hpos
    exact (hx S W hfr hpos).2
  filter_upwards [harcs, hrows, hbank] with x ha hr hb
  intro a b s t hfr hsD hns N hN M hM
  refine select_pair hk (ha 0 0) (ha 1 0)
    (e := fun p => Passage.ray U (z (0,p)) (γ x (0,p)) k (θ 0))
    (f := fun q => Passage.ray U (z (1,q)) (γ x (1,q)) k (θ 1))
    (ha 0) (ha 1) (fun r u v h1 h2 h3 O hO => ?_) (fun r u v h1 h2 h3 O hO => ?_)
    hb hsplit hfr hsD hns hN hM
  · obtain ⟨n, -, hn⟩ := hr 0 r u v h1 h2 h3 O hO
    exact ⟨n, hn⟩
  · obtain ⟨n, -, hn⟩ := hr 1 r u v h1 h2 h3 O hO
    exact ⟨n, hn⟩

end IGBlueprint.Lib.N27_5
