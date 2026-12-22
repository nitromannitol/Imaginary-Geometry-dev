import IGBlueprint.Lib.N29_8PropMain
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N28_2FinCast

/-!
# Node 29.8, proper domains: the relative number of turns

Two fine rays with the same positions up to a time `T` have logarithmic paths which differ by a constant number
of turns (`exists_turns`), and the same lifted secants (`secants_eq`). If the two rays obey the local rule on a
small disc for fields which differ by `N` periods, this number is `N` (`turns_eq`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_1Fin (LogArc argOf_diff lift_unique)
open IGBlueprint.Lib.N29_1 (connected_turn_constant)

theorem convex_past (T : ℝ) : Convex ℝ (secantDomain (Iic T)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Iic T hx.1 hy.1 ha hb hab, convex_Iic T hx.2.1 hy.2.1 ha hb hab, ?_⟩
  change a * x.1 + b * y.1 < a * x.2 + b * y.2
  have h1 := hx.2.2
  have h2 := hy.2.2
  rcases eq_or_lt_of_le ha with h | h
  · have hb' : b = 1 := by linarith
    subst hb'; rw [← h]; linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h) (mul_le_mul_of_nonneg_left h2.le hb)

/-- **The lifted secants of two paths which agree up to a translation in the past of `T`.** -/
theorem secants_eq {I I' : Set ℝ} {v v' : ℝ → ℂ} (h : LogArc I v) (h' : LogArc I' v') {T : ℝ} {c : ℂ}
    (hT : T ∈ I) (hT' : T ∈ I') (he : ∀ t ≤ T, v' t = v t - c) {s t : ℝ} (hst : s < t) (ht : t ≤ T) :
    logSecants I' v' s t = logSecants I v s t := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.spec
  obtain ⟨⟨h1', h2'⟩, h3'⟩ := h'.spec
  have hs1 : secantDomain (Iic T) ⊆ secantDomain I := fun p hp => ⟨h.low T hT hp.1, h.low T hT hp.2.1, hp.2.2⟩
  have hs2 : secantDomain (Iic T) ⊆ secantDomain I' := fun p hp => ⟨h'.low T hT' hp.1, h'.low T hT' hp.2.1, hp.2.2⟩
  obtain ⟨r, hr1, hr2, hr3⟩ := ((h3 T hT).and ((h3' T hT').and (Iio_mem_atBot T))).exists
  have hsub : ∀ {x y : ℝ}, x ≤ T → y ≤ T → v' y - v' x = v y - v x := fun {x y} hx hy => by
    rw [he x hx, he y hy, sub_sub_sub_cancel_right]
  refine lift_unique (convex_past T).isPreconnected (h1'.mono hs2) (h1.mono hs1)
    (w := fun p => v p.2 - v p.1) (fun p hp => ?_) (fun p hp => h2 p (hs1 hp)) (x₀ := (r, T))
    ⟨le_of_lt hr3, mem_Iic.2 le_rfl, hr3⟩ ?_ (s, t) ⟨hst.le.trans ht, ht, hst⟩
  · have := h2' p (hs2 hp)
    rw [hsub hp.1 hp.2.1] at this; exact this
  · show logSecants I' v' r T = logSecants I v r T
    rw [hr1, hr2, hsub (le_of_lt hr3) le_rfl]

variable {V V' : Window} {γ δ : Ray} {T : ℝ}

/-- **The logarithmic paths differ by a constant number of turns.** -/
theorem exists_turns (h : Fine V γ) (h' : Fine V' δ) (hT : T ∈ Alive V γ) (hT' : T ∈ Alive V' δ)
    (he : ∀ t ≤ T, posAt V' δ t = posAt V γ t) :
    ∃ j : ℤ, ∀ t ≤ T, Ray.logPath V γ t = deck j (Ray.logPath V' δ t) := by
  have hc : ContinuousOn (Ray.logPath V γ) (Iic T) := fun t ht =>
    (h.walks.continuousAt_logPath (low_alive hT ht) (h.ne_zero (low_alive hT ht))).continuousWithinAt
  have hc' : ContinuousOn (Ray.logPath V' δ) (Iic T) := fun t ht =>
    (h'.walks.continuousAt_logPath (low_alive hT' ht) (h'.ne_zero (low_alive hT' ht))).continuousWithinAt
  have key : ∀ t ∈ Iic T, ∃ m : ℤ, Ray.logPath V γ t = Ray.logPath V' δ t + m * (2 * Real.pi * Complex.I) :=
    fun t ht => Complex.exp_eq_exp_iff_exists_int.1 (by
      rw [h.walks.exp_logPath (low_alive hT ht) (h.ne_zero (low_alive hT ht)),
        h'.walks.exp_logPath (low_alive hT' ht) (h'.ne_zero (low_alive hT' ht))]
      exact (he t ht).symm)
  obtain ⟨m, hm⟩ := key T (mem_Iic.2 le_rfl)
  refine ⟨m, fun t ht => ?_⟩
  have h1 : (Ray.logPath V γ t - Ray.logPath V' δ t).im = (Ray.logPath V γ T - Ray.logPath V' δ T).im := by
    refine connected_turn_constant isPreconnected_Iic
      (Complex.continuous_im.comp_continuousOn (hc.sub hc')) (fun u hu => ?_) ht (mem_Iic.2 le_rfl)
    obtain ⟨n, hn⟩ := key u hu
    exact ⟨n, by simp only [Function.comp_apply, Pi.sub_apply]; rw [hn]; simp [fullTurn]⟩
  obtain ⟨n, hn⟩ := key t ht
  have h2 : n = m := by
    rw [hn, hm] at h1
    simpa using h1
  rw [hn, h2]
  unfold deck fullTurn
  push_cast; ring

/-- The offsets of two passages with the same past which obey the local rule. -/
theorem offset_of_rule {a b : Passage} {k s : ℝ} {O : Window} {f : Fld O} (ha : Iic s ⊆ a.I) (hb : Iic s ⊆ b.I)
    (hp : ∀ t ≤ s, a.pos t = b.pos t) (harg : ∀ x y, x < y → y ≤ s → a.arg x y = b.arg x y)
    (h : LocalRule k (fun _ => univ) f a b s s) : a.offset = b.offset := by
  have hs1 : s - 1 ≤ s := by linarith
  have hin : a.sameIn b s s := by
    refine ⟨s - 1, ha hs1, s - 1, hb hs1, by linarith, by linarith, N5_2.ofFun_congr fun u hu => ?_⟩
    show pt (a.pos _) = pt (b.pos _)
    rw [hp _ (by nlinarith [hu.2])]
  obtain ⟨⟨u, -, v, -, hu, hv, -, h2⟩, -⟩ := h.1 hin
  have h3 := h2 s ⟨hu.le, le_rfl⟩ s ⟨hv.le, le_rfl⟩ (hp s le_rfl)
  have hF : Tendsto (fun x : ℝ => ((s - 2 * x, s - 2 * x), (s - x, s - x))) (𝓝[>] 0) (𝓝 ((s, s), (s, s))) := by
    have : Continuous fun x : ℝ => ((s - 2 * x, s - 2 * x), (s - x, s - x)) := by fun_prop
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h4 := this.tendsto 0
    simpa using h4
  have h5 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < (s - max u v) / 2 := by
    have : 0 < (s - max u v) / 2 := by have := max_lt hu hv; linarith
    filter_upwards [Ioo_mem_nhdsGT this] with x hx using hx
  obtain ⟨x, h6, hx0, hx1⟩ := ((hF.eventually h3).and h5).exists
  have hu' := le_max_left u v
  have hv' := le_max_right u v
  have h7 := h6 ⟨by simp only; linarith, by simp only; linarith⟩ ⟨by simp only; linarith, by simp only; linarith⟩
    ⟨by simp only; linarith, by simp only; linarith⟩ ⟨by simp only; linarith, by simp only; linarith⟩
    (by simp only; linarith) (by simp only; linarith) (hp _ (by simp only; linarith)) (hp _ (by simp only; linarith))
  simp only at h7
  rw [harg _ _ (by linarith) (by linarith)] at h7
  linarith

/-- The disc with rational data. -/
def rb (q : (ℚ × ℚ) × ℚ) : Window := ballWin (ratC q.1) (q.2 : ℝ)

/-- **The number of turns is read by the local rule.** The first ray belongs to a field which is `N` periods
above the field of the second one; `θ'` is the angle after the shift of the first field. -/
theorem turns_eq {p : Seed} {θ θ' k : ℝ} {N : ℤ} (hr : 0 < p.r) (hθ : θ' * p.σ = θ * p.σ + N * p.r)
    (h : Fine (around V 0) γ) (h' : Fine (around V' 0) δ) (hT : T ∈ Alive (around V 0) γ)
    (hT' : T ∈ Alive (around V' 0) δ)
    (he : ∀ t ≤ T, posAt (around V' 0) δ t = posAt (around V 0) γ t) {W : Window}
    (hW : ∀ t < T, posAt (around V 0) γ t ∈ points W) {f : (q : (ℚ × ℚ) × ℚ) → ℤ → Fld (rb q)}
    (hrule : ∀ (q : (ℚ × ℚ) × ℚ) (M : ℤ), 0 < (q.2 : ℝ) → (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ) →
      rb q ≤ W → ∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay V 0 γ p θ' m).freshAt (Passage.fromRay V' 0 δ p θ n) s t →
        (Passage.fromRay V 0 γ p θ' m).pos s ∈ points (rb q) →
        (discSheet 0 (ratC q.1) M).marked V γ s m → (discSheet 0 (ratC q.1) M).marked V' δ t n →
          LocalRule k (fun _ => univ) (f q M) (Passage.fromRay V 0 γ p θ' m) (Passage.fromRay V' 0 δ p θ n) s t) :
    ∀ t ≤ T, Ray.logPath (around V 0) γ t = deck N (Ray.logPath (around V' 0) δ t) := by
  obtain ⟨J, hJ⟩ := exists_turns h h' hT hT' he
  suffices e : J = N by rw [← e]; exact hJ
  obtain ⟨r, u, -, hru, huT, hfr⟩ := h.exists_fresh (p := p) (θ := θ') (j := 0) (s₀ := T - 1) hT (by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_between hru
  have hsT : s < T := hs2.trans huT
  have hsA := low_alive hT hsT.le
  have hsA' := low_alive hT' hsT.le
  set a := Passage.fromRay V 0 γ p θ' 0 with ha
  set b := Passage.fromRay V' 0 δ p θ J with hb
  have hpos : ∀ t ≤ T, a.pos t = b.pos t := fun t ht => by
    rw [ha, hb, h.pos_eq (low_alive hT ht), h'.pos_eq (low_alive hT' ht), he t ht]
  have haf : a.fresh s := hfr.2.2 s ⟨hs1.le, hs2.le⟩
  have hbf : b.fresh s := by
    refine ⟨(h'.isPath (p := p) (θ := θ) (j := J)).arc s hsA', ⟨hsA', mem_Iic.2 le_rfl⟩, fun B hB hc => ?_⟩
    refine haf.2.2 B hB ?_
    rw [hpos s hsT.le]
    refine closure_mono ?_ hc
    rintro _ ⟨t, ⟨⟨-, ht⟩, htB⟩, rfl⟩
    have ht' : t ≤ s := ht
    exact ⟨t, ⟨⟨low_alive hsA ht', ht⟩, htB⟩, hpos t (ht'.trans hsT.le)⟩
  have hap : a.pos s = posAt (around V 0) γ s := by rw [ha, h.pos_eq hsA, add_zero]
  obtain ⟨q, ρ, hρ, hB, h0, hx⟩ := exists_ratball W.isOpen (hW s hsT) (h.ne_zero hsA)
  have hxW : a.pos s ∈ points (rb (q, ρ)) := by
    rw [hap]; show _ ∈ points (ballWin _ _); rw [points_ball]; exact hx
  obtain ⟨M, hM⟩ := exists_marked hρ h0 h hsA (by rw [h.atPoint_eq (p := p) (θ := θ') (j := 0) hsA]; exact hxW) 0
  have hM' : (discSheet 0 (ratC q) M).marked V' δ s J := by
    show (discSheet 0 (ratC q) M).log (Ray.atPoint V' 0 δ s) = deck J (Ray.logPath (around V' 0) δ s)
    rw [← hJ s hsT.le, h'.atPoint_eq (p := p) (θ := θ) (j := J) hsA']
    show (discSheet 0 (ratC q) M).log (b.pos s) = _
    rw [← hpos s hsT.le, ← h.atPoint_eq hsA]
    refine Eq.trans hM ?_
    show Ray.logPath (around V 0) γ s + fullTurn * (0 : ℤ) * Complex.I = _
    simp
  have hsub : rb (q, ρ) ≤ W := by
    show points (ballWin _ _) ⊆ points W; rw [points_ball]; exact hB
  have hL := hrule (q, ρ) M hρ h0 hsub 0 J s s ⟨haf, hbf, hpos s hsT.le⟩ hxW hM hM'
  have harg : ∀ x y, x < y → y ≤ s → a.arg x y = b.arg x y := fun x y hxy hy => by
    have hv : ∀ t ≤ T, (deck 0 ∘ Ray.logPath (around V 0) γ) t = (deck J ∘ Ray.logPath (around V' 0) δ) t :=
      fun t ht => by
        show Ray.logPath (around V 0) γ t + fullTurn * (0 : ℤ) * Complex.I = _
        rw [hJ t ht]; simp
    have h1 := secants_eq (c := 0) (h'.logArc J) (h.logArc 0) hT' hT
      (fun t ht => by rw [sub_zero]; exact hv t ht) hxy (hy.trans hsT.le)
    show logSecants _ (deck 0 ∘ Ray.logPath (around V 0) γ) x y + expTurn ((deck 0 ∘ Ray.logPath (around V 0) γ) x)
        ((deck 0 ∘ Ray.logPath (around V 0) γ) y) = logSecants _ (deck J ∘ Ray.logPath (around V' 0) δ) x y + _
    rw [hv x (hxy.le.trans (hy.trans hsT.le)), hv y (hy.trans hsT.le)]
    congr 1
  have hoff := offset_of_rule (fun t ht => low_alive hsA ht) (fun t ht => low_alive hsA' ht)
    (fun t ht => hpos t (ht.trans hsT.le)) harg hL
  have h8 : -θ' * p.σ - ((0 : ℤ) : ℝ) * p.r = -θ * p.σ - (J : ℝ) * p.r := hoff
  have h9 : ((J : ℝ) - N) * p.r = 0 := by push_cast at h8; linarith
  have h10 := (mul_eq_zero.1 h9).resolve_right hr.ne'
  exact_mod_cast sub_eq_zero.1 h10

end IGBlueprint.Lib.N29_8Prop
