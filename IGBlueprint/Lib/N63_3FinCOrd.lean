import IGBlueprint.Lib.N63_3FinLnd
import IGBlueprint.Lib.N63_3FinNmp
import IGBlueprint.Lib.N63_3FinDefs
import IGBlueprint.Lib.N62_1Fin

/-!
# Node 63.3: the order of the genuine points

`out_mono`: the slit chart is increasing on each genuine half-line. `str_order`: a copy visits each half-line in order. `agn_idx`: a landing against the
wall has no turns. **`orderStep`**: `OrderStep`, from the repaired 25.6 (regular landing).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N63_6Fin (Facts)

/-! ### The chart on the genuine half-lines -/

theorem mono_ray {g : ℝ → ℝ} {r M : ℝ} (hc : ContinuousOn g (Ioi r)) (hi : InjOn g (Ioi r)) (hb : ∀ t, t - M ≤ g t) : StrictMonoOn g (Ioi r) := by
  intro v hv v' hv' h
  by_contra hn
  have h1 : g v' < g v := lt_of_le_of_ne (not_lt.1 hn) fun e => h.ne' (hi hv' hv e)
  have h2 : v' ≤ max v' (g v + M) := le_max_left _ _
  have h3 : g v ≤ g (max v' (g v + M)) := by have := hb (max v' (g v + M)); have := le_max_right v' (g v + M); linarith
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc h2 (hc.mono fun t ht => lt_of_lt_of_le hv' ht.1) ⟨h1.le, h3⟩
  have h4 := hi (lt_of_lt_of_le hv' hw.1 : r < w) hv e
  exact absurd (h.trans_le hw.1) (by rw [h4]; exact lt_irrefl _)

theorem sgn_mul (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- **The slit chart is increasing on each genuine half-line.** -/
theorem out_mono {A : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} (S : Slit A z x e p) (s : Side) {v v' : ℝ} (hv : s.sign * e s < s.sign * v)
    (h : s.sign * v < s.sign * v') : s.sign * (hf A v).re < s.sign * (hf A v').re := by
  obtain ⟨M, hM⟩ := S.bdd
  set g : ℝ → ℝ := fun t => s.sign * (hf A ((s.sign * t : ℝ) : ℂ)).re with hg
  have hs := sgn_mul s
  have hout : ∀ t ∈ Ioi (s.sign * e s), s.sign * t ∉ Icc (e .left) (e .right) := fun t ht hm => by
    have ht : s.sign * e s < t := ht
    cases s
    · simp only [Side.sign] at ht hm; linarith [hm.1]
    · simp only [Side.sign] at ht hm; linarith [hm.2]
  have h1 : ContinuousOn g (Ioi (s.sign * e s)) := by
    have h2 : Continuous fun t : ℝ => hf A ((s.sign * t : ℝ) : ℂ) :=
      S.cont.comp_continuous (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)) fun t => by show 0 ≤ (((s.sign * t : ℝ) : ℂ)).im; simp
    exact (continuous_const.mul (Complex.continuous_re.comp h2)).continuousOn
  have h2 : InjOn g (Ioi (s.sign * e s)) := fun t ht t' ht' he => by
    have h3 := S.re_inj (hout t ht) (hout t' ht') (mul_left_cancel₀ (sign_ne s) he)
    exact mul_left_cancel₀ (sign_ne s) h3
  have h3 : ∀ t, t - M ≤ g t := fun t => by
    have h4 := (Complex.abs_re_le_norm _).trans (hM ((s.sign * t : ℝ) : ℂ) (by show 0 ≤ (((s.sign * t : ℝ) : ℂ)).im; simp))
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h4
    show t - M ≤ s.sign * _
    cases s <;> simp only [Side.sign] at h4 ⊢ <;> linarith [h4.1, h4.2]
  have h4 := mono_ray h1 h2 h3 (show s.sign * e s < s.sign * v from hv) (show s.sign * e s < s.sign * v' from hv.trans h) h
  simp only [hg, ← mul_assoc, hs, one_mul] at h4
  exact h4

/-! ### The order of the visits -/

/-- **A copy visits each half-line in order.** -/
theorem str_order {k : ℝ} {S : Set Sample} {w : Word} {h : HField} {c : Curve} {X : Stage} (H : Str k S w h c X) (e : Side) {p t x y : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hpt : p < t) (_hx : 0 < e.sign * x) (hy : 0 < e.sign * y) (h1 : c.run p = realPt x)
    (h2 : c.run t = realPt y) : e.sign * x < e.sign * y := by
  obtain ⟨φ, hm, hsurj, -, -, hrun, hlife⟩ := N5_2Fin.path_clock H.good.gen H.good.simple H.good.life
  obtain ⟨u, hu⟩ := hsurj ⟨p, hp.1.le, hp.2.le⟩
  obtain ⟨v, hv⟩ := hsurj ⟨t, ht.1.le, ht.2.le⟩
  have hu' : (φ u : ℝ) = p := congrArg Subtype.val hu
  have hv' : (φ v : ℝ) = t := congrArg Subtype.val hv
  obtain ⟨u1, -⟩ := hlife u (by rw [hu']; exact hp.2)
  obtain ⟨v1, v2⟩ := hlife v (by rw [hv']; exact ht.2)
  have huv : (u : ℝ) < v := by
    by_contra hn
    have h3 : (φ v : ℝ) ≤ φ u := hm (show v ≤ u from not_lt.1 hn)
    rw [hu', hv'] at h3; linarith
  have e1 : pt (X.η ((u : ℝ) / (1 - u)).toNNReal) = realPt x := by
    rw [← h1, ← H.path, ← hu', hrun, Stage.fromTime, ite_eq_left u1]
  have e2 : pt (X.η ((v : ℝ) / (1 - v)).toNNReal) = realPt y := by
    rw [← h2, ← H.path, ← hv', hrun, Stage.fromTime, ite_eq_left v1]
  have hlt : ((u : ℝ) / (1 - u)).toNNReal < ((v : ℝ) / (1 - v)).toNNReal := by
    have g1 : 0 < 1 - (u : ℝ) := by linarith
    have g2 : 0 < 1 - (v : ℝ) := by linarith
    refine (Real.toNNReal_lt_toNNReal_iff (div_pos (lt_of_le_of_lt u.2.1 huv) g2)).2 ?_
    rw [div_lt_div_iff₀ g1 g2]; nlinarith
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h3 | h3
  · exact absurd (N7_3Fin.visit_lt H.good.simple hy h3 v2 (lt_of_le_of_lt bot_le hlt) (OnePoint.coe_injective e2) (OnePoint.coe_injective e1))
      (not_lt.2 hlt.le)
  · have h4 : y = x := mul_left_cancel₀ (sign_ne e) h3
    have h5 := H.good.inj ⟨hp.1.le, hp.2⟩ ⟨ht.1.le, ht.2⟩ (by rw [H.path, h1, h2, h4])
    linarith

/-! ### The landing against the wall -/

/-- The height of the data at the landing. -/
theorem arr_c {K : ℝ} (hK : narrow K) {u : ℂ} (s e : Side) (g : HField) {x : ℝ} (hx : 0 < e.sign * x) :
    (outwardArrival K .bare u (s.θ + π) g).angleData.value x = e.sign * (lam (dual K) - 3 * period (dual K) / 4) - s.sign * (period (dual K) / 4) := by
  show (Word.bare.outerSteps K).value x + (s.θ + π - π) * chi (dual K) = _
  rw [out_val hK e hx]
  have h3 : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  have h4 : (s.θ + π - π) * chi (dual K) = -s.sign * (period (dual K) / 4) := by
    unfold Side.θ; rw [add_sub_cancel_right]; linear_combination -s.sign/2 * h3
  rw [h4]; ring

/-- **A landing against the wall** is on the side of the arm, and there are no turns. -/
theorem agn_idx {K : ℝ} (hK : narrow K) {u : ℂ} (s : Side) (g : HField) (hj : (outwardArrival K .bare u (s.θ + π) g).jumpLaw)
    (h : 0 < (outwardArrival K .bare u (s.θ + π) g).chosen.sign * (outwardArrival K .bare u (s.θ + π) g).x) :
    (outwardArrival K .bare u (s.θ + π) g).chosen = s ∧ (outwardArrival K .bare u (s.θ + π) g).turns = 0 := by
  set a := outwardArrival K .bare u (s.θ + π) g with ha
  have h1 := lam_pos hK
  have h2 := per_pos hK
  obtain ⟨-, -, hw, -⟩ := hj
  have hc : a.c = _ := arr_c hK s a.chosen g h
  rw [hc] at hw
  have a1 := hw .left
  have a2 := hw .right
  have hk : a.k = dual K := rfl
  rw [hk] at a1 a2
  have ec : a.chosen = if a.index ≤ 0 then .right else .left := rfl
  have et : a.turns = if a.index ≤ 0 then (-a.index).toNat else (a.index-1).toNat := rfl
  generalize a.index = n at *
  set P := period (dual K) with hP
  set l := lam (dual K) with hl
  have up : ∀ m : ℤ, (n - m : ℝ) * P < P → n ≤ m := fun m h => by
    have : (n - m : ℝ) < 1 := by by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h2.le]
    have h' : n - m < 1 := by exact_mod_cast this
    omega
  have dn : ∀ m : ℤ, (m - n : ℝ) * P < P → m ≤ n := fun m h => by
    have : (m - n : ℝ) < 1 := by by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h2.le]
    have h' : m - n < 1 := by exact_mod_cast this
    omega
  unfold genuineJump arriveHeight at a1 a2
  rw [← hP, ← hl] at a1 a2
  obtain ⟨b1, b2⟩ := a1
  obtain ⟨b3, b4⟩ := a2
  by_cases h0 : n ≤ 0
  · rw [ite_eq_left h0] at ec et
    rw [ec] at b1 b2 b3 b4 ⊢
    cases s <;> simp only [Side.sign, Side.select, reduceCtorEq, ite_true, ite_false] at b1 b2 b3 b4
    · exact absurd (dn 1 (by push_cast; linarith)) (by omega)
    · have := dn 0 (by push_cast; linarith)
      exact ⟨rfl, by rw [et]; omega⟩
  · rw [ite_eq_right h0] at ec et
    rw [ec] at b1 b2 b3 b4 ⊢
    cases s <;> simp only [Side.sign, Side.select, reduceCtorEq, ite_true, ite_false] at b1 b2 b3 b4
    · have := up 1 (by push_cast; linarith)
      exact ⟨rfl, by rw [et]; omega⟩
    · exact absurd (up 0 (by push_cast; linarith)) h0

/-! ### The order of the genuine points -/

/-- Real values of the slit chart are ordered. -/
theorem slit_le {A : Curve} {z : ℂ} {x q : ℝ} {e : Side → ℝ} (S : Slit A z x e q) {v v' p p' : ℝ} (h : v' < v) (h1 : A.hydroChart (realPt v) = realPt p)
    (h2 : A.hydroChart (realPt v') = realPt p') : p' ≤ p := by
  have val : ∀ {v p : ℝ}, A.hydroChart (realPt v) = realPt p → (hf A v).re = p := fun {v p} h => by
    rw [S.f_real] at h; rw [OnePoint.coe_injective h]; simp
  have inn : ∀ {v p : ℝ}, v ∈ Icc (e .left) (e .right) → A.hydroChart (realPt v) = realPt p → p = x := fun {v p} hv h => by
    have h3 := S.inner_mem hv
    rw [h] at h3
    have h4 := S.trace_real (w := (p : ℂ)) h3 (by simp)
    exact_mod_cast h4
  have e1 := val h1
  have e2 := val h2
  by_cases c1 : v' < e .left
  · have g1 := S.re_out.1 c1
    by_cases c2 : v < e .left
    · have := out_mono S .left (v := v) (v' := v') (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this; linarith
    · by_cases c3 : v ≤ e .right
      · rw [inn ⟨not_lt.1 c2, c3⟩ h1]; linarith
      · have := S.re_out.2 (not_le.1 c3); linarith
  · by_cases c2 : v' ≤ e .right
    · rw [inn ⟨not_lt.1 c1, c2⟩ h2]
      by_cases c3 : v ≤ e .right
      · rw [inn ⟨(not_lt.1 c1).trans h.le, c3⟩ h1]
      · have := S.re_out.2 (not_le.1 c3); linarith
    · have := out_mono S .right (v := v') (v' := v) (by simp only [Side.sign]; linarith [not_le.1 c2]) (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this; linarith

/-- The chart of the last copy at a real point. -/
theorem nmap_last (a : Arrival) (X : ℝ) : nmap a a.turns (realPt X) = a.stem.hydroChart (realPt (a.port a.chosen + X)) := by
  unfold nmap
  rw [ite_eq_right (lt_irrefl _)]
  show a.stem.hydroChart (pt ((X : ℂ) + (a.port a.chosen : ℂ))) = a.stem.hydroChart (pt _)
  congr 2
  push_cast; ring

/-- The time in the last copy. -/
theorem zr_last (a : Arrival) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : zr a (a.turns + 1 + r) = nmap a a.turns ((nrun a a.turns).run r) := by
  have h0 : (0 : ℝ) ≤ a.turns := Nat.cast_nonneg _
  have h1 : num (a.turns + 1 + r) = a.turns := by
    have : ⌈(a.turns + 1 + r : ℝ)⌉₊ = a.turns + 2 := by
      rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith [hr.1, hr.2]
    unfold num; omega
  unfold zr
  rw [ite_eq_right (by linarith [hr.1]), h1]
  congr 2; ring

/-- **The order of the genuine points**, for one arrival. -/
theorem order_det {k : ℝ} {S : Set Sample} {w : Word} {h : HField} {X : Stage} {a : Arrival} (hS : Slit a.stem a.z a.x a.port a.seam)
    (hX : Str k S w h (nrun a a.turns) X) (h0 : 0 < a.chosen.sign * a.x → a.turns = 0) {r t : ℝ} (hr : r ∈ Ico 1 (ze a)) (ht : t ∈ Ioo r (ze a))
    (h1 : Agn a r) (h2 : ¬ Agn a t) (e : Side) {p p₁ : ℝ} (hp : p ∈ e.ray) (h3 : zr a t = realPt p) (h4 : zr a r = realPt p₁) :
    ¬ e.sign * p₁ < e.sign * p := by
  have hp : 0 < e.sign * p := hp
  -- both times are in the last copy
  obtain ⟨t', ht', rfl⟩ : ∃ t' ∈ Ioo (0 : ℝ) 1, t = a.turns + 1 + t' := by
    refine ⟨t - (a.turns + 1), ⟨?_, by have := ht.2; unfold ze at this; linarith⟩, by ring⟩
    rcases h1 with ⟨rfl, h5⟩ | ⟨r', hr', rfl, -⟩
    · rw [h0 h5]; push_cast; linarith [ht.1]
    · linarith [ht.1, hr'.1]
  have hrun : ∀ q ∈ Icc (0 : ℝ) 1, (nrun a a.turns).run q ∈ closure half := fun q hq => hX.good.upper (by rw [hX.path]; exact ⟨q, hq, rfl⟩)
  rw [zr_last a ht'] at h3
  -- the point of the copy is real
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, (nrun a a.turns).run t' = realPt Y := by
    have h5 := hrun t' ⟨ht'.1.le, ht'.2.le⟩
    have h6 : (nrun a a.turns).run t' ≠ pole := by rw [← hX.path]; exact hX.good.finite t' ⟨ht'.1.le, ht'.2⟩
    generalize (nrun a a.turns).run t' = q at *
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h6
    | coe v =>
      have h7 := N8_4Fin.half_pt.1 h5
      rcases h7.eq_or_lt with h8 | h8
      · exact ⟨v.re, congrArg pt (Complex.ext (by simp) (by simp [← h8]))⟩
      · exfalso
        obtain ⟨h9, h10⟩ := nmap_pt hS a.turns (show v ∈ H from h8)
        have h11 := h9.symm.trans h3
        rw [OnePoint.coe_injective h11] at h10
        exact absurd (show 0 < ((p : ℂ)).im from h10) (by simp)
  rw [hY] at h3
  have hY0 : Y ≠ 0 := fun h => by
    have h5 : (nrun a a.turns).run 0 = pt 0 := by have := hX.good.start; rwa [hX.path] at this
    have h6 := hX.good.inj ⟨le_rfl, one_pos⟩ ⟨ht'.1.le, ht'.2⟩ (by rw [hX.path, h5, hY, h]; simp [realPt])
    linarith [ht'.1]
  have hp0 : p ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact lt_irrefl _ hp
  have hYp : Y * p < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => h2 (.inr ⟨t', ht', rfl, Y, p, hY, h3, h⟩)) (mul_ne_zero hY0 hp0)
  have hYe : e.sign * Y < 0 := by
    have h5 : (e.sign * Y) * (e.sign * p) = Y * p := by linear_combination (Y * p) * sgn_mul e
    by_contra hn
    have := mul_nonneg (not_lt.1 hn) hp.le
    linarith
  rw [nmap_last] at h3
  -- the comparison
  have key : ∀ {Y₁ q : ℝ}, e.sign * Y < e.sign * Y₁ → a.stem.hydroChart (realPt (a.port a.chosen + Y₁)) = realPt q → e.sign * p ≤ e.sign * q := fun {Y₁ q} g1 g2 => by
    cases e <;> simp only [Side.sign] at g1 ⊢
    · have := slit_le hS (v := a.port a.chosen + Y) (v' := a.port a.chosen + Y₁) (by linarith) h3 g2; linarith
    · have := slit_le hS (v := a.port a.chosen + Y₁) (v' := a.port a.chosen + Y) (by linarith) g2 h3; linarith
  rcases h1 with ⟨rfl, h5⟩ | ⟨r', hr', rfl, Y₁, q, g1, g2, g3⟩
  · have h6 : zr a 1 = realPt a.x := by unfold zr; rw [ite_eq_left le_rfl]; exact hS.finish
    have h7 : p₁ = a.x := Complex.ofReal_injective (OnePoint.coe_injective (h4.symm.trans h6))
    rw [h7]
    refine not_lt.2 (key (Y₁ := 0) (by rw [mul_zero]; exact hYe) ?_)
    rw [add_zero]
    exact (hS.corner _).2 (by cases a.chosen <;> simp)
  · rw [zr_last a hr', g1, g2] at h4
    have h7 : q = p₁ := Complex.ofReal_injective (OnePoint.coe_injective h4)
    rw [nmap_last] at g2
    rw [← h7]
    refine not_lt.2 (key (Y₁ := Y₁) ?_ g2)
    by_cases h8 : 0 < e.sign * Y₁
    · linarith
    have hY1 : Y₁ ≠ 0 := fun h => by rw [h, zero_mul] at g3; exact lt_irrefl _ g3
    have h9 : e.sign * Y₁ < 0 := lt_of_le_of_ne (not_lt.1 h8) (mul_ne_zero (sign_ne e) hY1)
    have h10 : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
    have h11 := str_order hX e.opp hr' ht' (by linarith [ht.1]) (x := Y₁) (y := Y) (by rw [h10]; linarith) (by rw [h10]; linarith) g1 hY
    rw [h10] at h11; linarith

/-- What the four steps use about one arrival. -/
structure Lan (S : Set Sample) (s : Side) (a : Arrival) : Prop where
  hit : a.regularHit
  facts : Facts a
  str : ∀ j ≤ a.turns, ∃ X, Str a.k S (nwrd a j) (nlyr a j) (nrun a j) X
  idx : 0 < a.chosen.sign * a.x → a.chosen = s ∧ a.turns = 0

theorem lan_ae (R25 : N43_2Fin.R25.Repaired25_6) {K : ℝ} (hK : narrow K) {S : Set Sample} (hS : Carrier (dual K) S) {u : ℂ} (hu : u ∈ H) (s : Side) :
    ∀ᵐ g ∂Word.bare.field K, Lan S s (outwardArrival K .bare u (s.θ + π) g) := by
  filter_upwards [reg_bare R25 hK hu (s.θ + π), str_ae hK hu hS s] with g h1 h2
  exact ⟨h1, (h2 h1).1, (h2 h1).2, agn_idx hK s g (h2 h1).1.law⟩

/-- The same in each clean host. -/
theorem lan_host (R25 : N43_2Fin.R25.Repaired25_6) (I : Inp) {u : ℂ} (hu : u ∈ H) {S : ℝ → Set Sample} (hS : ∀ K, narrow K → Carrier (dual K) (S K)) :
    Every fun d => ∀ s, Lan (S d.K) s (arr d u s) := by
  intro K z L R hK hR
  exact N63_1Fin.up_ae I.h343 I.h344 hK (Ψ := fun g => ∀ s, Lan (S K) s (outwardArrival K .bare u (s.θ + π) g))
    (ae_all_iff.2 fun s => lan_ae R25 hK (hS K hK) hu s) hR

/-- One carrier for each `K`. -/
theorem exists_car : ∃ S : ℝ → Set Sample, ∀ K, narrow K → Carrier (dual K) (S K) ∧ N62_8Fin.Rigid (dual K) (S K) ∧
    ∀ p ∈ S K, N62_8Fin.Reads (dual K) p.1 p.2.2 := by
  have h : ∀ K, ∃ S : Set Sample, narrow K → Carrier (dual K) S ∧ N62_8Fin.Rigid (dual K) S ∧ ∀ p ∈ S, N62_8Fin.Reads (dual K) p.1 p.2.2 := fun K => by
    by_cases hK : narrow K
    · obtain ⟨S, h1⟩ := N62_8Fin.rigidStep (N56_9Fin.flowing_dual hK.1)
      exact ⟨S, fun _ => h1⟩
    · exact ⟨∅, fun h => absurd h hK⟩
  choose S hS using h
  exact ⟨S, hS⟩

/-- **The step `OrderStep`**, from the regular landing. -/
theorem orderStep (R25 : N43_2Fin.R25.Repaired25_6) : OrderStep := by
  intro I u hu K z L R hK hR
  obtain ⟨S, hS⟩ := exists_car
  filter_upwards [lan_host R25 I hu (fun K hK => (hS K hK).1) K z L R hK hR] with x h i j hc s
  intro a r hr t ht h1 h2 e p hp p₁ h3 h4
  have H := h i j hc s
  obtain ⟨X, hX⟩ := H.str _ le_rfl
  exact order_det H.facts.slit hX (fun h => (H.idx h).2) hr ht h1 h2 e hp h3 h4

end IGBlueprint.Lib.N63_3Fin
