import IGBlueprint.Lib.N77_4Exchange
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N22_1CurveParts

/-!
Replacing the middle arc of a lifted path, for node 77.4.

A chart `φ` of an annulus, read on the open strip, has a logarithm `Λ`. A path `E · φ∘g · F`, with `E` and `F` outside
the image of the open strip, has lifts whose points are `T ∪ Λ∘g`, where `T` does not depend on the arc `g`.
The second statement exchanges one of three ordered lifts for the lift of another arc.
-/

noncomputable section

open Set Filter Topology Complex
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_4Swap
  IGBlueprint.Lib.N77_4Exchange

namespace IGBlueprint.Lib.N77_4Surgery

def strip (m : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 m}

structure Chart (m : ℝ) (φ : ℂ → Sph) (Λ : ℂ → ℂ) (U : Set Sph) : Prop where
  pos : 0 < m
  cont : ContinuousOn φ {z | z.re ∈ Icc 0 m}
  cΛ : ContinuousOn Λ (strip m)
  val : ∀ z ∈ strip m, φ z = pt (Complex.exp (Λ z))
  eqv : ∀ z ∈ strip m, ∀ j : ℤ, Λ (deck j z) = deck j (Λ z)
  inj : InjOn Λ (strip m)
  out : ∀ z ∈ strip m, φ z ∉ U

structure Arc (m : ℝ) (φ : ℂ → Sph) (w0 w1 : ℂ) (g : ℝ → ℂ) : Prop where
  cont : ContinuousOn g unitInterval
  g0 : g 0 = w0
  g1 : g 1 = w1
  mem : MapsTo g (Ioo 0 1) (strip m)
  inj : InjOn (fun u => φ (g u)) unitInterval

/-- The points of the lift of a path through the arc `g`, on the sheet `k`. -/
def ran (Λ : ℂ → ℂ) (T : Set ℂ) (k : ℤ) (g : ℝ → ℂ) : Set ℂ := T ∪ (fun u => deck k (Λ (g u))) '' Ioo 0 1

variable {m : ℝ} {φ : ℂ → Sph} {Λ : ℂ → ℂ} {U : Set Sph} {w0 w1 : ℂ} {g : ℝ → ℂ}

theorem deck_deck (a b : ℤ) (z : ℂ) : deck a (deck b z) = deck (a + b) z := by
  unfold deck; push_cast; ring

theorem deck_zero (z : ℂ) : deck 0 z = z := by simp [deck]

theorem exp_deck (j : ℤ) (z : ℂ) : Complex.exp (deck j z) = Complex.exp z := by
  have e : deck j z = z + (j : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold deck fullTurn; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem deck_strip (j : ℤ) {z : ℂ} : deck j z ∈ strip m ↔ z ∈ strip m := by
  have : (deck j z).re = z.re := by simp [deck]
  simp [strip, this]

theorem Arc.closed (h : Arc m φ w0 w1 g) (h0 : w0.re ∈ Icc 0 m) (h1 : w1.re ∈ Icc 0 m) :
    MapsTo g unitInterval {z | z.re ∈ Icc 0 m} := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with e | a
  · rw [← e, h.g0]; exact h0
  rcases eq_or_lt_of_le hu.2 with e | b
  · rw [e, h.g1]; exact h1
  exact Ioo_subset_Icc_self (h.mem ⟨a, b⟩ : (g u).re ∈ Ioo 0 m)

/-- **The lifts of a path through an arc.** -/
theorem surgery (c : Chart m φ Λ U) (E F : Curve) (w0 w1 : ℂ) (r0 : w0.re ∈ Icc 0 m) (r1 : w1.re ∈ Icc 0 m)
    (hL0 : φ w0 ≠ pt 0 → φ w0 ≠ pole → ∃ L, Tendsto Λ (𝓝[strip m] w0) (𝓝 L))
    (hL1 : φ w1 ≠ pt 0 → φ w1 ≠ pole → ∃ L, Tendsto Λ (𝓝[strip m] w1) (𝓝 L))
    (ne : φ w0 ≠ φ w1) (U0 : φ w0 ∈ U) (U1 : φ w1 ∈ U)
    (Es : E.start = pt 0) (Ff : F.finish = pole) (Ef : E.finish = φ w0) (Fs : F.start = φ w1)
    (EU : E.trace ⊆ U) (FU : F.trace ⊆ U) {g0 : ℝ → ℂ} (h0 : Arc m φ w0 w1 g0) (a0 : Passage) (l0 : a0.line)
    (e0 : a0.packedLine.map expPacked = (E.join (Curve.ofFun (φ ∘ g0))).join F) :
    ∃ (T : Set ℂ) (k : ℤ), (∀ z ∈ T, pt (Complex.exp z) ∈ U) ∧ ∀ g : ℝ → ℂ, Arc m φ w0 w1 g →
      (∃ a : Passage, a.line ∧ a.packedLine.map expPacked = (E.join (Curve.ofFun (φ ∘ g))).join F ∧
        range a.pos = ran Λ T k g) ∧
      ∀ a : Passage, a.line → a.packedLine.map expPacked = (E.join (Curve.ofFun (φ ∘ g))).join F →
        ∃ j : ℤ, range a.pos = deck j '' ran Λ T k g := by
  have zI : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have oI : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have sI : Ioo (0 : ℝ) 1 ⊆ unitInterval := Ioo_subset_Icc_self
  -- the arcs in the sphere
  have Gc : ∀ g, Arc m φ w0 w1 g → ContinuousOn (φ ∘ g) unitInterval := fun g h =>
    c.cont.comp h.cont (h.closed r0 r1)
  have G0 : ∀ g, Arc m φ w0 w1 g → (φ ∘ g) 0 = φ w0 := fun g h => by simp [h.g0]
  have G1 : ∀ g, Arc m φ w0 w1 g → (φ ∘ g) 1 = φ w1 := fun g h => by simp [h.g1]
  have βs : ∀ g, Arc m φ w0 w1 g → (Curve.ofFun (φ ∘ g)).start = φ w0 := fun g h => by
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun (Gc g h), G0 g h]
  have βf : ∀ g, Arc m φ w0 w1 g → (Curve.ofFun (φ ∘ g)).finish = φ w1 := fun g h => by
    rw [IGBlueprint.Lib.N77_4Narrow.finish_ofFun (Gc g h), G1 g h]
  have j1 : ∀ g, Arc m φ w0 w1 g → E.finish = (Curve.ofFun (φ ∘ g)).start := fun g h => by rw [βs g h, Ef]
  have j2 : ∀ g, Arc m φ w0 w1 g → (Curve.ofFun (φ ∘ g)).finish = F.start := fun g h => by rw [βf g h, Fs]
  set β0 := Curve.ofFun (φ ∘ g0) with hβ0
  set H3 := IGBlueprint.Lib.N77_4Stubs.three E β0 F with hH3
  have cH3 : ContinuousOn H3 unitInterval := IGBlueprint.Lib.N77_4Stubs.continuousOn_three (j1 g0 h0) (j2 g0 h0)
  have X0 : (E.join β0).join F = Curve.ofFun H3 := IGBlueprint.Lib.N77_4Stubs.join_join (j1 g0 h0) (j2 g0 h0)
  have H30 : H3 0 = pt 0 := by
    rw [← Es]; show (if (0 : ℝ) ≤ 1 / 3 then E.run (3 * 0) else _) = _
    rw [if_pos (by norm_num), mul_zero]; rfl
  have H31 : H3 1 = pole := by
    rw [← Ff]; show (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else F.run (3 * 1 - 2)) = _
    rw [if_neg (by norm_num), if_neg (by norm_num)]; norm_num; rfl
  -- the canonical parametrization of the old path, and its logarithm
  obtain ⟨G, cG, Gz, Go, hG, eG⟩ := lift_fun l0
  have eGH : Curve.ofFun G = Curve.ofFun H3 := by rw [← eG, e0, X0]
  obtain ⟨lR, clR, hR⟩ := run_log cG Gz Go hG
  have cla : ContinuousOn (fun t => a0.pos (logit t)) (Ioo 0 1) := by
    refine l0.2.1.comp_continuousOn ?_
    unfold logit
    refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht => ?_) fun t ht => ?_
    · exact (sub_pos.2 ht.2).ne'
    · exact (div_pos ht.1 (sub_pos.2 ht.2)).ne'
  have ila : InjOn (fun t => a0.pos (logit t)) (Ioo 0 1) := by
    intro s hs t ht h
    have := l0.2.2.1 h
    rw [← logistic_logit hs, ← logistic_logit ht, this]
  have ilR : InjOn lR (Ioo 0 1) := (log_range cG Gz Go cla hG clR hR).2 ila
  set R : ℝ → Sph := (Curve.ofFun G).run with hRd
  have cR : Continuous R := IGBlueprint.Lib.N17_2Window.continuous_run _
  -- the clock of the old path
  obtain ⟨q, hq, eq⟩ : ∃ q : RawCurve, (∀ u : unitInterval, q u = H3 u) ∧ Curve.ofFun H3 = Curve.ofRaw q :=
    ⟨⟨fun u => H3 u, cH3.domRestrict⟩, fun _ => rfl, IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl⟩
  have hL := IGBlueprint.Lib.N15_1.clock_pos_of (p := q) (by
    rw [show q 0 = H3 0 from hq 0, show q 1 = H3 1 from hq 1, H30, H31]
    exact OnePoint.coe_ne_infty _)
  set P : ℝ → ℝ := fun t => (IGBlueprint.Lib.N4_3Rep.Phi q (projIcc 0 1 zero_le_one t) : ℝ) with hP
  have cP : Continuous P := continuous_subtype_val.comp
    ((IGBlueprint.Lib.N4_3Rep.Phi_continuous q).comp continuous_projIcc)
  have mP : Monotone P := fun s t h =>
    IGBlueprint.Lib.N4_3Rep.Phi_mono q (monotone_projIcc zero_le_one h)
  have PI : ∀ t, P t ∈ unitInterval := fun t => Subtype.prop _
  have P0 : P 0 = 0 := by
    simp only [hP, projIcc_of_mem zero_le_one zI]
    exact congrArg Subtype.val (IGBlueprint.Lib.N4_3Rep.Phi_zero q hL)
  have P1 : P 1 = 1 := by
    simp only [hP, projIcc_of_mem zero_le_one oI]
    exact congrArg Subtype.val (IGBlueprint.Lib.N4_3Rep.Phi_one q hL)
  have RP : ∀ s ∈ unitInterval, R (P s) = H3 s := by
    intro s hs
    have h1 := IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL ⟨s, hs⟩
    rw [← eq, hq] at h1
    simp only [hP, projIcc_of_mem zero_le_one hs, hRd, eGH]
    exact h1
  set c1 : ℝ := P (1 / 3) with hc1
  set c2 : ℝ := P (2 / 3) with hc2
  have t13 : (1 / 3 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have t23 : (2 / 3 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have c10 : 0 ≤ c1 := (PI _).1
  have c21 : c2 ≤ 1 := (PI _).2
  have Rc1 : R c1 = φ w0 := by
    rw [hc1, RP _ t13, hH3]
    show (if (1 / 3 : ℝ) ≤ 1 / 3 then E.run (3 * (1 / 3)) else _) = _
    rw [if_pos le_rfl, show (3 : ℝ) * (1 / 3) = 1 by norm_num]
    exact Ef
  have Rc2 : R c2 = φ w1 := by
    rw [hc2, RP _ t23, hH3]
    show (if (2 / 3 : ℝ) ≤ 1 / 3 then _ else if (2 / 3 : ℝ) ≤ 2 / 3 then β0.run (3 * (2 / 3) - 1) else _) = _
    rw [if_neg (by norm_num), if_pos le_rfl, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num]
    exact βf g0 h0
  have c12 : c1 < c2 := lt_of_le_of_ne (mP (by norm_num)) fun h => ne (by rw [← Rc1, ← Rc2, h])
  have RE : ∀ t ∈ unitInterval, t ≤ c1 → R t ∈ E.trace := by
    intro t ht h
    rcases h.eq_or_lt with e | h
    · rw [e, Rc1, ← Ef]; exact ⟨1, oI, rfl⟩
    obtain ⟨x, hx⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨t, ht⟩
    have ex : P x = t := by
      simp only [hP, projIcc_of_mem zero_le_one x.2, Subtype.coe_eta, hx]
    have x13 : (x : ℝ) ≤ 1 / 3 := by
      by_contra n
      have := mP (not_le.1 n).le
      rw [ex, ← hc1] at this
      exact absurd h (not_lt.2 this)
    rw [← ex, RP _ x.2, hH3]
    show (if (x : ℝ) ≤ 1 / 3 then E.run (3 * x) else _) ∈ E.trace
    rw [if_pos x13]
    exact ⟨_, ⟨by linarith [x.2.1], by linarith⟩, rfl⟩
  have RF : ∀ t ∈ unitInterval, c2 ≤ t → R t ∈ F.trace := by
    intro t ht h
    rcases h.eq_or_lt with e | h
    · rw [← e, Rc2, ← Fs]; exact ⟨0, zI, rfl⟩
    obtain ⟨x, hx⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨t, ht⟩
    have ex : P x = t := by
      simp only [hP, projIcc_of_mem zero_le_one x.2, Subtype.coe_eta, hx]
    have x23 : 2 / 3 < (x : ℝ) := by
      by_contra n
      have := mP (not_lt.1 n)
      rw [ex, ← hc2] at this
      exact absurd h (not_lt.2 this)
    rw [← ex, RP _ x.2, hH3]
    show (if (x : ℝ) ≤ 1 / 3 then _ else if (x : ℝ) ≤ 2 / 3 then _ else F.run (3 * x - 2)) ∈ F.trace
    rw [if_neg (by linarith), if_neg (by linarith)]
    exact ⟨_, ⟨by linarith, by linarith [x.2.2]⟩, rfl⟩
  have RU : ∀ t ∈ unitInterval, t ≤ c1 ∨ c2 ≤ t → R t ∈ U := by
    rintro t ht (h | h)
    · exact EU (RE t ht h)
    · exact FU (RF t ht h)
  have inU : ∀ g, Arc m φ w0 w1 g → ∀ u ∈ Ioo (0 : ℝ) 1, φ (g u) ∉ U := fun g h u hu => c.out _ (h.mem hu)
  have pt0U : pt 0 ∈ U := Es ▸ EU ⟨0, zI, rfl⟩
  have poleU : pole ∈ U := Ff ▸ FU ⟨1, oI, rfl⟩
  have expval : ∀ z ∈ strip m, ∀ v : ℂ, φ z = pt v → Complex.exp (Λ z) = v := fun z hz v e =>
    OnePoint.coe_injective ((c.val z hz).symm.trans e)
  -- the sheet of the old arc
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∃ τ : ℝ → ℝ, Continuous τ ∧ τ 0 = c1 ∧ τ 1 = c2 ∧ MapsTo τ (Ioo 0 1) (Ioo c1 c2) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, lR (τ u) = deck k (Λ (g0 u)) := by
    obtain ⟨p, hp, ep⟩ : ∃ p : RawCurve, (∀ u : unitInterval, p u = (φ ∘ g0) u) ∧ β0 = Curve.ofRaw p :=
      ⟨⟨fun u => (φ ∘ g0) u, (Gc g0 h0).domRestrict⟩, fun _ => rfl, IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl⟩
    have hLp := IGBlueprint.Lib.N15_1.clock_pos_of (p := p) (by
      rw [show p 0 = (φ ∘ g0) 0 from hp 0, show p 1 = (φ ∘ g0) 1 from hp 1, G0 g0 h0, G1 g0 h0]
      exact ne)
    set Q : ℝ → ℝ := fun t => (IGBlueprint.Lib.N4_3Rep.Phi p (projIcc 0 1 zero_le_one t) : ℝ) with hQ
    have cQ : Continuous Q := continuous_subtype_val.comp
      ((IGBlueprint.Lib.N4_3Rep.Phi_continuous p).comp continuous_projIcc)
    have QI : ∀ t, Q t ∈ unitInterval := fun t => Subtype.prop _
    have Q0 : Q 0 = 0 := by
      simp only [hQ, projIcc_of_mem zero_le_one zI]
      exact congrArg Subtype.val (IGBlueprint.Lib.N4_3Rep.Phi_zero p hLp)
    have Q1 : Q 1 = 1 := by
      simp only [hQ, projIcc_of_mem zero_le_one oI]
      exact congrArg Subtype.val (IGBlueprint.Lib.N4_3Rep.Phi_one p hLp)
    have βQ : ∀ u ∈ unitInterval, β0.run (Q u) = φ (g0 u) := by
      intro u hu
      have h1 := IGBlueprint.Lib.N15_1.run_ofRaw_Phi hLp ⟨u, hu⟩
      rw [← ep, hp] at h1
      simp only [hQ, projIcc_of_mem zero_le_one hu]
      exact h1
    set τ : ℝ → ℝ := fun u => P ((Q u + 1) / 3) with hτ
    have cτ : Continuous τ := cP.comp ((cQ.add continuous_const).div_const _)
    have τ0 : τ 0 = c1 := by simp only [hτ, Q0, hc1]; norm_num
    have τ1 : τ 1 = c2 := by simp only [hτ, Q1, hc2]; norm_num
    have s3 : ∀ u, (Q u + 1) / 3 ∈ unitInterval := fun u =>
      ⟨by linarith [(QI u).1], by linarith [(QI u).2]⟩
    have Rτ : ∀ u ∈ unitInterval, R (τ u) = φ (g0 u) := by
      intro u hu
      simp only [hτ]
      rw [RP _ (s3 u), hH3]
      unfold IGBlueprint.Lib.N77_4Stubs.three
      rcases eq_or_lt_of_le (QI u).1 with z | z
      · rw [← z, if_pos (by norm_num), show (3 : ℝ) * ((0 + 1) / 3) = 1 by norm_num]
        have h2 := βQ u hu
        rw [← z] at h2
        rw [← h2]
        exact j1 g0 h0
      · rw [if_neg (by rw [not_le]; linarith), if_pos (by linarith [(QI u).2]),
          show (3 : ℝ) * ((Q u + 1) / 3) - 1 = Q u by ring, βQ u hu]
    have into : MapsTo τ (Ioo 0 1) (Ioo c1 c2) := by
      intro u hu
      refine ⟨lt_of_le_of_ne (mP (by linarith [(QI u).1])) fun e => ?_,
        lt_of_le_of_ne (mP (by linarith [(QI u).2])) fun e => ?_⟩
      · have h2 := Rτ u (sI hu)
        rw [show τ u = c1 from e.symm, Rc1] at h2
        exact inU g0 h0 u hu (h2 ▸ U0)
      · have h2 := Rτ u (sI hu)
        rw [show τ u = c2 from e, Rc2] at h2
        exact inU g0 h0 u hu (h2 ▸ U1)
    have into' : MapsTo τ (Ioo 0 1) (Ioo 0 1) := fun u hu =>
      ⟨lt_of_le_of_lt c10 (into hu).1, lt_of_lt_of_le (into hu).2 c21⟩
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    obtain ⟨k, hk⟩ := log_diff (A := Ioo (0 : ℝ) 1) (fun u => lR (τ u)) (fun u => Λ (g0 u))
      (clR.comp_continuous (cτ.comp continuous_subtype_val) fun u => into' u.2)
      (c.cΛ.comp_continuous ((h0.cont.mono sI).domRestrict) fun u => h0.mem u.2)
      (fun u => by
        have h1 := hR _ (into' u.2)
        rw [Rτ u (sI u.2), c.val _ (h0.mem u.2)] at h1
        exact OnePoint.coe_injective h1)
    exact ⟨k, τ, cτ, τ0, τ1, into, fun u hu => hk ⟨u, hu⟩⟩
  obtain ⟨τ, cτ, τ0, τ1, into, lτ⟩ := hk
  have τsurj : SurjOn τ (Ioo 0 1) (Ioo c1 c2) := by
    have := intermediate_value_Ioo (zero_le_one' ℝ) cτ.continuousOn
    rwa [τ0, τ1] at this
  set T : Set ℂ := lR '' (Ioo 0 1 ∩ {t | t ≤ c1 ∨ c2 ≤ t}) with hT
  refine ⟨T, k, ?_, fun g h => ?_⟩
  · rintro z ⟨t, ⟨ht, hc⟩, rfl⟩
    rw [hR t ht]
    exact RU t (sI ht) hc
  have d0 : (0 : ℝ) < c2 - c1 := sub_pos.2 c12
  set v : ℝ → ℝ := fun t => (t - c1) / (c2 - c1) with hv
  have cv : Continuous v := (continuous_id.sub continuous_const).div_const _
  have v1 : v c1 = 0 := by simp [hv]
  have v2 : v c2 = 1 := by simp only [hv]; exact div_self d0.ne'
  have vI : ∀ t ∈ Icc c1 c2, v t ∈ unitInterval := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) d0.le, (div_le_one d0).2 (by linarith [ht.2])⟩
  have vO : ∀ t ∈ Ioo c1 c2, v t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨div_pos (by linarith [ht.1]) d0, (div_lt_one d0).2 (by linarith [ht.2])⟩
  set H : ℝ → Sph := fun t => if t ≤ c1 then R t else if t ≤ c2 then φ (g (v t)) else R t with hH
  set l : ℝ → ℂ := fun t => if t ≤ c1 then lR t else if t < c2 then deck k (Λ (g (v t))) else lR t with hl
  have Hlow : ∀ t, t ≤ c1 → H t = R t := fun t h => if_pos h
  have Hmid : ∀ t ∈ Icc c1 c2, H t = φ (g (v t)) := by
    intro t ht
    rcases ht.1.eq_or_lt with e | a
    · rw [Hlow t e.ge, ← e, v1, h.g0, Rc1]
    · simp only [hH, if_neg (not_le.2 a), if_pos ht.2]
  have Hhigh : ∀ t, c2 ≤ t → H t = R t := by
    intro t ht
    rcases ht.eq_or_lt with e | a
    · rw [← e, Hmid c2 ⟨c12.le, le_rfl⟩, v2, h.g1, Rc2]
    · simp only [hH, if_neg (not_le.2 (c12.trans a)), if_neg (not_le.2 a)]
  have cH : ContinuousOn H unitInterval := by
    have a : ContinuousOn H (Icc 0 c1) := cR.continuousOn.congr fun t ht => Hlow t ht.2
    have b : ContinuousOn H (Icc c1 c2) :=
      ((Gc g h).comp cv.continuousOn (fun t ht => vI t ht)).congr Hmid
    have d : ContinuousOn H (Icc c2 1) := cR.continuousOn.congr fun t ht => Hhigh t ht.1
    have := (a.union_of_isClosed b isClosed_Icc isClosed_Icc).union_of_isClosed d
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc c10 c12.le, Icc_union_Icc_eq_Icc (c10.trans c12.le) c21] at this
  have H0 : H 0 = pt 0 := by
    rw [Hlow 0 c10, ← P0, RP 0 zI, H30]
  have H1 : H 1 = pole := by
    rw [Hhigh 1 c21, ← P1, RP 1 oI, H31]
  have llow : ∀ t, t ≤ c1 → l t = lR t := fun t h => if_pos h
  have lhigh : ∀ t, c2 ≤ t → l t = lR t := fun t ht => by
    simp only [hl, if_neg (not_le.2 (c12.trans_le ht)), if_neg (not_lt.2 ht)]
  have lmid : ∀ t ∈ Ioo c1 c2, l t = deck k (Λ (g (v t))) := fun t ht => by
    simp only [hl, if_neg (not_le.2 ht.1), if_pos ht.2]
  have hlH : ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (l t)) = H t := by
    intro t ht
    rcases le_or_gt t c1 with a | a
    · rw [llow t a, Hlow t a, hR t ht]
    rcases lt_or_ge t c2 with b | b
    · rw [lmid t ⟨a, b⟩, Hmid t ⟨a.le, b.le⟩, exp_deck, ← c.val _ (h.mem (vO t ⟨a, b⟩))]
    · rw [lhigh t b, Hhigh t b, hR t ht]
  -- the two ends of the middle piece
  have delta : ∀ z : ℂ, Continuous fun x : ℂ => deck k x := fun _ => by unfold deck; fun_prop
  have edge : ∀ (s e : ℝ) (w : ℂ), s ∈ Ioo (0 : ℝ) 1 → R s = φ w → (φ w ≠ pt 0 → φ w ≠ pole →
      ∃ L, Tendsto Λ (𝓝[strip m] w) (𝓝 L)) → φ w ∈ U → τ e = s → e ∈ unitInterval →
      (∀ a : Arc m φ w0 w1 g, Tendsto g (𝓝[Ioo 0 1] e) (𝓝[strip m] w)) →
      (∀ a : Arc m φ w0 w1 g0, Tendsto g0 (𝓝[Ioo 0 1] e) (𝓝[strip m] w)) →
      (𝓝[Ioo (0 : ℝ) 1] e).NeBot → Tendsto (fun u => deck k (Λ (g u))) (𝓝[Ioo 0 1] e) (𝓝 (lR s)) := by
    intro s e w hs Rs hLw _ τe _ tg tg0 nb
    have n0 : φ w ≠ pt 0 := by
      intro e0
      have := hR s hs
      rw [Rs, e0] at this
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective this)
    have np : φ w ≠ pole := by
      intro e0
      have := hR s hs
      rw [Rs, e0] at this
      exact OnePoint.coe_ne_infty _ this
    obtain ⟨L, hLt⟩ := hLw n0 np
    have dk : ContinuousAt (fun x : ℂ => deck k x) L := (delta L).continuousAt
    have t0 : Tendsto (fun u => deck k (Λ (g0 u))) (𝓝[Ioo 0 1] e) (𝓝 (deck k L)) :=
      dk.tendsto.comp (hLt.comp (tg0 h0))
    have t1 : Tendsto (fun u => lR (τ u)) (𝓝[Ioo 0 1] e) (𝓝 (lR s)) := by
      have c1' : ContinuousAt lR (τ e) := τe ▸ clR.continuousAt (isOpen_Ioo.mem_nhds hs)
      have c2' : ContinuousAt (fun u => lR (τ u)) e := c1'.comp cτ.continuousAt
      have := c2'.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
      rwa [τe] at this
    have eq1 : deck k L = lR s := by
      refine tendsto_nhds_unique t0 (t1.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact lτ u hu
    rw [← eq1]
    exact dk.tendsto.comp (hLt.comp (tg h))
  have ends : ∀ (f : ℝ → ℂ), Arc m φ w0 w1 f → Tendsto f (𝓝[Ioo 0 1] 0) (𝓝[strip m] w0) ∧
      Tendsto f (𝓝[Ioo 0 1] 1) (𝓝[strip m] w1) := by
    intro f hf
    refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
    · rw [← hf.g0]; exact (hf.cont 0 zI).mono sI
    · filter_upwards [self_mem_nhdsWithin] with u hu using hf.mem hu
    · rw [← hf.g1]; exact (hf.cont 1 oI).mono sI
    · filter_upwards [self_mem_nhdsWithin] with u hu using hf.mem hu
  have nb0 : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  have nb1 : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
  have at1 : 0 < c1 → Tendsto (fun u => deck k (Λ (g u))) (𝓝[Ioo 0 1] 0) (𝓝 (lR c1)) := fun p =>
    edge c1 0 w0 ⟨p, lt_of_lt_of_le c12 c21⟩ Rc1 hL0 U0 τ0 zI (fun a => (ends g a).1) (fun a => (ends g0 a).1) nb0
  have at2 : c2 < 1 → Tendsto (fun u => deck k (Λ (g u))) (𝓝[Ioo 0 1] 1) (𝓝 (lR c2)) := fun p =>
    edge c2 1 w1 ⟨lt_of_le_of_lt c10 c12, p⟩ Rc2 hL1 U1 τ1 oI (fun a => (ends g a).2) (fun a => (ends g0 a).2) nb1
  have cΛg : ContinuousOn (fun u => deck k (Λ (g u))) (Ioo 0 1) :=
    (delta 0).comp_continuousOn (c.cΛ.comp (h.cont.mono sI) h.mem)
  have cl : ContinuousOn l (Ioo 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have cr : ContinuousAt lR t := clR.continuousAt (isOpen_Ioo.mem_nhds ht)
    have cmid : ∀ s ∈ Ioo c1 c2, ContinuousAt (fun x => deck k (Λ (g (v x)))) s := fun s hs =>
      (cΛg.continuousAt (isOpen_Ioo.mem_nhds (vO s hs))).comp cv.continuousAt
    rcases lt_trichotomy t c1 with a | a | a
    · refine cr.congr ?_
      filter_upwards [Iio_mem_nhds a] with x hx using (llow x hx.le).symm
    · have p : 0 < c1 := a ▸ ht.1
      rw [a] at cr ⊢
      refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
      · refine cr.continuousWithinAt.congr (fun x hx => llow x hx) (llow _ le_rfl)
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have m1 : Tendsto v (𝓝[>] c1) (𝓝[Ioo 0 1] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨v1 ▸ cv.continuousAt.continuousWithinAt, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT c12] with x hx using vO x hx
        show Tendsto l (𝓝[>] c1) (𝓝 (l c1))
        rw [llow c1 le_rfl]
        refine ((at1 p).comp m1).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT c12] with x hx using (lmid x hx).symm
    rcases lt_trichotomy t c2 with b | b | b
    · refine (cmid t ⟨a, b⟩).congr ?_
      filter_upwards [Ioo_mem_nhds a b] with x hx using (lmid x hx).symm
    · have p : c2 < 1 := b ▸ ht.2
      rw [b] at cr ⊢
      refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
      · rw [← continuousWithinAt_Iio_iff_Iic]
        have m2 : Tendsto v (𝓝[<] c2) (𝓝[Ioo 0 1] 1) := by
          refine tendsto_nhdsWithin_iff.2 ⟨v2 ▸ cv.continuousAt.continuousWithinAt, ?_⟩
          filter_upwards [Ioo_mem_nhdsLT c12] with x hx using vO x hx
        show Tendsto l (𝓝[<] c2) (𝓝 (l c2))
        rw [lhigh c2 le_rfl]
        refine ((at2 p).comp m2).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT c12] with x hx using (lmid x hx).symm
      · refine cr.continuousWithinAt.congr (fun x hx => lhigh x hx) (lhigh _ le_rfl)
    · refine cr.congr ?_
      filter_upwards [Ioi_mem_nhds b] with x hx using (lhigh x hx.le).symm
  have ig : InjOn (fun u => deck k (Λ (g u))) (Ioo 0 1) := by
    intro s hs t ht e
    have : Λ (g s) = Λ (g t) := by
      have := congrArg (deck (-k)) e
      simpa [deck_deck, deck_zero] using this
    have eg := c.inj (h.mem hs) (h.mem ht) this
    exact h.inj (sI hs) (sI ht) (by simp only [eg])
  have il : InjOn l (Ioo 0 1) := by
    have outer : ∀ t ∈ Ioo (0 : ℝ) 1, t ≤ c1 ∨ c2 ≤ t → l t = lR t ∧ H t ∈ U := by
      rintro t ht (a | a)
      · exact ⟨llow t a, (Hlow t a).symm ▸ RU t (sI ht) (Or.inl a)⟩
      · exact ⟨lhigh t a, (Hhigh t a).symm ▸ RU t (sI ht) (Or.inr a)⟩
    have inner : ∀ t ∈ Ioo c1 c2, H t ∉ U := fun t ht => by
      rw [Hmid t ⟨ht.1.le, ht.2.le⟩]; exact inU g h _ (vO t ht)
    have split : ∀ t : ℝ, (t ≤ c1 ∨ c2 ≤ t) ∨ t ∈ Ioo c1 c2 := fun t => by
      rcases le_or_gt t c1 with a | a
      · exact Or.inl (Or.inl a)
      rcases lt_or_ge t c2 with b | b
      · exact Or.inr ⟨a, b⟩
      · exact Or.inl (Or.inr b)
    intro s hs t ht e
    have eH : H s = H t := by rw [← hlH s hs, ← hlH t ht, e]
    rcases split s with a | a <;> rcases split t with b | b
    · rw [(outer s hs a).1, (outer t ht b).1] at e
      exact ilR hs ht e
    · exact absurd (eH ▸ (outer s hs a).2) (inner t b)
    · exact absurd (eH.symm ▸ (outer t ht b).2) (inner s a)
    · rw [lmid s a, lmid t b] at e
      have := ig (vO s a) (vO t b) e
      simp only [hv] at this
      have := (div_left_inj' d0.ne').1 this
      linarith
  have rng : l '' Ioo 0 1 = ran Λ T k g := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_or_gt t c1 with a | a
      · exact Or.inl ⟨t, ⟨ht, Or.inl a⟩, (llow t a).symm⟩
      rcases lt_or_ge t c2 with b | b
      · exact Or.inr ⟨v t, vO t ⟨a, b⟩, (lmid t ⟨a, b⟩).symm⟩
      · exact Or.inl ⟨t, ⟨ht, Or.inr b⟩, (lhigh t b).symm⟩
    · rintro (⟨t, ⟨ht, a | a⟩, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨t, ht, llow t a⟩
      · exact ⟨t, ht, lhigh t a⟩
      have x : c1 + (c2 - c1) * u ∈ Ioo c1 c2 := by
        have h1 := mul_pos d0 hu.1
        have h2 := mul_lt_mul_of_pos_left hu.2 d0
        exact ⟨by linarith, by linarith⟩
      refine ⟨_, ⟨lt_of_le_of_lt c10 x.1, lt_of_lt_of_le x.2 c21⟩, ?_⟩
      rw [lmid _ x]
      have : v (c1 + (c2 - c1) * u) = u := by
        simp only [hv]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ d0.ne']
      rw [this]
  -- the new path is this function
  have curve : (E.join (Curve.ofFun (φ ∘ g))).join F = Curve.ofFun H := by
    set β := Curve.ofFun (φ ∘ g) with hβ
    obtain ⟨p, hp, ep⟩ : ∃ p : RawCurve, (∀ u : unitInterval, p u = (φ ∘ g) u) ∧ β = Curve.ofRaw p :=
      ⟨⟨fun u => (φ ∘ g) u, (Gc g h).domRestrict⟩, fun _ => rfl, IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl⟩
    have hLp := IGBlueprint.Lib.N15_1.clock_pos_of (p := p) (by
      rw [show p 0 = (φ ∘ g) 0 from hp 0, show p 1 = (φ ∘ g) 1 from hp 1, G0 g h, G1 g h]
      exact ne)
    have inj : Function.Injective (IGBlueprint.Lib.N4_3Rep.Phi p) := by
      intro a b e
      have := IGBlueprint.Lib.N4_3Rep.eq_of_Phi_eq p hLp e
      rw [hp, hp] at this
      exact Subtype.ext (h.inj a.2 b.2 this)
    have surj := IGBlueprint.Lib.N4_3Rep.Phi_surj p hLp
    set eqv : unitInterval ≃ unitInterval := Equiv.ofBijective _ ⟨inj, surj⟩ with heqv
    set hom := Continuous.homeoOfEquivCompactToT2 (f := eqv) (IGBlueprint.Lib.N4_3Rep.Phi_continuous p) with hhom
    set ψ : ℝ → ℝ := fun t => (hom.symm (projIcc 0 1 zero_le_one t) : ℝ) with hψ
    have cψ : Continuous ψ := continuous_subtype_val.comp (hom.symm.continuous.comp continuous_projIcc)
    have ψI : ∀ t, ψ t ∈ unitInterval := fun t => Subtype.prop _
    have Φψ : ∀ x : unitInterval, IGBlueprint.Lib.N4_3Rep.Phi p (hom.symm x) = x := fun x =>
      hom.apply_symm_apply x
    have ψΦ : ∀ x y : unitInterval, IGBlueprint.Lib.N4_3Rep.Phi p x = y → hom.symm y = x := fun x y e =>
      inj (by rw [Φψ, e])
    have mψ : Monotone ψ := by
      intro s t hst
      have h1 := monotone_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one hst
      by_contra n
      have h2 : hom.symm (projIcc 0 1 zero_le_one t) < hom.symm (projIcc 0 1 zero_le_one s) := not_le.1 n
      have h3 := IGBlueprint.Lib.N4_3Rep.Phi_mono p h2.le
      rw [Φψ, Φψ] at h3
      have h4 := le_antisymm h1 h3
      rw [h4] at h2
      exact lt_irrefl _ h2
    have ψ0 : ψ 0 = 0 := by
      simp only [hψ, projIcc_of_mem zero_le_one zI]
      exact congrArg Subtype.val (ψΦ 0 ⟨0, zI⟩ (by
        rw [IGBlueprint.Lib.N4_3Rep.Phi_zero p hLp]; rfl))
    have ψ1 : ψ 1 = 1 := by
      simp only [hψ, projIcc_of_mem zero_le_one oI]
      exact congrArg Subtype.val (ψΦ 1 ⟨1, oI⟩ (by
        rw [IGBlueprint.Lib.N4_3Rep.Phi_one p hLp]; rfl))
    have βψ : ∀ t ∈ unitInterval, β.run t = (φ ∘ g) (ψ t) := by
      intro t ht
      have h1 := IGBlueprint.Lib.N15_1.run_ofRaw_Phi hLp (hom.symm ⟨t, ht⟩)
      rw [← ep, hp, Φψ] at h1
      simp only [hψ, projIcc_of_mem zero_le_one ht]
      exact h1
    set lam : ℝ → ℝ := fun t => if t ≤ 1 / 3 then P t else
      if t ≤ 2 / 3 then c1 + (c2 - c1) * ψ (3 * t - 1) else P t with hlam
    have mid : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), lam t = c1 + (c2 - c1) * ψ (3 * t - 1) := by
      intro t ht
      rcases ht.1.eq_or_lt with e | a
      · rw [← e]
        simp only [hlam, if_pos le_rfl]
        rw [show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, ψ0, mul_zero, add_zero]
      · simp only [hlam, if_neg (not_le.2 a), if_pos ht.2]
    have low : ∀ t, t ≤ 1 / 3 → lam t = P t := fun t ht => if_pos ht
    have high : ∀ t, 2 / 3 ≤ t → lam t = P t := by
      intro t ht
      rcases ht.eq_or_lt with e | a
      · rw [← e, mid _ ⟨by norm_num, le_rfl⟩, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num, ψ1, ← hc2]
        ring
      · simp only [hlam, if_neg (not_le.2 (show (1 / 3 : ℝ) < t by linarith)), if_neg (not_le.2 a)]
    have midI : ∀ t, c1 + (c2 - c1) * ψ t ∈ Icc c1 c2 := fun t => by
      have h1 := mul_nonneg d0.le (ψI t).1
      have h2 := mul_le_mul_of_nonneg_left (ψI t).2 d0.le
      exact ⟨by linarith, by linarith⟩
    have clam : Continuous lam := by
      refine Continuous.if_le cP ?_ continuous_id continuous_const fun t ht => ?_
      · refine Continuous.if_le ?_ cP continuous_id continuous_const fun t ht => ?_
        · exact continuous_const.add (continuous_const.mul (cψ.comp ((continuous_const.mul continuous_id).sub continuous_const)))
        · rw [show t = 2 / 3 from ht, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num, ψ1, ← hc2]; ring
      · rw [show t = 1 / 3 from ht, if_pos (by norm_num), show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, ψ0, ← hc1]; ring
    have mlam : Monotone lam := by
      have a : MonotoneOn lam (Iic (1 / 3)) := fun s hs t ht hst => by
        rw [low s hs, low t ht]; exact mP hst
      have b : MonotoneOn lam (Icc (1 / 3) (2 / 3)) := fun s hs t ht hst => by
        rw [mid s hs, mid t ht]
        have := mψ (show 3 * s - 1 ≤ 3 * t - 1 by linarith)
        have := mul_le_mul_of_nonneg_left this d0.le
        linarith
      have d : MonotoneOn lam (Ici (2 / 3)) := fun s hs t ht hst => by
        rw [high s hs, high t ht]; exact mP hst
      have ab : MonotoneOn lam (Iic (2 / 3)) := by
        have := a.union_right b isGreatest_Iic (isLeast_Icc (by norm_num))
        rwa [Iic_union_Icc_eq_Iic (by norm_num)] at this
      have := ab.union_right d isGreatest_Iic isLeast_Ici
      rwa [Iic_union_Ici, monotoneOn_univ] at this
    have lam0 : lam 0 = 0 := by rw [low 0 (by norm_num), P0]
    have lam1 : lam 1 = 1 := by rw [high 1 (by norm_num), P1]
    have lamI : ∀ u ∈ unitInterval, lam u ∈ unitInterval := fun u hu =>
      ⟨lam0 ▸ mlam hu.1, lam1 ▸ mlam hu.2⟩
    have comp : Curve.ofFun (H ∘ lam) = Curve.ofFun H :=
      IGBlueprint.Lib.StrongMarkov.ofFun_comp' cH lamI clam.continuousOn (mlam.monotoneOn _) lam0 lam1
    rw [IGBlueprint.Lib.N77_4Stubs.join_join (j1 g h) (j2 g h), ← comp]
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun t ht => ?_
    have old : t ≤ 1 / 3 ∨ 2 / 3 < t → IGBlueprint.Lib.N77_4Stubs.three E β F t = H3 t := by
      rintro (a | a)
      · rw [hH3]
        unfold IGBlueprint.Lib.N77_4Stubs.three
        simp only [if_pos a]
      · have a' : ¬ t ≤ 1 / 3 := by rw [not_le]; linarith
        rw [hH3]
        unfold IGBlueprint.Lib.N77_4Stubs.three
        simp only [if_neg a', if_neg (not_le.2 a)]
    simp only [Function.comp]
    rcases le_or_gt t (1 / 3) with a | a
    · have b : P t ≤ c1 := hc1 ▸ mP a
      rw [old (Or.inl a), low t a, Hlow _ b, RP t ht]
    rcases le_or_gt t (2 / 3) with b | b
    · have m1 := midI (3 * t - 1)
      have u3 : 3 * t - 1 ∈ unitInterval := ⟨by linarith, by linarith⟩
      rw [mid t ⟨a.le, b⟩, Hmid _ m1]
      have : v (c1 + (c2 - c1) * ψ (3 * t - 1)) = ψ (3 * t - 1) := by
        simp only [hv]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ d0.ne']
      rw [this]
      show (if t ≤ 1 / 3 then _ else if t ≤ 2 / 3 then β.run (3 * t - 1) else _) = _
      rw [if_neg (not_le.2 a), if_pos b, βψ _ u3]
      rfl
    · have b' : c2 ≤ P t := hc2 ▸ mP b.le
      rw [old (Or.inr b), high t b.le, Hhigh _ b', RP t ht]
  obtain ⟨ex, al⟩ := line_of_log cH il H0 H1 cl hlH
  rw [curve, ← rng]
  exact ⟨ex, al⟩

/-- **Exchange of the middle one of three ordered lifts.** `q` runs through the arc `g` and `q'` through `g'`;
the outer lifts run through the arc `h`, which misses the translates of both. -/
theorem move (c : Chart m φ Λ U) {p q q' r : Passage} (hp : p.line) (hq : q.line) (hq' : q'.line) (hr : r.line)
    (l1 : Low p q) (l2 : Low q r) (n1 : ¬ p.sharedAny q) (n2 : ¬ q.sharedAny r)
    {w0 w1 z0 z1 : ℂ} {g g' h : ℝ → ℂ} (hg : Arc m φ w0 w1 g) (hg' : Arc m φ w0 w1 g') (hh : Arc m φ z0 z1 h)
    (r0 : w0.re = 0) (dg : ∀ j : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, g u ≠ deck j (h v))
    (dg' : ∀ j : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, g' u ≠ deck j (h v))
    (dw : ∀ j : ℤ, ∀ v ∈ unitInterval, w0 ≠ deck j (h v))
    {To T : Set ℂ} (hTo : ∀ z ∈ To, pt (Complex.exp z) ∈ U) {ko k n1' n2' mm : ℤ}
    (ep : range p.pos = deck n1' '' ran Λ To ko h) (er : range r.pos = deck n2' '' ran Λ To ko h)
    (eq : range q.pos = deck mm '' ran Λ T k g) (eq' : range q'.pos = deck mm '' ran Λ T k g') :
    Low p q' ∧ Low q' r ∧ ¬ p.sharedAny q' ∧ ¬ q'.sharedAny r := by
  have sI : Ioo (0 : ℝ) 1 ⊆ unitInterval := Ioo_subset_Icc_self
  have zI : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  -- a disc at the common start which misses all translates of `h`
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ z : ℂ, dist z w0 < ε → ∀ j : ℤ, ∀ v ∈ unitInterval, z ≠ deck j (h v) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      (Complex.continuous_im.comp_continuousOn hh.cont)).isBounded.exists_norm_le
    have hB' : ∀ v ∈ unitInterval, |(h v).im| ≤ B := fun v hv => by
      simpa using hB _ ⟨v, hv, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (B + |w0.im| + 1)
    have T0 : 0 < fullTurn := by unfold fullTurn; positivity
    have T1 : 1 ≤ fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
    set C : Set ℂ := ⋃ j ∈ Finset.Icc (-(N : ℤ)) N, deck j '' (h '' unitInterval) with hC
    have Cc : IsClosed C := by
      refine isClosed_biUnion_finset fun j _ => (IsCompact.image ?_ (by unfold deck; fun_prop)).isClosed
      exact isCompact_Icc.image_of_continuousOn hh.cont
    have wC : w0 ∉ C := by
      intro hw
      obtain ⟨j, -, _, ⟨v, hv, rfl⟩, e⟩ := mem_iUnion₂.1 hw
      exact dw j v hv e.symm
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 Cc.isOpen_compl w0 wC
    refine ⟨min δ 1, lt_min δ0 one_pos, fun z hz j v hv e => ?_⟩
    have zC : z ∈ C := by
      refine mem_iUnion₂.2 ⟨j, ?_, _, ⟨v, hv, rfl⟩, e.symm⟩
      have h1 : |z.im - w0.im| < 1 := by
        have := Complex.abs_im_le_norm (z - w0)
        rw [Complex.sub_im] at this
        exact lt_of_le_of_lt this (by rw [← dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_right _ _))
      have h2 : z.im = (h v).im + fullTurn * j := by rw [e]; simp [deck]
      have h3 : |fullTurn * (j : ℝ)| < B + |w0.im| + 1 := by
        have : fullTurn * (j : ℝ) = (z.im - w0.im) + w0.im - (h v).im := by rw [h2]; ring
        rw [this]
        have a := abs_sub ((z.im - w0.im) + w0.im) (h v).im
        have b := abs_add_le (z.im - w0.im) w0.im
        linarith [hB' v hv]
      have h4 : |(j : ℝ)| < N := by
        rw [abs_mul, abs_of_pos T0] at h3
        have := le_mul_of_one_le_left (abs_nonneg (j : ℝ)) T1
        linarith
      have h5 := abs_lt.1 h4
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast h5.1.le, by exact_mod_cast h5.2.le⟩
    exact hδ (lt_of_lt_of_le hz (min_le_left _ _)) zC
  set D : Set ℂ := strip m ∩ Metric.ball w0 ε with hD
  have Dc : Convex ℝ D := by
    refine Convex.inter ?_ (convex_ball _ _)
    exact (convex_Ioo (0 : ℝ) m).linear_preimage Complex.reLm
  have meets : ∀ f : ℝ → ℂ, Arc m φ w0 w1 f → IsPreconnected (D ∪ f '' Ioo 0 1) := by
    intro f hf
    have t : Tendsto f (𝓝[Ioo 0 1] 0) (𝓝 w0) := by
      rw [← hf.g0]; exact (hf.cont 0 zI).mono sI
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
    obtain ⟨u, ub, uI⟩ := ((t.eventually (Metric.ball_mem_nhds w0 ε0)).and self_mem_nhdsWithin).exists
    exact IsPreconnected.union (f u) ⟨hf.mem uI, ub⟩ ⟨u, uI, rfl⟩ Dc.isPreconnected
      (isPreconnected_Ioo.image _ (hf.cont.mono sI))
  set V : Set ℂ := D ∪ g '' Ioo 0 1 ∪ g' '' Ioo 0 1 with hV
  have Dne : D.Nonempty := by
    have t : Tendsto g (𝓝[Ioo 0 1] 0) (𝓝 w0) := by
      rw [← hg.g0]; exact (hg.cont 0 zI).mono sI
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
    obtain ⟨u, ub, uI⟩ := ((t.eventually (Metric.ball_mem_nhds w0 ε0)).and self_mem_nhdsWithin).exists
    exact ⟨g u, hg.mem uI, ub⟩
  have Vc : IsPreconnected V := by
    have e : V = (D ∪ g '' Ioo 0 1) ∪ (D ∪ g' '' Ioo 0 1) := by
      rw [hV]; ext z; simp only [mem_union]; tauto
    obtain ⟨d, hd⟩ := Dne
    rw [e]
    exact IsPreconnected.union d (Or.inl hd) (Or.inl hd) (meets g hg) (meets g' hg')
  have VS : V ⊆ strip m := by
    rintro z ((hz | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
    exacts [hz.1, hg.mem hu, hg'.mem hu]
  have Vh : ∀ z ∈ V, ∀ j : ℤ, ∀ v ∈ Ioo (0 : ℝ) 1, z ≠ deck j (h v) := by
    rintro z ((hz | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) j v hv
    exacts [hε z hz.2 j v (sI hv), dg j u hu v hv, dg' j u hu v hv]
  set W : Set ℂ := (fun z => deck mm (deck k (Λ z))) '' V with hW
  have Wc : IsPreconnected W := by
    have cd : Continuous fun x : ℂ => deck mm (deck k x) := by unfold deck; fun_prop
    exact Vc.image _ (cd.comp_continuousOn (c.cΛ.mono VS))
  have Wo : ∀ n : ℤ, Disjoint W (deck n '' ran Λ To ko h) := by
    intro n
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨y, hy | ⟨v, hv, rfl⟩, e⟩
    · have h1 := hTo y hy
      have h2 : Complex.exp y = Complex.exp (Λ z) := by
        have := congrArg Complex.exp e
        rwa [exp_deck, exp_deck, exp_deck] at this
      rw [h2, ← c.val z (VS hz)] at h1
      exact c.out z (VS hz) h1
    · have hv' : h v ∈ strip m := hh.mem hv
      have h1 : Λ (deck (n + ko - mm - k) (h v)) = Λ z := by
        rw [c.eqv _ hv']
        have := congrArg (deck (-(mm + k))) e
        simp only [deck_deck] at this
        rw [show -(mm + k) + (n + ko) = n + ko - mm - k by ring,
          show -(mm + k) + (mm + k) = 0 by ring, deck_zero] at this
        exact this
      have h2 := c.inj ((deck_strip _).2 hv') (VS hz) h1
      exact Vh z hz _ v hv h2.symm
  have eqa : ∀ f : ℝ → ℂ, ∀ u ∈ Ioo (0 : ℝ) 1, f u ∈ V → deck mm (deck k (Λ (f u))) ∈ W := fun f u _ h =>
    ⟨_, h, rfl⟩
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine swap_lower hp hq hq' hr l1 l2 n1 n2 W Wc (ep ▸ Wo n1') (er ▸ Wo n2') ?_ ?_
  · refine ⟨_, eqa g _ half (Or.inl (Or.inr ⟨_, half, rfl⟩)), ?_⟩
    rw [eq]
    exact ⟨_, Or.inr ⟨_, half, rfl⟩, rfl⟩
  · rw [eq, eq']
    rintro _ ⟨y, hy | ⟨u, hu, rfl⟩, rfl⟩
    · exact Or.inl ⟨y, Or.inl hy, rfl⟩
    · exact Or.inr (eqa g' u hu (Or.inr ⟨u, hu, rfl⟩))

end IGBlueprint.Lib.N77_4Surgery
