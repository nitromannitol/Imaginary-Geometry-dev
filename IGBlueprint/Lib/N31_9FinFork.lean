import IGBlueprint.Lib.N31_8FinBall
import IGBlueprint.Lib.N31_8FinJump
import IGBlueprint.Lib.N31_3FinSame

/-!
# Node 31.9: one ball for one angle

`SkelJ`: the interfaces of 31.7 with the integers of the seeds. `ball_or_fork`: two step functions for one distribution, with interfaces
on the rays of two plane fields which complete the two fields. If `2 / (4 - k)` is an integer and `k ≠ 2`, then the
distribution is constant on the ball, or near some point of the ball the integers of the seeds have exactly two values, they are at least
three apart, and both occur arbitrarily close to the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_9Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N31_8Fin

variable {U : Window} {d : Fld U} {g : ℂ → ℝ} {w : ℕ → ℂ} {J : ℕ → ℤ}

/-- The interfaces on a ball, with the integers `J` of the seeds `w`. -/
def SkelJ (k θ : ℝ) (d : Fld U) (o : ℂ) (s : ℝ) (w : ℕ → ℂ) (J : ℕ → ℤ) (H : PlaneField) : Prop :=
  ∃ Z ⊆ dyadicSeeds ⊤, Z.Finite ∧ Disjoint Z (closure (ball o s)) ∧
    (∀ j, w j ∈ ball o s → w j ∉ ⋃ z ∈ Z, (planeGraphAt k (θ + π) H z).finiteTrace) ∧
    ∃ g : ℂ → ℝ, Measurable g ∧ (∃ C, ∀ z ∈ ball o s, |g z| ≤ C) ∧ Represents d (ball o s) g ∧
      ∀ A, IsComp (ball o s \ ⋃ z ∈ Z, (planeGraphAt k (θ + π) H z).finiteTrace) A →
        ∃ c : ℤ, (∀ j, w j ∈ A → J j = c) ∧ ∀ᵐ z ∂volume.restrict A, g z = period k * c

theorem SkelJ.skel {k θ : ℝ} {o : ℂ} {s : ℝ} {H : PlaneField} (h : SkelJ k θ d o s w J H) : Skel k θ d o s H := by
  obtain ⟨Z, h1, h2, h3, -, g, h4, h5, h6, h7⟩ := h
  exact ⟨Z, h1, h2, h3, g, h4, h5, h6, fun A hA => (h7 A hA).imp fun c hc => hc.2⟩

/-- Near the point `p` the integers have exactly two values, far apart, both taken arbitrarily close to `p`. -/
def ForkAt (w : ℕ → ℂ) (J : ℕ → ℤ) (p : ℂ) (ρ : ℝ) : Prop :=
  ∃ c c' : ℤ, 3 ≤ c' - c ∧ (∀ j, w j ∈ ball p ρ → J j = c ∨ J j = c') ∧
    ∀ ε : ℝ, 0 < ε → ∃ i j, w i ∈ ball p ε ∧ w j ∈ ball p ε ∧ J i = c ∧ J j = c'

/-! ### The two sides of an arc -/

/-- **The two sides are dense** in the flattened disc. -/
theorem side_dense (F : Flattening) {R : ℝ} {A : Set ℂ} (hA : IsOpen A) (hne : A.Nonempty) (hAR : ∀ z ∈ A, ‖F.F z‖ < R) :
    ∃ e, (A ∩ incidentSide F e R).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  by_cases h0 : (F.F a).im = 0
  · have h1 : Tendsto (fun t : ℝ => F.F.symm (F.F a + t * Complex.I)) (𝓝[>] 0) (𝓝 a) := by
      have h2 : Continuous fun t : ℝ => F.F.symm (F.F a + t * Complex.I) := by
        exact F.F.symm.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have h3 := h2.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero, F.F.symm_apply_apply] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (hA.mem_nhds ha)).and self_mem_nhdsWithin).exists
    have h4 : (F.F (F.F.symm (F.F a + t * Complex.I))).im = t := by
      rw [F.F.apply_symm_apply]; simp [h0]
    have ht0' : (0 : ℝ) < t := ht0
    refine ⟨.left, _, ht, hAR _ ht, ?_⟩
    rw [h4]
    simp only [Side.sign]
    linarith
  · rcases lt_or_gt_of_ne h0 with h | h
    · refine ⟨.right, a, ha, hAR _ ha, ?_⟩
      simp only [Side.sign]; linarith
    · refine ⟨.left, a, ha, hAR _ ha, ?_⟩
      simp only [Side.sign]; linarith

/-- **Both sides come close to the centre.** -/
theorem side_close (F : Flattening) (e : Side) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ A, IsOpen A ∧ A.Nonempty ∧ A ⊆ incidentSide F e R ∩ ball (F.F.symm 0) ε := by
  have h1 : F.F.symm ⁻¹' ball (F.F.symm 0) ε ∈ 𝓝 (0 : ℂ) :=
    F.F.symm.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨incidentSide F e (min δ R), side_open F e _, side_nonempty F e (lt_min hδ hR), fun z hz => ⟨⟨hz.1.trans_le (min_le_right _ _), hz.2⟩, ?_⟩⟩
  have h2 : F.F z ∈ ball (0 : ℂ) δ := mem_ball_zero_iff.2 (hz.1.trans_le (min_le_left _ _))
  have h3 := hsub h2
  rwa [mem_preimage, F.F.symm_apply_apply] at h3

/-! ### The arithmetic of the resonance -/

/-- The height of the jump is an odd multiple of the period, at least three of them. -/
theorem jump_height {k : ℝ} (hk : flowing k) (h2 : k ≠ 2) {i : ℤ} (hi : 2 / (4 - k) = i) {a b n N : ℤ}
    (ha : period k * a + N * period k = n * period k - 2 * lam k)
    (hb : period k * b + N * period k = n * period k + 2 * lam k - period k) : 3 ≤ b - a := by
  have h3 : (4 - k) * lam k = period k := N28_3.four_sub_mul_lam hk.1
  have h4 : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have h5 : 0 < 4 - k := by linarith [hk.2]
  have h6 : (2 : ℝ) = i * (4 - k) := by rw [← hi]; field_simp
  have hP : 0 < period k := h3 ▸ mul_pos h5 h4
  have h7 : 2 * lam k = i * period k := by rw [← h3]; linear_combination lam k * h6
  have h8 : ((b - a : ℤ) : ℝ) = ((2 * i - 1 : ℤ) : ℝ) := by
    refine mul_left_cancel₀ hP.ne' ?_
    push_cast
    linear_combination hb - ha + 2 * h7
  have h9 : b - a = 2 * i - 1 := by exact_mod_cast h8
  have h10 : 0 < i := by
    have : (0 : ℝ) < i := by rw [← hi]; positivity
    exact_mod_cast this
  have h11 : i ≠ 1 := fun h => h2 (by rw [h, Int.cast_one, one_mul] at h6; linarith)
  omega

/-- **One ball.** -/
theorem ball_or_fork {k θ : ℝ} (hk : flowing k) (hk2 : k ≠ 2) (hint : ∃ i : ℤ, 2 / (4 - k) = i) {o : ℂ} {s : ℝ}
    {H₁ H₂ : PlaneField} (hBU : ball o s ⊆ points U) (h₁ : SkelJ k θ d o s w J H₁) (h₂ : Skel k θ d o s H₂)
    (hR : Rules k (θ + π) (θ + π) H₁ H₂) (hL : ∃ j : ℤ, ∀ A ⊆ ball o s, ∀ c : ℝ, Represents d A (fun _ => c) →
      Represents (H₁ - H₂) A fun _ => c + j * period k)
    (hw : ∀ A, IsOpen A → A.Nonempty → A ⊆ ball o s → ∃ j, w j ∈ A) :
    (∃ c, Represents d (ball o s) fun _ => c) ∨ ∃ p ρ, 0 < ρ ∧ ball p ρ ⊆ ball o s ∧ ForkAt w J p ρ := by
  obtain ⟨Z₁, z1, z2, z3, z4, g₁, m1, b1, r1, c1⟩ := h₁
  obtain ⟨Z₂, w1, w2, w3, g₂, m2, b2, r2, c2⟩ := h₂
  have h0 : (0 : ℂ) ∈ dyadicSeeds ⊤ := ⟨trivial, 0, 0, 0, by simp⟩
  have t1 : ∀ z ∈ dyadicSeeds ⊤, Tame k (θ + π) H₁ z := fun z hz => (hR z hz 0 h0).1
  have t2 : ∀ z ∈ dyadicSeeds ⊤, Tame k (θ + π) H₂ z := fun z hz => (hR 0 h0 z hz).2.1
  obtain ⟨f1, v1⟩ := skel_flat z1 z2 z3 t1 fun A hA => (c1 A hA).imp fun c hc => hc.2
  obtain ⟨f2, -⟩ := skel_flat w1 w2 w3 t2 c2
  have he := repr_unique isOpen_ball hBU m1 m2 b1 b2 r1 r2
  have q1 : ∀ p ∈ ball o s, p ∉ ⋃ z ∈ Z₁, range (path k (θ + π) H₁ z) → Flat g₁ p := fun p hp hpn => by
    obtain ⟨W, hW, c, hc⟩ := f1 p hp hpn
    exact ⟨_, W, hW, hc⟩
  have q2 : ∀ p ∈ ball o s, p ∉ ⋃ z ∈ Z₂, range (path k (θ + π) H₂ z) → Flat g₁ p := fun p hp hpn => by
    obtain ⟨W, hW, c, hc⟩ := f2 p hp hpn
    refine ⟨period k * c, W ∩ ball o s, inter_mem hW (isOpen_ball.mem_nhds hp), ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hc,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right he] with w hw1 hw2
    rw [hw2, hw1]
  rcases jumpArc (ball o s) isOpen_ball (convex_ball o s).isPreconnected g₁ Z₁ Z₂ (path k (θ + π) H₁) (path k (θ + π) H₂)
    z2.countable w2.countable (fun z hz => ⟨(t1 z (z1 hz)).ridge.arc, (t1 z (z1 hz)).null⟩)
    (fun z hz => (t2 z (w1 hz)).ridge.arc) q1 q2 with ⟨c, hc⟩ | ⟨z, hz, z', hz', s', t, u, v, hal, i, hi, j, hj, hij, F, hF, R, hR0, c, hne, hside⟩
  · exact .inl ⟨c, repr_congr r1 subset_rfl isOpen_ball hc⟩
  right
  -- the two values
  obtain ⟨n, hn⟩ := (hR z (z1 hz) z' (w1 hz')).2.2 s' t u v hal
  obtain ⟨N, hN⟩ := hL
  have hd : ∀ e, Represents d (incidentSide F e R) fun _ => c e := fun e =>
    repr_congr r1 (hside e).1 (side_open F e R) (hside e).2
  have hval : ∀ e, c e + N * period k = interfaceValue k (n * period k) (u < v) e := fun e => by
    have := hn i hi j hj hij e F hF R hR0 _ (hN _ (hside e).1 _ (hd e))
    rwa [sub_self, mul_zero, zero_add] at this
  choose a ha using fun e => v1 _ (side_open F e R) (side_nonempty F e hR0) (hside e).1 _ (hside e).2
  have hP : 0 < period k := N31_3Fin.period_pos hk
  have huv : ¬ u < v := fun huv => by
    have e1 := hval .left
    have e2 := hval .right
    rw [interfaceValue, ite_eq_left huv] at e1 e2
    exact hne (by linarith)
  have h3 : 3 ≤ a .right - a .left := by
    obtain ⟨i₀, hi₀⟩ := hint
    refine jump_height hk hk2 hi₀ (n := n) (N := N) ?_ ?_
    · have e1 := hval .left
      rw [interfaceValue, ite_eq_right huv, ha] at e1
      simpa [Side.select] using e1
    · have e1 := hval .right
      rw [interfaceValue, ite_eq_right huv, ha] at e1
      simpa [Side.select] using e1
  -- the flattened disc
  set W : Set ℂ := {z | ‖F.F z‖ < R} with hWd
  have hWo : IsOpen W := isOpen_lt F.F.continuous.norm continuous_const
  have hWB : W ⊆ ball o s := by
    have h4 : W ⊆ closedBall o s := fun y hy => by
      refine closure_ball_subset_closedBall (mem_closure_iff.2 fun O hO hyO => ?_)
      obtain ⟨e, y', hy', hy2⟩ := side_dense F (hO.inter hWo) ⟨y, hyO, hy⟩ fun z hz => hz.2
      exact ⟨y', hy'.1, (hside e).1 hy2⟩
    have hs : s ≠ 0 := fun hs => by
      obtain ⟨y, hy⟩ := side_nonempty F .left hR0
      have := (hside .left).1 hy
      rw [hs, ball_zero] at this
      exact this
    rw [← interior_closedBall o hs]
    exact interior_maximal h4 hWo
  have hp : F.F.symm 0 ∈ W := by
    show ‖F.F (F.F.symm 0)‖ < R
    rw [F.F.apply_symm_apply, norm_zero]; exact hR0
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hWo _ hp
  -- the integers of the seeds
  set S := ⋃ z ∈ Z₁, (planeGraphAt k (θ + π) H₁ z).finiteTrace with hS
  have hScl : IsClosed S := z2.isClosed_biUnion fun z _ => (N9_8.isClosed_trace _).preimage OnePoint.continuous_coe
  have hDo : IsOpen (ball o s \ S) := isOpen_ball.sdiff hScl
  have read : ∀ l O, w l ∈ O → IsOpen O → O ⊆ W → ∃ e, (O ∩ incidentSide F e R).Nonempty ∧ J l = a e := fun l O hl hO hOW => by
    have h4 : w l ∈ ball o s \ S := ⟨hWB (hOW hl), z4 l (hWB (hOW hl))⟩
    obtain ⟨b, hb, hb'⟩ := c1 _ ⟨w l, h4, rfl⟩
    have h5 := hDo.connectedComponentIn (x := w l)
    obtain ⟨e, he⟩ := side_dense F (h5.inter hO) ⟨w l, mem_connectedComponentIn h4, hl⟩ fun z hz => hOW hz.2
    refine ⟨e, he.mono fun y hy => ⟨hy.1.2, hy.2⟩, ?_⟩
    have h6 : period k * b = period k * a e := by
      rw [← ha]
      exact value_unique ((h5.inter hO).inter (side_open F e R)) he
        (ae_restrict_of_ae_restrict_of_subset (fun y hy => hy.1.1) hb')
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hside e).2)
    have h7 : (b : ℝ) = a e := mul_left_cancel₀ hP.ne' h6
    rw [hb l (mem_connectedComponentIn h4)]
    exact_mod_cast h7
  have near : ∀ e, ∀ ε : ℝ, 0 < ε → ∃ l, w l ∈ ball (F.F.symm 0) ε ∧ J l = a e := fun e ε hε => by
    obtain ⟨A, hA, hAn, hAs⟩ := side_close F e hR0 hε
    obtain ⟨l, hl⟩ := hw A hA hAn fun y hy => (hside e).1 (hAs hy).1
    refine ⟨l, (hAs hl).2, ?_⟩
    obtain ⟨e', ⟨y, hy, hy'⟩, h4⟩ := read l A hl hA fun y hy => (hAs hy).1.1
    have h5 : e' = e := by
      by_contra h
      have h6 := (hAs hy).1.2
      have h7 := hy'.2
      cases e <;> cases e' <;> first | exact h rfl | (simp only [Side.sign] at h6 h7; linarith)
    rw [h4, h5]
  refine ⟨F.F.symm 0, ρ, hρ, hρW.trans hWB, a .left, a .right, h3, fun l hl => ?_, fun ε hε => ?_⟩
  · obtain ⟨e, -, h4⟩ := read l _ hl isOpen_ball hρW
    cases e
    · exact .inl h4
    · exact .inr h4
  · obtain ⟨l, hl, e1⟩ := near .left ε hε
    obtain ⟨l', hl', e2⟩ := near .right ε hε
    exact ⟨l, l', hl, hl', e1, e2⟩

end IGBlueprint.Lib.N31_9Fin
