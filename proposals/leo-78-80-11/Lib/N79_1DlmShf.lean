import IGBlueprint.Lib.N79_1DlmDsc
import IGBlueprint.Lib.N79_1RulBasEdg

/-!
# Node 79.1, a contact with line 1: a turned copy of a ray of line 1 and a ray of line 2

The contact may be read on a copy of line 1 which is `m` turns higher in the strip. `discLine_up`: such a copy of a disc ray is a disc ray with another
angle. `rays_turned`: almost surely the turned rays of line 1 and the rays of line 2 are good pairs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint IGBlueprint.Lib
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N79_1RingEdge (τ)
open IGBlueprint.QGrow (strip_facts)

abbrev DiscIx := ℂ × ℂ × ℚ × ℚ × ℚ

/-- The ray function of `RayVersion` in terms of the three windows. -/
def rayOf (p : PairParameters) (V O U : Window) : Fld O → Curve :=
  Classical.epsilon fun F => Measurable F ∧ ∀ᵐ x ∂exitJoint (.flow p.q 0 0) (fun _ => 0) V U, F (restrictField O x.2) = x.1.exitPath V

theorem rayOf_congr (p : PairParameters) {V O U V' O' U' N : Window} (e1 : V = V') (e2 : O = O') (e3 : U = U') {φ φ' : ℂ → ℂ} {β β' : ℂ → ℝ} (h : Fld N)
    (h1 : EqOn φ φ' (points O)) (h2 : EqOn β β' (points O)) : rayOf p V O U (pullAdd O φ β h) = rayOf p V' O' U' (pullAdd O' φ' β' h) := by
  subst e1 e2 e3
  rw [N4_6FieldRead.pullAdd_congr_on h h1 h2]

/-- A disc ray with the angle `c₀ / chi`. -/
def discLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c₀ : ℝ) (i : DiscIx) : Curve :=
  (Classical.epsilon (RayVersion p (win (ball i.1 (i.2.2.1 : ℝ))) (win (ball i.1 (i.2.2.2.1 : ℝ))) (win (ball i.1 (i.2.2.2.2 : ℝ))) i.2.1)
    (moveField (around (win (ball i.1 (i.2.2.2.1 : ℝ))) i.2.1) i.2.1 c₀ (I.angularField p h (win (ball i.1 (i.2.2.2.1 : ℝ)))))).map (translate i.2.1)

theorem discLine_eq (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (i : DiscIx) :
    Root79Line2.lineOf p I h s (.inl i) = discLine p I h (pathAngle p s * chi p.q) i := rfl

/-- The same disc `m` turns higher. -/
def up (m : ℤ) (i : DiscIx) : DiscIx := (i.1 + m * τ, i.2.1 + m * τ, i.2.2)

theorem deck_eq (m : ℤ) (w : ℂ) : deck m w = w + m * τ := by
  simp only [deck, fullTurn, τ]; push_cast; ring

theorem up_strip {I : AnnularCut} (m : ℤ) (w : ℂ) : w + m * τ ∈ I.openStrip ↔ w ∈ I.openStrip := by
  have : (w + m * τ).re = w.re := by simp [τ]
  show (w + m * τ).re ∈ Ioo 0 I.modulus ↔ w.re ∈ Ioo 0 I.modulus
  rw [this]

theorem angular_up {p : PairParameters} {I : AnnularCut} (hI : I.marked) (m : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) :
    -γ p * (I.diskLift (w + m * τ)).im - chi p.q * I.diskTurn (w + m * τ) = -γ p * (I.diskLift w).im - chi p.q * I.diskTurn w - m * p.r := by
  obtain ⟨h1, h2⟩ := N79_1RulBas.lift_turn hI m hw
  rw [deck_eq] at h1 h2
  rw [h1, h2]
  have : γ p * fullTurn = p.r := div_mul_cancel₀ _ (Real.two_pi_pos.ne' : fullTurn ≠ 0)
  linear_combination (-(m : ℝ)) * this

theorem translate_two (a b : ℂ) : translate b ∘ translate a = translate (a + b) := by
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + a + b) = pt (z + (a + b)); rw [add_assoc]

theorem moved_eq (p : PairParameters) (I : AnnularCut) (hI : I.RayFacts p) (h : Fld I.window) {c z : ℂ} {e : ℝ} (h1 : 2 * e < π) (hs : ball c e ⊆ I.openStrip) (c₀ : ℝ) :
    moveField (around (win (ball c e)) z) z c₀ (I.angularField p h (win (ball c e))) =
      pullAdd (around (win (ball c e)) z) (fun w => localCoord (I.logPoint ∘ value) (w + z))
        (fun w => -γ p * (I.diskLift (w + z)).im - chi p.q * I.diskTurn (w + z) + c₀) h := by
  have hpe : points (win (ball c e)) = ball c e := N79_1.points_disc c e
  have hi : InjOn (localCoord (I.logPoint ∘ value)) (ball c e) := by
    intro x hx y hy he
    refine hI.inj x (hs hx) y (hs hy) he ?_
    have h4 := Complex.abs_im_le_norm (x - y)
    rw [Complex.sub_im, ← dist_eq_norm] at h4
    unfold fullTurn
    linarith [dist_triangle_right x y c, mem_ball.1 hx, mem_ball.1 hy, Real.pi_pos]
  have hβ : ContinuousOn (fun w => -γ p * (I.diskLift w).im - chi p.q * I.diskTurn w) (ball c e) :=
    (N25_2.continuousOn_of_harmonic fun x hx => hI.angle x hx).mono hs
  unfold moveField AnnularCut.angularField
  exact N4_6FieldCompose.pullAdd_comp (W := around (win (ball c e)) z) (V := win (ball c e)) (g := fun w => w + z) (b := fun _ => c₀)
    (by rw [hpe]; exact hI.diff.mono hs) (by rw [hpe]; exact hi) (by rw [hpe]; exact hI.maps.mono_left hs) (by rw [hpe]; exact hβ) (by fun_prop)
    (add_left_injective z).injOn (N79_1Angle.mapsTo_around c z e) continuousOn_const h

/-- **A turned copy of a disc ray is a disc ray.** -/
theorem discLine_up {p : PairParameters} {I : AnnularCut} (hI : I.marked) (h : Fld I.window) (m : ℤ) (c₀ : ℝ) {i : DiscIx} (h1 : 2 * (i.2.2.2.1 : ℝ) < π)
    (hs : ball i.1 (i.2.2.2.1 : ℝ) ⊆ I.openStrip) : discLine p I h (c₀ + m * p.r) (up m i) = (discLine p I h c₀ i).map (translate (m * τ)) := by
  obtain ⟨c, z, δ, η, ε⟩ := i
  have R := Root79Line2.rayFacts_marked p I hI
  have hs' : ball (c + m * τ) (η : ℝ) ⊆ I.openStrip := fun w hw => by
    have : w - m * τ ∈ ball c (η : ℝ) := by
      rw [mem_ball_iff_norm] at hw ⊢; rwa [sub_sub, add_comm (m * τ : ℂ) c]
    have := (up_strip m (w - m * τ)).2 (hs this)
    rwa [sub_add_cancel] at this
  have ew : ∀ r : ℝ, around (win (ball (c + m * τ) r)) (z + m * τ) = around (win (ball c r)) z := fun r => by
    rw [N79_1.around_disc, N79_1.around_disc, add_sub_add_right_eq_sub]
  have hc := N5_2.continuous_translate
  unfold discLine up
  simp only at h1 hs ⊢
  rw [moved_eq p I R h h1 hs', moved_eq p I R h h1 hs,
    N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (hc z).continuousOn (mapsTo_univ _ _) (hc _).continuousOn, translate_two]
  congr 1
  have ws : ∀ w ∈ points (around (win (ball c (η : ℝ))) z), w + z ∈ I.openStrip := fun w hw => hs (by
    have : w + z ∈ points (win (ball c (η : ℝ))) := N79_1Angle.mapsTo_around c z η w hw
    rwa [N79_1.points_disc] at this)
  refine rayOf_congr p (ew δ) (ew η) (ew ε) h (fun w hw => ?_) fun w hw => ?_
  · show value (I.logPoint (w + (z + m * τ))) = value (I.logPoint (w + z))
    rw [← add_assoc, ← deck_eq]
    exact congrArg value (by rw [deck_eq]; exact (strip_facts I hI).per _ m)
  · show -γ p * (I.diskLift (w + (z + m * τ))).im - chi p.q * I.diskTurn (w + (z + m * τ)) + (c₀ + m * p.r) = _
    rw [ew] at hw
    rw [show w + (z + m * τ) = w + z + m * τ from (add_assoc _ _ _).symm]
    linear_combination angular_up (p := p) hI m (ws w hw)

/-- What a turned ray of line 1 and a ray of line 2 have in common. -/
def TurnPair (p : PairParameters) (I : AnnularCut) (Tt : GraphTest) (h : Fld I.window) (m : ℤ) (i j : DiscIx) : Prop :=
  PairOn p.q Tt (pathAngle p false * chi p.q + m * p.r) (pathAngle p true * chi p.q)
    ((Root79Line2.lineOf p I h false (.inl i)).map (translate (m * τ))) (Root79Line2.lineOf p I h true (.inl j))
    (closedBall (i.1 + m * τ) i.2.2.1) (closedBall j.1 j.2.2.1)
    (I.angularField p h (win (ball (i.1 + m * τ) (i.2.2.2.1 : ℝ) ∪ ball j.1 (j.2.2.2.1 : ℝ))))

theorem turn_pair (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F) {Tt : GraphTest} (hT : usualGraph p.q Tt) (m : ℤ)
    {i j : DiscIx} (hi : Root79Line2.DiscOk I {z | ratPoint z} i) (hj : Root79Line2.DiscOk I {z | ratPoint z} j)
    (hne : (ball (i.1 + m * τ) (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty) : ∀ᵐ h ∂I.gaussian p, TurnPair p I Tt h m i j := by
  obtain ⟨c,z,δ,η,ε⟩ := i
  obtain ⟨c',z',δ',η',ε'⟩ := j
  obtain ⟨-, -, h1, h2, h3, hzV, hU⟩ := hi
  obtain ⟨-, -, h1', h2', h3', hzV', hU'⟩ := hj
  have R := Root79Line2.rayFacts_marked p I hI
  have hs := disc_strip I hU
  have hs' := disc_strip I hU'
  rw [IGBlueprint.Lib.N79_1.points_disc] at hzV hzV'
  have r1 : (δ : ℝ) < η := by exact_mod_cast h1
  have r2 : (η : ℝ) < ε := by exact_mod_cast h2
  have r1' : (δ' : ℝ) < η' := by exact_mod_cast h1'
  have r2' : (η' : ℝ) < ε' := by exact_mod_cast h2'
  have hsm : ball (c + m * τ) (ε : ℝ) ⊆ I.openStrip := fun w hw => by
    have : w - m * τ ∈ ball c (ε : ℝ) := by
      rw [mem_ball_iff_norm] at hw ⊢; rwa [sub_sub, add_comm (m * τ : ℂ) c]
    have := (up_strip m (w - m * τ)).2 (hs this)
    rwa [sub_add_cancel] at this
  have hzm : z + m * τ ∈ ball (c + m * τ) (δ : ℝ) := by
    rw [mem_ball_iff_norm] at hzV ⊢; rwa [add_sub_add_right_eq_sub]
  have key := ae_pair_annulus (q := p.q) hp.1 h28 hT (pathAngle p false*chi p.q + m * p.r) (pathAngle p true*chi p.q)
    (N := I.window) (m := I.physicalMean p) (φ := localCoord (I.logPoint ∘ value))
    (β := fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
    R.admissible R.mean hzm r1 r2 hzV' r1' r2' (R.diff.mono hsm) (R.diff.mono hs')
    (inj_two p I R h3 h3' hsm hs' hne) (R.maps.mono_left hsm) (R.maps.mono_left hs')
    (fun x hx => R.angle x (hsm hx)) (fun x hx => R.angle x (hs' hx))
    (epsilon_reads p hp h28.1 (c + m * τ) (z + m * τ) hzm r1 r2) (epsilon_reads p hp h28.1 c' z' hzV' r1' r2')
  filter_upwards [key] with h hh
  have e := discLine_up (p := p) hI h m (pathAngle p false * chi p.q) (i := (c,z,δ,η,ε)) (by show 2 * (η : ℝ) < π; linarith)
    ((ball_subset_ball r2.le).trans hs)
  unfold TurnPair
  rw [discLine_eq, ← e]
  exact hh

/-- **The turned rays of line 1 and the rays of line 2.** -/
theorem rays_turned (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F) {Tt : GraphTest} (hT : usualGraph p.q Tt) :
    ∀ᵐ h ∂I.gaussian p, ∀ (m : ℤ) (i j : DiscIx), Root79Line2.DiscOk I {z | ratPoint z} i → Root79Line2.DiscOk I {z | ratPoint z} j →
      (ball (i.1 + m * τ) (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty → TurnPair p I Tt h m i j := by
  set R : Set ℂ := range (fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ)*Complex.I) with hR
  have hRc : R.Countable := countable_range _
  set T : Set DiscIx := R ×ˢ (R ×ˢ univ) with hT'
  have hTc : T.Countable := hRc.prod (hRc.prod countable_univ)
  have hmem : ∀ i, Root79Line2.DiscOk I {z | ratPoint z} i → i ∈ T := by
    rintro ⟨c,z,δ,η,ε⟩ h
    obtain ⟨⟨a, b, hc⟩, ⟨a', b', hz⟩, -⟩ := h
    exact ⟨⟨(a, b), hc.symm⟩, ⟨(a', b'), hz.symm⟩, mem_univ _⟩
  have H : ∀ᵐ h ∂I.gaussian p, ∀ m : ℤ, ∀ i ∈ T, ∀ j ∈ T, Root79Line2.DiscOk I {z | ratPoint z} i → Root79Line2.DiscOk I {z | ratPoint z} j →
      (ball (i.1 + m * τ) (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty → TurnPair p I Tt h m i j := by
    refine ae_all_iff.2 fun m => (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
    by_cases hok : (Root79Line2.DiscOk I {z | ratPoint z} i ∧ Root79Line2.DiscOk I {z | ratPoint z} j) ∧
        (ball (i.1 + m * τ) (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty
    · filter_upwards [turn_pair p I hp hI h28 hT m hok.1.1 hok.1.2 hok.2] with h hh _ _ _
      exact hh
    · exact ae_of_all _ fun h h1 h2 h3 => absurd ⟨⟨h1, h2⟩, h3⟩ hok
  filter_upwards [H] with h hh m i j hi hj hne
  exact hh m i (hmem i hi) j (hmem j hj) hi hj hne

end IGBlueprint.Lib.N79_1Dlm
