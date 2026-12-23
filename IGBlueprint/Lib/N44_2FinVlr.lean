import IGBlueprint.Lib.N44_2FinVlu
import IGBlueprint.Lib.N44_1FinStem
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 44.2, step `EdgeStep`: the first arcs of both colours in the signed field

`arm_mirror`: the right arm is the mirror image of the left arm of the mirrored input. `ArcVal`: the value of a mean of the signed field on
the first arc of colour `s`. `ae_val`: the kernel of the first arc, and this value.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd)

/-! ### The right arm -/

local notation "I" => unitInterval
open IGBlueprint.Lib.N17_2Chart (comp comp_apply) in
/-- The image of a joined curve, for a map which is continuous on a compact set. -/
theorem map_joinK {K : Set Sph} (hK : IsCompact K) {a b : Curve} {f : SphereMap} (hab : a.finish = b.start)
    (ha : a.trace ⊆ K) (hb : b.trace ⊆ K) (hf : ContinuousOn f K) : (a.join b).map f = (a.map f).join (b.map f) := by
  have h1 : ∀ u, WindSwap.pj hab u ∈ K := fun u => by
    rw [N7_3Fin.pj_apply]
    split_ifs with h
    · exact ha ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩
    · exact hb ⟨2 * u - 1, ⟨by push Not at h; linarith, by linarith [u.2.2]⟩, rfl⟩
  rw [WindSwap.join_eq hab, N17_2Chart.map_ofRaw hK h1 hf, N17_2Chart.map_eq hK ha hf,
    N17_2Chart.map_eq hK hb hf]
  refine (N8_2Fin.join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_).symm
  · rw [comp_apply, comp_apply, ← N1_2.run_eq_rep a 1, ← N1_2.run_eq_rep b 0]
    exact congrArg f hab
  · have hm : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
    rw [comp_apply, comp_apply, N7_3Fin.pj_apply, ite_eq_left hu, projIcc_of_mem _ hm,
      ← N1_2.run_eq_rep a ⟨_, hm⟩]
  · have hm : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
    rw [comp_apply, comp_apply, N7_3Fin.pj_apply, projIcc_of_mem _ hm, ← N1_2.run_eq_rep b ⟨_, hm⟩]
    split_ifs with h
    · have h2 : (u : ℝ) = 1 / 2 := le_antisymm h hu
      show f (a.run (2 * (u : ℝ))) = f (b.run (2 * (u : ℝ) - 1))
      rw [h2]
      norm_num
      exact congrArg f hab
    · rfl

theorem run_rep (c : Curve) {t : ℝ} (ht : t ∈ I) : c.run t = c.rep ⟨t, ht⟩ := N1_2.run_eq_rep c ⟨t, ht⟩

variable {a : ArmInput}

theorem value_mirror (q : Sph) : (value (mirror q)).re = -(value q).re := by
  induction q using OnePoint.rec with
  | infty => show (0 : ℂ).re = -(0 : ℂ).re; simp
  | coe x =>
    show (value (mirror (pt x))).re = -x.re
    rw [N1_1.mirror_pt]
    show (-star x).re = -x.re
    simp

theorem map_joinM {a b : Curve} (hab : a.finish = b.start) : (a.join b).map mirror = (a.map mirror).join (b.map mirror) :=
  map_joinK (K := univ) isCompact_univ hab (subset_univ _) (subset_univ _) N3_2.continuous_mirror.continuousOn

/-- **The right arm** is the mirror image of the left arm of the mirrored input. -/
theorem arm_mirror (hR : Rays a) {L R : Curve} {p p' : ℝ} (G : ArmGeo (mirrored flip a) L R p p') : (arm flip a .right).path = L.map mirror := by
  have hinv : ∀ c : Curve, (c.map mirror).map mirror = c := sym_mirror.map_map
  have h1 : (mirrored flip a).initial .left = (a.initial .right).map mirror := hR.mir
  have h2 : (mirrored flip a).land .left = -a.land .right := by
    show (value ((mirrored flip a).initial .left).finish).re = _
    rw [h1, sym_mirror.finish]; exact value_mirror _
  have h3 : launch flip (mirrored flip a) .left = launch flip a .right := rfl
  have h4 : restore flip a .right = mirror ∘ restore flip (mirrored flip a) .left := rfl
  have h5 : (mirrored flip a).land .left ∈ Side.left.ray ↔ a.land .right ∈ Side.right.ray := by
    show 0 < (-1 : ℝ) * _ ↔ 0 < (1 : ℝ) * _
    rw [h2]; constructor <;> intro h <;> linarith
  rw [G.path]
  rcases G.reg.side .left with h | h
  · rw [Reg.arm_right h, Reg.arm_right (h5.1 h)]
    show a.initial .right = ((mirrored flip a).initial .left).map mirror
    rw [h1, hinv]
  · obtain ⟨r', τ', hLa⟩ := exists_launch (a := mirrored flip a) G.reg.ends.1.1 G.rays .left
    obtain ⟨-, hS, -⟩ := G.second (G.reg.launch_wrong hLa G.rays h)
    have hj : ((mirrored flip a).initial .left).finish = (((launch flip (mirrored flip a) .left).slit.tail (launch flip (mirrored flip a) .left)).map
        (restore flip (mirrored flip a) .left)).start := by
      rw [hLa.sym.start, hS.start, ← hLa.sym.finish, hLa.first]
    have h6 : a.land .right ∉ Side.right.ray := fun h' => by
      have a1 := h5.2 h'
      have a2 : 0 < (-1 : ℝ) * (mirrored flip a).land .left := a1
      have a3 : 0 < (1 : ℝ) * (mirrored flip a).land .left := h
      linarith
    have h7 : a.land .right ∈ Side.right.opp.ray := by
      have a3 : 0 < (1 : ℝ) * (mirrored flip a).land .left := h
      show 0 < (-1 : ℝ) * a.land .right
      rw [h2] at a3; linarith
    rw [Reg.arm_wrong h, Reg.arm_wrong h7]
    show (a.initial .right).join (((launch flip a .right).slit.tail (launch flip a .right)).map (restore flip a .right)) =
      (((mirrored flip a).initial .left).join (((launch flip (mirrored flip a) .left).slit.tail (launch flip (mirrored flip a) .left)).map
        (restore flip (mirrored flip a) .left))).map mirror
    rw [map_joinM hj, h1, hinv, h3, h4, map_comp hLa.sym.iso N1_1.iso_mirror]

/-! ### The value for both colours -/

/-- A chart of a part of the complement of two arms, which touches the arc `c` at `u`. -/
structure Look (L R c : Curve) (F : ℂ → ℂ) (u : ℝ) (b : ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  inj : InjOn F H
  maps : MapsTo F H (off2 L R)
  nearu : ∀ᶠ y : ℝ in 𝓝 u, ∃ q ∈ c.finiteTrace, 0 < q.im ∧ Tendsto F (𝓝[H] (y : ℂ)) (𝓝 q)
  limu : Tendsto F (𝓝[H] (u : ℂ)) (𝓝 b)
  memb : b ∈ c.finiteTrace
  pos : 0 < b.im

/-- The chart is real near `v`. -/
structure Anc (L R : Curve) (F : ℂ → ℂ) (v e : ℝ) : Prop where
  nearv : ∀ᶠ y : ℝ in 𝓝 v, ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∉ L.finiteTrace ∧ (r : ℂ) ∉ R.finiteTrace ∧ Tendsto F (𝓝[H] (y : ℂ)) (𝓝 (r : ℂ))
  limv : Tendsto F (𝓝[H] (v : ℂ)) (𝓝 (e : ℂ))
  offL : (e : ℂ) ∉ L.finiteTrace
  offR : (e : ℂ) ∉ R.finiteTrace

/-- **The value** of a mean of the signed field on the first arc of colour `s`. -/
def ArcVal (K : ℝ) (s : Side) (z : ℂ) (L R c : Curve) (T : HField) : Prop :=
  ∀ (F : ℂ → ℂ) (Θ : ℂ → ℝ) (u v e p p' : ℝ) (b : ℂ), L.finish = realPt p → R.finish = realPt p' → Look L R c F u b → Anc L R F v e →
    s.select (u < v) (v < u) → b ≠ z → (e < p ∨ p' < e) → Lift H F Θ →
    Tendsto Θ (𝓝[H] (v : ℂ)) (𝓝 (s.select (2 * sg e) (-(2 * sg (-e))))) →
      Tendsto (fun x => hvalue T (F x) - chi K * Θ x) (𝓝[H] (u : ℂ)) (𝓝 (s.select (-lam K) (lam K)))

variable {K : ℝ} {z : ℂ} {L R c : Curve} {M : HField}

theorem arcVal_left (hK : 0 < K) (hc : c.trace ⊆ L.trace) (hM : HarmonicDist M (off c)) (h : LeftVal K z L R c M) :
    ArcVal K .left z L R c (-M) := by
  intro F Θ u v e p p' b h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h10 := (h F Θ u v e p p' b h1 h2 ⟨h3.diff, h3.inj, h3.maps, h5, h3.nearu, h3.limu, h3.memb, h3.pos,
    h4.nearv.mono fun y ⟨r, a1, a2, _, a3⟩ => ⟨r, a1, a2, a3⟩, h4.limv, h4.offL, h4.offR⟩ h6 h7 h8 h9).neg
  refine h10.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h11 : F x ∈ off c := ⟨(h3.maps hx).1, fun h' => (h3.maps hx).2 (.inl (hc h'))⟩
  have h12 := (mvh_neg.move_rep (isOpen_off c) sdiff_subset hM).2 _ h11
  have h13 : hvalue (-M) (F x) = -1 * hvalue M (F x) + 0 := h12
  rw [h13, N41_1Fin.chi_dual hK]; ring

/-! ### The mirror -/

theorem mirror_mem {c c' : Curve} (h : c'.map mirror = c) (q : ℂ) : q ∈ c.finiteTrace ↔ -star q ∈ c'.finiteTrace := by
  show pt q ∈ c.trace ↔ pt (-star q) ∈ c'.trace
  rw [← h, sym_mirror.trace, ← N1_1.mirror_pt]
  exact ⟨fun ⟨x, hx, e⟩ => by rw [← e, N1_1.mirror_mirror]; exact hx, fun h => ⟨_, h, N1_1.mirror_mirror _⟩⟩

theorem mirror_foot {c c' : Curve} (h : c'.map mirror = c) {p : ℝ} (hp : c.finish = realPt p) : c'.finish = realPt (-p) := by
  rw [← h, sym_mirror.finish] at hp
  rw [← N1_1.mirror_mirror c'.finish, hp]
  show mirror (pt p) = pt ((-p : ℝ) : ℂ)
  rw [N1_1.mirror_pt, show star (p : ℂ) = _ from Complex.conj_ofReal p]; push_cast; rfl

theorem star_real (r : ℝ) : -star (r : ℂ) = ((-r : ℝ) : ℂ) := by rw [show star (r : ℂ) = _ from Complex.conj_ofReal r]; push_cast; rfl

theorem tendsto_mir {F : ℂ → ℂ} {y : ℝ} {q : ℂ} (h : Tendsto F (𝓝[H] (y : ℂ)) (𝓝 q)) :
    Tendsto (fun w => -star (F (-star w))) (𝓝[H] ((-y : ℝ) : ℂ)) (𝓝 (-star q)) :=
  ((continuous_star.tendsto q).comp (h.comp (tendsto_nstar y))).neg

theorem lift_mir {F : ℂ → ℂ} {α : ℂ → ℝ} (hα : Lift H F α) : Lift H (fun w => -star (F (-star w))) fun w => -α (-star w) := by
  refine ⟨(hα.1.comp sigma.continuous.continuousOn fun w hw => sigma_H hw).neg, fun w hw => ?_⟩
  rw [deriv_mirror]
  obtain ⟨h2, h3⟩ := hα.2 _ (sigma_H hw)
  refine ⟨star_ne_zero.2 h2, ?_⟩
  rw [norm_star]
  conv_lhs => rw [h3]
  show (starRingEnd ℂ) _ = _
  rw [map_mul, Complex.conj_ofReal, N20_2.cis_neg_eq_conj]

theorem diff_mir {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H) : DifferentiableOn ℂ (fun w => -star (F (-star w))) H := by
  intro w hw
  have h1 : DifferentiableAt ℂ (fun v => F (-v)) (star w) :=
    (hF.differentiableAt (N1_1.isOpen_H.mem_nhds (nstar_H hw))).comp _ differentiableAt_id.neg
  have h3 : DifferentiableAt ℂ (fun v => star (F (-star v))) w := by
    have := h1.star_star
    rw [star_star] at this
    exact this
  exact h3.neg.differentiableWithinAt

theorem arcVal_right (hK : 0 < K) {L' R' c' : Curve} (eL : R'.map mirror = L) (eR : L'.map mirror = R) (ec : c'.map mirror = c)
    (hc : c'.trace ⊆ L'.trace) (hM : HarmonicDist M (off c')) (h : LeftVal K (-star z) L' R' c' M) : ArcVal K .right z L R c (-flip M) := by
  intro F Θ u v e p p' b h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hs : ∀ q : ℂ, -star (-star q) = q := fun q => by rw [star_neg, star_star, neg_neg]
  have hm : ∀ {c c' : Curve}, c'.map mirror = c → ∀ q : ℂ, -star q ∈ c'.finiteTrace → q ∈ c.finiteTrace := fun h q => (mirror_mem h q).2
  have him : ∀ q : ℂ, 0 < q.im → 0 < (-star q).im := fun q h => nstar_H h
  have hnb : ∀ (y₀ : ℝ) {P : ℝ → Prop}, (∀ᶠ y in 𝓝 y₀, P y) → ∀ᶠ y in 𝓝 (-y₀), P (-y) := fun y₀ P h1 => by
    have h2 : Tendsto (fun y : ℝ => -y) (𝓝 (-y₀)) (𝓝 y₀) := by
      have := (continuous_neg (G := ℝ)).tendsto (-y₀); rwa [neg_neg] at this
    exact h2.eventually h1
  have hV : View L' R' c' (fun w => -star (F (-star w))) (-u) (-v) (-star b) (-e) := by
    refine ⟨diff_mir h3.diff, fun w hw w' hw' e1 => ?_, fun w hw => ⟨nstar_H (h3.maps (nstar_H hw)).1, fun h' => (h3.maps (nstar_H hw)).2 ?_⟩,
      neg_lt_neg h5, ?_, tendsto_mir h3.limu, (mirror_mem ec b).1 h3.memb, him b h3.pos, ?_, ?_, fun h' => h4.offR ?_, fun h' => h4.offL ?_⟩
    · have h1 := h3.inj (nstar_H hw) (nstar_H hw') (star_injective (neg_injective e1))
      exact star_injective (neg_injective h1)
    · exact h'.elim (fun h => .inr (hm eR _ h)) fun h => .inl (hm eL _ h)
    · filter_upwards [hnb u h3.nearu] with y ⟨q, a1, a2, a3⟩
      refine ⟨-star q, (mirror_mem ec q).1 a1, him q a2, ?_⟩
      have := tendsto_mir a3
      rwa [neg_neg] at this
    · filter_upwards [hnb v h4.nearv] with y ⟨r, a1, a2, a2', a3⟩
      refine ⟨-r, neg_ne_zero.2 a1, fun h' => a2' (hm eR _ (by rw [star_real]; exact h')), ?_⟩
      have := tendsto_mir a3
      rwa [neg_neg, star_real] at this
    · have := tendsto_mir h4.limv
      rwa [star_real] at this
    · exact hm eR _ (by rw [star_real]; exact h')
    · exact hm eL _ (by rw [star_real]; exact h')
  have h10 := h _ _ (-u) (-v) (-e) (-p') (-p) (-star b) (mirror_foot eR h2) (mirror_foot eL h1) hV
    (fun e1 => h6 (by rw [← hs b, e1, hs])) (h7.symm.imp neg_lt_neg neg_lt_neg) (lift_mir h8) (by
      have := (h9.comp (tendsto_nstar v)).neg
      rwa [show -(Side.right.select (2 * sg e) (-(2 * sg (-e)))) = 2 * sg (-e) from neg_neg _] at this)
  have h11 := h10.comp (by have := tendsto_nstar (-u); rwa [neg_neg] at this)
  refine h11.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h12 : -star (F x) ∈ off c' := by
    refine ⟨nstar_H (h3.maps hx).1, fun h' => (h3.maps hx).2 (.inr (hm eR _ (hc h')))⟩
  have h13 := (mvh_flip.move_rep (isOpen_off c') sdiff_subset hM).2 _ h12
  have h14 := (mvh_flip.move_rep (isOpen_off c') sdiff_subset hM).1
  have h15 := (mvh_neg.move_rep (mvh_flip.isOpen_image (isOpen_off c') sdiff_subset) (mvh_flip.image_sub sdiff_subset) h14).2 _ ⟨_, h12, rfl⟩
  have h16 : hvalue (-flip M) (F x) = -1 * hvalue (flip M) (F x) + 0 := by
    have : hvalue (-flip M) (-star (-star (F x))) = -1 * hvalue (flip M) (-star (-star (F x))) + 0 := h15
    rwa [hs] at this
  have h17 : hvalue (flip M) (F x) = -1 * hvalue M (-star (F x)) + 0 := by
    have : hvalue (flip M) (-star (-star (F x))) = -1 * hvalue M (-star (F x)) + 0 := h13
    rwa [hs] at this
  simp only [Function.comp_apply]
  rw [hs, h16, h17, N41_1Fin.chi_dual hK]; ring

end IGBlueprint.Lib.N44_2Fin
