import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.N13_1FinRst
import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N10_6FinRev

/-!
# Node 11.2: the chord of two far marks at the circle

`isOpen_follows`: the curves that follow a tube form an open set. `Cir`: the facts at the first visit of the circle of radius `L` by a
simple chord without real points of modulus at most `L` except the origin. `word_law`, `cut_law`: the word with two marks and the
word after a cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_2FinRest

open IGBlueprint IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N11_2FinDefs

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-! ### The curves that follow a tube -/

theorem isOpen_follows {T : Tube} (hT : T.valid) : IsOpen {b : Curve | T.follows b} := by
  rw [Metric.isOpen_iff]
  rintro b ⟨a, ⟨a0, a1, am⟩, h⟩
  have hmono : ∀ j ≤ T.n, ∀ i ≤ j, a i ≤ a j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.le_succ_iff.1 hi with h1 | rfl
      · exact (ih (by omega) i h1).trans (am j (by omega))
      · exact le_rfl
  have hI : ∀ i ≤ T.n, a i ∈ unitInterval := fun i hi =>
    ⟨by rw [← a0]; exact hmono i hi 0 (Nat.zero_le _), by rw [← a1]; exact hmono _ le_rfl i hi⟩
  have hd : ∀ i, ∃ δ > 0, i < T.n → ∀ x ∈ Icc (a i) (a (i + 1)), ∀ q, dist (b.run x) q < δ → q ∈ T.patch i := by
    intro i
    by_cases hi : i < T.n
    · have hK : IsCompact (b.part (a i) (a (i + 1))).trace := by
        rw [N15_1.trace_part b (hI i hi.le).1 (am i hi) (hI _ hi).2]
        exact isCompact_Icc.image_of_continuousOn ((N5_2Fin.continuousOn_run b).mono
          (Icc_subset_Icc (hI i hi.le).1 (hI _ hi).2))
      obtain ⟨δ, hδ, h1⟩ := hK.exists_thickening_subset_open (hT.2 i hi) (h i hi)
      refine ⟨δ, hδ, fun _ x hx q hq => h1 (Metric.mem_thickening_iff.2 ⟨b.run x, ?_, by rw [dist_comm]; exact hq⟩)⟩
      rw [N15_1.trace_part b (hI i hi.le).1 (am i hi) (hI _ hi).2]
      exact ⟨x, hx, rfl⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose δ hδ hδ' using hd
  have hne : (Finset.range T.n).Nonempty := ⟨0, Finset.mem_range.2 hT.1⟩
  refine ⟨(Finset.range T.n).inf' hne δ, (Finset.lt_inf'_iff hne).2 fun i _ => hδ i, fun c hc => ?_⟩
  have hc' : matchCost b.rep c.rep < (Finset.range T.n).inf' hne δ := by
    rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep, dist_comm]; exact hc
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hc'
  set f : ℕ → unitInterval := fun i => projIcc (0 : ℝ) 1 zero_le_one (a i) with hf
  have hfv : ∀ i ≤ T.n, (f i : ℝ) = a i := fun i hi => congrArg Subtype.val (projIcc_of_mem _ (hI i hi))
  refine ⟨fun i => e (f i), ⟨?_, ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
  · have : f 0 = ⊥ := Subtype.ext (by rw [hfv 0 (Nat.zero_le _), a0]; rfl)
    show ((e (f 0) : unitInterval) : ℝ) = 0
    rw [this, e.map_bot]; rfl
  · have : f T.n = ⊤ := Subtype.ext (by rw [hfv _ le_rfl, a1]; rfl)
    show ((e (f T.n) : unitInterval) : ℝ) = 1
    rw [this, e.map_top]; rfl
  · have h1 : f i ≤ f (i + 1) := Subtype.coe_le_coe.1 (by rw [hfv i hi.le, hfv _ hi]; exact am i hi)
    exact Subtype.coe_le_coe.2 (e.monotone h1)
  · have h1 : f i ≤ f (i + 1) := Subtype.coe_le_coe.1 (by rw [hfv i hi.le, hfv _ hi]; exact am i hi)
    show (c.part ((e (f i) : unitInterval) : ℝ) ((e (f (i + 1)) : unitInterval) : ℝ)).trace ⊆ _
    rw [N15_1.trace_part c (e (f i)).2.1 (Subtype.coe_le_coe.2 (e.monotone h1)) (e (f (i + 1))).2.2]
    rintro _ ⟨x, hx, rfl⟩
    have hxI : x ∈ unitInterval := ⟨(e (f i)).2.1.trans hx.1, hx.2.trans (e (f (i + 1))).2.2⟩
    set y := e.symm ⟨x, hxI⟩ with hy
    have hy1 : f i ≤ y := by rw [hy, OrderIso.le_symm_apply]; exact hx.1
    have hy2 : y ≤ f (i + 1) := by rw [hy, OrderIso.symm_apply_le]; exact hx.2
    refine hδ' i hi y ⟨by rw [← hfv i hi.le]; exact hy1, by rw [← hfv _ hi]; exact hy2⟩ _ ?_
    have h2 := (CurveBorel.le_mc b.rep c.rep e y).trans_lt he
    rw [hy, OrderIso.apply_symm_apply, ← hy, ← N1_2.run_eq_rep, ← N1_2.run_eq_rep] at h2
    exact (CurveBorel.dist_le_sdist _ _).trans_lt (h2.trans_le (Finset.inf'_le _ (Finset.mem_range.2 hi)))

/-! ### The words -/

variable {t : ℝ}

/-- One mark at the distance `t` on each side. -/
def Sh (t : ℝ) (ht : 0 < t) : Shp where
  n _ := 1
  x s _ := s.sign * t
  mem s _ := by
    show 0 < s.sign * (s.sign * t)
    have h1 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
    rw [← mul_assoc, h1, one_mul]; exact ht
  mono _ := Subsingleton.strictMono _

def vs (r : Side → ℝ) (ht : 0 < t) : Vals (Sh t ht) := fun s => Fin.cons 0 fun _ => r s

theorem word_law {k : ℝ} (hk : 0 < k) (r : Side → ℝ) (ht : 0 < t) :
    chordal k (two r t) = chordal k ((Sh t ht).word (vs r ht)) := by
  rw [← tl_chordal hk (Sh t ht) (σ := vs r ht) fun _ => rfl]
  refine congrArg (chordal k) ?_
  unfold two Word.two tl
  refine congrArg₂ Word.mk ?_ ?_ <;>
  · show _ = List.ofFn fun i : Fin 1 => _
    rw [List.ofFn_succ, List.ofFn_zero]
    simp [Sh, vs, jmp, Side.sign]

theorem vs_low {r : Side → ℝ} (hr : ∀ s, -2 < r s) (ht : 0 < t) (s : Side) (j : Fin ((Sh t ht).n s + 1)) :
    -2 < vs r ht s j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · show (-2 : ℝ) < 0; norm_num
  · exact hr s

theorem cut_law {k : ℝ} (hk : 0 < k) (r : Side → ℝ) (ht : 0 < t) {a : Curve} {h : SphereMap} {ρ : Side → ℝ → ℝ}
    (hs : Slit a h ρ) : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
      chordal k (cutD (vs r ht) hs) = chordal k (Word.two (r .left) (r .right) p q) := by
  refine ⟨ρ .left t, ρ .right t, hs.pos _ _ ht.le, hs.pos _ _ ht.le, ?_⟩
  unfold cutD
  have hp := hs.pos .left t ht.le
  have hq := hs.pos .right t ht.le
  have ho : (Word.two (r .left) (r .right) (ρ .left t) (ρ .right t)).ordered := by
    refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
    · exact le_of_eq (congrArg _ (Subsingleton.elim (α := Fin 1) j i))
    · have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [this]; show -(ρ .left t) ≤ 0; linarith
    · exact le_of_eq (congrArg _ (Subsingleton.elim (α := Fin 1) i j))
    · have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [this]; exact hq.le
  rw [tl_chordal hk _ fun _ => rfl]
  refine N14_1.chordal_eq_of_cum hk (Shp.ordered _ _) ho fun s x hx => ?_
  rw [Shp.cum_eq _ _ _ hx]
  have key : ∀ s : Side, (cutW (hr := hs.pos) (hm := hs.mono) (vs r ht) s 0 +
      ∑ i : Fin 2, if |(cutS (Sh t ht) ρ hs.pos hs.mono).x s i| ≤ x then jmp (cutW (hr := hs.pos) (hm := hs.mono) (vs r ht) s) i else 0) =
        if ρ s t ≤ x then r s else 0 := by
    intro s
    have e0 : jmp (cutW (hr := hs.pos) (hm := hs.mono) (vs r ht) s) (0 : Fin 2) = 0 := jmp_cutV _ _
    have e1 : jmp (cutW (hr := hs.pos) (hm := hs.mono) (vs r ht) s) (1 : Fin 2) = r s := by
      refine (jmp_cutV _ _).trans ?_
      show r s - 0 = r s
      rw [sub_zero]
    have e2 : |(cutS (Sh t ht) ρ hs.pos hs.mono).x s (1 : Fin 2)| = ρ s t := by
      show abs (s.sign * ρ s (abs (s.sign * t))) = _
      rw [abs_sign_mul, abs_sign_mul, abs_of_pos ht, abs_of_pos (hs.pos s t ht.le)]
    rw [Fin.sum_univ_two, e0, e1, e2, ite_self, zero_add]
    exact zero_add _
  refine (key s).trans ?_
  cases s
  · exact (N10_6Fin.two_cum_left hp x).symm
  · exact (N10_6Fin.two_cum_right hq x).symm

/-! ### The first visit of the circle -/

theorem isClosed_circ (L : ℝ) : IsClosed (circ L) :=
  ((isCompact_sphere _ _).image OnePoint.continuous_coe).isClosed

theorem isClosed_dsk (L : ℝ) : IsClosed (dsk L) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

/-- The facts at the first visit. -/
structure Cir (L : ℝ) (X : Curve) : Prop where
  pos : 0 < X.firstTime (circ L)
  lt : X.firstTime (circ L) < 1
  mem : X.run (X.firstTime (circ L)) ∈ circ L
  stub : Stub (X.through (circ L))
  tip : ‖value (X.through (circ L)).finish‖ = L
  low : ∀ u ∈ Ico (0 : ℝ) 1, ‖value ((X.through (circ L)).run u)‖ < L

theorem cir_of {L : ℝ} (hL : 0 < L) {X : Curve} (hs : X.Simple) (h0 : X.run 0 = pt 0) (h1 : X.run 1 = pole)
    (htr : X.trace ⊆ closure half) (hoff : ∀ s x, 0 < x → x ≤ L → pt (ctr s x) ∉ X.trace) : Cir L X := by
  set τ := X.firstTime (circ L) with hτ
  have hτI : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem X _
  have hcont := N5_2Fin.continuousOn_run X
  have hO1 : IsOpen (pt '' Metric.ball (0 : ℂ) L) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hO2 : IsOpen (dsk L)ᶜ := (isClosed_dsk L).isOpen_compl
  -- a connected part without the circle stays in the disk
  have key : ∀ J : Set ℝ, IsPreconnected J → J ⊆ unitInterval → 0 ∈ J → (∀ v ∈ J, X.run v ∉ circ L) →
      ∀ v ∈ J, X.run v ∈ pt '' Metric.ball (0 : ℂ) L := by
    intro J hJ hJI h0J hJL v hv
    suffices h2 : X.run '' J ⊆ pt '' Metric.ball (0 : ℂ) L from h2 ⟨v, hv, rfl⟩
    refine (hJ.image _ (hcont.mono hJI)).subset_left_of_subset_union hO1 hO2 ?_ ?_ ⟨X.run 0, ⟨0, h0J, rfl⟩, ?_⟩
    · rw [Set.disjoint_left]
      exact fun q h2 h3 => h3 (image_mono Metric.ball_subset_closedBall h2)
    · rintro _ ⟨v, hv, rfl⟩
      by_cases h2 : X.run v ∈ dsk L
      · obtain ⟨z, hz, e⟩ := h2
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h3 | h3
        · exact Or.inl ⟨z, mem_ball_zero_iff.2 h3, e⟩
        · exact absurd ⟨z, mem_sphere_zero_iff_norm.2 h3, e⟩ (hJL v hv)
      · exact Or.inr h2
    · rw [h0]; exact ⟨0, Metric.mem_ball_self hL, rfl⟩
  have hpole : pole ∉ pt '' Metric.ball (0 : ℂ) L := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
  have hhit : ∃ u : unitInterval, X.rep u ∈ circ L := by
    by_contra hcon
    push Not at hcon
    refine hpole ?_
    rw [← h1]
    refine key unitInterval isPreconnected_Icc subset_rfl ⟨le_rfl, zero_le_one⟩ (fun v hv => ?_) 1 ⟨zero_le_one, le_rfl⟩
    have := hcon ⟨v, hv⟩
    rwa [← N1_2.run_eq_rep] at this
  obtain ⟨u, hu, hu'⟩ := N2_9.exists_first (isClosed_circ L) X hhit
  have hmem : X.run τ ∈ circ L := by rw [hτ, ← hu, N1_2.run_eq_rep]; exact hu'
  have hτ0 : 0 < τ := hτI.1.lt_of_ne fun e => by
    rw [← e, h0] at hmem
    obtain ⟨z, hz, e'⟩ := hmem
    have : z = 0 := OnePoint.coe_injective e'
    rw [this, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hL.ne hz
  have hτ1 : τ < 1 := hτI.2.lt_of_ne fun e => by
    rw [e, h1] at hmem
    obtain ⟨z, -, e'⟩ := hmem
    exact OnePoint.coe_ne_infty _ e'
  have hlow : ∀ v ∈ Ico (0 : ℝ) τ, X.run v ∈ pt '' Metric.ball (0 : ℂ) L :=
    key _ isPreconnected_Ico (fun v hv => ⟨hv.1, hv.2.le.trans hτI.2⟩) ⟨le_rfl, hτ0⟩ fun v hv h2 =>
      not_le.2 hv.2 (csInf_le (N2_9.bdd_first X _) (Or.inr ⟨⟨hv.1, hv.2.le.trans hτI.2⟩, h2⟩))
  refine ⟨hτ0, hτ1, hmem, ⟨N4_5B.simple_part hs le_rfl hτ0 hτI.2, ?_, ?_⟩, ?_, ?_⟩
  · show (X.part 0 τ).start = pt 0
    rw [N31_6.start_part]; exact h0
  · rintro _ ⟨v, hv, rfl⟩
    show (X.part 0 τ).run v ∈ half
    have hvI : v ∈ unitInterval := ⟨hv.1.le, hv.2⟩
    rw [N14_1.run_prefix hτI hvI]
    have hx0 : 0 < τ * v := mul_pos hτ0 hv.1
    have hxτ : τ * v ≤ τ := mul_le_of_le_one_right hτ0.le hv.2
    have hxI : τ * v ∈ unitInterval := ⟨hx0.le, hxτ.trans hτI.2⟩
    have hmt : X.run (τ * v) ∈ X.trace := ⟨_, hxI, rfl⟩
    obtain ⟨z, hz, e⟩ : ∃ z : ℂ, ‖z‖ ≤ L ∧ pt z = X.run (τ * v) := by
      rcases hxτ.lt_or_eq with h2 | h2
      · obtain ⟨z, hz, e⟩ := hlow _ ⟨hx0.le, h2⟩
        exact ⟨z, (mem_ball_zero_iff.1 hz).le, e⟩
      · rw [h2]
        obtain ⟨z, hz, e⟩ := hmem
        exact ⟨z, (mem_sphere_zero_iff_norm.1 hz).le, e⟩
    rcases N5_2Fin.closure_half_cases' (htr hmt) with h2 | h2 | ⟨x, h2⟩
    · exact h2
    · exact absurd (e.trans h2) (OnePoint.coe_ne_infty _)
    · exfalso
      have hzx : z = (x : ℂ) := OnePoint.coe_injective (e.trans h2)
      rw [hzx, Complex.norm_real, Real.norm_eq_abs] at hz
      rcases lt_trichotomy x 0 with h3 | h3 | h3
      · refine hoff .left (-x) (by linarith) (by rw [abs_of_neg h3] at hz; exact hz) ?_
        have : ctr .left (-x) = (x : ℂ) := by unfold ctr; simp [Side.sign]
        rw [this]; rw [h2] at hmt; exact hmt
      · rw [h3] at h2
        have h4 : X.run (τ * v) = X.run 0 := by rw [h2, h0]; simp [realPt]
        exact hx0.ne' (hs hxI ⟨le_rfl, zero_le_one⟩ h4)
      · refine hoff .right x h3 (by rw [abs_of_pos h3] at hz; exact hz) ?_
        have : ctr .right x = (x : ℂ) := by unfold ctr; simp [Side.sign]
        rw [this]; rw [h2] at hmt; exact hmt
  · show ‖value (X.part 0 τ).finish‖ = L
    rw [N31_6.finish_part]
    obtain ⟨z, hz, e⟩ := hmem
    rw [← e]; exact mem_sphere_zero_iff_norm.1 hz
  · intro v hv
    show ‖value ((X.part 0 τ).run v)‖ < L
    rw [N14_1.run_prefix hτI ⟨hv.1, hv.2.le⟩]
    obtain ⟨z, hz, e⟩ := hlow (τ * v) ⟨mul_nonneg hτ0.le hv.1, by nlinarith [hv.2]⟩
    rw [← e]; exact mem_ball_zero_iff.1 hz

end IGBlueprint.Lib.N11_2FinRest
