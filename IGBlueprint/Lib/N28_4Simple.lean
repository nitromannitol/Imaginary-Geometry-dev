import IGBlueprint.S27Common
import IGBlueprint.Lib.N28_4Meet
import IGBlueprint.Lib.N28_2Copies
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N34_3_SepRays

/-! Node 28.4, no split for `k ≤ 8/3` (IG 12060–80). The rays of such a seed are simple proper
lines, so every time of a ray is a fresh time with a local arc, and the common two-seed rule of
node 27.5 applies at every meeting with sheets on disks which avoid the two seeds. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.N34_3 (NiceRay)

/-- The frame of every pair statement: two samples with distinct seeds and one field in the
plane. -/
def PairAE (k θ : ℝ) (Q : ℂ → ℂ → Ray → Ray → Prop) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (h : Ω → Fld b.U), b.fits (.flow k 0 0) → b.U = ⊤ →
    IsProbabilityMeasure P → HasLawOn P h b.law →
    ∀ (z w : ℂ) (X Y : Ω → Ray), z ≠ w →
      RaySample b (.flow k 0 0) P z θ h X →
      RaySample b (.flow k 0 0) P w θ h Y →
      ∀ᵐ x ∂P, Q z w (X x) (Y x)

theorem flow_good {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  have h1 := hk.2
  refine ⟨hk.1, ?_⟩
  change -2 < 2 - k + fullTurn * 0 / lam k
  rw [mul_zero, zero_div, add_zero]
  linarith

theorem flow_A {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).A = 0 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ k = t ^ 2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk.1, (Real.sq_sqrt hk.1.le).symm⟩
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Seed.A Seed.r Seed.σ Seed.flow chi lam fullTurn InteractingSLE.sleLambda
    QuantumZipper.chiC
  dsimp only
  rw [Real.sqrt_sq ht.le]
  field_simp
  ring

theorem flow_avoid {k : ℝ} (h83 : k ≤ 8/3) :
    avoid (Seed.flow k 0 0).q ≤ (Seed.flow k 0 0).ρ := by
  change k / 2 - 2 ≤ 2 - k + fullTurn * 0 / lam k
  rw [mul_zero, zero_div, add_zero]
  linarith

/-- A ray of a simple seed is a simple proper line, read on the whole clock. -/
theorem ae_nice {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k θ : ℝ} (hk : flowing k)
    (h83 : k ≤ 8/3) {b : Background} {h : Ω → Fld b.U} (hu : b.U = ⊤) {z : ℂ} {X : Ω → Ray}
    (hs : RaySample b (.flow k 0 0) P z θ h X) : ∀ᵐ x ∂P, NiceRay (X x) := by
  set p := Seed.flow k 0 0 with hp
  have hpg : p.good := flow_good hk
  obtain ⟨G, Λ, -, -, hG, hae⟩ :=
    N34_3.exists_reader_all hpg hk.2 (flow_avoid h83)
  obtain ⟨-, -, hs'⟩ := hs
  dsimp only at hs'
  rw [if_pos hu] at hs'
  obtain ⟨e, hlaw, hx⟩ := hs'
  have hae' : ∀ᵐ x ∂P, ∀ i : ℤ, ((e x).addIndex i).sequence ∈ G := by
    have h1 : ∀ᵐ y ∂(entrance p), y.1 ∈ {e : PlaneRay | ∀ i : ℤ, (e.addIndex i).sequence ∈ G} := by
      have h2 : (entrance p).map Prod.fst = p.rayLaw := N24_5.map_fst_entrance hpg
      rw [← h2] at hae
      exact ae_of_ae_map measurable_fst.aemeasurable hae
    exact ae_of_ae_map hlaw.1 (hlaw.2 ▸ h1)
  filter_upwards [hx, hae'] with x hx1 hx2
  obtain ⟨i, -, hi⟩ := hx1
  rw [hi]
  exact (hG _ (hx2 i)).1

theorem around_top (z : ℂ) : around ⊤ z = ⊤ := if_pos rfl

/-- The position of the passage of a nice ray with seed `z`, on any sheet. -/
private theorem line {y : Ray} (hy : NiceRay y) (z : ℂ) (p : Seed) (θ : ℝ) (j : ℤ) :
    let l := Passage.logLine ⊤ y p θ j
    l.I = univ ∧ N29_1.ProperLine l.pos ∧ l.arg = logSecants l.I l.pos ∧
      (Passage.fromRay ⊤ z y p θ j).pos = fun t => Complex.exp (Ray.logPath ⊤ y t) + z := by
  obtain ⟨hc, hbot, htop, hinj, -, -, hlive⟩ := hy
  intro l
  have hI : l.I = univ := eq_univ_of_forall hlive
  have hpos : l.pos = fun t => deck j (Ray.logPath ⊤ y t) := rfl
  refine ⟨hI, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rw [hpos]
    exact hc.add continuous_const
  · intro s t hst
    rw [hpos] at hst
    unfold deck at hst
    exact hinj (congrArg Complex.exp (add_right_cancel hst))
  · have : Complex.re ∘ l.pos = fun t => (Ray.logPath ⊤ y t).re := by
      funext t
      simp [hpos, deck]
    rw [this]
    exact hbot
  · have : Complex.re ∘ l.pos = fun t => (Ray.logPath ⊤ y t).re := by
      funext t
      simp [hpos, deck]
    rw [this]
    exact htop
  · funext t
    change Complex.exp ((Passage.logLine (around ⊤ z) y p θ j).pos t) + z = _
    rw [around_top]
    change Complex.exp (deck j (Ray.logPath ⊤ y t)) + z = _
    unfold deck
    rw [Complex.exp_add]
    have : Complex.exp ((fullTurn : ℂ) * (j : ℂ) * Complex.I) = 1 := by
      have h2 : (fullTurn : ℂ) * (j : ℂ) * Complex.I = j * (2 * Real.pi * Complex.I) := by
        unfold fullTurn
        push_cast
        ring
      rw [h2]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [this, mul_one]

/-- The ray passage of a nice ray is simple. -/
theorem ray_inj {y : Ray} (hy : NiceRay y) (z : ℂ) (k θ : ℝ) :
    Function.Injective (Passage.ray ⊤ z y k θ).pos := by
  obtain ⟨-, -, -, hpos⟩ := line hy z (Seed.flow k 0 0) θ 0
  have hapos : (Passage.ray ⊤ z y k θ).pos = fun t => Complex.exp (Ray.logPath ⊤ y t) + z := hpos
  obtain ⟨-, -, -, hinj, -⟩ := hy
  intro s t h
  rw [hapos] at h
  exact hinj (add_right_cancel h)

/-- The ray passage of a nice ray never returns to its seed. -/
theorem ray_ne {y : Ray} (hy : NiceRay y) (z : ℂ) (k θ : ℝ) (s : ℝ) :
    (Passage.ray ⊤ z y k θ).pos s ≠ z := by
  obtain ⟨-, -, -, hpos⟩ := line hy z (Seed.flow k 0 0) θ 0
  have hapos : (Passage.ray ⊤ z y k θ).pos = fun t => Complex.exp (Ray.logPath ⊤ y t) + z := hpos
  intro h
  rw [hapos] at h
  exact Complex.exp_ne_zero _ (add_right_cancel (h.trans (zero_add z).symm))

/-- The ray passage of a nice ray is tame, never at its seed, and fresh at every time. -/
private theorem ray_facts {y : Ray} (hy : NiceRay y) (z : ℂ) (k θ : ℝ) :
    let a := Passage.ray ⊤ z y k θ
    Tame a ∧ (∀ t, a.pos t ≠ z) ∧ ∀ s, a.fresh s := by
  intro a
  set p := Seed.flow k 0 0 with hp
  obtain ⟨hI, hl, harg, hpos⟩ := line hy z p θ 0
  have ha : a = (Passage.logLine ⊤ y p θ 0).project z := by
    change (Passage.logLine (around ⊤ z) y p θ 0).project z = _
    rw [around_top]
  have haI : a.I = univ := by rw [ha]; exact hI
  have hapos : a.pos = fun t => Complex.exp (Ray.logPath ⊤ y t) + z := hpos
  obtain ⟨hc, hbot, htop, hinj, -, -, -⟩ := hy
  have hcont : Continuous a.pos := by
    rw [hapos]
    exact (Complex.continuous_exp.comp hc).add continuous_const
  have hne : ∀ t, a.pos t ≠ z := fun t h => by
    rw [hapos] at h
    exact Complex.exp_ne_zero _ (add_right_cancel (h.trans (zero_add z).symm))
  have hainj : Function.Injective a.pos := fun s t h => by
    rw [hapos] at h
    exact hinj (add_right_cancel h)
  have harcs : ∀ s, a.localArc s := fun s => by
    rw [ha]
    exact N29_1.project_localArc_of_logSecants hI hl harg z s
  have hproper : Tendsto (fun t => ‖a.pos t‖) atTop atTop := by
    have h1 : Tendsto (fun t => ‖Complex.exp (Ray.logPath ⊤ y t)‖) atTop atTop := by
      simp only [Complex.norm_exp]
      exact Real.tendsto_exp_atTop.comp htop
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖z‖) h1)
    rw [hapos]
    have := norm_sub_norm_le (Complex.exp (Ray.logPath ⊤ y t)) (-z)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  have hhome : Tendsto a.pos atBot (𝓝 z) := by
    have h1 : Tendsto (fun t => Complex.exp (Ray.logPath ⊤ y t)) atBot (𝓝 0) :=
      Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 hbot)
    rw [hapos]
    simpa using h1.add_const z
  refine ⟨⟨haI, hcont, harcs, hproper⟩, hne, fun s => ?_⟩
  -- fresh: the past outside a neighbourhood of `s` stays away from `a.pos s`
  have hsI : s ∈ a.I ∩ Iic s := ⟨haI ▸ mem_univ _, le_refl s⟩
  refine ⟨harcs s, hsI, fun N hN hcl => ?_⟩
  set r := ‖a.pos s - z‖ / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < ‖a.pos s - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne s))
    positivity
  obtain ⟨M, hM⟩ := eventually_atBot.1 (hhome.eventually (Metric.closedBall_mem_nhds z hr0))
  have hsub : a.pos '' ((a.I ∩ Iic s) \ N) ⊆
      a.pos '' (Icc M s ∩ (interior N)ᶜ) ∪ Metric.closedBall z r := by
    rintro _ ⟨t, ⟨⟨-, hts⟩, htN⟩, rfl⟩
    by_cases hMt : M ≤ t
    · exact Or.inl ⟨t, ⟨⟨hMt, hts⟩, fun h => htN (interior_subset h)⟩, rfl⟩
    · exact Or.inr (hM t (le_of_lt (not_le.1 hMt)))
  have hclosed : IsClosed (a.pos '' (Icc M s ∩ (interior N)ᶜ) ∪ Metric.closedBall z r) :=
    ((isCompact_Icc.inter_right isOpen_interior.isClosed_compl).image hcont).isClosed.union
      Metric.isClosed_closedBall
  rcases (closure_minimal hsub hclosed) hcl with ⟨t, ⟨-, htN⟩, hts⟩ | hball
  · exact htN (hainj hts ▸ mem_interior_iff_mem_nhds.2 hN)
  · rw [Metric.mem_closedBall, dist_eq_norm] at hball
    linarith

/-- The centres and radii of the disks used for the sheets. -/
private abbrev Code := ℚ × ℚ × ℚ

private def ctr (i : Code) : ℂ := ⟨i.1, i.2.1⟩

private def disk (z : ℂ) (i : Code) : Window :=
  win (Metric.ball (ctr i) (min (i.2.2 : ℝ) ‖ctr i - z‖))

private def sheetLog (z : ℂ) (i : Code) (v : ℂ) : ℂ :=
  Complex.log ((v - z) / (ctr i - z)) + Complex.log (ctr i - z)

private def sheet (z : ℂ) (i : Code) : Sheet := ⟨z, sheetLog z i⟩

/-- The disk of code `i`, with a radius which avoids both seeds. -/
private def both (z w : ℂ) (i : Code) : Window :=
  win (Metric.ball (ctr i) (min (i.2.2 : ℝ) (min ‖ctr i - z‖ ‖ctr i - w‖)))

private theorem points_both (z w : ℂ) (i : Code) :
    points (both z w i) = Metric.ball (ctr i) (min (i.2.2 : ℝ) (min ‖ctr i - z‖ ‖ctr i - w‖)) :=
  N27_5.points_win_ball _ _

private theorem over_sheet (z : ℂ) (i : Code) (O : Window)
    (hO : points O ⊆ Metric.ball (ctr i) ‖ctr i - z‖) : (sheet z i).«over» O := by
  have key : ∀ v ∈ points O, ctr i - z ≠ 0 ∧ (v - z) / (ctr i - z) ∈ Complex.slitPlane := by
    intro v hv
    have h1 := hO hv
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have h0 : ctr i - z ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
    refine ⟨h0, Complex.mem_slitPlane_iff.2 (Or.inl ?_)⟩
    have h2 : (v - z) / (ctr i - z) = 1 + (v - ctr i) / (ctr i - z) := by
      field_simp
      ring
    have h3 : ‖(v - ctr i) / (ctr i - z)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
      exact h1
    have h4 := (abs_le.1 (Complex.abs_re_le_norm ((v - ctr i) / (ctr i - z)))).1
    rw [h2, Complex.add_re, Complex.one_re]
    linarith
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h1 : DifferentiableAt ℂ (fun u => Complex.log ((u - z) / (ctr i - z))) v :=
      ((differentiableAt_id.sub_const z).div_const (ctr i - z)).clog (key v hv).2
    exact (h1.add_const (Complex.log (ctr i - z))).differentiableWithinAt
  · obtain ⟨h0, hs⟩ := key v hv
    change Complex.exp (Complex.log ((v - z) / (ctr i - z)) + Complex.log (ctr i - z)) = v - z
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hs), Complex.exp_log h0,
      div_mul_cancel₀ _ h0]

/-- Every point other than the two seeds lies in one of the disks. -/
private theorem exists_disk {z w u : ℂ} (hz : u ≠ z) (hw : u ≠ w) :
    ∃ i : Code, u ∈ points (both z w i) := by
  set d := min ‖u - z‖ ‖u - w‖ / 3 with hd
  have hd0 : 0 < d := by
    have h1 : 0 < ‖u - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have h2 : 0 < ‖u - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
    exact div_pos (lt_min h1 h2) (by norm_num)
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show u.re - d / 2 < u.re + d / 2 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show u.im - d / 2 < u.im + d / 2 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show d < 2 * d by linarith)
  refine ⟨(x, y, r), ?_⟩
  have hc : ‖u - ctr (x, y, r)‖ < d := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (u - ctr (x, y, r))
    have h2 : |(u - ctr (x, y, r)).re| < d / 2 := by
      change |u.re - (x : ℝ)| < d / 2
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have h3 : |(u - ctr (x, y, r)).im| < d / 2 := by
      change |u.im - (y : ℝ)| < d / 2
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    linarith
  have far : ∀ q : ℂ, 3 * d ≤ ‖u - q‖ → d < ‖ctr (x, y, r) - q‖ := by
    intro q hq
    have := norm_sub_le_norm_sub_add_norm_sub u (ctr (x, y, r)) q
    linarith
  rw [points_both, Metric.mem_ball, dist_eq_norm]
  refine hc.trans (lt_min hr1 (lt_min (far z ?_) (far w ?_)))
  · have := min_le_left ‖u - z‖ ‖u - w‖
    linarith
  · have := min_le_right ‖u - z‖ ‖u - w‖
    linarith

/-- The common two-seed rule at every meeting of the two rays. -/
theorem ae_meetRule (k θ : ℝ) (hk : flowing k) (h83 : k ≤ 8/3) :
    PairAE k θ fun z w X Y =>
      Tame (Passage.ray ⊤ z X k θ) ∧ Tame (Passage.ray ⊤ w Y k θ) ∧
        MeetRule k (Passage.ray ⊤ z X k θ) (Passage.ray ⊤ w Y k θ) := by
  intro Ω _ b P h hfit hu hp hh z w X Y hzw hX hY
  set p := Seed.flow k 0 0 with hpdef
  have hpg : p.good := flow_good hk
  have hA : p.A = 0 := flow_A hk
  have hb0 : p.b = 0 := rfl
  -- one disk at a time
  have key : ∀ i : Code, ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
      let A := Passage.fromRay b.U z (X x) p θ m
      let B := Passage.fromRay b.U w (Y x) p θ n
      (0 < min (i.2.2 : ℝ) (min ‖ctr i - z‖ ‖ctr i - w‖)) →
      A.freshAt B s t → A.pos s ∈ points (both z w i) →
      (sheet z i).marked b.U (X x) s m → (sheet w i).marked b.U (Y x) t n →
        LocalRule k (fun _ => univ) ((sheet z i).field (both z w i) p (h x)) A B s t := by
    intro i
    have hsub : ∀ q : ℂ, (q = z ∨ q = w) →
        points (both z w i) ⊆ Metric.ball (ctr i) ‖ctr i - q‖ := by
      intro q hq
      rw [points_both]
      refine Metric.ball_subset_ball ((min_le_right _ _).trans ?_)
      rcases hq with rfl | rfl
      exacts [min_le_left _ _, min_le_right _ _]
    have hle : both z w i ≤ b.U := by rw [hu]; exact le_top
    have ha : OnSheet P k b p θ h X (both z w i) (sheet z i) :=
      ⟨hpg, rfl, hfit, hh, hX, hle, over_sheet z i _ (hsub z (Or.inl rfl))⟩
    have hb : OnSheet P k b p θ h Y (both z w i) (sheet w i) :=
      ⟨hpg, rfl, hfit, hh, hY, hle, over_sheet w i _ (hsub w (Or.inr rfl))⟩
    have h27 := n27_5 P k (both z w i) b b p p (sheet z i) (sheet w i) θ θ h h X Y hk hp ha hb
      (fun _ => univ) (fun _ _ => ae_of_all _ fun _ => mem_univ _)
    filter_upwards [h27] with x hx m n s t A B _ hf hpos hm hn
    have hfield : (sheet z i).field (both z w i) p (h x) =
        (sheet w i).field (both z w i) p (h x) := by
      have e : ∀ l : Sheet, l.insertion p = 0 := by
        intro l
        funext v
        simp [Sheet.insertion, hA, hb0]
      simp only [Sheet.field, e]
    exact hx hfield m n s t hf hpos hm hn
  filter_upwards [ae_all_iff.2 key, ae_nice hk h83 hu hX, ae_nice hk h83 hu hY,
    N28_2.ae_line_facts (z := z) hpg hk.2 hfit hX, N28_2.ae_line_facts (z := w) hpg hk.2 hfit hY]
    with x hx hNX hNY hLX hLY
  have hU : ∀ q : ℂ, around b.U q = ⊤ := fun q => by rw [hu]; exact around_top q
  obtain ⟨hTa, hza, hfa⟩ := ray_facts hNX z k θ
  obtain ⟨hTb, hzb, hfb⟩ := ray_facts hNY w k θ
  refine ⟨hTa, hTb, fun s t hpos => ?_⟩
  set u := (Passage.ray ⊤ z (X x) k θ).pos s with hudef
  have huz : u ≠ z := hza s
  have huw : u ≠ w := fun h => hzb t (hpos.symm.trans h)
  obtain ⟨i, hi⟩ := exists_disk huz huw
  have hr : 0 < min (i.2.2 : ℝ) (min ‖ctr i - z‖ ‖ctr i - w‖) := by
    rw [points_both, Metric.mem_ball] at hi
    exact dist_nonneg.trans_lt hi
  -- the ray passages are the zeroth lifts
  have hray : ∀ (q : ℂ) (y : Ray),
      Passage.ray ⊤ q y k θ = Passage.fromRay b.U q y p θ 0 := by
    intro q y
    rw [hu]
    rfl
  have hfar : ∀ (q : ℂ), (q = z ∨ q = w) → ∀ y : Ray, NiceRay y →
      (∀ t, Ray.live (around b.U q) y t →
        Complex.exp (Ray.logPath (around b.U q) y t) = (Ray.atClock (around b.U q) y t).η t) →
      ∀ τ : ℝ, (Passage.ray ⊤ q y k θ).pos τ = u →
        ∃ m : ℤ, (sheet q i).marked b.U y τ m := by
    intro q hq y hy hexp τ hτ
    have hlive : Ray.live (around b.U q) y τ := by
      rw [hU]; exact hy.2.2.2.2.2.2 τ
    have hyp : (Passage.ray ⊤ q y k θ).pos τ = Complex.exp (Ray.logPath ⊤ y τ) + q :=
      congrFun (line hy q p θ 0).2.2.2 τ
    have hat : Ray.atPoint b.U q y τ = u := by
      unfold Ray.atPoint
      rw [← hexp τ hlive, hU, ← hyp, hτ]
    have hover : (sheet q i).«over» (both z w i) := by
      refine over_sheet q i _ ?_
      rw [points_both]
      refine Metric.ball_subset_ball ((min_le_right _ _).trans ?_)
      rcases hq with rfl | rfl
      exacts [min_le_left _ _, min_le_right _ _]
    have h1 : Complex.exp (sheetLog q i u) = Complex.exp (Ray.logPath ⊤ y τ) := by
      have h2 := hover.2 u hi
      change Complex.exp (sheetLog q i u) = u - q at h2
      rw [h2, ← hτ, hyp, add_sub_cancel_right]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨m, ?_⟩
    change sheetLog q i (Ray.atPoint b.U q y τ) = deck m (Ray.logPath (around b.U q) y τ)
    rw [hat, hU, hm]
    unfold deck fullTurn
    push_cast
    ring
  obtain ⟨m, hm⟩ := hfar z (Or.inl rfl) (X x) hNX hLX.2.1 s rfl
  obtain ⟨n, hn⟩ := hfar w (Or.inr rfl) (Y x) hNY hLY.2.1 t hpos.symm
  -- change the lifts of the two passages: pieces and positions do not see them
  have hposm : ∀ (q : ℂ) (y : Ray), NiceRay y → ∀ j : ℤ,
      (Passage.fromRay b.U q y p θ j).pos = (Passage.ray ⊤ q y k θ).pos ∧
      (Passage.fromRay b.U q y p θ j).I = (Passage.ray ⊤ q y k θ).I := by
    intro q y hy j
    rw [hu]
    refine ⟨(line hy q p θ j).2.2.2.trans (line hy q p θ 0).2.2.2.symm, ?_⟩
    change (Passage.logLine (around ⊤ q) y p θ j).I = (Passage.logLine (around ⊤ q) y p θ 0).I
    rfl
  obtain ⟨hAp, hAI⟩ := hposm z (X x) hNX m
  obtain ⟨hBp, hBI⟩ := hposm w (Y x) hNY n
  set A := Passage.fromRay b.U z (X x) p θ m with hAdef
  set B := Passage.fromRay b.U w (Y x) p θ n with hBdef
  have harcm : ∀ (q : ℂ) (y : Ray), NiceRay y → ∀ (j : ℤ) (τ : ℝ),
      (Passage.fromRay b.U q y p θ j).fresh τ := by
    intro q y hy j τ
    obtain ⟨hI, hl, harg, -⟩ := line hy q p θ j
    have harc : (Passage.fromRay b.U q y p θ j).localArc τ := by
      have e : Passage.fromRay b.U q y p θ j = (Passage.logLine ⊤ y p θ j).project q := by
        rw [hu]
        change (Passage.logLine (around ⊤ q) y p θ j).project q = _
        rw [around_top]
      rw [e]
      exact N29_1.project_localArc_of_logSecants hI hl harg q τ
    obtain ⟨hp', hI'⟩ := hposm q y hy j
    obtain ⟨-, -, hf⟩ := ray_facts hy q k θ
    obtain ⟨-, hmem, hiso⟩ := hf τ
    rw [← hI', ← hp'] at *
    exact ⟨harc, hmem, hiso⟩
  have hfresh : A.freshAt B s t :=
    ⟨harcm z (X x) hNX m s, harcm w (Y x) hNY n t, by rw [hAp, hBp]; exact hpos⟩
  have hrule := hx i m n s t hr hfresh (by rw [hAp]; exact hi) hm hn
  have htame : ∀ (q : ℂ) (y : Ray), NiceRay y → ∀ j : ℤ,
      Tame (Passage.fromRay b.U q y p θ j) := by
    intro q y hy j
    obtain ⟨hp', hI'⟩ := hposm q y hy j
    obtain ⟨hT, -, -⟩ := ray_facts hy q k θ
    exact ⟨hI'.trans hT.all, hp' ▸ hT.cont, fun τ => (harcm q y hy j τ).1, hp' ▸ hT.proper⟩
  refine ⟨A, B, htame z (X x) hNX m, htame w (Y x) hNY n, hAp, hBp, ⟨m - n, ?_⟩,
    hrule.1, fun h => (hrule.2.1 h).2⟩
  -- both offsets are whole multiples of the period
  have hr : p.r = period k := by
    have hA' := hA
    unfold Seed.A at hA'
    have hft : fullTurn ≠ 0 := by
      unfold fullTurn
      positivity
    have h1 := (sub_eq_zero.1 hA')
    rw [div_eq_iff hft] at h1
    rw [h1]
    change chi k * fullTurn = 2 * π * chi k
    unfold fullTurn
    ring
  change (-θ * p.σ - (n : ℝ) * p.r) - (-θ * p.σ - (m : ℝ) * p.r) = ((m - n : ℤ) : ℝ) * period k
  rw [hr]
  push_cast
  ring

/-- **No split for `k ≤ 8/3`**: from a matched stretch on, the two rays go on together up to
every later time of the first. -/
theorem no_split_simple (k θ : ℝ) (hk : flowing k) (h83 : k ≤ 8/3) :
    PairAE k θ fun z w X Y =>
      let a := Passage.ray ⊤ z X k θ
      let b := Passage.ray ⊤ w Y k θ
      ∀ s t, a.sameOut b s t → ∀ T ∈ a.I, ∃ u ∈ a.I, ∃ v ∈ b.I,
        T ≤ u ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v := by
  intro Ω _ b P h hfit hu hp hh z w X Y hzw hX hY
  filter_upwards [ae_meetRule k θ hk h83 b P h hfit hu hp hh z w X Y hzw hX hY] with x hx
  exact no_split_of_rule hx.1 hx.2.1 (contRule_of_meet hx.1 hx.2.1 hx.2.2)

/-- **No crossing for `k ≤ 8/3`**. -/
theorem no_cross_simple (k θ : ℝ) (hk : flowing k) (h83 : k ≤ 8/3) :
    PairAE k θ fun z w X Y =>
      (Passage.ray ⊤ z X k θ).crossPairs (Passage.ray ⊤ w Y k θ) = ∅ := by
  intro Ω _ b P h hfit hu hp hh z w X Y hzw hX hY
  filter_upwards [ae_meetRule k θ hk h83 b P h hfit hu hp hh z w X Y hzw hX hY] with x hx
  exact crossPairs_of_meet hk hx.1 hx.2.1 hx.2.2

end IGBlueprint.Lib.N28_4
