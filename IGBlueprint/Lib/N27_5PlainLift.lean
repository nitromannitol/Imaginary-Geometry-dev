import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.N27_5BankRegular
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N27_1CapTrap

/-! Deterministic ingredients of `plainLight` (node 27.5): injectivity of a simple normalized
curve's path, the chart lift on an open set, regularity of the disk ray, fresh visits, and
rescaled openings. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### A simple normalized curve of a nowhere constant path -/

theorem injOn_of_simple {F : ℝ → Sph} (hF : ContinuousOn F I)
    (hne : ∀ a b : ℝ, a ∈ I → b ∈ I → a < b → ∃ u ∈ Icc a b, F u ≠ F a)
    (hs : (Curve.ofFun F).Simple) : InjOn F I := by
  have hp : ∀ u : I, N5_2.rawOf F u = F u := fun u => N1_2.ofFun_spec hF u
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 := by
    refine lt_of_le_of_ne (clock_nonneg _ _) fun h => ?_
    obtain ⟨u, hu, hu0⟩ := hne 0 1 unitInterval.zero_mem unitInterval.one_mem one_pos
    apply hu0
    set w : I := ⟨u, hu⟩ with hw
    have h0 : Curve.clock (N5_2.rawOf F) w = 0 :=
      le_antisymm (h ▸ clock_mono _ (unitInterval.le_one')) (clock_nonneg _ _)
    have := eq_of_clock_eq (N5_2.rawOf F) (a := 0) (b := w) unitInterval.nonneg'
      (by rw [clock_zero, h0])
    rw [hp, hp] at this
    exact this.symm
  have hrun : ∀ u : I, (Curve.ofFun F).run (Phi (N5_2.rawOf F) u) = F u :=
    fun u => N5_2.run_Phi hF hL u
  have key : ∀ a b : I, (a : ℝ) < b → F a ≠ F b := by
    intro a b hab heq
    have h1 : Phi (N5_2.rawOf F) a = Phi (N5_2.rawOf F) b := by
      refine Subtype.ext (hs (Phi (N5_2.rawOf F) a).2 (Phi (N5_2.rawOf F) b).2 ?_)
      rw [hrun, hrun, heq]
    obtain ⟨u, hu, hua⟩ := hne a b a.2 b.2 hab
    apply hua
    have huI : u ∈ I := ⟨le_trans a.2.1 hu.1, le_trans hu.2 b.2.2⟩
    set w : I := ⟨u, huI⟩ with hw
    have h2 : Phi (N5_2.rawOf F) w = Phi (N5_2.rawOf F) a := by
      refine le_antisymm ?_ (Phi_mono _ (show a ≤ w from hu.1))
      rw [h1]
      exact Phi_mono _ (show w ≤ b from hu.2)
    have h3 := hrun w
    rw [h2, hrun] at h3
    exact h3.symm
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (key ⟨a, ha⟩ ⟨b, hb⟩ h)
  · exact h
  · exact absurd hab.symm (key ⟨b, hb⟩ ⟨a, ha⟩ h)

/-! ### The exterior chart lift on an open set -/

theorem chart_lift_open {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {F : ℂ → ℂ} {δ θ : ℂ → ℝ} {G : Set ℂ} (hG : IsOpen G)
    (hF : DifferentiableOn ℂ F G) (hmap : MapsTo F G (e.exterior s))
    (hδ : ContinuousOn δ G)
    (hδarg : ∀ w ∈ G, ArgOf (δ w) (e.jCoord s (F w)))
    (hθ : Lift G (fun w => e.jCoord s (F w)) θ) :
    Lift G F (fun w => N25_6.exteriorPhase e s (F w) - 2 * δ w + θ w) := by
  refine ⟨((N25_6.continuousOn_exteriorPhase hf).comp hF.continuousOn hmap |>.sub
    (hδ.const_mul 2)).add hθ.1, ?_⟩
  intro w hw
  have hB := N25_6.exteriorPhase_arg hf (hmap hw)
  have hD := hδarg w hw
  have hT := hθ.2 w hw
  have hdF := (hF.differentiableAt (hG.mem_nhds hw)).hasDerivAt
  have he := (N21_3.hasDerivAt_jCoord hf (hmap hw)).comp w hdF
  have hchain : deriv (fun w => e.jCoord s (F w)) w = deriv (e.jCoord s) (F w) * deriv F w :=
    he.deriv.trans (congrArg (· * deriv F w) (N21_3.hasDerivAt_jCoord hf (hmap hw)).deriv.symm)
  have h := N4_5X.argOf_mul (N5_3LiftDivide.argOf_quotient hB (N4_5X.argOf_mul hD hD)) hT
  have hj : deriv (e.jCoord s) (F w) ≠ 0 := fun hz => hT.1 (by rw [hchain, hz, zero_mul])
  rw [hchain] at h
  have hval : (e.jCoord s (F w)) ^ 2 / deriv (e.jCoord s) (F w) /
      (e.jCoord s (F w) * e.jCoord s (F w)) *
      (deriv (e.jCoord s) (F w) * deriv F w) = deriv F w := by
    have := hD.1
    field_simp
  rw [hval] at h
  convert h using 1
  ring

/-! ### The disk ray from the centre -/

theorem ae_rayReg_maximal {k : ℝ} (hk : flowing k) {V : Window} {mV : ℂ → ℝ}
    (hprop : properData V mV) :
    Exhausts V (exhauster V) ∧ ∀ᵐ y ∂maximal (.flow k 0 0) V mV, RayReg V y.1 := by
  have hp : (Seed.flow k 0 0).good := N25_6.ordinary_seed_good hk
  have hq : (Seed.flow k 0 0).q < 4 := hk.2
  have h22 := N25_1.n22_1_hyp (Seed.flow k 0 0) V mV hp hprop
  have hExh : Exhausts V (exhauster V) := Classical.epsilon_spec h22.2.1
  refine ⟨hExh, ?_⟩
  have hMax : Maximal (Seed.flow k 0 0) V mV (exhauster V)
      (maximal (Seed.flow k 0 0) V mV) := by
    obtain ⟨J, hJ, _⟩ := h22.2.2.1 (exhauster V) hExh
    exact Classical.epsilon_spec ⟨J, hJ⟩
  have hPres : ∀ m : ℕ, ExitPrescription (Seed.flow k 0 0) mV (exhauster V m)
      (exitJoint (Seed.flow k 0 0) mV (exhauster V m) V) := fun m => by
    obtain ⟨⟨J', hJ', _⟩, _, _⟩ := h22.1 (exhauster V m) (hExh.1 m).1
    exact Classical.epsilon_spec ⟨J', hJ'⟩
  have hcont_m : ∀ m : ℕ, ∀ᵐ y ∂(maximal (Seed.flow k 0 0) V mV),
      y.1 m ∈ N20_0.planeCont ∧ Tendsto (y.1 m).η atBot (𝓝 0) := fun m => by
    have hJ := hPres m
    have h1 : ∀ᵐ q ∂(exitJoint (Seed.flow k 0 0) mV (exhauster V m) V),
        q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
      filter_upwards [N22_1.exit_continuous hJ, hJ.2.1] with q hqc hq
      exact ⟨hqc, hq.2.1.1.1⟩
    exact ae_of_ae_map (p := fun q => q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0))
      (hMax.2.2 m).1 ((hMax.2.2 m).2.symm ▸ h1)
  have hlev : ∀ n, ∀ᵐ y ∂maximal (Seed.flow k 0 0) V mV,
      N27_1.logStage (exhauster V n) (y.1 n) := fun n => by
    have h := N27_1.ProperStage hp hq hprop (hExh.1 n).1
    exact ae_of_ae_map (p := fun q => N27_1.logStage (exhauster V n) q.1) (hMax.2.2 n).1
      ((hMax.2.2 n).2.symm ▸ h)
  filter_upwards [ae_all_iff.2 hcont_m, hMax.2.1, ae_all_iff.2 hlev] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Fresh visits -/

theorem fresh_of_closed {a : Passage} {s v : ℝ} (hv : v ∈ a.I) (hsv : s < v)
    (hloc : a.localArc v) (hc : ContinuousOn a.pos (Icc s v)) (hinj : ∀ u ∈ Icc s v, a.pos u = a.pos v → u = v)
    {C : Set ℂ} (hC : IsClosed C) (hold : ∀ u ∈ a.I, u ≤ s → a.pos u ∈ C) (hnew : a.pos v ∉ C) :
    a.fresh v := by
  refine ⟨hloc, ⟨hv, le_refl v⟩, fun N hN => ?_⟩
  obtain ⟨d, hd, hdN⟩ := Metric.mem_nhds_iff.1 hN
  have hsub : (a.I ∩ Iic v) \ N ⊆ {u | u ∈ a.I ∧ u ≤ s} ∪ Icc s (v - d) := by
    rintro u ⟨⟨huI, huv⟩, huN⟩
    have huv' : u ≤ v := huv
    rcases le_or_gt u s with h | h
    · exact Or.inl ⟨huI, h⟩
    · refine Or.inr ⟨h.le, ?_⟩
      by_contra hcon
      push_neg at hcon
      apply huN
      apply hdN
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hsub2 : Icc s (v - d) ⊆ Icc s v := Icc_subset_Icc_right (by linarith)
  have hK : IsCompact (a.pos '' Icc s (v - d)) := isCompact_Icc.image_of_continuousOn (hc.mono hsub2)
  have himg : a.pos '' ((a.I ∩ Iic v) \ N) ⊆ C ∪ a.pos '' Icc s (v - d) := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hsub hu with h | h
    · exact Or.inl (hold u h.1 h.2)
    · exact Or.inr ⟨u, h, rfl⟩
  intro hmem
  rcases closure_minimal himg (hC.union hK.isClosed) hmem with h | ⟨u, hu, huv⟩
  · exact hnew h
  · have : u = v := hinj u (hsub2 hu) huv
    linarith [hu.2]

/-! ### Rescaled openings -/

/-- The opening with the physical chart dilated. -/
def scaleO (o : Opening) (c : ℝ) : Opening := ⟨o.a, (c : ℂ) * o.z, c * o.R, c * o.x⟩

theorem scaleO_poleImage (o : Opening) {c : ℝ} (hc : 0 < c) :
    (scaleO o c).poleImage = o.poleImage := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  show cis o.a.w * star ((c : ℂ) * o.z) / ((c : ℂ) * o.z) = cis o.a.w * star o.z / o.z
  rw [star_mul', show star (c : ℂ) = c from Complex.conj_ofReal c, mul_left_comm,
    mul_div_mul_left _ _ hc']

theorem scaleO_f (o : Opening) {c : ℝ} (hc : 0 < c) (w : ℂ) :
    (scaleO o c).f w = o.f (w / c) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold Opening.f
  rw [scaleO_poleImage o hc]
  show o.poleImage * (w - (c : ℂ) * o.z) / (w - star ((c : ℂ) * o.z)) = _
  rw [star_mul', show star (c : ℂ) = c from Complex.conj_ofReal c]
  have h1 : o.poleImage * (w / c - o.z) = o.poleImage * (w - (c : ℂ) * o.z) / c := by
    field_simp
  have h2 : w / c - star o.z = (w - (c : ℂ) * star o.z) / c := by
    field_simp
  rw [h1, h2, div_div_div_cancel_right₀ hc']

theorem scaleO_inv (o : Opening) {c : ℝ} (hc : 0 < c) (v : ℂ) :
    (scaleO o c).inv v = c * o.inv v := by
  unfold Opening.inv
  rw [scaleO_poleImage o hc]
  show (v * star ((c : ℂ) * o.z) - o.poleImage * ((c : ℂ) * o.z)) / (v - o.poleImage) = _
  rw [star_mul', show star (c : ℂ) = c from Complex.conj_ofReal c, mul_div_assoc']
  ring

theorem scaleO_location (o : Opening) {c : ℝ} (hc : 0 < c) (i : o.a.Idx) :
    (scaleO o c).location i = c * o.location i := by
  show ((scaleO o c).inv (cis (o.a.v i))).re = c * (o.inv (cis (o.a.v i))).re
  rw [scaleO_inv o hc, Complex.re_ofReal_mul]

theorem scaleO_pivot (o : Opening) {c : ℝ} (hc : 0 < c) : (scaleO o c).pivot = o.pivot := by
  unfold Opening.pivot
  rw [scaleO_poleImage o hc]
  rfl

theorem mem_marks_word (o : Opening) (y : ℝ) :
    y ∈ o.word.marks ↔ y = 0 ∨ ∃ i : o.a.Idx, o.a.gap i ≠ o.pivot ∧ y = o.location i := by
  have hrange : ∀ (l : List (ℝ × ℝ)),
      y ∈ range (fun i : Fin l.length => (l.get i).1) ↔ ∃ p ∈ l, p.1 = y := fun l => by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨l.get i, List.get_mem _ _, hi⟩
    · rintro ⟨p, hp, hpy⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
      exact ⟨i, by simp only; rw [hi]; exact hpy⟩
  have hm : y ∈ o.word.marks ↔
      y = 0 ∨ ((∃ p ∈ o.word.left, p.1 = y) ∨ ∃ p ∈ o.word.right, p.1 = y) := by
    show y ∈ insert 0 (range o.word.xL ∪ range o.word.xR) ↔ _
    rw [mem_insert_iff, mem_union]
    exact or_congr_right (or_congr (hrange o.word.left) (hrange o.word.right))
  rw [hm]
  refine or_congr_right ?_
  simp only [Opening.word, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_ofFn,
    decide_eq_true_eq]
  constructor
  · rintro (⟨p, ⟨i, ⟨_, hi⟩, rfl⟩, rfl⟩ | ⟨p, ⟨i, ⟨_, hi⟩, rfl⟩, rfl⟩)
    · exact ⟨i, hi.ne', rfl⟩
    · exact ⟨i, hi.ne, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inr ⟨_, ⟨i, ⟨⟨i, rfl⟩, h⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨i, ⟨⟨i, rfl⟩, h⟩, rfl⟩, rfl⟩

theorem scaleO_valid {o : Opening} (ho : o.valid) {c : ℝ} (hc : 0 < c) : (scaleO o c).valid := by
  obtain ⟨hl, hR, hz, hp, hx, hm⟩ := ho
  have hx' : |c * o.x| = c * |o.x| := by rw [abs_mul, abs_of_pos hc]
  refine ⟨hl, mul_pos hc hR, ?_, ?_, ?_, ?_⟩
  · show 8 * (c * o.R) < ((c : ℂ) * o.z).im
    rw [Complex.im_ofReal_mul]
    nlinarith
  · intro i
    rw [scaleO_poleImage o hc]
    exact hp i
  · show |c * o.x| ∈ Ioo (3 * (c * o.R) / 2) (2 * (c * o.R))
    rw [hx']
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  · intro h
    apply hm
    rw [mem_marks_word] at h ⊢
    have hxx : (scaleO o c).x = c * o.x := rfl
    rcases h with h | ⟨i, hi, hy⟩
    · rw [hxx] at h
      exact Or.inl ((mul_eq_zero.1 h).resolve_left hc.ne')
    · rw [hxx] at hy
      rw [scaleO_pivot o hc] at hi
      exact Or.inr ⟨i, hi, mul_left_cancel₀ hc.ne' (hy.trans (scaleO_location o hc i))⟩

theorem scaleO_unforced {o : Opening} (ho : o.unforced) {c : ℝ} (hc : 0 < c) :
    (scaleO o c).unforced := by
  intro i
  rw [scaleO_pivot o hc]
  exact ⟨fun h => mul_neg_of_pos_of_neg hc ((ho i).1 h), fun h => mul_pos hc ((ho i).2 h)⟩

theorem norm_cis_plain (x : ℝ) : ‖cis x‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I x

/-- A mark at the origin would sit at the tip angle. -/
theorem location_ne_zero {o : Opening} (hz : 0 < o.z.im) (i : o.a.Idx)
    (hp : cis (o.a.v i) ≠ o.poleImage) (hw : cis (o.a.v i) ≠ cis o.a.w) : o.location i ≠ 0 := by
  intro h
  have him : (o.inv (cis (o.a.v i))).im = 0 := by
    have h1 := N27_1.OpeningLift.f_inv o hz hp
    set u := o.inv (cis (o.a.v i)) with hu
    have h0 : 0 ≤ u.im :=
      N27_1.OpeningLift.im_inv_nonneg o hz (norm_cis_plain _).le hp
    refine le_antisymm (not_lt.1 fun hpos => ?_) h0
    have hne : u ≠ o.z := by
      intro he
      rw [he] at h1
      have : o.f o.z = 0 := by simp [Opening.f]
      rw [this] at h1
      exact absurd (congrArg norm h1) (by simp [norm_cis_plain])
    have h2 := (N27_1.OpeningLift.f_mem_puncDisc o hz hpos hne).1
    rw [h1, mem_ball_zero_iff, norm_cis_plain] at h2
    exact lt_irrefl 1 h2
  have hu0 : o.inv (cis (o.a.v i)) = 0 := Complex.ext h him
  have h1 := N27_1.OpeningLift.f_inv o hz hp
  rw [hu0, ← N27_1.CapTrap.inv_cis_w o hz,
    N27_1.OpeningLift.f_inv o hz (N27_1.CapTrap.cis_w_ne_poleImage o hz)] at h1
  exact hw h1.symm

/-- Far enough out, the physical chart shows a small neighbourhood of the tip and no mark. -/
theorem exists_good_scale {o : Opening} (ho : o.valid) (hun : o.unforced)
    (hw : ∀ i, cis (o.a.v i) ≠ cis o.a.w) {N : Nest} (hN : N.valid) {S : Set ℂ}
    (hS : S ∈ 𝓝 (cis o.a.w)) :
    ∃ c : ℝ, 0 < c ∧ (scaleO o c).valid ∧ (scaleO o c).unforced ∧ (scaleO o c).usable N ∧
      MapsTo (scaleO o c).f (closure (points N.outer.inside)) S ∧
      ∀ x ∈ Ioo N.outer.l N.outer.r,
        x ∉ range (scaleO o c).word.xL ∪ range (scaleO o c).word.xR := by
  have hz : 0 < o.z.im := by linarith [ho.2.1, ho.2.2.1]
  obtain ⟨M, hM⟩ := N27_1.CapTrap.exists_norm_le_of_pole hN.2.2.1.2.2.2.2.2.2.2
  -- the tip is the image of the origin
  have h0 : o.f 0 = cis o.a.w := by
    have := N27_1.OpeningLift.f_inv o hz (N27_1.CapTrap.cis_w_ne_poleImage o hz)
    rwa [N27_1.CapTrap.inv_cis_w o hz] at this
  have hcont : ContinuousAt o.f 0 := N27_1.OpeningLift.continuousAt_f o hz (by simp)
  have h1 : o.f ⁻¹' S ∈ 𝓝 (0 : ℂ) := hcont.preimage_mem_nhds (h0.symm ▸ hS)
  obtain ⟨d, hd, hdS⟩ := Metric.mem_nhds_iff.1 h1
  have hA : ∀ᶠ c : ℝ in atTop, |M| / c < d :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hd)
  have hB : ∀ᶠ c : ℝ in atTop, |M| < c * ‖o.z‖ := by
    have hz0 : 0 < ‖o.z‖ := norm_pos_iff.2 fun h => by rw [h] at hz; simp at hz
    exact (tendsto_id.atTop_mul_const hz0).eventually_gt_atTop _
  have hC : ∀ᶠ c : ℝ in atTop, ∀ i : o.a.Idx,
      c * o.location i ∉ Ioo N.outer.l N.outer.r := by
    refine eventually_all.2 fun i => ?_
    have hne := location_ne_zero hz i (ho.2.2.2.1 i) (hw i)
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [(tendsto_id.atTop_mul_const_of_neg h).eventually_lt_atBot N.outer.l]
        with c hc hmem
      exact absurd hmem.1 (not_lt.2 (le_of_lt hc))
    · filter_upwards [(tendsto_id.atTop_mul_const h).eventually_gt_atTop N.outer.r]
        with c hc hmem
      exact absurd hmem.2 (not_lt.2 (le_of_lt hc))
  obtain ⟨c, hc0, hcA, hcB, hcC⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hA.and (hB.and hC))).exists
  refine ⟨c, hc0, scaleO_valid ho hc0, scaleO_unforced hun hc0,
    ⟨scaleO_valid ho hc0, hN, ?_⟩, ?_, ?_⟩
  · intro hmem
    have h2 := hM _ hmem
    have h3 : ‖(scaleO o c).z‖ = c * ‖o.z‖ := by
      show ‖(c : ℂ) * o.z‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    rw [h3] at h2
    exact absurd (h2.trans (le_abs_self M)) (not_le.2 hcB)
  · intro w hwK
    rw [scaleO_f o hc0]
    refine hdS ?_
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right ((hM w hwK).trans (le_abs_self M)) hc0.le) hcA
  · intro x hx hmem
    have hxm : x ∈ (scaleO o c).word.marks := mem_insert_of_mem _ hmem
    rw [mem_marks_word] at hxm
    rcases hxm with h | ⟨i, hi, h⟩
    · have hne : (0 : ℝ) ∉ range (scaleO o c).word.xL ∪ range (scaleO o c).word.xR := by
        intro h0m
        have key : ∀ (l : List (ℝ × ℝ)), (∀ p ∈ l, p.1 ≠ 0) →
            (0 : ℝ) ∉ range (fun i : Fin l.length => (l.get i).1) := by
          rintro l hl ⟨j, hj⟩
          exact hl _ (List.get_mem _ _) hj
        have hmk : ∀ i : o.a.Idx, (scaleO o c).location i ≠ 0 := fun i => by
          rw [scaleO_location o hc0]
          exact mul_ne_zero hc0.ne' (location_ne_zero hz i (ho.2.2.2.1 i) (hw i))
        rcases h0m with h0m | h0m
        · refine key (scaleO o c).word.left (fun p hp => ?_) h0m
          simp only [Opening.word, List.mem_map] at hp
          obtain ⟨j, _, rfl⟩ := hp
          exact hmk j
        · refine key (scaleO o c).word.right (fun p hp => ?_) h0m
          simp only [Opening.word, List.mem_map] at hp
          obtain ⟨j, _, rfl⟩ := hp
          exact hmk j
      exact hne (h ▸ hmem)
    · have h' := h.trans (scaleO_location o hc0 i)
      exact hcC i (h' ▸ hx)

end IGBlueprint.Lib.N27_5
