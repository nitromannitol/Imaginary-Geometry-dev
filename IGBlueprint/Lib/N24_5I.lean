import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N6_2
import IGBlueprint.Lib.N1_1Lift

/-!
# Node 24.5, step 6: the dilated paths of two rays with a common tail come together

IG.tex 10237-10239 ("After `C^j` the prefixes shrink to zero diameter. Match them linearly and
the tails exactly."). For curves `c, d` with `c.part s 1 = d.part t 1` whose prefixes up to `s`, `t`
stay in the disk of radius `R`, `fd (c.map φ) (d.map φ) ≤ 4 π λ R` for the dilation `φ` by `λ`
(`fd_map_le`): pause each curve on its prefix (cost `2 π λ R`), and the two paused curves are
equal. The representative of the path of a transient ray does not reach `∞` before time `1`
(`rep_ne_pole`). This proves `ShrinkProp` (`shrinkProp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

theorem matchCost_zero_of_eq {f g : RawCurve} (h : Curve.ofRaw f = Curve.ofRaw g) :
    matchCost f g = 0 := by
  have := dist_ofRaw f g
  rw [h, dist_self] at this
  exact this.symm

theorem dist_lt_of_mc {f g : RawCurve} {e : I ≃o I} {r : ℝ} (h : mc f g e < r) (u : I) :
    dist (f u) (g (e u)) < r :=
  ((dist_le_sdist _ _).trans (le_mc f g e u)).trans_lt h

/-! ### The representative does not reach `∞` early -/

/-- A raw curve that is at `∞` only at time `1`: any representative of its class is at `∞` only
at the end, if it has constant clock speed. -/
theorem rep_ne_pole {c : Curve} {P : RawCurve} (hc : Curve.ofRaw P = c)
    (hP : ∀ u : I, P u = pole → u = 1) (hP1 : P 1 = pole) :
    ∀ u : I, (u : ℝ) < 1 → c.rep u ≠ pole := by
  have hspec : Curve.ofRaw c.rep = c ∧ ∀ t : I, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    Classical.epsilon_spec (N4_3Rep.hasRep c)
  set a := c.rep with hadef
  have ha : Curve.ofRaw a = c := hspec.1
  have hm : matchCost a P = 0 := matchCost_zero_of_eq (ha.trans hc.symm)
  intro u0 hu0 hpole
  -- after `u0` the representative stays at `∞`
  have hafter : ∀ u : I, u0 ≤ u → a u = a u0 := by
    intro u hu
    rw [hpole]
    refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    obtain ⟨δ, hδ, hPδ⟩ := Metric.continuousAt_iff.1 (P.continuous.continuousAt (x := 1)) (ε/2)
      (by positivity)
    rw [hP1] at hPδ
    set K : Set I := {v | (v : ℝ) ≤ 1 - δ/2} with hK
    have hKc : IsCompact K := (isClosed_le continuous_subtype_val continuous_const).isCompact
    obtain ⟨m, hm0, hmK⟩ : ∃ m > 0, ∀ v ∈ K, m ≤ dist (P v) pole := by
      rcases K.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun v hv => by rw [he] at hv; exact hv.elim⟩
      obtain ⟨v0, hv0, hmin⟩ := hKc.exists_isMinOn hne
        (P.continuous.dist continuous_const).continuousOn
      refine ⟨dist (P v0) pole, dist_pos.2 fun h => ?_, fun v hv => hmin hv⟩
      have := hP v0 h
      have h1 : ((v0 : I) : ℝ) ≤ 1 - δ/2 := hv0
      rw [this] at h1
      norm_num at h1
      linarith
    obtain ⟨e, he⟩ := exists_mc_lt (show matchCost a P < min m (ε/2) by
      rw [hm]; exact lt_min hm0 (by positivity))
    have h0 := dist_lt_of_mc he u0
    rw [hpole, dist_comm] at h0
    have hu0K : e u0 ∉ K := fun hK' => by
      have := hmK _ hK'
      linarith [min_le_left m (ε/2)]
    have hlt : 1 - δ/2 < ((e u0 : I) : ℝ) := lt_of_not_ge hu0K
    have hmono : ((e u0 : I) : ℝ) ≤ ((e u : I) : ℝ) := e.monotone hu
    have hd : dist (e u) 1 < δ := by
      rw [Subtype.dist_eq, Set.Icc.coe_one, Real.dist_eq, abs_lt]
      constructor <;> linarith [(e u).2.2]
    have h1 := hPδ hd
    have h2 := dist_lt_of_mc he u
    calc dist (a u) pole ≤ dist (a u) (P (e u)) + dist (P (e u)) pole := dist_triangle _ _ _
      _ ≤ ε/2 + ε/2 := by linarith [min_le_right m (ε/2)]
      _ = ε := by ring
  -- so the clock stops at `u0`, and the curve is constant
  have hclk := N1_1.clock_eq_of_const a (le_top : u0 ≤ 1) fun t h1 _ => hafter t h1
  change Curve.clock a u0 = Curve.clock a 1 at hclk
  rw [hspec.2 u0] at hclk
  have hL : Curve.clock a 1 = 0 := by
    have : ((u0 : ℝ) - 1) * Curve.clock a 1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hconst := N6_2.const_of_clock_one hL
  have hst : a 0 = P 0 := by
    have h1 := N4_3Rep.start_ofRaw a
    have h2 := N4_3Rep.start_ofRaw P
    rw [ha] at h1
    rw [hc] at h2
    rw [← h1, h2]
  have : P 0 = pole := by rw [← hst, ← hconst u0]; exact hpole
  have := hP 0 this
  exact zero_ne_one (Subtype.ext_iff.1 this)

/-! ### A prefix away from `∞` is bounded -/

theorem exists_bound {a : RawCurve} {s : I} (h : ∀ u : I, u ≤ s → a u ≠ pole) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u : I, u ≤ s → ∃ z : ℂ, a u = pt z ∧ ‖z‖ ≤ R := by
  set K := a '' {u : I | u ≤ s} with hK
  have hKc : IsCompact K :=
    ((isClosed_le continuous_id continuous_const).isCompact).image a.continuous
  have hcov : K ⊆ ⋃ n : ℕ, pt '' Metric.ball (0 : ℂ) n := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (h u hu)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.2 ⟨n, z, by simpa using hn, hz⟩
  obtain ⟨n, hn⟩ := hKc.elim_directed_cover _
    (fun n => OnePoint.isOpenMap_coe _ Metric.isOpen_ball) hcov
    (Monotone.directed_le fun i j hij => image_mono (Metric.ball_subset_ball (by exact_mod_cast hij)))
  refine ⟨n, by positivity, fun u hu => ?_⟩
  obtain ⟨z, hz, hzu⟩ := hn ⟨u, hu, rfl⟩
  exact ⟨z, hzu.symm, by simpa using (Metric.mem_ball.1 hz).le⟩

theorem sarg_pt_le (z w : ℂ) : sarg (pt z) (pt w) ≤ ‖z - w‖ := by
  show ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) ≤ ‖z - w‖
  refine div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ?_ ?_) <;>
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖])

theorem sdist_pt_le (z w : ℂ) : sdist (pt z) (pt w) ≤ Real.pi * ‖z - w‖ :=
  (sdist_le_pi_mul _ _).trans (mul_le_mul_of_nonneg_left (sarg_pt_le z w) Real.pi_pos.le)

/-! ### The matching of two curves with a common tail -/

/-- The affine reparametrization `x ↦ s + (1-s) x` of the tail. -/
def tailMap (s : I) : C(I, I) :=
  ⟨fun x => ⟨s + (1 - s) * x, by
    have := s.2.1; have := s.2.2; have := x.2.1; have := x.2.2
    constructor <;> nlinarith⟩, by fun_prop⟩

/-- The pause `u ↦ max u s`. -/
def pauseMap (s : I) : C(I, I) :=
  ⟨fun u => ⟨max (u : ℝ) s, le_max_of_le_left u.2.1, max_le u.2.2 s.2.2⟩, by fun_prop⟩

/-- The clock of the paused curve in the tail: `u ↦ max 0 ((u - s)/(1 - s))`. -/
def clockMap (s : I) (hs : (s : ℝ) < 1) : I → I := fun u =>
  ⟨max 0 (((u : ℝ) - s) / (1 - s)), le_max_left _ _, max_le zero_le_one (by
    rw [div_le_one (by linarith)]; linarith [u.2.2])⟩

theorem continuous_clockMap (s : I) (hs : (s : ℝ) < 1) : Continuous (clockMap s hs) := by
  unfold clockMap; fun_prop

theorem monotone_clockMap (s : I) (hs : (s : ℝ) < 1) : Monotone (clockMap s hs) := by
  intro u v huv
  show max 0 (((u : ℝ) - s) / (1 - s)) ≤ max 0 (((v : ℝ) - s) / (1 - s))
  have : (u : ℝ) ≤ v := huv
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem ofRaw_pause_eq (a : RawCurve) (s : I) (hs : (s : ℝ) < 1) :
    Curve.ofRaw (a.comp (pauseMap s)) = Curve.ofRaw (a.comp (tailMap s)) := by
  refine N6_3.ofRaw_comp_mono (continuous_clockMap s hs) (monotone_clockMap s hs) ?_ ?_ ?_
  · apply Subtype.ext
    show max 0 ((0 - (s : ℝ)) / (1 - s)) = 0
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [s.2.1]) (by linarith))
  · apply Subtype.ext
    show max 0 ((1 - (s : ℝ)) / (1 - s)) = 1
    rw [div_self (by linarith)]; exact max_eq_right zero_le_one
  · intro u
    show a _ = a _
    congr 1
    apply Subtype.ext
    show max (u : ℝ) s = s + (1 - s) * max 0 (((u : ℝ) - s) / (1 - s))
    rcases le_total (u : ℝ) s with h | h
    · rw [max_eq_right h, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith))]; ring
    · rw [max_eq_left h, max_eq_right (div_nonneg (by linarith) (by linarith)),
        mul_div_cancel₀ _ (by linarith)]; ring

theorem part_eq_tail (c : Curve) (s : I) :
    c.part s 1 = Curve.ofRaw (c.rep.comp (tailMap s)) := by
  unfold Curve.part
  refine N17_2Chart.ofFun_eq fun x => ?_
  show c.rep _ = c.run ((s : ℝ) + (1 - s) * x)
  have hx : (s : ℝ) + (1 - s) * x ∈ I := ((tailMap s) x).2
  rw [show (s : ℝ) + (1 - s) * x = (((tailMap s) x : I) : ℝ) from rfl, N17_2Chart.run_coe]

theorem map_eq_ofRaw (c : Curve) {f : Sph → Sph} (hf : Continuous f) :
    c.map f = Curve.ofRaw ((ContinuousMap.mk f hf).comp c.rep) := by
  unfold Curve.map
  refine N17_2Chart.ofFun_eq fun u => ?_
  show f (c.rep u) = f (c.run u)
  rw [N17_2Chart.run_coe]

theorem continuous_dil (t₀ : ℝ) : Continuous (dilation (Real.exp (-t₀))) := by
  rw [← N24_5Scale.coe_dilHomeo]; exact (N24_5Scale.dilHomeo t₀).continuous

/-- The cost of pausing a dilated curve on a bounded prefix. -/
theorem matchCost_pause_le {a : RawCurve} {s : I} {R : ℝ}
    (hR : ∀ u : I, u ≤ s → ∃ z : ℂ, a u = pt z ∧ ‖z‖ ≤ R) (t₀ : ℝ) :
    matchCost ((ContinuousMap.mk _ (continuous_dil t₀)).comp a)
      ((ContinuousMap.mk _ (continuous_dil t₀)).comp (a.comp (pauseMap s))) ≤
      2 * Real.pi * Real.exp (-t₀) * R := by
  refine (matchCost_le_mc _ _ (OrderIso.refl I)).trans (mc_le _ _ _ fun u => ?_)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, OrderIso.refl_apply]
  rcases le_total u s with h | h
  · have hp : pauseMap s u = s := Subtype.ext (max_eq_right h)
    rw [hp]
    obtain ⟨z, hz, hzR⟩ := hR u h
    obtain ⟨w, hw, hwR⟩ := hR s le_rfl
    rw [hz, hw, N24_5Scale.dilation_pt, N24_5Scale.dilation_pt]
    refine (sdist_pt_le _ _).trans ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : ‖z - w‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    have hπ := Real.pi_pos
    have he := Real.exp_pos (-t₀)
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hπ.le he.le)]
  · have hp : pauseMap s u = u := Subtype.ext (max_eq_left h)
    rw [hp, sdist_self]
    obtain ⟨w, -, hwR⟩ := hR s le_rfl
    have : 0 ≤ R := (norm_nonneg w).trans hwR
    positivity

/-- **Two curves with a common tail, dilated.** -/
theorem fd_map_le {c d : Curve} {s t : I} (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (htail : c.part s 1 = d.part t 1) {R : ℝ}
    (hRc : ∀ u : I, u ≤ s → ∃ z : ℂ, c.rep u = pt z ∧ ‖z‖ ≤ R)
    (hRd : ∀ u : I, u ≤ t → ∃ z : ℂ, d.rep u = pt z ∧ ‖z‖ ≤ R) (t₀ : ℝ) :
    Curve.fd (c.map (dilation (Real.exp (-t₀)))) (d.map (dilation (Real.exp (-t₀)))) ≤
      4 * Real.pi * Real.exp (-t₀) * R := by
  set F := ContinuousMap.mk _ (continuous_dil t₀) with hF
  rw [← dist_eq_fd, map_eq_ofRaw c (continuous_dil t₀), map_eq_ofRaw d (continuous_dil t₀)]
  have hpp : Curve.ofRaw (c.rep.comp (pauseMap s)) = Curve.ofRaw (d.rep.comp (pauseMap t)) := by
    rw [ofRaw_pause_eq _ s hs, ofRaw_pause_eq _ t ht, ← part_eq_tail, ← part_eq_tail, htail]
  have h0 : dist (Curve.ofRaw (F.comp (c.rep.comp (pauseMap s))))
      (Curve.ofRaw (F.comp (d.rep.comp (pauseMap t)))) = 0 := by
    rw [dist_ofRaw]
    exact N61_1.matchCost_comp_zero (continuous_dil t₀) (matchCost_zero_of_eq hpp)
  have h1 : dist (Curve.ofRaw (F.comp c.rep)) (Curve.ofRaw (F.comp (c.rep.comp (pauseMap s)))) ≤
      2 * Real.pi * Real.exp (-t₀) * R := by
    rw [dist_ofRaw]; exact matchCost_pause_le hRc t₀
  have h2 : dist (Curve.ofRaw (F.comp (d.rep.comp (pauseMap t)))) (Curve.ofRaw (F.comp d.rep)) ≤
      2 * Real.pi * Real.exp (-t₀) * R := by
    rw [dist_comm, dist_ofRaw]; exact matchCost_pause_le hRd t₀
  calc dist (Curve.ofRaw (F.comp c.rep)) (Curve.ofRaw (F.comp d.rep))
      ≤ dist (Curve.ofRaw (F.comp c.rep)) (Curve.ofRaw (F.comp (c.rep.comp (pauseMap s)))) +
        dist (Curve.ofRaw (F.comp (c.rep.comp (pauseMap s))))
          (Curve.ofRaw (F.comp (d.rep.comp (pauseMap t)))) +
        dist (Curve.ofRaw (F.comp (d.rep.comp (pauseMap t)))) (Curve.ofRaw (F.comp d.rep)) :=
        dist_triangle4 _ _ _ _
    _ ≤ 4 * Real.pi * Real.exp (-t₀) * R := by linarith

/-! ### Rays -/

theorem path_congr {e e' : PlaneRay} (h : e.η = e'.η) : e.path = e'.path := by
  unfold PlaneRay.path
  rw [h]

theorem dRay_iter_η (e : PlaneRay) (j : ℕ) :
    (dRay^[j] e).η = (e.viewedAt (j * Real.log 2)).η := by
  induction j with
  | zero =>
    funext s
    show e.η s = ((Real.exp (-((0 : ℕ) * Real.log 2)) : ℝ) : ℂ) * e.η (s + (0 : ℕ) * Real.log 2)
    simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    funext s
    show ((Real.exp (-Real.log 2) : ℝ) : ℂ) * (dRay^[j] e).η (s + Real.log 2) =
      ((Real.exp (-(((j+1 : ℕ) : ℝ) * Real.log 2)) : ℝ) : ℂ) *
        e.η (s + ((j+1 : ℕ) : ℝ) * Real.log 2)
    rw [ih]
    show ((Real.exp (-Real.log 2) : ℝ) : ℂ) * (((Real.exp (-((j : ℝ) * Real.log 2)) : ℝ) : ℂ) *
        e.η (s + Real.log 2 + j * Real.log 2)) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have e1 : -Real.log 2 + -((j : ℝ) * Real.log 2) = -(((j+1 : ℕ) : ℝ) * Real.log 2) := by
      push_cast; ring
    have e2 : s + Real.log 2 + (j : ℝ) * Real.log 2 = s + ((j+1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; ring
    rw [e1, e2]

theorem dRay_iter_path {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (j : ℕ) :
    (dRay^[j] e).path = e.path.map (dilation (Real.exp (-(j * Real.log 2)))) := by
  rw [path_congr (dRay_iter_η e j), N24_5Scale.viewedAt_path hg ht]

/-- The representative of the path of a transient ray is in `ℂ` before time `1`. -/
theorem rep_path_ne_pole {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) :
    ∀ u : I, (u : ℝ) < 1 → e.path.rep u ≠ pole := by
  refine rep_ne_pole (N24_5Ray.path_eq_ofRaw hg ht).symm (fun u hu => ?_) ?_
  · by_contra h1
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)
    revert hu
    show N24_5Ray.pathFun e u ≠ pole
    unfold N24_5Ray.pathFun
    split_ifs
    · exact OnePoint.coe_ne_infty _
    · exact OnePoint.coe_ne_infty _
  · show N24_5Ray.pathFun e 1 = pole
    unfold N24_5Ray.pathFun
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]

/-- **`ShrinkProp` holds.** -/
theorem shrinkProp : ShrinkProp := by
  intro e e' hg hg' ht ht' ⟨s, hs, t, htt, htail⟩
  set s' : I := ⟨s, hs.1.le, hs.2.le⟩
  set t' : I := ⟨t, htt.1.le, htt.2.le⟩
  obtain ⟨R₁, hR₁, hc⟩ := exists_bound (a := e.path.rep) (s := s')
    fun u hu => rep_path_ne_pole hg ht u (lt_of_le_of_lt hu hs.2)
  obtain ⟨R₂, hR₂, hd⟩ := exists_bound (a := e'.path.rep) (s := t')
    fun u hu => rep_path_ne_pole hg' ht' u (lt_of_le_of_lt hu htt.2)
  set R := max R₁ R₂
  have hc' : ∀ u : I, u ≤ s' → ∃ z : ℂ, e.path.rep u = pt z ∧ ‖z‖ ≤ R := fun u hu => by
    obtain ⟨z, hz, hzR⟩ := hc u hu; exact ⟨z, hz, hzR.trans (le_max_left _ _)⟩
  have hd' : ∀ u : I, u ≤ t' → ∃ z : ℂ, e'.path.rep u = pt z ∧ ‖z‖ ≤ R := fun u hu => by
    obtain ⟨z, hz, hzR⟩ := hd u hu; exact ⟨z, hz, hzR.trans (le_max_right _ _)⟩
  have hb : ∀ j : ℕ, Curve.fd (dRay^[j] e).path (dRay^[j] e').path ≤
      4 * Real.pi * Real.exp (-(j * Real.log 2)) * R := fun j => by
    rw [dRay_iter_path hg ht, dRay_iter_path hg' ht']
    exact fd_map_le hs.2 htt.2 htail hc' hd' _
  have hlim : Tendsto (fun j : ℕ => 4 * Real.pi * Real.exp (-(j * Real.log 2)) * R) atTop
      (𝓝 (4 * Real.pi * 0 * R)) := by
    refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
    have h2 : Tendsto (fun j : ℕ => (j : ℝ) * Real.log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  rw [mul_zero, zero_mul] at hlim
  refine squeeze_zero (fun j => ?_) hb hlim
  rw [← dist_eq_fd]; exact dist_nonneg

end IGBlueprint.Lib.N24_5
