import IGBlueprint.Lib.PrintedP4OSFamily
import IGBlueprint.Lib.PrintedP4OSPaths
import IGBlueprint.Lib.N28_2Fin
import IGBlueprint.Lib.N43_1Fin

/-!
# The interior rays of one field over their whole lives

The set of live times of a ray, run on a clock over the whole real line, gives a path which obeys the pair rule with
every other ray of the field. The ray does not meet itself where a logarithm about a point away from it is
continuous, and a loop near its start separates the start from the rest of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real unitInterval

namespace IGBlueprint.PrintedIV.OneSidedLife

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N30_1Fin
open IGBlueprint.PrintedIV.OneSidedPaths IGBlueprint.PrintedIV.OneSidedRays
open IGBlueprint.Lib.N28_2Fin (LocArc)

/-! ### Clocks -/

lemma exists_clock {A : Set ℝ} (hA : IsOpen A) (hne : A.Nonempty) (hlow : IsLowerSet A) :
    ∃ a a' : ℝ → ℝ, Clock a a' A := by
  by_cases hb : BddAbove A
  · set T := sSup A with hT
    have hAT : A = Iio T := by
      ext s
      constructor
      · intro hs
        obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (hA.mem_nhds hs) ⟨s + 1, by linarith⟩
        have hm : (s + u) / 2 ∈ A := hsub ⟨by linarith, by linarith⟩
        have := le_csSup hb hm
        exact mem_Iio.2 (by linarith)
      · intro hs
        obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hne hs
        exact hlow hsu.le hu
    refine ⟨fun r => T - Real.exp (-r), fun s => -Real.log (T - s), ?_, ?_, ?_, hA, ?_, ?_⟩
    · exact continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    · intro r s h
      have := Real.exp_lt_exp.2 (neg_lt_neg h)
      dsimp only
      linarith
    · rw [hAT]
      ext s
      constructor
      · rintro ⟨r, rfl⟩
        exact mem_Iio.2 (by have := Real.exp_pos (-r); dsimp only; linarith)
      · intro hs
        have h0 : 0 < T - s := sub_pos.2 hs
        refine ⟨-Real.log (T - s), ?_⟩
        simp only [neg_neg, Real.exp_log h0]
        ring
    · intro r
      simp
    · refine ((continuousOn_const.sub continuousOn_id).log fun s hs => ?_).neg
      rw [hAT] at hs
      exact (sub_pos.2 (show s < T from hs)).ne'
  · have hAu : A = univ := eq_univ_of_forall fun s => by
      obtain ⟨u, hu, hsu⟩ := not_bddAbove_iff.1 hb s
      exact hlow hsu.le hu
    exact ⟨id, id, continuous_id, strictMono_id, by rw [hAu, range_id], hA, fun _ => rfl,
      continuousOn_id⟩

lemma clock_atBot {a a' : ℝ → ℝ} {A : Set ℝ} (h : Clock a a' A) (hlow : IsLowerSet A) :
    Tendsto a atBot atBot := by
  refine tendsto_atBot.2 fun M => ?_
  have h1 : min M (a 0) ∈ A := hlow (min_le_right _ _) (h.mem 0)
  filter_upwards [Iic_mem_atBot (a' (min M (a 0)))] with r hr
  calc a r ≤ a (a' (min M (a 0))) := h.mono.monotone hr
    _ = min M (a 0) := h.right h1
    _ ≤ M := min_le_left _ _

lemma clock_late {a a' : ℝ → ℝ} {A : Set ℝ} (h : Clock a a' A) : Tendsto a atTop (late A) := by
  refine tendsto_iInf.2 fun s => tendsto_iInf.2 fun hs => tendsto_principal.2 ?_
  filter_upwards [Ioi_mem_atTop (a' s)] with r hr
  refine ⟨h.mem r, ?_⟩
  rw [mem_Ioi, ← h.right hs]
  exact h.mono hr

/-! ### The position of a ray in the plane -/

def rpos (γ : Ray) (z : ℂ) (t : ℝ) : ℂ := Lib.N25_6Fin.posAt (around hWin z) γ t + z

def life (γ : Ray) (z : ℂ) : Set ℝ := Lib.N25_6Fin.Alive (around hWin z) γ

/-- What is used of one ray: it is read by walks, and up to each live time it is a nice whole-plane ray whose
logarithm about the start is simple. -/
structure Good (γ : Ray) (z : ℂ) : Prop where
  walks : Lib.N25_6Fin.Walks (around hWin z) γ
  read : ∀ S ∈ life γ z, ∃ e : PlaneRay, Nice e ∧ SimpleLift e ∧ ∀ t ≤ S, pos e z t = rpos γ z t

variable {γ : Ray} {z : ℂ}

lemma Good.isOpen (h : Good γ z) : IsOpen (life γ z) := Lib.N28_2Fin.isOpen_alive h.walks

lemma life_lower : IsLowerSet (life γ z) := fun _ _ hle hs => Lib.N28_2Fin.low_alive hs hle

lemma life_nonempty : (life γ z).Nonempty := ⟨_, Lib.N25_6Fin.endTime_alive 0⟩

lemma Good.later (h : Good γ z) {s : ℝ} (hs : s ∈ life γ z) : ∃ S ∈ life γ z, s < S := by
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (h.isOpen.mem_nhds hs) ⟨s + 1, by linarith⟩
  exact ⟨(s + u) / 2, hsub ⟨by linarith, by linarith⟩, by linarith⟩

lemma Good.near (h : Good γ z) {s : ℝ} (hs : s ∈ life γ z) :
    ∃ e : PlaneRay, Nice e ∧ ∃ S ∈ life γ z, s < S ∧ rpos γ z =ᶠ[𝓝 s] pos e z := by
  obtain ⟨S, hS, hsS⟩ := h.later hs
  obtain ⟨e, he, -, heq⟩ := h.read S hS
  refine ⟨e, he, S, hS, hsS, ?_⟩
  exact Filter.eventually_of_mem (Iio_mem_nhds hsS) fun r hr => (heq r (le_of_lt hr)).symm

lemma Good.continuousOn (h : Good γ z) : ContinuousOn (rpos γ z) (life γ z) := fun s hs => by
  obtain ⟨e, he, -, -, -, heq⟩ := h.near hs
  exact (((he.ridge z).cont.continuousAt).congr heq.symm).continuousWithinAt

lemma Good.ne (h : Good γ z) {s : ℝ} (hs : s ∈ life γ z) : rpos γ z s ≠ z := by
  obtain ⟨e, -, ⟨l, -, -, hl⟩, heq⟩ := h.read s hs
  rw [← heq s le_rfl, pos, ← hl]
  intro h0
  exact Complex.exp_ne_zero _ (add_eq_right.1 h0)

lemma Good.mem_H (h : Good γ z) {s : ℝ} (hs : s ∈ life γ z) : rpos γ z s ∈ H := by
  exact Lib.N25_6Fin.mem_around_hWin.1 (h.walks.pos_mem hs)

lemma Good.atBot (h : Good γ z) : Tendsto (rpos γ z) atBot (𝓝 z) := by
  obtain ⟨S, hS⟩ := life_nonempty (γ := γ) (z := z)
  obtain ⟨e, he, -, heq⟩ := h.read S hS
  exact (he.ridge z).bot.congr' (Filter.eventually_of_mem (Iic_mem_atBot S) fun r hr => heq r hr)

lemma Good.locArc (h : Good γ z) {a a' : ℝ → ℝ} {A : Set ℝ} (ha : Clock a a' A) (hsub : A ⊆ life γ z)
    (r : ℝ) : LocArc (rpos γ z ∘ a) r := by
  obtain ⟨e, he, -, -, -, heq⟩ := h.near (hsub (ha.mem r))
  obtain ⟨d, hd, hc, hi⟩ := (he.ridge z).arc (a r)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 heq
  have h1 : ∀ᶠ u in 𝓝 r, dist (a u) (a r) < min d ε :=
    (ha.cont.tendsto r).eventually (ball_mem_nhds _ (lt_min hd hε))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : ∀ u ∈ Icc (r - η / 2) (r + η / 2), a u ∈ Icc (a r - d) (a r + d) ∧
      rpos γ z (a u) = pos e z (a u) := fun u hu => by
    have h3 : dist (a u) (a r) < min d ε := hη' (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have h4 := abs_lt.1 ((Real.dist_eq _ _) ▸ h3.trans_le (min_le_left d ε))
    exact ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, hε' (h3.trans_le (min_le_right _ _))⟩
  refine ⟨η / 2, by linarith, ?_, fun p hp q hq hpq => ?_⟩
  · exact (hc.comp ha.cont.continuousOn fun u hu => (h2 u hu).1).congr fun u hu => (h2 u hu).2
  · refine ha.mono.injective (hi (h2 p hp).1 (h2 q hq).1 ?_)
    rw [← (h2 p hp).2, ← (h2 q hq).2]
    exact hpq

/-! ### All the rays of one field -/

theorem ae_life {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField) (hlaw : HasLawOn P h b.law)
    (z : Fin q → ℂ) (θ : Fin q → ℝ) (γ : Fin q → Ω → Ray)
    (hγ : ∀ j, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z j) (θ j) h (γ j)) :
    ∀ᵐ x ∂P, (∀ i, Good (γ i x) (z i)) ∧
      ∀ i j (a a' c c' : ℝ → ℝ) (A C : Set ℝ), Clock a a' A → Clock c c' C → A ⊆ life (γ i x) (z i) →
        C ⊆ life (γ j x) (z j) → PairRule (rpos (γ i x) (z i) ∘ a) (rpos (γ j x) (z j) ∘ c) := by
  have hfine : ∀ᵐ x ∂P, ∀ i, Lib.N28_2Fin.Fine (around hWin (z i)) (γ i x) := ae_all_iff.2 fun i =>
    Lib.N28_2Fin.ae_fine Lib.N22_1Fin.n22_1_of Lib.N23_1Fin.n23_1 (Lib.N26_1Fin.flow_good k hk) hk.2
      (Lib.N43_1Fin.half_fits hb) (hγ i)
  filter_upwards [ae_rays k hk b hb h hlaw z θ γ hγ, hfine] with x hx hf
  set s0 : Fin q → ℝ := fun m => Ray.endTime (around hWin (z m)) (γ m x) 0 with hs0
  have h0 : ∀ m, s0 m ∈ life (γ m x) (z m) := fun m => Lib.N25_6Fin.endTime_alive 0
  have hgood : ∀ i, Good (γ i x) (z i) := fun i => by
    refine ⟨(hf i).walks, fun S hS => ?_⟩
    have hT : ∀ m, Function.update s0 i S m ∈ life (γ m x) (z m) := fun m => by
      by_cases hm : m = i
      · subst hm
        rwa [Function.update_self]
      · rw [Function.update_of_ne hm]
        exact h0 m
    obtain ⟨e, h1, -, h3, h4, -⟩ := hx (Function.update s0 i S) hT
    refine ⟨e i, h1 i, h4 i, fun t ht => ?_⟩
    have := h3 i t (by rwa [Function.update_self])
    rw [pos, this]
    rfl
  refine ⟨hgood, fun i j a a' c c' A C ha hc hA hC => ?_⟩
  refine pairRule_life ha hc fun S hS T hT => ?_
  set T' : Fin q → ℝ := fun m => max (if m = i then S else s0 m) (if m = j then T else s0 m) with hT'
  have h1 : ∀ m, (if m = i then S else s0 m) ∈ life (γ m x) (z m) := fun m => by
    split_ifs with hm
    · subst hm
      exact hA hS
    · exact h0 m
  have h2 : ∀ m, (if m = j then T else s0 m) ∈ life (γ m x) (z m) := fun m => by
    split_ifs with hm
    · subst hm
      exact hC hT
    · exact h0 m
  have hT'l : ∀ m, T' m ∈ life (γ m x) (z m) := fun m => by
    show max _ _ ∈ _
    rcases max_choice (if m = i then S else s0 m) (if m = j then T else s0 m) with hm | hm
    · rw [hm]
      exact h1 m
    · rw [hm]
      exact h2 m
  obtain ⟨e, he, hp, h3, -, h5⟩ := hx T' hT'l
  refine ⟨pos (e i) (z i), pos (e j) (z j), hp i j,
    badPts_subsingleton (fun t => ((he j).ridge (z j)).arc t) (h5 i j), fun r hr => ?_, fun r hr => ?_⟩
  · have hr' : r ≤ T' i := le_trans (mem_Iic.1 hr) (le_trans (by rw [if_pos rfl]) (le_max_left _ _))
    rw [pos, h3 i r hr']
    rfl
  · have hr' : r ≤ T' j := le_trans (mem_Iic.1 hr) (le_trans (by rw [if_pos rfl]) (le_max_right _ _))
    rw [pos, h3 j r hr']
    rfl

/-! ### Where the ray does not meet itself -/

/-- A continuous function whose exponential is `1` is constant on an interval. -/
lemma lift_const {d : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn d (uIcc a b))
    (h : ∀ u ∈ uIcc a b, Complex.exp (d u) = 1) : d a = d b := by
  have hn : ∀ u ∈ uIcc a b, ∃ n : ℤ, d u = n * (2 * π * Complex.I) := fun u hu =>
    Complex.exp_eq_one_iff.1 (h u hu)
  obtain ⟨m, hm⟩ := hn a left_mem_uIcc
  obtain ⟨n, hn'⟩ := hn b right_mem_uIcc
  have him : ∀ k : ℤ, ((k : ℂ) * (2 * π * Complex.I)).im = k * (2 * π) := fun k => by
    simp [Complex.mul_im]
  by_contra hne
  have hmn : m ≠ n := fun e => hne (by rw [hm, hn', e])
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((j : ℝ) + 1 / 2) * (2 * π) ∈ uIcc (d a).im (d b).im := by
    rw [hm, hn', him, him]
    have key : ∀ m n : ℤ, m < n → ∃ j : ℤ, ((j : ℝ) + 1 / 2) * (2 * π) ∈
        Icc ((m : ℝ) * (2 * π)) (n * (2 * π)) := fun m n hmn => by
      have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      exact ⟨m, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · obtain ⟨j, hj⟩ := key m n hlt
      exact ⟨j, Icc_subset_uIcc hj⟩
    · obtain ⟨j, hj⟩ := key n m hlt
      exact ⟨j, Icc_subset_uIcc' hj⟩
  obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc (Complex.continuous_im.comp_continuousOn hc) hj
  obtain ⟨k, hk⟩ := hn u hu
  change (d u).im = _ at hu'
  rw [hk, him] at hu'
  have h2 : (k : ℝ) = j + 1 / 2 := mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) hu'
  have h3 : (2 * k : ℤ) = 2 * j + 1 := by
    have : (2 * k : ℝ) = 2 * j + 1 := by rw [h2]; ring
    exact_mod_cast this
  omega

/-- The ray is simple as long as it stays where a logarithm about its start is continuous. -/
lemma Good.injOn (h : Good γ z) {R : Set ℂ} {L : ℂ → ℂ} (hL : ContinuousOn L R)
    (hexp : ∀ w ∈ R, Complex.exp (L w) = w - z) {s1 : ℝ} (hR : ∀ t ∈ life γ z, s1 ≤ t → rpos γ z t ∈ R) :
    InjOn (rpos γ z) (life γ z ∩ Ici s1) := by
  intro s hs t ht hst
  have hS : max s t ∈ life γ z := by
    rcases max_choice s t with e | e <;> rw [e]
    exacts [hs.1, ht.1]
  obtain ⟨e, he, ⟨l, hlc, hli, hl⟩, heq⟩ := h.read _ hS
  have hsub : ∀ u ∈ uIcc s t, u ≤ max s t ∧ u ∈ life γ z ∧ s1 ≤ u := fun u hu =>
    ⟨hu.2, life_lower hu.2 hS, le_trans (le_min hs.2 ht.2) hu.1⟩
  have hc : ContinuousOn (fun u => l u - L (rpos γ z u)) (uIcc s t) :=
    hlc.continuousOn.sub (hL.comp (h.continuousOn.mono fun u hu => (hsub u hu).2.1)
      fun u hu => hR u (hsub u hu).2.1 (hsub u hu).2.2)
  have h1 : ∀ u ∈ uIcc s t, Complex.exp (l u - L (rpos γ z u)) = 1 := fun u hu => by
    obtain ⟨h2, h3, h4⟩ := hsub u hu
    have h5 : Complex.exp (l u) = rpos γ z u - z := by
      rw [hl, ← heq u h2, pos, add_sub_cancel_right]
    rw [Complex.exp_sub, hexp _ (hR u h3 h4), h5, div_self (sub_ne_zero.2 (h.ne h3))]
  have h6 := lift_const hc h1
  rw [hst] at h6
  exact hli (sub_left_injective h6)

/-- A logarithm of `w - z` near a point `p` other than `z`. -/
lemma log_near {z p : ℂ} (hp : p ≠ z) : ∃ L : ℂ → ℂ, ContinuousOn L (ball p ‖p - z‖) ∧
    ∀ w ∈ ball p ‖p - z‖, Complex.exp (L w) = w - z := by
  have h0 : p - z ≠ 0 := sub_ne_zero.2 hp
  have key : ∀ w ∈ ball p ‖p - z‖, (w - z) / (p - z) ∈ Complex.slitPlane := fun w hw => by
    have h1 : ‖(w - z) / (p - z) - 1‖ < 1 := by
      rw [div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.2 h0), sub_sub_sub_cancel_right]
      rwa [mem_ball, dist_eq_norm] at hw
    have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
    rw [Complex.sub_re, Complex.one_re] at h2
    exact Or.inl (by linarith)
  refine ⟨fun w => Complex.log (p - z) + Complex.log ((w - z) / (p - z)), ?_, fun w hw => ?_⟩
  · exact continuousOn_const.add
      (((continuousOn_id.sub continuousOn_const).div_const _).clog key)
  · rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_log (Complex.slitPlane_ne_zero (key w hw)),
      mul_div_cancel₀ _ h0]

/-- A logarithm of `w - z` far out in the half plane. -/
lemma log_far (z : ℂ) : ∃ L : ℂ → ℂ, ContinuousOn L {w | 0 < w.im ∧ 2 * ‖z‖ < ‖w‖} ∧
    ∀ w ∈ {w : ℂ | 0 < w.im ∧ 2 * ‖z‖ < ‖w‖}, Complex.exp (L w) = w - z := by
  have hw0 : ∀ w ∈ {w : ℂ | 0 < w.im ∧ 2 * ‖z‖ < ‖w‖}, w ≠ 0 := fun w hw h => by
    have := hw.1
    rw [h] at this
    simp at this
  have key : ∀ w ∈ {w : ℂ | 0 < w.im ∧ 2 * ‖z‖ < ‖w‖}, 1 - z / w ∈ Complex.slitPlane := fun w hw => by
    have h1 : ‖z / w‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hw0 w hw))]
      linarith [hw.2, norm_nonneg z]
    have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).2
    exact Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)
  refine ⟨fun w => Complex.log w + Complex.log (1 - z / w), ?_, fun w hw => ?_⟩
  · exact (continuousOn_id.clog fun w hw => Or.inr hw.1.ne').add
      ((continuousOn_const.sub (continuousOn_const.div continuousOn_id hw0)).clog key)
  · rw [Complex.exp_add, Complex.exp_log (hw0 w hw), Complex.exp_log (Complex.slitPlane_ne_zero (key w hw))]
    field_simp [hw0 w hw]

/-! ### A loop near the start -/

/-- A loop of the ray near its start separates the start from every far point. -/
lemma Good.separates (h : Good γ z) {z0 : ℂ} {s t : ℝ} (hst : s < t) (ht : t ∈ life γ z)
    (hloop : rpos γ z s = rpos γ z t) (hsmall : ∀ u ∈ Icc s t, rpos γ z u ∈ ball z (‖z - z0‖ / 2))
    (hz0 : z0 ∉ rpos γ z '' Icc s t) : z0 ∉ connectedComponentIn (rpos γ z '' Icc s t)ᶜ z := by
  set K := rpos γ z '' Icc s t with hK
  have hIl : Icc s t ⊆ life γ z := fun u hu => life_lower hu.2 ht
  have hcont : ContinuousOn (rpos γ z) (Icc s t) := h.continuousOn.mono hIl
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hcont).isClosed
  have hzK : z ∈ Kᶜ := by
    rintro ⟨u, hu, hu'⟩
    exact h.ne (hIl hu) hu'
  intro hmem
  have hpc : IsPathConnected (connectedComponentIn Kᶜ z) :=
    (hKc.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hzK)
  obtain ⟨p, hp⟩ := hpc.joinedIn z (mem_connectedComponentIn hzK) z0 hmem
  have hpK : ∀ τ, p τ ∉ K := fun τ => connectedComponentIn_subset _ _ (hp τ)
  have hz0z : z0 ≠ z := fun e => by
    have h1 := hsmall s (left_mem_Icc.2 hst.le)
    rw [e, sub_self, norm_zero, zero_div, ball_zero] at h1
    exact h1
  set cl : ℝ → ℝ := fun u => max s (min u t) with hcl
  have hclm : ∀ u, cl u ∈ Icc s t := fun u =>
    ⟨le_max_left _ _, max_le hst.le (min_le_right _ _)⟩
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hcls : cl s = s := by
    show max s (min s t) = s
    rw [min_eq_left hst.le, max_self]
  have hclt : cl t = t := by
    show max s (min t t) = t
    rw [min_self, max_eq_right hst.le]
  have hF : Continuous fun w : ℝ × ℝ => rpos γ z (cl w.2) - p.extend w.1 :=
    (hcont.comp_continuous (hclc.comp continuous_snd) fun w => hclm w.2).sub
      (p.continuous_extend.comp continuous_fst)
  have hpe : ∀ τ : ℝ, p.extend τ ∉ K := fun τ => hpK (projIcc 0 1 zero_le_one τ)
  have hF0 : ∀ w : ℝ × ℝ, rpos γ z (cl w.2) - p.extend w.1 ≠ 0 := fun w h0 =>
    hpe w.1 ⟨cl w.2, hclm w.2, sub_eq_zero.1 h0⟩
  let F : C(ℝ × ℝ, {w : ℂ // w ≠ 0}) := ⟨fun w => ⟨_, hF0 w⟩, hF.subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (F (0, 0)).1), Complex.exp_ne_zero _⟩ : {w : ℂ // w ≠ 0}) = F (0, 0) :=
    Subtype.ext (Complex.exp_log (F (0, 0)).2)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0) (Complex.log (F (0, 0)).1) h₀
  have hGe : ∀ τ u, Complex.exp (G (τ, u)) = rpos γ z (cl u) - p.extend τ := fun τ u =>
    congrArg Subtype.val (congrFun hG (τ, u))
  have hGc : ∀ u : ℝ, Continuous fun τ => G (τ, u) := fun u =>
    G.continuous.comp (continuous_id.prodMk continuous_const)
  have hGc' : ∀ τ : ℝ, Continuous fun u => G (τ, u) := fun τ =>
    G.continuous.comp (continuous_const.prodMk continuous_id)
  have hk : G (0, t) - G (0, s) = G (1, t) - G (1, s) := by
    have h1 : (G (0, t) - G (0, s)) - (G (1, t) - G (1, s)) = 0 - 0 := by
      have h2 : ∀ τ, Complex.exp (G (τ, t) - G (τ, s)) = 1 := fun τ => by
        rw [Complex.exp_sub, hGe, hGe, hcls, hclt, hloop, div_self]
        have := hF0 (τ, t)
        rwa [hclt] at this
      have h3 := lift_const (d := fun τ => G (τ, t) - G (τ, s)) (a := 0) (b := 1)
        ((hGc t).sub (hGc s)).continuousOn fun τ _ => h2 τ
      rw [h3]
      ring
    rwa [sub_zero, sub_eq_zero] at h1
  obtain ⟨e, -, ⟨l, hlc, hli, hl⟩, heq⟩ := h.read t ht
  have hle : ∀ u ∈ Icc s t, Complex.exp (l u) = rpos γ z u - z := fun u hu => by
    rw [hl, ← heq u hu.2, pos, add_sub_cancel_right]
  have hu : uIcc s t = Icc s t := uIcc_of_le hst.le
  have h0 : G (0, t) - G (0, s) = l t - l s := by
    have h1 := lift_const (d := fun u => G (0, u) - l u) (a := s) (b := t)
      ((hGc' 0).sub hlc).continuousOn fun u huu => by
        rw [hu] at huu
        have h2 : p.extend 0 = z := p.extend_zero
        have h3 : cl u = u := by
          show max s (min u t) = u
          rw [min_eq_left huu.2, max_eq_right huu.1]
        rw [Complex.exp_sub, hGe, h2, h3, hle u huu, div_self (sub_ne_zero.2 (h.ne (hIl huu)))]
    linear_combination -h1
  obtain ⟨L, hLc, hLe⟩ := log_near (z := z0) (p := z) hz0z.symm
  have hball : ∀ u ∈ Icc s t, rpos γ z u ∈ ball z ‖z - z0‖ := fun u hu' =>
    ball_subset_ball (by linarith [norm_nonneg (z - z0)]) (hsmall u hu')
  have h1 : G (1, t) - G (1, s) = 0 := by
    have h2 := lift_const (d := fun u => G (1, u) - L (rpos γ z (cl u))) (a := s) (b := t)
      ((hGc' 1).sub (hLc.comp_continuous (hcont.comp_continuous hclc hclm)
        fun u => hball _ (hclm u))).continuousOn fun u huu => by
        have h3 : p.extend 1 = z0 := p.extend_one
        have h4 : rpos γ z (cl u) - z0 ≠ 0 := by
          have := hF0 (1, u)
          rwa [h3] at this
        rw [Complex.exp_sub, hGe, h3, hLe _ (hball _ (hclm u)), div_self h4]
    rw [hcls, hclt, hloop] at h2
    linear_combination -h2
  rw [h0, h1, sub_eq_zero] at hk
  exact hst.ne' (hli hk)

end IGBlueprint.PrintedIV.OneSidedLife
