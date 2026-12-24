import IGBlueprint.Lib.N78_BonRay
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N11_1FinFinA

/-!
# 78.1, `boundary_steps`, `TimesOnce`: the curve of an auxiliary

For a ray of `Fine` which lands at a real point other than 0 the image of its limit path under an injective chart has in each interval of time a point
which it visits once.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Bon
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.E3.RayW IGBlueprint.Lib.N78_1

local notation "I" => unitInterval
local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-- In each interval of time there is a point outside `N` which `F` visits once. -/
def DnF (N : Set Sph) (F : ℝ → Sph) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, (∀ s ∈ I, F s = F t → s = t) ∧ F t ∉ N

theorem fine_time {γ : Ray} (h : γ ∈ Fine) (i : ℕ) : sS γ i = exitT γ i := (exitT_eq h.1 i).symm

theorem fine_strict {γ : Ray} (h : γ ∈ Fine) (i : ℕ) : sS γ i < sS γ (i+1) := by
  rw [fine_time h, fine_time h]; exact h.2.1 i

theorem fine_cont {γ : Ray} (h : γ ∈ Fine) (i : ℕ) : Continuous (γ i).η := (h.1 i).1.1.2

/-- A closed condition at the rational times up to `T` holds at all of them. -/
theorem all_times {C : Set ℝ} (hC : IsClosed C) {T : ℝ} (h : ∀ r : ℚ, (r : ℝ) ≤ T → (r : ℝ) ∈ C) {t : ℝ} (ht : t ≤ T) : t ∈ C := by
  have h1 : Iio T ⊆ closure (Iio T ∩ range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
  have h2 : closure (Iio T ∩ range ((↑) : ℚ → ℝ)) ⊆ C := by
    refine closure_minimal ?_ hC
    rintro _ ⟨hr, r, rfl⟩
    exact h r (le_of_lt hr)
  have h3 : t ∈ closure (Iio T) := by rw [closure_Iio]; exact ht
  exact h2 (closure_minimal h1 isClosed_closure h3)

theorem fine_step {γ : Ray} (h : γ ∈ Fine) (i : ℕ) {t : ℝ} (ht : t ≤ sS γ i) : (γ (i+1)).η t = (γ i).η t := by
  rw [fine_time h] at ht
  exact (all_times (C := {t | (γ i).η t = (γ (i+1)).η t}) (isClosed_eq (fine_cont h i) (fine_cont h (i+1))) (h.2.2.1 i) ht).symm

theorem fine_path {γ : Ray} (h : γ ∈ Fine) {n : ℕ} {t : ℝ} (ht : t ≤ sS γ n) : path γ t = (γ n).η t + Complex.I := by
  have hmono : Monotone (sS γ) := monotone_nat_of_le_succ fun n => (fine_strict h n).le
  have hne : {m | t ≤ Ray.endTime Vw γ m}.Nonempty := ⟨n, ht⟩
  have hm := Nat.sInf_mem hne
  have hle : sInf {m | t ≤ Ray.endTime Vw γ m} ≤ n := Nat.sInf_le ht
  rw [path, N27_1.atPoint_eq_eta, N27_1.eta_agree_of_step (T := sS γ) hmono (fun n r hr => fine_step h n hr) hle hm]

theorem fine_H {γ : Ray} (h : γ ∈ Fine) {t : ℝ} (ht : ∃ n, t ≤ sS γ n) : 0 < (path γ t).im := by
  obtain ⟨n, hn⟩ := ht
  rw [fine_path h hn, Complex.add_im, Complex.I_im]
  rw [fine_time h] at hn
  obtain ⟨m, hm⟩ := h.2.2.2.1 n
  have h1 := all_times (C := {t | 1 / ((m : ℝ) + 1) ≤ ((γ n).η t).im + 1})
    (isClosed_le continuous_const ((Complex.continuous_im.comp (fine_cont h n)).add continuous_const)) hm hn
  exact lt_of_lt_of_le (by positivity) h1

/-- At a rational time the point is visited once. -/
theorem fine_once {γ : Ray} (h : γ ∈ Fine) {q : ℚ} (hq : ∃ n, (q : ℝ) ≤ sS γ n) :
    path γ q ≠ Complex.I ∧ ∀ t, (∃ n, t ≤ sS γ n) → path γ t = path γ q → t = q := by
  have hmono : Monotone (sS γ) := monotone_nat_of_le_succ fun n => (fine_strict h n).le
  have key : ∀ n, (q : ℝ) ≤ sS γ n → ∀ k : ℕ, ∃ m : ℕ, ∀ t ≤ sS γ n, 1 / ((k : ℝ) + 1) < |t - q| →
      1 / ((m : ℝ) + 1) ≤ ‖(γ n).η t - (γ n).η q‖ := by
    intro n hn k
    rw [fine_time h] at hn ⊢
    obtain ⟨m, hm⟩ := h.2.2.2.2 n q hn k
    refine ⟨m, fun t ht htk => ?_⟩
    have h1 := all_times (C := {t : ℝ | |t - q| ≤ 1 / ((k : ℝ) + 1)} ∪ {t | 1 / ((m : ℝ) + 1) ≤ ‖(γ n).η t - (γ n).η q‖})
      ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).union
        (isClosed_le continuous_const ((fine_cont h n).sub continuous_const).norm)) (fun r hr => by
          rcases le_total |(r : ℝ) - q| (1 / ((k : ℝ) + 1)) with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (hm r hr h1)) ht
    exact h1.resolve_left (not_le.2 htk)
  obtain ⟨n, hn⟩ := hq
  refine ⟨fun he => ?_, fun t ht he => ?_⟩
  · rw [fine_path h hn] at he
    have h0 : (γ n).η q = 0 := by simpa using he
    obtain ⟨m, hm⟩ := key n hn 0
    have h1 : Tendsto (fun t => ‖(γ n).η t - (γ n).η q‖) atBot (𝓝 0) := by
      have := (N22_1.prefixRegular_tendsto (h.1 n)).norm
      simpa [h0] using this
    have h2 : ∀ᶠ t in atBot, ‖(γ n).η t - (γ n).η q‖ < 1 / ((m : ℝ) + 1) := h1.eventually (gt_mem_nhds (by positivity))
    obtain ⟨t, ht1, ht2, ht3⟩ := (h2.and ((eventually_le_atBot (sS γ n)).and (eventually_le_atBot ((q : ℝ) - 2)))).exists
    refine absurd (hm t ht2 ?_) (not_le.2 ht1)
    rw [abs_of_nonpos (by linarith)]
    norm_num; linarith
  · obtain ⟨k, hk⟩ := ht
    set N := max n k
    have hn' : (q : ℝ) ≤ sS γ N := hn.trans (hmono (le_max_left _ _))
    have ht' : t ≤ sS γ N := hk.trans (hmono (le_max_right _ _))
    rw [fine_path h hn', fine_path h ht'] at he
    by_contra hne
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨m, hm⟩ := key N hn' j
    have h1 := hm t ht' hj
    rw [add_right_cancel he, sub_self, norm_zero] at h1
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

theorem fine_bot {γ : Ray} (h : γ ∈ Fine) : Tendsto (path γ) atBot (𝓝 Complex.I) := by
  have h1 : Tendsto (fun t => (γ 0).η t + Complex.I) atBot (𝓝 Complex.I) := by
    simpa using (N22_1.prefixRegular_tendsto (h.1 0)).add_const Complex.I
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (sS γ 0)] with t ht
  exact (fine_path h ht).symm

/-- **The limit path**, read on the clock of its life. -/
theorem fine_limit {γ : Ray} (h : γ ∈ Fine) {u : ℂ} (hu : u.im = 1) {y : ℝ} (hl : Ray.lands hWin u γ (realPt y)) :
    ContinuousOn (N78_1.whole u y (fun t => path γ t + (u - Complex.I)) (clockOf (sS γ))) I ∧
      Ray.limitPath hWin u γ = Curve.ofFun (N78_1.whole u y (fun t => path γ t + (u - Complex.I)) (clockOf (sS γ))) := by
  set A : ℝ → ℂ := fun t => path γ t + (u - Complex.I) with hA
  have hAn : ∀ n, ∀ t ≤ sS γ n, A t = (γ n).η t + u := fun n t ht => by
    show path γ t + (u - Complex.I) = _
    rw [fine_path h ht]; ring
  have hAc : ∀ n, ContinuousOn A (Iic (sS γ n)) := fun n =>
    ((fine_cont h n).add continuous_const).continuousOn.congr fun t ht => hAn n t ht
  have hbot : Tendsto A atBot (𝓝 u) := by
    have := (fine_bot h).add_const (u - Complex.I)
    rwa [add_sub_cancel] at this
  obtain ⟨hQ, hlim⟩ := prefix_tendsto (y := y) (fine_strict h) hAc hbot ((lands_iff hu γ _).1 hl)
  refine ⟨hQ, limit_eq ?_⟩
  have e : Ray.geometry hWin u γ = fun i => Curve.ofFun (N78_1.pre u A (sS γ i)) := by
    funext i
    have hG : ContinuousOn (N78_1.pre u A (sS γ i)) I := pre_continuous hbot (hAc (i+1)) (fine_strict h i)
    set f0 : ℝ → Sph := fun τ => if τ ≤ 0 then pt 0 else pt ((γ i).η (sS γ i + Real.log τ)) with hf0
    have hfg : ∀ τ ∈ I, translate u (f0 τ) = N78_1.pre u A (sS γ i) τ := by
      intro τ hτ
      rw [hf0]; unfold N78_1.pre; beta_reduce
      split
      · change pt (0 + u) = pt u; rw [zero_add]
      · have hlog : Real.log τ ≤ 0 := Real.log_nonpos hτ.1 hτ.2
        rw [hAn i _ (by linarith)]; rfl
    have hfc : ContinuousOn f0 I := by
      refine ((N5_2.continuous_translate (-u)).comp_continuousOn hG).congr fun τ hτ => ?_
      change f0 τ = translate (-u) (N78_1.pre u A (sS γ i) τ)
      rw [← hfg τ hτ, translate_neg_translate]
    have h1 : Ray.geometry hWin u γ i = (Ray.code Vw γ i).map (translate u) := by
      unfold Ray.geometry; rw [around_eq hu]
    have hcode : Ray.code Vw γ i = Curve.ofFun f0 := rfl
    rw [h1, hcode, N5_2.map_ofFun hfc (N5_2.continuous_translate u)]
    exact ofFun_congr fun τ hτ => hfg τ hτ
  rw [e]; exact hlim

/-- **In each interval of time the auxiliary has a point which it visits once.** -/
theorem aux_once {γ : Ray} (h : γ ∈ Fine) {u : ℂ} (hu : u.im = 1) {y : ℝ} (hy : y ≠ 0) (hl : Ray.lands hWin u γ (realPt y)) {f : ℂ → ℂ}
    (hi : InjOn f H) (hc : ContinuousOn (atInfinity f) (closure half \ {pt 0, pole}))
    (hs : simpleEnd ((Ray.limitPath hWin u γ).map (atInfinity f))) :
    DnF {((Ray.limitPath hWin u γ).map (atInfinity f)).finish} ((Ray.limitPath hWin u γ).map (atInfinity f)).run := by
  obtain ⟨hQ, he⟩ := fine_limit h hu hl
  rw [he] at hs ⊢
  set A : ℝ → ℂ := fun t => path γ t + (u - Complex.I) with hA
  set k := clockOf (sS γ) with hk
  set Q := N78_1.whole u y A k with hQd
  have hcl : Clocked A (sS γ) k := clocked_clockOf (fine_strict h)
  have hAH : ∀ t, (∃ n, t ≤ sS γ n) → A t ∈ H := fun t ht => by
    show 0 < (path γ t + (u - Complex.I)).im
    rw [Complex.add_im, Complex.sub_im, hu, Complex.I_im, sub_self, add_zero]
    exact fine_H h ht
  have huH : u ∈ H := by show 0 < u.im; rw [hu]; exact one_pos
  have hhalf : ∀ z ∈ H, pt z ∈ closure half \ {pt 0, pole} := fun z hz => ⟨subset_closure ⟨z, hz, rfl⟩, by
    rintro (h0 | h0)
    · have : z = 0 := OnePoint.coe_injective h0
      rw [this] at hz; exact lt_irrefl (0 : ℝ) hz
    · exact OnePoint.coe_ne_infty _ h0⟩
  have hQ0 : Q 0 = pt u := ite_eq_left le_rfl
  have hQ1 : Q 1 = pt (y : ℂ) := by rw [hQd, N78_1.whole, ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
  have hQm : MapsTo Q I (closure half \ {pt 0, pole}) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, hQ0]; exact hhalf u huH
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1, hQ1]
      refine ⟨N9_8.realPt_mem_closure_half y, ?_⟩
      rintro (h2 | h2)
      · exact hy (by exact_mod_cast (OnePoint.coe_injective h2 : (y : ℂ) = 0))
      · exact OnePoint.coe_ne_infty _ h2
    · rw [hQd, whole_mid ⟨h0, h1⟩]; exact hhalf _ (hAH _ (hcl.live s ⟨h0, h1⟩))
  set W : ℝ → Sph := fun s => atInfinity f (Q s) with hWd
  have hW : ContinuousOn W I := hc.comp hQ hQm
  have eC : (Curve.ofFun Q).map (atInfinity f) = Curve.ofFun W := N62_7Fin.map_ofFun hQ hW
  rw [eC] at hs ⊢
  set C := Curve.ofFun W with hC
  obtain ⟨φ, p1, p2, p3, p4, p5, p6, p7⟩ := N11_1FinFin.clock_exists hW
  obtain ⟨σ, hσ⟩ := hs
  have hend : ∀ t ∈ I, C.run t = C.finish → t = 1 := fun t ht hte => hσ.inj t ht 1 ⟨hσ.1.2.le, le_rfl⟩ hte
  intro a b ha hab hb
  obtain ⟨c, h1, h2⟩ := exists_between hab
  obtain ⟨d, h3, h4⟩ := exists_between h2
  obtain ⟨s1, i1, e1⟩ := p6 c ⟨ha.trans h1.le, by linarith⟩
  obtain ⟨s2, i2, e2⟩ := p6 d ⟨by linarith, h4.le.trans hb⟩
  have h12 : s1 < s2 := by
    by_contra! hn
    have := p1 i2 i1 hn
    rw [e1, e2] at this; linarith
  obtain ⟨r1, k1, k2⟩ := exists_between h12
  obtain ⟨r2, k3, k4⟩ := exists_between k2
  have m1 : r1 ∈ Ioo (0 : ℝ) 1 := ⟨i1.1.trans_lt k1, k2.trans_le i2.2⟩
  have m2 : r2 ∈ Ioo (0 : ℝ) 1 := ⟨m1.1.trans k3, k4.trans_le i2.2⟩
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (hcl.mono m1 m2 k3)
  have hq : ∃ n, (q : ℝ) ≤ sS γ n := (hcl.live r2 m2).imp fun n hn => q2.le.trans hn
  obtain ⟨τ, hτ, hτq⟩ := hcl.surj q hq
  have l1 : r1 < τ := (hcl.mono.lt_iff_lt m1 hτ).1 (by rw [hτq]; exact q1)
  have l2 : τ < r2 := (hcl.mono.lt_iff_lt hτ m2).1 (by rw [hτq]; exact q2)
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨o1, o2⟩ := fine_once h hq
  have eW : ∀ s ∈ Ioo (0 : ℝ) 1, W s = pt (f (A (k s))) := fun s hs => by
    show atInfinity f (Q s) = _
    rw [hQd, whole_mid hs]; rfl
  have hlow : c ≤ φ τ := by rw [← e1]; exact p1 i1 hτI (k1.trans l1).le
  have hupp : φ τ ≤ d := by rw [← e2]; exact p1 hτI i2 (l2.trans k4).le
  have hne : C.run (φ τ) ≠ C.finish := fun he => by
    have := hend _ (p3 hτI) he
    linarith
  refine ⟨φ τ, ⟨h1.trans_le hlow, hupp.trans_lt h4⟩, fun r hr her => ?_, hne⟩
  obtain ⟨s, hs, rfl⟩ := p6 r hr
  have hee : W s = pt (f (A q)) := by
    rw [← p7 s hs, her, p7 τ hτI, eW τ hτ, hτq]
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · exfalso
    rw [← h0] at hee
    have h5 : pt (f u) = pt (f (A q)) := by rw [← hee]; show _ = atInfinity f (Q 0); rw [hQ0]; rfl
    have h6 := hi huH (hAH _ hq) (OnePoint.coe_injective h5)
    refine o1 ?_
    have h7 : u = path γ q + (u - Complex.I) := h6
    linear_combination -h7
  rcases eq_or_lt_of_le hs.2 with h1' | h1'
  · exfalso
    refine hne ?_
    rw [← her, h1', p5]; rfl
  · rw [eW s ⟨h0, h1'⟩] at hee
    have h6 := hi (hAH _ (hcl.live s ⟨h0, h1'⟩)) (hAH _ hq) (OnePoint.coe_injective hee)
    have h7 : k s = q := o2 _ (hcl.live s ⟨h0, h1'⟩) (add_right_cancel (h6 : path γ (k s) + (u - Complex.I) = path γ q + (u - Complex.I)))
    rw [hcl.mono.injOn ⟨h0, h1'⟩ hτ (h7.trans hτq.symm)]

end IGBlueprint.Lib.N78_Bon
