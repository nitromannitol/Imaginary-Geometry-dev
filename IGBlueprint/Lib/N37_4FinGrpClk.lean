import IGBlueprint.Lib.N37_4FinOrd
import IGBlueprint.Lib.N37_4FinGrpJoin
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N43_2FinEx

/-!
# Node 37.4: equal parts of two rays and changes of clock

`clock_of_eq`: two functions which are constant on no interval and give the same curve differ by an increasing change of clock.
`clk_of_cuts`: if the parts of two rays between their cuts are the same curves, the rays differ on these parts by an increasing change
of clock. `front_of_clk`: conversely, a change of clock of the past gives the same initial parts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)

/-- Constant on no interval. -/
def Moves (F : ℝ → Sph) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a

/-- **The change of clock between two functions with the same curve.** -/
theorem clock_of_eq {F G : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) (nF : Moves F) (nG : Moves G)
    (he : Curve.ofFun F = Curve.ofFun G) :
    ∃ η : ℝ → ℝ, StrictMonoOn η (Icc 0 1) ∧ η '' Icc 0 1 = Icc 0 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (η u) = F u := by
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  obtain ⟨ψ, hψ⟩ := exists_clocked hG
  have h1 := hφ.strict nF
  have h2 := hψ.strict nG
  have hex : ∀ u : ℝ, ∃ v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 ∧ ψ v = φ u := fun u => by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · obtain ⟨v, hv, h⟩ := hψ.surj (hφ.maps hu)
      exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose η hη using hex
  refine ⟨η, fun u hu v hv huv => ?_, Subset.antisymm ?_ fun v hv => ?_, fun u hu => ?_⟩
  · obtain ⟨h3, h4⟩ := hη u hu
    obtain ⟨h5, h6⟩ := hη v hv
    refine (h2.lt_iff_lt h3 h5).1 ?_
    rw [h4, h6]; exact h1 hu hv huv
  · rintro _ ⟨u, hu, rfl⟩
    exact (hη u hu).1
  · obtain ⟨u, hu, h⟩ := hφ.surj (hψ.maps hv)
    refine ⟨u, hu, h2.injOn (hη u hu).1 hv ?_⟩
    rw [(hη u hu).2, h]
  · obtain ⟨h3, h4⟩ := hη u hu
    rw [← hψ.run _ h3, h4, ← he, hφ.run u hu]

/-! ### One ray -/

section One

variable {U : Window} {q : Ray}

/-- The times between two cuts. -/
def Tm (o : Option ℝ) (v : ℝ) : Set ℝ := match o with
  | none => Iic v
  | some s => Icc s v

theorem mem_Tm_end {o : Option ℝ} {v : ℝ} (h : ∀ s, o = some s → s ≤ v) : v ∈ Tm o v := by
  cases o with
  | none => exact mem_Iic.2 (le_refl v)
  | some s => exact mem_Icc.2 ⟨h s rfl, le_refl v⟩

theorem Tm_le {o : Option ℝ} {v t : ℝ} (h : t ∈ Tm o v) : t ≤ v := by
  cases o with
  | none => exact h
  | some s => exact h.2

/-- **The ray is constant on no interval.** -/
theorem pos_moves (h : Fine U q) {a b : ℝ} (hb : b ∈ Alive U q) (hab : a < b) : ∃ c ∈ Icc a b, posAt U q c ≠ posAt U q a := by
  by_contra! hc
  have hsub : Icc a b ⊆ Alive U q := fun t ht => low_alive hb ht.2
  have hL := h.logArc 0
  have hL0 : deck 0 ∘ Ray.logPath U q = Ray.logPath U q := by
    funext t; show Ray.logPath U q t + _ = _; simp
  rw [hL0] at hL
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hpre : IsPreconnected (Ray.logPath U q '' Icc a b) := isPreconnected_Icc.image _ (hL.cont.mono hsub)
  have hcount : (Ray.logPath U q '' Icc a b).Countable := by
    refine (countable_range fun n : ℤ => Ray.logPath U q a + n * (2 * Real.pi * Complex.I)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 : Complex.exp (Ray.logPath U q t) = Complex.exp (Ray.logPath U q a) := by
      rw [h.walks.exp_logPath (hsub ht) (h.ne_zero (hsub ht)), h.walks.exp_logPath (hsub ha) (h.ne_zero (hsub ha))]
      exact hc t ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, hn.symm⟩
  have h2 := hcount.isTotallyDisconnected _ Subset.rfl hpre ⟨a, ha, rfl⟩ ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  exact hab.ne (hL.inj (hsub ha) hb h2)

theorem clock_eta (h : Fine U q) {v s : ℝ} (hv : v ∈ Alive U q) (hs : s ≤ v) : (Ray.atClock U q v).η s = posAt U q s := by
  set i := sInf {n | v ≤ Ray.endTime U q n}
  have hi : v ≤ Ray.endTime U q i := N30_1SelectedCut.selected_level_live hv
  rw [(h.walks.read (hs.trans hi)).2]
  show (q i).η (min v s) = _
  rw [min_eq_right hs]

theorem map_zero (c : Curve) : c.map (translate 0) = c := by
  have h : translate 0 = id := by
    funext x
    cases x with
    | none => rfl
    | some z => show OnePoint.some (z + 0) = _; rw [add_zero]; rfl
  unfold Curve.map
  rw [h]; exact ofFun_run c

/-- The function of the initial part. -/
def headF (U : Window) (q : Ray) (v u : ℝ) : Sph := if u ≤ 0 then pt 0 else pt (posAt U q (v + Real.log u))

/-- The function of the part between two times. -/
def midF (U : Window) (q : Ray) (s v u : ℝ) : Sph := pt (posAt U q (s + (v - s) * u))

theorem log_nonpos' {u : ℝ} (h : u ≤ 1) (h0 : 0 < u) : Real.log u ≤ 0 := Real.log_nonpos h0.le h

theorem cut_none (h : Fine U q) {v : ℝ} (hv : v ∈ Alive U q) (c0 : ContinuousOn (headF U q v) (Icc 0 1)) :
    Ray.betweenCuts U q none v = Curve.ofFun (headF U q v) := by
  show ((Ray.atClock (around U 0) q v).prefixTo v).map (translate 0) = _
  rw [map_zero, N25_6Fin.around_zero]
  refine ofFun_congr c0 fun u hu => ?_
  unfold headF
  by_cases h0 : u ≤ 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, clock_eta h hv]
    linarith [log_nonpos' hu.2 (not_le.1 h0)]

theorem mid_mem {s v u : ℝ} (hsv : s ≤ v) (hu : u ∈ Icc (0 : ℝ) 1) : s + (v - s) * u ∈ Icc s v :=
  ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

theorem mid_cont (h : Fine U q) {s v : ℝ} (hv : v ∈ Alive U q) (hsv : s ≤ v) : ContinuousOn (midF U q s v) (Icc 0 1) := by
  intro u hu
  have h1 := h.walks.continuousAt_pos (low_alive hv (mid_mem hsv hu).2)
  have h2 : ContinuousAt (fun u : ℝ => s + (v - s) * u) u := by fun_prop
  exact (OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.comp (f := fun u : ℝ => s + (v - s) * u) h1 h2)).continuousWithinAt

theorem cut_some (h : Fine U q) {s v : ℝ} (hv : v ∈ Alive U q) (hsv : s ≤ v) :
    Ray.betweenCuts U q (some s) v = Curve.ofFun (midF U q s v) := by
  show (Ray.atClock U q v).portion s v = _
  unfold PlaneRay.portion
  refine ofFun_congr (mid_cont h hv hsv) fun u hu => ?_
  show pt _ = pt _
  rw [clock_eta h hv (mid_mem hsv hu).2]

theorem mid_moves (h : Fine U q) {s v : ℝ} (hv : v ∈ Alive U q) (hsv : s < v) : Moves (midF U q s v) := by
  intro a b ha hab hb
  have hd : 0 < v - s := sub_pos.2 hsv
  have h1 : s + (v - s) * a < s + (v - s) * b := by nlinarith
  obtain ⟨c, hc, hne⟩ := pos_moves h (low_alive hv (mid_mem hsv.le ⟨ha.trans hab.le, hb⟩).2) h1
  have e : s + (v - s) * ((c - s) / (v - s)) = c := by field_simp; ring
  refine ⟨(c - s) / (v - s), ⟨?_, ?_⟩, fun he => hne ?_⟩
  · rw [le_div_iff₀ hd]; linarith [hc.1]
  · rw [div_le_iff₀ hd]; linarith [hc.2]
  · have := OnePoint.coe_injective he
    rwa [e] at this

theorem pos_atBot (h : Fine U q) : Tendsto (posAt U q) atBot (𝓝 0) := by
  refine (h.walks.geo 0).1.congr' ?_
  filter_upwards [Iic_mem_atBot (Ray.endTime U q 0)] with t ht
  exact ((h.walks.read ht).2).symm

theorem head_cont (h : Fine U q) {v : ℝ} (hv : v ∈ Alive U q) : ContinuousOn (headF U q v) (Icc 0 1) := by
  intro u hu
  rcases hu.1.eq_or_lt with h0 | h0
  · subst h0
    have h1 : Tendsto (fun u : ℝ => pt (posAt U q (v + Real.log u))) (𝓝[>] 0) (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto _).comp ((pos_atBot h).comp (tendsto_atBot_add_const_left _ v Real.tendsto_log_nhdsGT_zero))
    show Tendsto (headF U q v) (𝓝[Icc 0 1] 0) (𝓝 (headF U q v 0))
    rw [show headF U q v 0 = pt 0 from ite_eq_left le_rfl]
    have h2 : Tendsto (headF U q v) (𝓝[≥] 0) (𝓝 (pt 0)) := by
      rw [← Ioi_insert, nhdsWithin_insert, tendsto_sup]
      refine ⟨?_, h1.congr' ?_⟩
      · rw [tendsto_pure_left]
        intro s hs
        rw [show headF U q v 0 = pt 0 from ite_eq_left le_rfl]; exact mem_of_mem_nhds hs
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact (ite_eq_right (not_le.2 hu)).symm
    exact h2.mono_left (nhdsWithin_mono _ fun u hu => hu.1)
  · have h1 := h.walks.continuousAt_pos (low_alive hv (show v + Real.log u ≤ v by linarith [log_nonpos' hu.2 h0]))
    have h2 : ContinuousAt (fun u : ℝ => v + Real.log u) u := continuousAt_const.add (Real.continuousAt_log h0.ne')
    have h3 : ContinuousAt (fun u : ℝ => pt (posAt U q (v + Real.log u))) u :=
      OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.comp (f := fun u : ℝ => v + Real.log u) h1 h2)
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds h0] with w hw
    exact (ite_eq_right (not_le.2 hw)).symm

theorem head_exp {v t : ℝ} : headF U q v (Real.exp (t - v)) = pt (posAt U q t) := by
  unfold headF
  rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp]; congr 2; ring

theorem exp_mem {v t : ℝ} (h : t ≤ v) : Real.exp (t - v) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

theorem head_moves (h : Fine U q) {v : ℝ} (hv : v ∈ Alive U q) : Moves (headF U q v) := by
  intro a b ha hab hb
  have hb0 : 0 < b := ha.trans_lt hab
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    refine ⟨b, ⟨hab.le, le_rfl⟩, ?_⟩
    rw [show headF U q v 0 = pt 0 from ite_eq_left le_rfl, show headF U q v b = _ from ite_eq_right (not_le.2 hb0)]
    exact fun he => h.ne_zero (low_alive hv (show v + Real.log b ≤ v by linarith [log_nonpos' hb hb0])) (OnePoint.coe_injective he)
  · have h1 : v + Real.log a < v + Real.log b := by linarith [Real.log_lt_log h0 hab]
    obtain ⟨c, hc, hne⟩ := pos_moves h (low_alive hv (show v + Real.log b ≤ v by linarith [log_nonpos' hb hb0])) h1
    refine ⟨Real.exp (c - v), ⟨?_, ?_⟩, fun he => hne ?_⟩
    · rw [← Real.log_le_iff_le_exp h0]; linarith [hc.1]
    · rw [← Real.le_log_iff_exp_le hb0]; linarith [hc.2]
    · rw [head_exp, show headF U q v a = _ from ite_eq_right (not_le.2 h0)] at he
      exact OnePoint.coe_injective he

end One

/-! ### Two rays -/

section Two

variable {U : Window} {q q' : Ray}

theorem mid_start {s v : ℝ} : midF U q s v 0 = pt (posAt U q s) := by unfold midF; congr 2; ring

theorem head_start {v : ℝ} : headF U q v 0 = pt 0 := ite_eq_left le_rfl

/-- **Equal parts of two rays differ by an increasing change of clock.** -/
theorem clk_of_cuts (h : Fine U q) (h' : Fine U q') {o o' : Option ℝ} {v v' : ℝ} (hv : v ∈ Alive U q) (hv' : v' ∈ Alive U q')
    (ho : ∀ s, o = some s → s < v) (ho' : ∀ s, o' = some s → s < v')
    (he : Ray.betweenCuts U q o v = Ray.betweenCuts U q' o' v') :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Tm o v) ∧ φ '' Tm o v = Tm o' v' ∧ ∀ t ∈ Tm o v, posAt U q' (φ t) = posAt U q t := by
  cases o with
  | none =>
    cases o' with
    | none =>
      rw [cut_none h hv (head_cont h hv), cut_none h' hv' (head_cont h' hv')] at he
      obtain ⟨η, h1, h2, h3⟩ := clock_of_eq (head_cont h hv) (head_cont h' hv') (head_moves h hv) (head_moves h' hv') he
      have hm : ∀ u ∈ Icc (0 : ℝ) 1, η u ∈ Icc (0 : ℝ) 1 := fun u hu => h2 ▸ mem_image_of_mem η hu
      have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < u → 0 < η u := fun u hu h0 => (hm 0 h01).1.trans_lt (h1 h01 hu h0)
      have hη0 : η 0 = 0 := by
        have h4 : (0 : ℝ) ∈ η '' Icc 0 1 := by rw [h2]; exact h01
        obtain ⟨u, hu, h5⟩ := h4
        rcases hu.1.eq_or_lt with h6 | h6
        · rw [← h6] at h5; exact h5
        · exact absurd h5 (hpos u hu h6).ne'
      refine ⟨fun t => v' + Real.log (η (Real.exp (t - v))), fun s hs t ht hst => ?_, Subset.antisymm ?_ fun w hw => ?_, fun t ht => ?_⟩
      · have h4 := h1 (exp_mem hs) (exp_mem ht) (Real.exp_lt_exp.2 (by linarith : s - v < t - v))
        have h5 := Real.log_lt_log (hpos _ (exp_mem hs) (Real.exp_pos _)) h4
        show v' + _ < v' + _
        linarith
      · rintro _ ⟨t, ht, rfl⟩
        have h4 := hm _ (exp_mem ht)
        have h5 := log_nonpos' h4.2 (hpos _ (exp_mem ht) (Real.exp_pos _))
        show v' + _ ≤ v'
        linarith
      · have h4 : Real.exp (w - v') ∈ η '' Icc 0 1 := by rw [h2]; exact exp_mem hw
        obtain ⟨u, hu, h5⟩ := h4
        have h6 : 0 < u := by
          rcases hu.1.eq_or_lt with h7 | h7
          · rw [← h7, hη0] at h5; exact absurd h5 (Real.exp_pos _).ne
          · exact h7
        refine ⟨v + Real.log u, ?_, ?_⟩
        · show v + _ ≤ v
          linarith [log_nonpos' hu.2 h6]
        · show v' + Real.log (η (Real.exp (v + Real.log u - v))) = w
          rw [add_sub_cancel_left, Real.exp_log h6, h5, Real.log_exp]; ring
      · have h4 := h3 _ (exp_mem ht)
        rw [head_exp] at h4
        have h5 : headF U q' v' (η (Real.exp (t - v))) = pt (posAt U q' (v' + Real.log (η (Real.exp (t - v))))) :=
          ite_eq_right (not_le.2 (hpos _ (exp_mem ht) (Real.exp_pos _)))
        rw [h5] at h4
        exact OnePoint.coe_injective h4
    | some s' =>
      exfalso
      have hs' := ho' s' rfl
      rw [cut_none h hv (head_cont h hv), cut_some h' hv' hs'.le] at he
      obtain ⟨φ, h1⟩ := exists_clocked (head_cont h hv)
      obtain ⟨ψ, h2⟩ := exists_clocked (mid_cont h' hv' hs'.le)
      have h3 := h1.start
      rw [he, h2.start, mid_start, head_start] at h3
      exact h'.ne_zero (low_alive hv' hs'.le) (OnePoint.coe_injective h3)
  | some s =>
    have hs := ho s rfl
    cases o' with
    | none =>
      exfalso
      rw [cut_some h hv hs.le, cut_none h' hv' (head_cont h' hv')] at he
      obtain ⟨φ, h1⟩ := exists_clocked (mid_cont h hv hs.le)
      obtain ⟨ψ, h2⟩ := exists_clocked (head_cont h' hv')
      have h3 := h1.start
      rw [he, h2.start, mid_start, head_start] at h3
      exact h.ne_zero (low_alive hv hs.le) (OnePoint.coe_injective h3).symm
    | some s' =>
      have hs' := ho' s' rfl
      rw [cut_some h hv hs.le, cut_some h' hv' hs'.le] at he
      obtain ⟨η, h1, h2, h3⟩ := clock_of_eq (mid_cont h hv hs.le) (mid_cont h' hv' hs'.le) (mid_moves h hv hs) (mid_moves h' hv' hs') he
      have hd : 0 < v - s := sub_pos.2 hs
      have hd' : 0 < v' - s' := sub_pos.2 hs'
      have hin : ∀ t ∈ Icc s v, (t - s) / (v - s) ∈ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨div_nonneg (sub_nonneg.2 ht.1) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
      have hm : ∀ u ∈ Icc (0 : ℝ) 1, η u ∈ Icc (0 : ℝ) 1 := fun u hu => h2 ▸ mem_image_of_mem η hu
      refine ⟨fun t => s' + (v' - s') * η ((t - s) / (v - s)), fun x hx t ht hxt => ?_, Subset.antisymm ?_ fun w hw => ?_, fun t ht => ?_⟩
      · have h4 := h1 (hin x hx) (hin t ht) (div_lt_div_of_pos_right (by linarith : x - s < t - s) hd)
        show s' + _ < s' + _
        have := mul_lt_mul_of_pos_left h4 hd'
        linarith
      · rintro _ ⟨t, ht, rfl⟩
        exact mid_mem hs'.le (hm _ (hin t ht))
      · have h4 : (w - s') / (v' - s') ∈ η '' Icc 0 1 := by
          rw [h2]
          exact ⟨div_nonneg (sub_nonneg.2 hw.1) hd'.le, (div_le_one hd').2 (by linarith [hw.2])⟩
        obtain ⟨u, hu, h5⟩ := h4
        refine ⟨s + (v - s) * u, mid_mem hs.le hu, ?_⟩
        show s' + (v' - s') * η ((s + (v - s) * u - s) / (v - s)) = w
        rw [show (s + (v - s) * u - s) / (v - s) = u by field_simp; ring, h5]
        field_simp; ring
      · have h4 := OnePoint.coe_injective (h3 _ (hin t ht))
        rw [show s + (v - s) * ((t - s) / (v - s)) = t by field_simp; ring] at h4
        exact h4

/-- **A change of clock of the past gives the same initial part.** -/
theorem front_of_clk (h : Fine U q) (h' : Fine U q') {v v' : ℝ} (hv : v ∈ Alive U q) (hv' : v' ∈ Alive U q') {φ : ℝ → ℝ}
    (hm : StrictMonoOn φ (Iic v)) (hi : φ '' Iic v = Iic v') (he : ∀ t ≤ v, posAt U q' (φ t) = posAt U q t) :
    Ray.betweenCuts U q none v = Ray.betweenCuts U q' none v' := by
  rw [cut_none h hv (head_cont h hv), cut_none h' hv' (head_cont h' hv')]
  have hle : ∀ t ≤ v, φ t ≤ v' := fun t ht => show φ t ∈ Iic v' from hi ▸ mem_image_of_mem φ ht
  have hlog : ∀ u ∈ Icc (0 : ℝ) 1, 0 < u → v + Real.log u ≤ v := fun u hu h0 => by linarith [log_nonpos' hu.2 h0]
  let χ : ℝ → ℝ := fun u => if u ≤ 0 then 0 else Real.exp (φ (v + Real.log u) - v')
  have h0 : ∀ u : ℝ, 0 < u → χ u = Real.exp (φ (v + Real.log u) - v') := fun u hu => ite_eq_right (not_le.2 hu)
  have h00 : χ 0 = 0 := ite_eq_left le_rfl
  refine ofFun_reparam (φ := χ) (head_cont h' hv') ⟨fun x hx y hy hxy => ?_, fun u hu => ?_, fun w hw => ?_⟩ fun u hu => ?_
  · rcases hx.1.eq_or_lt with h1 | h1
    · rw [← h1, h00]
      rcases hy.1.eq_or_lt with h2 | h2
      · rw [← h2, h00]
      · rw [h0 y h2]; exact (Real.exp_pos _).le
    · have h2 := h1.trans_le hxy
      rw [h0 x h1, h0 y h2]
      refine Real.exp_le_exp.2 (sub_le_sub_right (hm.monotoneOn (hlog x hx h1) (hlog y hy h2) ?_) _)
      linarith [Real.log_le_log h1 hxy]
  · rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1, h00]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h0 u h1]; exact exp_mem (hle _ (hlog u hu h1))
  · rcases hw.1.eq_or_lt with h1 | h1
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h00]; exact h1⟩
    · have h2 : v' + Real.log w ∈ φ '' Iic v := by
        rw [hi]; exact mem_Iic.2 (by linarith [log_nonpos' hw.2 h1])
      obtain ⟨t, ht, h3⟩ := h2
      refine ⟨Real.exp (t - v), exp_mem ht, ?_⟩
      rw [h0 _ (Real.exp_pos _), Real.log_exp, show v + (t - v) = t by ring, h3, add_sub_cancel_left, Real.exp_log h1]
  · rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1, h00, head_start, head_start]
    · rw [h0 u h1, head_exp, he _ (hlog u hu h1)]
      exact (ite_eq_right (not_le.2 h1)).symm

end Two

end IGBlueprint.Lib.N37_4Fin
