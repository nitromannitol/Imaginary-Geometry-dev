import IGBlueprint.Lib.N78_CutMap
import IGBlueprint.Lib.N74_1Bdry
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N27_5BankOpen

/-! Node 78.1, the crossing in the strip (lem:annobserver). A path which starts on the stub, runs in
the region between the stub and the outer lines and ends on the outer frontier lifts to the closed
strip of the cut, from its initial edge to its far edge. -/

noncomputable section

namespace IGBlueprint.Lib.N78_CrossLift
open IGBlueprint Set Metric Complex Filter Topology
open IGBlueprint.Lib.GrownRing IGBlueprint.Lib.N78_RingMap IGBlueprint.Lib.N78_CutMap
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- A connected part of a circle with two points contains an arc. -/
theorem sphere_arc {C : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hC : C ⊆ sphere 0 ρ) (hc : IsPreconnected C)
    {z₁ z₂ : ℂ} (h1 : z₁ ∈ C) (h2 : z₂ ∈ C) (hne : z₁ ≠ z₂) :
    ∃ a b : ℝ, a < b ∧ ∀ t ∈ Ioo a b, (ρ : ℂ) * exp ((t : ℂ) * I) ∈ C := by
  set E : ℝ → ℂ := fun t => (ρ : ℂ) * exp ((t : ℂ) * I) with hE
  have hEc : Continuous E := by fun_prop
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hper : ∀ (t : ℝ) (k : ℤ), E (t + k * (2 * Real.pi)) = E t := by
    intro t k
    have : (((t + k * (2 * Real.pi) : ℝ)) : ℂ) * I = (t:ℂ) * I + k * (2 * Real.pi * I) := by
      push_cast; ring
    simp only [hE, this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have heq : ∀ s t : ℝ, E s = E t → ∃ k : ℤ, t = s + k * (2 * Real.pi) := by
    intro s t h
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hρ0 h).symm
    refine ⟨k, ?_⟩
    have : ((t : ℝ) : ℂ) * I = ((s + k * (2 * Real.pi) : ℝ) : ℂ) * I := by
      rw [hk]; push_cast; ring
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero this)
  have harg : ∀ z ∈ C, E (arg z) = z := by
    intro z hz
    have := norm_mul_exp_arg_mul_I z
    rwa [mem_sphere_zero_iff_norm.1 (hC hz)] at this
  have h2π := Real.two_pi_pos
  set a := arg z₁ with ha
  set b := toIcoMod h2π a (arg z₂) with hb
  have hbI : b ∈ Ico a (a + 2 * Real.pi) := toIcoMod_mem_Ico _ _ _
  have hEa : E a = z₁ := harg _ h1
  have hEb : E b = z₂ := by
    have : b = arg z₂ + ((-toIcoDiv h2π a (arg z₂) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hb, ← self_sub_toIcoDiv_zsmul h2π a (arg z₂), zsmul_eq_mul]; push_cast; ring
    rw [this, hper, harg _ h2]
  have hab : a < b := hbI.1.lt_of_ne fun h => hne (by rw [← hEa, ← hEb, h])
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hpC⟩ := hcon a b hab
  obtain ⟨q, hq, hqC⟩ := hcon b (a + 2 * Real.pi) hbI.2
  have hpq : p < q := hp.2.trans hq.1
  have hqp : q ≤ p + 2 * Real.pi := by linarith [hq.2, hp.1]
  have hcov : C ⊆ E '' Icc p q ∪ E '' Icc q (p + 2 * Real.pi) := by
    intro z hz
    set t := toIcoMod h2π p (arg z) with ht
    have htI : t ∈ Ico p (p + 2 * Real.pi) := toIcoMod_mem_Ico _ _ _
    have hEt : E t = z := by
      have : t = arg z + ((-toIcoDiv h2π p (arg z) : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [ht, ← self_sub_toIcoDiv_zsmul h2π p (arg z), zsmul_eq_mul]; push_cast; ring
      rw [this, hper, harg _ hz]
    rcases le_total t q with h | h
    · exact Or.inl ⟨t, ⟨htI.1, h⟩, hEt⟩
    · exact Or.inr ⟨t, ⟨h, htI.2.le⟩, hEt⟩
  have hn1 : (C ∩ E '' Icc p q).Nonempty := ⟨z₂, h2, b, ⟨hp.2.le, hq.1.le⟩, hEb⟩
  have hn2 : (C ∩ E '' Icc q (p + 2 * Real.pi)).Nonempty := by
    refine ⟨z₁, h1, a + 2 * Real.pi, ⟨hq.2.le, by linarith [hp.1]⟩, ?_⟩
    have := hper a 1
    rw [Int.cast_one, one_mul] at this
    rw [this, hEa]
  obtain ⟨z, hz, ⟨s, hs, hsz⟩, ⟨t, ht, htz⟩⟩ := isPreconnected_closed_iff.1 hc _ _
    (isCompact_Icc.image hEc).isClosed (isCompact_Icc.image hEc).isClosed hcov hn1 hn2
  obtain ⟨k, hk⟩ := heq s t (hsz.trans htz.symm)
  have hk0 : (0:ℝ) ≤ k := by
    have : 0 ≤ (k:ℝ) * (2 * Real.pi) := by linarith [hs.2, ht.1]
    exact nonneg_of_mul_nonneg_left this h2π
  have hk1 : (k:ℝ) ≤ 1 := by
    have : (k:ℝ) * (2 * Real.pi) ≤ 1 * (2 * Real.pi) := by linarith [hs.1, ht.2]
    exact le_of_mul_le_mul_right this h2π
  have hk0' : (0:ℤ) ≤ k := by exact_mod_cast hk0
  have hk1' : k ≤ 1 := by exact_mod_cast hk1
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [Int.cast_zero, zero_mul, add_zero] at hk
    have hsq : s = q := le_antisymm hs.2 (hk ▸ ht.1)
    exact hqC (by have h := hz; rw [← hsz, hsq] at h; exact h)
  · rw [Int.cast_one, one_mul] at hk
    have hsp : s = p := le_antisymm (by linarith [ht.2]) hs.1
    exact hpC (by have h := hz; rw [← hsz, hsp] at h; exact h)

/-- The cluster set of a path in a compact set is a continuum; when it is a point, the path tends to
it. -/
theorem tendsto_cluster {φ : ℝ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hφ : MapsTo φ (Ioo 0 1) K)
    (hc : ContinuousOn φ (Ioo 0 1)) {t₀ : ℝ} (ht : t₀ ∈ Icc (0:ℝ) 1) :
    ∃ C : Set ℂ, C ⊆ K ∧ IsPreconnected C ∧ C.Nonempty ∧
      (∀ z ∈ C, ∀ W ∈ 𝓝 z, ∀ ε > 0, ∃ t ∈ Ioo (0:ℝ) 1, |t - t₀| < ε ∧ φ t ∈ W) ∧
      (C.Subsingleton → ∃ z ∈ C, Tendsto φ (𝓝[Ioo 0 1] t₀) (𝓝 z)) := by
  set S : ℕ → Set ℝ := fun n => Ioo 0 1 ∩ ball t₀ (1 / (n + 1)) with hS
  set Cl : ℕ → Set ℂ := fun n => closure (φ '' S n) with hCl
  have hpos : ∀ n : ℕ, (0:ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have hSne : ∀ n, (S n).Nonempty := by
    intro n
    have h : t₀ ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 h _ (hpos n)
    exact ⟨y, hy, by rwa [mem_ball, dist_comm]⟩
  have hSc : ∀ n, IsPreconnected (S n) := by
    intro n
    rw [hS]
    simp only [Real.ball_eq_Ioo, Ioo_inter_Ioo]
    exact isPreconnected_Ioo
  have hSanti : ∀ {m n}, m ≤ n → S n ⊆ S m := fun {m n} h =>
    inter_subset_inter_right _ (ball_subset_ball (Nat.one_div_le_one_div h))
  have hClK : ∀ n, Cl n ⊆ K := fun n =>
    closure_minimal (image_subset_iff.2 fun t h => hφ h.1) hK.isClosed
  have hClc : ∀ n, IsCompact (Cl n) := fun n => hK.of_isClosed_subset isClosed_closure (hClK n)
  have hClp : ∀ n, IsPreconnected (Cl n) := fun n =>
    ((hSc n).image _ (hc.mono inter_subset_left)).closure
  have hClanti : ∀ {m n}, m ≤ n → Cl n ⊆ Cl m := fun h => closure_mono (image_mono (hSanti h))
  -- an open set which holds the intersection holds one of the sets
  have hfin : ∀ U : Set ℂ, IsOpen U → ⋂ n, Cl n ⊆ U → ∃ n, Cl n ⊆ U := by
    intro U hU h
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => Cl n \ U) (fun n => sdiff_subset_sdiff_left (hClanti n.le_succ))
      (fun n => by
        obtain ⟨x, hx, hxU⟩ := not_subset.1 (hcon n)
        exact ⟨x, hx, hxU⟩)
      ((hClc 0).diff hU) (fun n => isClosed_closure.sdiff hU)
    have hz' := mem_iInter.1 hz
    exact (hz' 0).2 (h (mem_iInter.2 fun n => (hz' n).1))
  refine ⟨⋂ n, Cl n, (iInter_subset _ 0).trans (hClK 0), ?_, ?_, ?_, ?_⟩
  · intro U V hU hV hsub hCU hCV
    by_contra hcon
    set C := ⋂ n, Cl n with hC
    have hCc : IsCompact C :=
      (hClc 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) (iInter_subset _ 0)
    have hdis : ∀ w ∈ C, w ∈ U → w ∉ V := fun w hw hu hv => hcon ⟨w, hw, hu, hv⟩
    have e1 : C ∩ U = C \ V := Subset.antisymm (fun w h => ⟨h.1, hdis w h.1 h.2⟩)
      fun w h => ⟨h.1, (hsub h.1).resolve_right h.2⟩
    have e2 : C ∩ V = C \ U := Subset.antisymm (fun w h => ⟨h.1, fun hu => hdis w h.1 hu h.2⟩)
      fun w h => ⟨h.1, (hsub h.1).resolve_left h.2⟩
    obtain ⟨U', V', hU', hV', h1, h2, hd⟩ := SeparatedNhds.of_isCompact_isCompact
      (e1 ▸ hCc.diff hV) (e2 ▸ hCc.diff hU)
      (disjoint_left.2 fun w a b => hdis w a.1 a.2 b.2)
    have hCUV : C ⊆ U' ∪ V' := fun w hw =>
      (hsub hw).imp (fun h => h1 ⟨hw, h⟩) (fun h => h2 ⟨hw, h⟩)
    obtain ⟨n, hn⟩ := hfin (U' ∪ V') (hU'.union hV') hCUV
    obtain ⟨x, hx⟩ := hCU
    obtain ⟨y, hy⟩ := hCV
    obtain ⟨z, -, hzU, hzV⟩ := hClp n U' V' hU' hV' hn
      ⟨x, mem_iInter.1 hx.1 n, h1 hx⟩ ⟨y, mem_iInter.1 hy.1 n, h2 hy⟩
    exact disjoint_left.1 hd hzU hzV
  · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Cl
      (fun n => hClanti n.le_succ) (fun n => ((hSne n).image _).closure) (hClc 0)
      (fun n => isClosed_closure)
  · intro z hz W hW ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨_, hxW, t, htS, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hz n) W hW
    refine ⟨t, htS.1, ?_, hxW⟩
    have := mem_ball.1 htS.2
    rw [Real.dist_eq] at this
    exact this.trans hn
  · intro hsub
    have hne : (⋂ n, Cl n).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Cl
        (fun n => hClanti n.le_succ) (fun n => ((hSne n).image _).closure) (hClc 0)
        (fun n => isClosed_closure)
    obtain ⟨z, hz⟩ := hne
    refine ⟨z, hz, tendsto_nhds.2 fun U hU hzU => ?_⟩
    obtain ⟨n, hn⟩ := hfin U hU fun w hw => hsub hw hz ▸ hzU
    refine mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds t₀ (hpos n))) fun t h => ?_
    exact hn (subset_closure (mem_image_of_mem _ h))

/-- A point of the unit circle is not sent into the outer region. -/
theorem circle_out {M : OuterObservation} (hM : M.good) {v : ℂ} (hv : ‖v‖ = 1) :
    M.diskChart (pt v) ∉ M.region := by
  intro h
  obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := (chart_extended hM).1.2.2.1.surjOn h
  have hu1 := mem_ball_zero_iff.1 hu
  set k : ℂ → ℂ := fun w => value (M.diskChart (pt w)) with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := fun w hw =>
    ((chart_extended hM).1.2.2.2.2 w (mem_image_of_mem _ hw)
      (chart_ne hM hw)).differentiableWithinAt
  have hki : InjOn k (ball 0 1) := fun x hx y hy h => by
    refine chart_inj hM hx hy ?_
    show M.diskChart (pt x) = M.diskChart (pt y)
    rw [← pt_value (chart_ne hM hx), ← pt_value (chart_ne hM hy)]
    exact congrArg pt h
  set δ := (1 - ‖u‖) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hsub : ball u δ ⊆ ball 0 1 := fun w hw => by
    rw [mem_ball_zero_iff]
    have h1 := norm_le_norm_add_norm_sub' w u
    have h2 := mem_ball_iff_norm.1 hw
    linarith
  have hW : IsOpen (pt '' (k '' ball u δ)) := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_image isOpen_ball hkd hki isOpen_ball hsub)
  have hcl : ContinuousOn M.diskChart (pt '' closedBall 0 1) := by
    refine (chart_extended hM).2.mono ?_
    have e' : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
    rw [← e']
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hvc : pt v ∈ pt '' closedBall (0:ℂ) 1 :=
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv.le)
  have htend : Tendsto (fun t : ℝ => M.diskChart (pt ((t:ℂ) * v))) (𝓝[Ioo 0 1] 1)
      (𝓝 (M.diskChart (pt v))) := by
    refine (hcl _ hvc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun t : ℝ => pt ((t:ℂ) * v) :=
        OnePoint.continuous_coe.comp (by fun_prop)
      have h1 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo (0:ℝ) 1))
      simpa using h1
    · refine eventually_mem_nhdsWithin.mono fun t ht => mem_image_of_mem _ ?_
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1, hv, mul_one]
      exact ht.2.le
  have hy : M.diskChart (pt v) ∈ pt '' (k '' ball u δ) := by
    refine ⟨k u, mem_image_of_mem _ (mem_ball_self hδ0), ?_⟩
    rw [hk]
    exact (pt_value (chart_ne hM hu)).trans e
  have hev : ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) 1] 1, ‖(t:ℂ) * v‖ > ‖u‖ + δ := by
    have : Tendsto (fun t : ℝ => ‖(t:ℂ) * v‖) (𝓝 1) (𝓝 ‖((1:ℝ):ℂ) * v‖) :=
      (by fun_prop : Continuous fun t : ℝ => ‖(t:ℂ) * v‖).tendsto 1
    rw [ofReal_one, one_mul, hv] at this
    exact (this.eventually_const_lt (by rw [hδ]; linarith)).filter_mono nhdsWithin_le_nhds
  have : NeBot (𝓝[Ioo (0:ℝ) 1] 1) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  obtain ⟨t, ⟨htW, htn⟩, htI⟩ := ((htend.eventually (hW.mem_nhds hy)).and hev |>.and
    eventually_mem_nhdsWithin).exists
  obtain ⟨_, ⟨w, hw, rfl⟩, ew⟩ := htW
  have htv : (t:ℂ) * v ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htI.1, hv,
      mul_one]
    exact htI.2
  have : w = (t:ℂ) * v := chart_inj hM (hsub hw) htv
    ((pt_value (chart_ne hM (hsub hw))).symm.trans ew)
  rw [← this] at htn
  have h1 := norm_le_norm_add_norm_sub' w u
  have h2 := mem_ball_iff_norm.1 hw
  linarith

variable {M : OuterObservation} {S : Curve} {L : ℝ} {f : ℂ → ℂ}

/-- The boundary values of the cut map are not constant on any arc of the inner circle. -/
theorem inner_noarc (hM : M.good) (h : RingData (chartSet M S) L f) {a b : ℝ} (hab : a < b)
    (y : Sph) : ¬ ∀ t ∈ Ioo a b,
      M.diskChart (pt (f ((Real.exp (-L) : ℂ) * exp ((t:ℂ) * I)))) = y := by
  intro hcon
  set r := Real.exp (-L) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := h.lt_one
  have hrc : (r:ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  set E : ℝ → ℂ := fun t => (r:ℂ) * exp ((t:ℂ) * I) with hE
  have hEn : ∀ t, ‖E t‖ = r := fun t => by
    rw [hE, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hK : ∀ t, f (E t) ∈ chartSet M S := fun t =>
    h.inner (mem_sphere_zero_iff_norm.2 (hEn t))
  set m := (a + b) / 2 with hm
  have hmI : m ∈ Ioo a b := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  set c := f (E m) with hc
  have hfc : ∀ t ∈ Ioo a b, f (E t) = c := fun t ht =>
    chart_inj hM (hK t).1 (hK m).1 ((hcon t ht).trans (hcon m hmI).symm)
  set ζ : ℂ := exp (-((m:ℂ) * I)) with hζ
  have hζ1 : ‖ζ‖ = 1 := by
    rw [hζ, ← neg_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  obtain ⟨δ₁, hδ₁, harg⟩ : ∃ δ₁ > 0, ∀ w : ℂ, ‖w - 1‖ < δ₁ → |arg w| < (b - a) / 2 := by
    have hc1 : ContinuousAt arg 1 := continuousAt_arg (by simp [mem_slitPlane_iff])
    obtain ⟨d, hd, H⟩ := Metric.continuousAt_iff.1 hc1 ((b - a) / 2) (by linarith)
    refine ⟨d, hd, fun w hw => ?_⟩
    have := H (show dist w 1 < d by rwa [dist_eq_norm])
    rwa [arg_one, Real.dist_eq, sub_zero] at this
  set δ := min (1 - r) δ₁ / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min (by linarith) hδ₁)
  have hδr : δ < 1 - r := by
    have := min_le_left (1 - r) δ₁
    rw [hδ]; linarith
  have hδ1 : δ < δ₁ := by
    have := min_le_right (1 - r) δ₁
    rw [hδ]; linarith [lt_min (show 0 < 1 - r by linarith) hδ₁]
  have hlow : ∀ v ∈ ball ζ δ, r < ‖v‖ := fun v hv => by
    have h1 := norm_le_norm_add_norm_sub v ζ
    have h2 := mem_ball_iff_norm.1 hv
    rw [norm_sub_rev] at h1
    rw [hζ1] at h1
    linarith [norm_sub_rev v ζ]
  have hn : ∀ v : ℂ, ‖(r:ℂ) / v‖ = r / ‖v‖ := fun v => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hAnn : MapsTo (fun v => (r:ℂ) / v) (ball 0 1 ∩ ball ζ δ) (Ann r 1) := by
    intro v hv
    have h1 := hlow v hv.2
    have h2 := mem_ball_zero_iff.1 hv.1
    have hv0 : 0 < ‖v‖ := hr0.trans h1
    refine ⟨?_, ?_⟩
    · rw [hn, lt_div_iff₀ hv0]; nlinarith
    · rw [hn, div_lt_one hv0]; exact h1
  have hcAnn : MapsTo (fun v => (r:ℂ) / v) (closedBall 0 1 ∩ ball ζ δ) (cAnn r) := by
    intro v hv
    have h1 := hlow v hv.2
    have h2 := mem_closedBall_zero_iff.1 hv.1
    have hv0 : 0 < ‖v‖ := hr0.trans h1
    refine ⟨?_, ?_⟩
    · rw [hn, le_div_iff₀ hv0]; nlinarith
    · rw [hn, div_le_one hv0]; exact h1.le
  have hv0 : ∀ v ∈ ball ζ δ, v ≠ 0 := fun v hv => norm_pos_iff.1 (hr0.trans (hlow v hv))
  refine IGBlueprint.Lib.N74_1Bdry.not_const_on_arc (F := fun v => f ((r:ℂ) / v)) (ζ := ζ)
    (δ := δ) ?_ ?_ hζ1 hδ0 ?_ c ?_
  · refine h.diff.comp (fun v hv => ?_) hAnn
    exact ((differentiableAt_const _).div differentiableAt_id (hv0 v hv.2)).differentiableWithinAt
  · intro x hx y' hy e
    have := h.bij.injOn (hAnn hx) (hAnn hy) e
    rw [div_eq_div_iff (hv0 x hx.2) (hv0 y' hy.2)] at this
    exact (mul_left_cancel₀ hrc this).symm
  · refine h.cont.comp (fun v hv => ?_) hcAnn
    exact ((continuousAt_const).div continuousAt_id (hv0 v hv.2)).continuousWithinAt
  · intro v hv1 hv
    set w := v / ζ with hw
    have hw1 : ‖w‖ = 1 := by rw [hw, norm_div, hv1, hζ1, div_one]
    have hwd : ‖w - 1‖ < δ₁ := by
      have : w - 1 = (v - ζ) / ζ := by rw [hw, sub_div, div_self hζ0]
      rw [this, norm_div, hζ1, div_one]
      exact (mem_ball_iff_norm.1 hv).trans hδ1
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = arg w := ⟨_, rfl⟩
    have ha := abs_lt.1 (harg w hwd)
    rw [← hθ] at ha
    have hwe : exp ((θ : ℂ) * I) = w := by
      have := norm_mul_exp_arg_mul_I w
      rwa [hw1, ofReal_one, one_mul, ← hθ] at this
    have hve : (r:ℂ) / v = E (m - θ) := by
      have hv' : v = w * ζ := by rw [hw, div_mul_cancel₀ _ hζ0]
      rw [hv', ← hwe, hζ, hE]
      simp only
      rw [← exp_add, div_eq_mul_inv, ← exp_neg]
      congr 2
      push_cast
      ring
    show f ((r:ℂ) / v) = c
    rw [hve]
    exact hfc _ ⟨by rw [hm]; linarith [ha.2], by rw [hm]; linarith [ha.1]⟩

/-- The boundary values of the cut map are not constant on any arc of the outer circle. -/
theorem outer_noarc (hM : M.good) (h : RingData (chartSet M S) L f) {a b : ℝ} (hab : a < b)
    (y : Sph) : ¬ ∀ t ∈ Ioo a b, M.diskChart (pt (f (exp ((t:ℂ) * I)))) = y := by
  intro hcon
  set E : ℝ → ℂ := fun t => exp ((t:ℂ) * I) with hE
  have hE1 : ∀ t, E t ∈ sphere (0:ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t)
  have hsc : sphere (0:ℂ) 1 ⊆ cAnn (Real.exp (-L)) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ h.lt_one.le, hz.le⟩
  set A := (fun t => f (E t)) '' Ioo a b with hA
  have hAs : A ⊆ sphere (0:ℂ) 1 := image_subset_iff.2 fun t _ => h.circle.mapsTo (hE1 t)
  have hAc : IsPreconnected A := isPreconnected_Ioo.image _
    (h.cont.comp (by fun_prop : Continuous E).continuousOn fun t _ => hsc (hE1 t))
  set m := (a + b) / 2 with hm
  set d := min ((b - a) / 4) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hd4 : d ≤ (b - a) / 4 := min_le_left _ _
  have hd1 : d ≤ 1 := min_le_right _ _
  have h1 : m ∈ Ioo a b := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have h2 : m + d ∈ Ioo a b := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have hne : f (E m) ≠ f (E (m + d)) := by
    intro e
    have e' := h.circle.injOn (hE1 _) (hE1 _) e
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 e'
    have : ((m:ℝ) : ℂ) * I = ((m + d + k * (2 * Real.pi) : ℝ) : ℂ) * I := by
      rw [hk]; push_cast; ring
    have hr := ofReal_injective (mul_right_cancel₀ I_ne_zero this)
    have hπ := Real.pi_gt_three
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
    · rw [hk0, Int.cast_zero, zero_mul] at hr; linarith
    · have : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  obtain ⟨c, e, hce, harc⟩ := sphere_arc one_pos hAs hAc (mem_image_of_mem _ h1)
    (mem_image_of_mem _ h2) hne
  refine IGBlueprint.Lib.ArcNonconstancy.not_const_on_arc (chart_extended hM) hce y fun t ht => ?_
  obtain ⟨s, hs, es⟩ := harc t ht
  rw [ofReal_one, one_mul] at es
  show M.diskChart (pt (exp ((t:ℂ) * I))) = y
  rw [← es]
  exact hcon s hs

/-- **The lift of a crossing.** `γ` starts on the stub, runs in the region between the stub and the
outer lines and ends on the outer frontier. It lifts to the closed strip of the cut. -/
theorem lift_path (hM : M.good) (hF : stubFill S ⊆ M.region) (h : RingData (chartSet M S) L f)
    {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1))
    (hopen : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∈ M.region \ stubFill S) (h0 : γ 0 ∈ stubFill S)
    (h1 : γ 1 ∉ M.region) :
    ∃ β : ℝ → ℂ, Continuous β ∧
      (∀ t ∈ Icc (0:ℝ) 1, cutMap M L f (pt (exp (β t - (L:ℂ)))) = γ t) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, (β t).re ∈ Ioo 0 L) ∧ (β 0).re = 0 ∧ (β 1).re = L := by
  set r := Real.exp (-L) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := h.lt_one
  set G : ℂ → Sph := fun z => M.diskChart (pt (f z)) with hG
  have hcAc : IsCompact (cAnn r) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hAc : Ann r 1 ⊆ cAnn r := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hfcl : MapsTo f (cAnn r) (closedBall 0 1) := by
    intro z hz
    have hz' : z ∈ closure (Ann r 1) := by
      have h1 : pt z ∈ closure (pt '' Ann r 1) := by
        rw [closure_ring hr0 hr1]; exact mem_image_of_mem _ hz
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    have := (h.cont.mono (closure_minimal hAc hcAc.isClosed)).image_closure
      (mem_image_of_mem f hz')
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact closure_mono (image_subset_iff.2 (show Ann r 1 ⊆ f ⁻¹' ball 0 1 from
      fun w hw => (h.bij.mapsTo hw).1)) this
  have hcl : ContinuousOn M.diskChart (pt '' closedBall 0 1) := by
    refine (chart_extended hM).2.mono ?_
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hGc : ContinuousOn G (cAnn r) :=
    hcl.comp (OnePoint.continuous_coe.comp_continuousOn h.cont)
      fun z hz => mem_image_of_mem _ (hfcl hz)
  have hGin : ∀ z ∈ Ann r 1, G z ∈ M.region \ stubFill S := fun z hz => by
    rw [← image_chart hM hF]
    exact mem_image_of_mem _ (h.bij.mapsTo hz)
  have hGinj : InjOn G (Ann r 1) := fun x hx y hy e =>
    h.bij.injOn hx hy (chart_inj hM (h.bij.mapsTo hx).1 (h.bij.mapsTo hy).1 e)
  have hGsur : SurjOn G (Ann r 1) (M.region \ stubFill S) := by
    intro w hw
    rw [← image_chart hM hF] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨z, hz, rfl⟩ := h.bij.surjOn hu
    exact ⟨z, hz, rfl⟩
  have hGout : ∀ z : ℂ, ‖z‖ = 1 → G z ∉ M.region := fun z hz =>
    circle_out hM (mem_sphere_zero_iff_norm.1 (h.circle.mapsTo (mem_sphere_zero_iff_norm.2 hz)))
  have hGinner : ∀ z : ℂ, ‖z‖ = r → G z ∈ stubFill S := fun z hz =>
    (h.inner (mem_sphere_zero_iff_norm.2 hz)).2
  have htri : ∀ z ∈ cAnn r, z ∈ Ann r 1 ∨ ‖z‖ = r ∨ ‖z‖ = 1 := by
    intro z hz
    rcases hz.1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl h1.symm)
    rcases hz.2.eq_or_lt with h2 | h2
    · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h1, h2⟩
  set φ : ℝ → ℂ := fun t => Function.invFunOn G (Ann r 1) (γ t) with hφ
  have hφA : ∀ t ∈ Ioo (0:ℝ) 1, φ t ∈ Ann r 1 ∧ G (φ t) = γ t := fun t ht =>
    ⟨Function.invFunOn_mem (hGsur (hopen t ht)), Function.invFunOn_eq (hGsur (hopen t ht))⟩
  -- the cluster values at a time lie over the point of that time
  have hval : ∀ t₀ ∈ Icc (0:ℝ) 1, ∀ ψ : ℝ → ℂ, (∀ t ∈ Ioo (0:ℝ) 1, ψ t ∈ cAnn r ∧ G (ψ t) = γ t) →
      ∀ z ∈ cAnn r, (∀ W ∈ 𝓝 z, ∀ ε > 0, ∃ t ∈ Ioo (0:ℝ) 1, |t - t₀| < ε ∧ ψ t ∈ W) →
      G z = γ t₀ := by
    intro t₀ ht₀ ψ hψ z hz hcl'
    by_contra hne
    obtain ⟨U, V, hU, hV, hzU, htV, hd⟩ := t2_separation hne
    have h1 : ∀ᶠ t in 𝓝[Icc 0 1] t₀, γ t ∈ V := (hγ t₀ ht₀).eventually (hV.mem_nhds htV)
    obtain ⟨ε, hε, h1'⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have h2 : ∀ᶠ w in 𝓝[cAnn r] z, G w ∈ U := (hGc z hz).eventually (hU.mem_nhds hzU)
    obtain ⟨W, hW, h2'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
    obtain ⟨t, htI, htd, htW⟩ := hcl' W hW ε hε
    have a : G (ψ t) ∈ U := h2' ⟨htW, (hψ t htI).1⟩
    have b : γ t ∈ V := h1' ⟨by rwa [mem_ball, Real.dist_eq], Ioo_subset_Icc_self htI⟩
    exact disjoint_left.1 hd a ((hψ t htI).2 ▸ b)
  have hφm : MapsTo φ (Ioo 0 1) (cAnn r) := fun t ht => hAc (hφA t ht).1
  have hφ' : ∀ t ∈ Ioo (0:ℝ) 1, φ t ∈ cAnn r ∧ G (φ t) = γ t := fun t ht =>
    ⟨hφm ht, (hφA t ht).2⟩
  -- continuity inside
  have hφc : ContinuousOn φ (Ioo 0 1) := by
    intro t₀ ht₀
    have htI := Ioo_subset_Icc_self ht₀
    -- the cluster values at `t₀` are the single point `φ t₀`
    have key : ∀ x ∈ cAnn r, G x = γ t₀ → x = φ t₀ := by
      intro x hx e
      rcases htri x hx with h' | h' | h'
      · exact hGinj h' (hφA t₀ ht₀).1 (e.trans (hφA t₀ ht₀).2.symm)
      · exact absurd (e ▸ hGinner x h') (hopen t₀ ht₀).2
      · exact absurd (e ▸ (hopen t₀ ht₀).1) (hGout x h')
    refine tendsto_nhds.2 fun U hU hU0 => ?_
    by_contra hcon
    have hfr : ∃ᶠ t in 𝓝[Ioo 0 1] t₀, φ t ∈ cAnn r \ U := by
      refine (Filter.not_eventually.1 hcon).mp (eventually_mem_nhdsWithin.mono fun t ht h => ?_)
      exact ⟨hφm ht, h⟩
    obtain ⟨x, hx, hcx⟩ := (hcAc.diff hU).exists_mapClusterPt_of_frequently hfr
    refine hx.2 (key x hx.1 (hval t₀ htI φ hφ' x hx.1 fun W hW ε hε => ?_) ▸ hU0)
    have h1 := (mapClusterPt_iff_frequently.1 hcx) W hW
    have h2 : ∀ᶠ t in 𝓝[Ioo 0 1] t₀, t ∈ Ioo (0:ℝ) 1 ∧ |t - t₀| < ε := by
      refine eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds ?_)
      filter_upwards [ball_mem_nhds t₀ hε] with t ht
      rwa [mem_ball, Real.dist_eq] at ht
    obtain ⟨t, htW, htI', htd⟩ := (h1.and_eventually h2).exists
    exact ⟨t, htI', htd, htW⟩
  have hlim : ∀ t₀ ∈ Icc (0:ℝ) 1, t₀ = 0 ∨ t₀ = 1 →
      ∃ z ∈ cAnn r, G z = γ t₀ ∧ Tendsto φ (𝓝[Ioo 0 1] t₀) (𝓝 z) := by
    intro t₀ ht₀ hend
    obtain ⟨C, hCK, hCp, hCne, hCcl, hCt⟩ := tendsto_cluster hcAc hφm hφc ht₀
    have hCv : ∀ z ∈ C, G z = γ t₀ := fun z hz => hval t₀ ht₀ φ hφ' z (hCK hz) (hCcl z hz)
    have hsub : C.Subsingleton := by
      intro x hx y hy
      by_contra hne
      rcases hend with rfl | rfl
      · have hCs : C ⊆ sphere 0 r := fun z hz => by
          rw [mem_sphere_zero_iff_norm]
          rcases htri z (hCK hz) with h' | h' | h'
          · exact absurd (hCv z hz ▸ h0) (hGin z h').2
          · exact h'
          · exact absurd (hF (hCv z hz ▸ h0)) (hGout z h')
        obtain ⟨a, b, hab, harc⟩ := sphere_arc hr0 hCs hCp hx hy hne
        exact inner_noarc hM h hab (γ 0) fun t ht => hCv _ (harc t ht)
      · have hCs : C ⊆ sphere 0 1 := fun z hz => by
          rw [mem_sphere_zero_iff_norm]
          rcases htri z (hCK hz) with h' | h' | h'
          · exact absurd (hCv z hz ▸ (hGin z h').1) h1
          · exact absurd (hF (hCv z hz ▸ hGinner z h')) h1
          · exact h'
        obtain ⟨a, b, hab, harc⟩ := sphere_arc one_pos hCs hCp hx hy hne
        refine outer_noarc hM h hab (γ 1) fun t ht => ?_
        have := hCv _ (harc t ht)
        rwa [ofReal_one, one_mul] at this
    obtain ⟨z, hz, ht⟩ := hCt hsub
    exact ⟨z, hCK hz, hCv z hz, ht⟩
  obtain ⟨z0, hz0, hv0, ht0⟩ := hlim 0 (left_mem_Icc.2 zero_le_one) (Or.inl rfl)
  obtain ⟨z1, hz1, hv1, ht1⟩ := hlim 1 (right_mem_Icc.2 zero_le_one) (Or.inr rfl)
  set ψ : ℝ → ℂ := fun t => if t ≤ 0 then z0 else if t < 1 then φ t else z1 with hψ
  have hψI : ∀ t ∈ Ioo (0:ℝ) 1, ψ t = φ t := fun t ht => by
    rw [hψ]; simp only [if_neg ht.1.not_ge, if_pos ht.2]
  have hψ0 : ψ 0 = z0 := by rw [hψ]; simp
  have hψ1 : ψ 1 = z1 := by
    rw [hψ]; simp only [if_neg (by norm_num : ¬(1:ℝ) ≤ 0), lt_irrefl, if_false]
  have hψc : ContinuousOn ψ (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | htp
    · refine (continuousWithinAt_inter (Iio_mem_nhds zero_lt_one)).1 ?_
      have e : Icc (0:ℝ) 1 ∩ Iio 1 = insert 0 (Ioo 0 1) := by
        rw [Ioo_insert_left zero_lt_one]
        exact Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
      rw [e, continuousWithinAt_insert_self]
      show Tendsto ψ _ (𝓝 (ψ 0))
      rw [hψ0]
      exact ht0.congr' (eventually_mem_nhdsWithin.mono fun x hx => (hψI x hx).symm)
    rcases ht.2.eq_or_lt with rfl | ht1'
    · refine (continuousWithinAt_inter (Ioi_mem_nhds zero_lt_one)).1 ?_
      have e : Icc (0:ℝ) 1 ∩ Ioi 0 = insert 1 (Ioo 0 1) := by
        rw [Ioo_insert_right zero_lt_one]
        exact Set.ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
      rw [e, continuousWithinAt_insert_self]
      show Tendsto ψ _ (𝓝 (ψ 1))
      rw [hψ1]
      exact ht1.congr' (eventually_mem_nhdsWithin.mono fun x hx => (hψI x hx).symm)
    have hI : Ioo (0:ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds htp ht1'
    refine ((hφc.continuousAt hI).congr ?_).continuousWithinAt
    exact mem_of_superset hI fun x hx => (hψI x hx).symm
  have hψm : ∀ t ∈ Icc (0:ℝ) 1, ψ t ∈ cAnn r ∧ G (ψ t) = γ t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | htp
    · rw [hψ0]; exact ⟨hz0, hv0⟩
    rcases ht.2.eq_or_lt with rfl | ht1'
    · rw [hψ1]; exact ⟨hz1, hv1⟩
    rw [hψI t ⟨htp, ht1'⟩]; exact hφ' t ⟨htp, ht1'⟩
  have hψ0' : ∀ t : unitInterval, ψ t ≠ 0 := fun t =>
    norm_pos_iff.1 (hr0.trans_le (hψm t t.2).1.1)
  haveI : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  haveI : ContractibleSpace unitInterval :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨l, hlc, hle⟩ := IGBlueprint.Lib.N27_5.exists_continuous_log
    (fun t : unitInterval => ψ t) hψc.restrict hψ0'
  set β : ℝ → ℂ := fun t => l (projIcc 0 1 zero_le_one t) + (L:ℂ) with hβ
  have hβe : ∀ t ∈ Icc (0:ℝ) 1, exp (β t - (L:ℂ)) = ψ t := fun t ht => by
    rw [hβ]
    simp only [add_sub_cancel_right]
    rw [hle, projIcc_of_mem _ ht]
  have hre : ∀ t ∈ Icc (0:ℝ) 1, (β t).re = Real.log ‖ψ t‖ + L := fun t ht => by
    rw [← hβe t ht, norm_exp, Real.log_exp, sub_re, ofReal_re]
    ring
  have hlr : Real.log r = -L := by rw [hr, Real.log_exp]
  refine ⟨β, (hlc.comp continuous_projIcc).add continuous_const, fun t ht => ?_,
    fun t ht => ?_, ?_, ?_⟩
  · rw [hβe t ht, ← (hψm t ht).2]
    have hfc : closure (pt '' AnnularCut.ring L) = pt '' cAnn r := closure_ring hr0 hr1
    unfold cutMap
    rw [if_pos (hfc.symm ▸ mem_image_of_mem _ (hψm t ht).1), value_pt]
  · have htI := Ioo_subset_Icc_self ht
    have hA : ψ t ∈ Ann r 1 := (hψI t ht).symm ▸ (hφA t ht).1
    have hp : 0 < ‖ψ t‖ := hr0.trans hA.1
    have a := Real.log_lt_log hr0 hA.1
    have b := Real.log_neg hp hA.2
    rw [hre t htI]
    exact ⟨by linarith, by linarith⟩
  · have h00 := left_mem_Icc.2 (zero_le_one' ℝ)
    have : ‖ψ 0‖ = r := by
      rw [hψ0]
      rcases htri z0 hz0 with h' | h' | h'
      · exact absurd (hv0 ▸ h0) (hGin z0 h').2
      · exact h'
      · exact absurd (hF (hv0 ▸ h0)) (hGout z0 h')
    rw [hre 0 h00, this, hlr, neg_add_cancel]
  · have h11 := right_mem_Icc.2 (zero_le_one' ℝ)
    have : ‖ψ 1‖ = 1 := by
      rw [hψ1]
      rcases htri z1 hz1 with h' | h' | h'
      · exact absurd (hv1 ▸ (hGin z1 h').1) h1
      · exact absurd (hF (hv1 ▸ hGinner z1 h')) h1
      · exact h'
    rw [hre 1 h11, this, Real.log_one, zero_add]

end IGBlueprint.Lib.N78_CrossLift
