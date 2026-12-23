import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N43_2FinLate

/-!
# `follows_edge` of node 79.1, the data at a contact: the turn of a ray near its landing

The turn of a ray is read with a principal value, so it is a lift of the arguments of the secants only between near times.
`late_secants`: when the ray lands at a point which is not its seed, it is such a lift on all late times. `late_clock`: the clock of a path which
runs along the ray up to the landing goes through all late times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedWgt

open IGBlueprint IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N43_2Fin (mem_late)

/-- On times where the logarithm stays in a small ball, the turn is a lift of the arguments of the secants. -/
theorem proj_secants : ∃ r > 0, ∀ {a : Passage}, LogArc a.I a.pos → a.arg = logSecants a.I a.pos → ∀ (z c : ℂ) {J : Set ℝ}, J ⊆ a.I →
    (∀ t ∈ J, dist (a.pos t) c < r) → liftedSecants J (a.project z).pos (a.project z).arg := by
  obtain ⟨ε, hε, hpos⟩ := exp_slope_pos
  refine ⟨ε / 3, by linarith, ?_⟩
  intro a ha harg z c J hJ hrad
  have h := ha.spec.1
  rw [← harg] at h
  have hcJ : ContinuousOn a.pos J := ha.cont.mono hJ
  have hsub : secantDomain J ⊆ secantDomain a.I := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
  let d := fun p : ℝ × ℝ => a.pos p.2 - a.pos p.1
  let q := fun p => (Complex.exp (d p) - 1) / d p
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => a.pos p.1) (secantDomain J) := hcJ.comp continuousOn_fst fun p hp => hp.1
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => a.pos p.2) (secantDomain J) := hcJ.comp continuousOn_snd fun p hp => hp.2.1
  have hdc : ContinuousOn d (secantDomain J) := hc2.sub hc1
  have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d p ≠ 0 :=
    sub_ne_zero.2 fun he => hp.2.2.ne' (ha.inj (hJ hp.2.1) (hJ hp.1) he)
  have hdlt (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : ‖d p‖ < ε := by
    calc
      ‖d p‖ ≤ dist (a.pos p.2) c + dist (a.pos p.1) c := by
        simpa [d, dist_eq_norm, norm_sub_rev] using dist_triangle (a.pos p.2) c (a.pos p.1)
      _ < ε := by linarith [hrad p.2 hp.2.1, hrad p.1 hp.1]
  have hqc : ContinuousOn q (secantDomain J) :=
    ((Complex.continuous_exp.comp_continuousOn hdc).sub continuousOn_const).div hdc hdne
  have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q p).re := hpos _ (hdlt p hp) (hdne p hp)
  have hqarg : ContinuousOn (fun p => (q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (a.project z).arg p.1 p.2 = a.arg p.1 p.2 + ((a.pos p.1).im + (q p).arg) := by
    have : a.pos p.1 ≠ a.pos p.2 := fun he => hdne p hp (sub_eq_zero.2 he.symm)
    simp [Passage.project, expTurn, q, d, this]
  refine ⟨((h.1.mono hsub).add ((Complex.continuous_im.comp_continuousOn hc1).add hqarg)).congr hrewrite, fun p hp => ?_⟩
  rw [hrewrite p hp]
  have heq : (a.project z).pos p.2 - (a.project z).pos p.1 = d p * (Complex.exp (a.pos p.1) * q p) := by
    change Complex.exp (a.pos p.2) + z - (Complex.exp (a.pos p.1) + z) = _
    have hne := hdne p hp
    dsimp only [d, q] at hne ⊢
    rw [Complex.exp_sub]
    field_simp [hne, Complex.exp_ne_zero]
    ring
  rw [heq]
  have hqne : q p ≠ 0 := fun he => by simpa [he] using hqpos p hp
  exact argOf_product (h.2 p (hsub hp))
    (argOf_product (argOf_exp_im _) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)

variable {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ} {j : ℤ}

/-- **The turn of a ray at late times.** -/
theorem late_secants (h : Fine (around U z) γ) {x : ℂ} (hx : x ≠ z)
    (hl : Tendsto (Passage.fromRay U z γ p θ j).pos (late (Alive (around U z) γ)) (𝓝 x)) :
    ∃ a ∈ Alive (around U z) γ, liftedSecants (Alive (around U z) γ ∩ Ioi a) (Passage.fromRay U z γ p θ j).pos (Passage.fromRay U z γ p θ j).arg := by
  set V := around U z with hV
  have hne : (Alive V γ).Nonempty := ⟨_, endTime_alive 0⟩
  have hA := h.logArc j
  set v : ℝ → ℂ := deck j ∘ Ray.logPath V γ with hv
  obtain ⟨r, hr, hsec⟩ := proj_secants
  have hpos : ∀ t ∈ Alive V γ, Complex.exp (v t) = (Passage.fromRay U z γ p θ j).pos t - z := fun t _ => (add_sub_cancel_right _ z).symm
  have hxz : x - z ≠ 0 := sub_ne_zero.2 hx
  -- a branch of the logarithm near `x - z`
  set w := x - z with hw
  have hslit : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  have hlog : Tendsto (fun t => Complex.log (((Passage.fromRay U z γ p θ j).pos t - z) / w)) (late (Alive V γ)) (𝓝 0) := by
    have h1 : Tendsto (fun t => ((Passage.fromRay U z γ p θ j).pos t - z) / w) (late (Alive V γ)) (𝓝 1) := by
      have := (hl.sub_const z).div_const w
      rwa [← hw, div_self hxz] at this
    have h2 := (continuousAt_clog hslit).tendsto.comp h1
    rwa [Complex.log_one] at h2
  have h1 : Tendsto (fun t => ((Passage.fromRay U z γ p θ j).pos t - z) / w) (late (Alive V γ)) (𝓝 1) := by
    have := (hl.sub_const z).div_const w
    rwa [← hw, div_self hxz] at this
  obtain ⟨a, ha, hsub⟩ := (mem_late hne).1 ((h1.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)).and (hlog.eventually (ball_mem_nhds 0 hr)))
  set J := Alive V γ ∩ Ioi a with hJ
  have hJc : IsPreconnected J := (ordConnected_alive.inter ordConnected_Ioi).isPreconnected
  have hvc : ContinuousOn v J := hA.cont.mono inter_subset_left
  have hpc : ContinuousOn (fun t => ((Passage.fromRay U z γ p θ j).pos t - z) / w) J :=
    ((Complex.continuous_exp.comp_continuousOn hvc).div_const w).congr fun t ht => by rw [← hpos t ht.1]; rfl
  have hlc : ContinuousOn (fun t => Complex.log (((Passage.fromRay U z γ p θ j).pos t - z) / w)) J :=
    hpc.clog fun t ht => (hsub ht).1
  -- the difference of the two logarithms is constant
  have hD : ∀ t ∈ J, Complex.exp (v t - Complex.log (((Passage.fromRay U z γ p θ j).pos t - z) / w)) = w := fun t ht => by
    have h3 : ((Passage.fromRay U z γ p θ j).pos t - z) / w ≠ 0 := Complex.slitPlane_ne_zero (hsub ht).1
    have h4 : (Passage.fromRay U z γ p θ j).pos t - z ≠ 0 := fun e => h3 (by rw [e, zero_div])
    rw [Complex.exp_sub, Complex.exp_log h3, hpos t ht.1]
    field_simp
  by_cases hJe : J.Nonempty
  swap
  · refine ⟨a, ha, ?_⟩
    have e : Alive V γ ∩ Ioi a = ∅ := not_nonempty_iff_eq_empty.1 hJe
    rw [e]
    exact ⟨fun q hq => absurd hq.1 (notMem_empty _), fun q hq => absurd hq.1 (notMem_empty _)⟩
  obtain ⟨t₀, ht₀⟩ := hJe
  set c := v t₀ - Complex.log (((Passage.fromRay U z γ p θ j).pos t₀ - z) / w) with hc
  have hconst : ∀ t ∈ J, v t - Complex.log (((Passage.fromRay U z γ p θ j).pos t - z) / w) = c := fun t ht => by
    have key : ∀ s ∈ J, ∃ m : ℤ, (v s - Complex.log (((Passage.fromRay U z γ p θ j).pos s - z) / w)) - c = m * (2 * π * Complex.I) := fun s hs => by
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hD s hs).trans (hD t₀ ht₀).symm)
      exact ⟨m, by rw [hm]; ring⟩
    have h5 : ((v t - Complex.log (((Passage.fromRay U z γ p θ j).pos t - z) / w)) - c).im =
        ((v t₀ - Complex.log (((Passage.fromRay U z γ p θ j).pos t₀ - z) / w)) - c).im :=
      connected_turn_constant hJc (Complex.continuous_im.comp_continuousOn ((hvc.sub hlc).sub continuousOn_const)) (fun s hs => by
        obtain ⟨m, hm⟩ := key s hs
        exact ⟨m, (congrArg Complex.im hm).trans (by simp [fullTurn])⟩) ht ht₀
    obtain ⟨m, hm⟩ := key t ht
    refine sub_eq_zero.1 (Complex.ext (by rw [hm]; simp) ?_)
    rw [h5, ← hc, sub_self]
  refine ⟨a, ha, hsec (a := Passage.logLine V γ p θ j) hA rfl z c inter_subset_left fun t ht => ?_⟩
  show dist (v t) c < r
  rw [dist_eq_norm, ← hconst t ht, sub_sub_cancel]
  simpa using (hsub ht).2

/-- **The clock at the end.** A path runs along a path `y` with the times `I` in an open set `O`, and its limit is not in `O`. Then its clock exceeds
every time in `I`, and `y` converges to the limit. -/
theorem late_clock {I : Set ℝ} {y x : ℝ → ℂ} {O : Set ℂ} {f : ℝ → ℝ} {u t : ℝ} {q : ℂ} (hI : I.OrdConnected) (hyc : ContinuousOn y I) (hyO : MapsTo y I O)
    (hO : q ∉ O) (hut : u < t) (hx : Tendsto x (𝓝[<] t) (𝓝 q)) (f1 : StrictMonoOn f (Ico u t)) (f2 : ContinuousOn f (Ico u t))
    (f3 : ∀ r ∈ Ico u t, f r ∈ I ∧ x r = y (f r)) :
    (∀ a ∈ I, ∃ r ∈ Ico u t, a < f r) ∧ (∀ r₀ ∈ Ico u t, ∀ s ∈ I, f r₀ ≤ s → ∃ r ∈ Ico r₀ t, f r = s) ∧ Tendsto y (late I) (𝓝 q) ∧
      Tendsto f (𝓝[<] t) (late I) := by
  have hu : u ∈ Ico u t := ⟨le_rfl, hut⟩
  have k1 : ∀ a ∈ I, ∃ r ∈ Ico u t, a < f r := by
    intro a ha
    by_contra hn
    push Not at hn
    have hbd : BddAbove (f '' Ico u t) := ⟨a, by rintro _ ⟨r, hr, rfl⟩; exact hn r hr⟩
    have hne : (f '' Ico u t).Nonempty := ⟨_, u, hu, rfl⟩
    set T := sSup (f '' Ico u t) with hT
    have hTI : T ∈ I := hI.out (f3 u hu).1 ha ⟨le_csSup hbd ⟨u, hu, rfl⟩, csSup_le hne (by rintro _ ⟨r, hr, rfl⟩; exact hn r hr)⟩
    have hf : Tendsto f (𝓝[<] t) (𝓝[I] T) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
        · obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne hb
          filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
          exact h1.trans_le (f1.monotoneOn hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le)
        · filter_upwards [Ioo_mem_nhdsLT hut] with s hs
          exact (le_csSup hbd ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩).trans_lt hb
      · filter_upwards [Ioo_mem_nhdsLT hut] with s hs using (f3 s ⟨hs.1.le, hs.2⟩).1
    have h2 : Tendsto x (𝓝[<] t) (𝓝 (y T)) := by
      refine ((hyc T hTI).tendsto.comp hf).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hut] with s hs using (f3 s ⟨hs.1.le, hs.2⟩).2.symm
    exact hO (tendsto_nhds_unique hx h2 ▸ hyO hTI)
  have k2 : ∀ r₀ ∈ Ico u t, ∀ s ∈ I, f r₀ ≤ s → ∃ r ∈ Ico r₀ t, f r = s := by
    intro r₀ h0 s hs hrs
    obtain ⟨r₁, h1, h2⟩ := k1 s hs
    have h3 : r₀ ≤ r₁ := by
      by_contra hn
      exact absurd (f1.monotoneOn h1 h0 (not_le.1 hn).le) (not_le.2 (hrs.trans_lt h2))
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc h3 (f2.mono fun w hw => ⟨h0.1.trans hw.1, hw.2.trans_lt h1.2⟩) ⟨hrs, h2.le⟩
    exact ⟨r, ⟨hr.1, hr.2.trans_lt h1.2⟩, e⟩
  have hne : I.Nonempty := ⟨_, (f3 u hu).1⟩
  refine ⟨k1, k2, fun N hN => ?_, fun N hN => ?_⟩
  · obtain ⟨l, hl, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hx hN)
    set r₀ := max u ((l + t) / 2) with hr₀
    have h0 : r₀ ∈ Ico u t := ⟨le_max_left _ _, max_lt hut (by have : l < t := hl; linarith)⟩
    refine (mem_late hne).2 ⟨f r₀, (f3 r₀ h0).1, fun s hs' => ?_⟩
    obtain ⟨r, hr, e⟩ := k2 r₀ h0 s hs'.1 (le_of_lt hs'.2)
    have hr' : r ∈ Ico u t := ⟨h0.1.trans hr.1, hr.2⟩
    have h1 : x r ∈ N := hs ⟨by have : l < t := hl; have := (le_max_right u ((l + t) / 2)).trans hr.1; linarith, hr.2⟩
    show y s ∈ N
    rwa [← e, ← (f3 r hr').2]
  · obtain ⟨a, ha, hs⟩ := (mem_late hne).1 hN
    obtain ⟨r, hr, h1⟩ := k1 a ha
    refine mem_map.2 ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs'
    have h2 : s ∈ Ico u t := ⟨hr.1.trans hs'.1.le, hs'.2⟩
    exact hs ⟨(f3 s h2).1, h1.trans (f1 hr h2 hs'.1)⟩

end IGBlueprint.Lib.N79_1FedWgt
