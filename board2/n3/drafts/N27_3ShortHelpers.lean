import IGBlueprint.Lib.N27_3PassageGeom
import IGBlueprint.Lib.N27_3Flattening
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N25_1RecordMeas

/-! Proof of `ShortHelpers k` (the confined-helper clause of Node 27.3) strictly from:
- `ShrinkingTrials k` (from `n27_1`),
- `PairFreshRule k` (first-contact rule and persistence for 2-ray ordinary families), and
- `RayLogRegular` (consistency, continuity, `geometricTo`, `simpleLiftTo`, nonzero tip, and
  continuous `tipLog` up to every compact exit level).

Key components:
1. `passage_of_rayLogRegular`: open downward-closed `a.I`, `a.pos t = (γ m).η t + z`, `a.localArc t`
   for every `t ∈ a.I` (via `logSecants` on open convex `secantDomain a.I` and `expTurn`),
   and prefix compact confinement (`∀ K ⊆ points U, IsCompact K → ∃ M ∈ a.I, ...`).
2. `ray_individual_min_endTime`: for fixed rational `T_q` and level `m`,
   `T x := min T_q (Ray.endTime V (γ x 0) m)` is a genuine `Ray.individual V P X T` stopping time
   (using `endTime ≤ t ↔ (history t m).η t ∉ points (exhauster V m)`).
3. Rational polygonal path connectivity `polyConn` inside
   `ball (posOf H s_q) ε_q \ posOf H '' [s_q - δ_q, s_q + δ_q]` and recursive `Nat.rec` selector
   `i_fn` measurable in `Ray.markedRecord V X T`.
4. `shortHelpers_of_hyps`: countable union over `(T_q, m, s_q, δ_q, ε_q, j₀, e)` combining
   `ShrinkingTrials`, `PairFreshRule`, `exists_flattening_of_localArc`, `exists_real_bank_of_local_line`,
   and `N27_3PassageGeom.agreesOn_max_extension`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint

/-- Exact pair-rule + persistence clause of Node 27.3, taken as an explicit hypothesis
so `N27_3ShortHelpers` can be built and verified independently of `N27_3PairRule`. -/
def PairFreshRule (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
    OrdinaryFamily b k P z θ h γ →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
      (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
      ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
        (a 0).matchedOut (a 1) k s t

/-- Per-ray pathwise regularity sufficient for `Passage.ray` to have open downward-closed `I`,
continuous/locally-simple `pos`, `localArc` at every live time, and prefix compact-set time bounds. -/
def RayLogRegular (V : Window) (γ : Ray) : Prop :=
  Ray.consistent (exhauster V) γ ∧
  (∀ m, γ m ∈ N20_0.planeCont ∧ Tendsto (γ m).η atBot (𝓝 0)) ∧
  (∀ m, (γ m).geometricTo (Ray.endTime V γ m)) ∧
  (∀ m, (γ m).simpleLiftTo (Ray.endTime V γ m)) ∧
  (∀ m, ∀ t ≤ Ray.endTime V γ m, (γ m).η t ≠ 0) ∧
  (∀ m, ContinuousOn (γ m).tipLog (Iic (Ray.endTime V γ m)))

/-! ### Part 1: Passage regularity from `RayLogRegular` -/

theorem endTime_strictMono_of_regular {V : Window} {γ : Ray}
    (hExh : Exhausts V (exhauster V)) (hreg : RayLogRegular V γ) :
    StrictMono (Ray.endTime V γ) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have hle_eta := N25_1.consistent_endTime_le_and_eta (hreg.1)
  have hle : Ray.endTime V γ m ≤ Ray.endTime V γ (m + 1) := (hle_eta m).1
  refine lt_of_le_of_ne hle fun heq => ?_
  set t := Ray.endTime V γ m
  have hstop_m := (hreg.1 m).1
  have hstop_m1 := (hreg.1 (m + 1)).1
  have hcl : (γ m).η t ∈ closure (points (exhauster V m)) := by
    have hcont : Continuous (γ m).η := (hreg.2.1 m).1.1.2
    have htend : Tendsto (fun n : ℕ => (γ m).η (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 ((γ m).η t)) := by
      have harg : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at harg
      exact hcont.continuousAt.tendsto.comp harg
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n => ?_)
    exact hstop_m.2.1 (t - 1 / ((n : ℝ) + 1)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  have hin : (γ m).η t ∈ points (exhauster V (m + 1)) := (hExh.1 m).2.2 hcl
  have heta_eq : (γ (m + 1)).η t = (γ m).η t := (hle_eta m).2 t le_rfl
  have hout : (γ (m + 1)).η t ∉ points (exhauster V (m + 1)) := by
    rw [heq]; exact hstop_m1.1
  exact hout (heta_eq ▸ hin)

theorem ray_live_open_downward {V : Window} {γ : Ray}
    (hExh : Exhausts V (exhauster V)) (hreg : RayLogRegular V γ) :
    IsOpen {t : ℝ | Ray.live V γ t} ∧ (∀ s t, s ≤ t → Ray.live V γ t → Ray.live V γ s) ∧
    (∀ t, Ray.live V γ t ↔ ∃ m, t < Ray.endTime V γ m) := by
  have hsm := endTime_strictMono_of_regular hExh hreg
  have hiff : ∀ t, Ray.live V γ t ↔ ∃ m, t < Ray.endTime V γ m := fun t =>
    ⟨fun ⟨m, hm⟩ => ⟨m + 1, hm.trans_lt (hsm (Nat.lt_succ_self m))⟩, fun ⟨m, hm⟩ => ⟨m, hm.le⟩⟩
  have hopen : IsOpen {t : ℝ | Ray.live V γ t} := by
    rw [show {t : ℝ | Ray.live V γ t} = ⋃ m : ℕ, Iio (Ray.endTime V γ m) by
      ext t; simp [hiff]]
    exact isOpen_iUnion fun _ => isOpen_Iio
  exact ⟨hopen, fun s t hst ⟨m, hm⟩ => ⟨m, hst.trans hm⟩, hiff⟩

theorem consistent_U_and_eta_of_regular {V : Window} {γ : Ray}
    (hExh : Exhausts V (exhauster V)) (hreg : RayLogRegular V γ) {m n : ℕ} (hmn : m ≤ n) :
    Ray.endTime V γ m ≤ Ray.endTime V γ n ∧
    (∀ t ≤ Ray.endTime V γ m, (γ n).η t = (γ m).η t ∧ (γ n).U t = (γ m).U t) := by
  induction hmn with
  | refl => exact ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | @step k hmk ih =>
    have hstep := N25_1.consistent_endTime_le_and_eta hreg.1 k
    have habs := (hreg.1 k).2
    have h0k : (0 : ℂ) ∈ points (exhauster V k) := (hExh.1 k).1.1
    have hTk : (γ (k + 1)).exitTime (exhauster V k) = Ray.endTime V γ k := by
      have hbdd : BddBelow {s | (γ (k + 1)).η s ∉ points (exhauster V k)} := by
        obtain ⟨M, hM⟩ := eventually_atBot.1 ((hreg.2.1 (k + 1)).2.eventually
          ((exhauster V k).isOpen.mem_nhds h0k))
        exact ⟨M, fun s hs => le_of_not_gt fun hlt => hs (hM s hlt.le)⟩
      have hle1 : Ray.endTime V γ k ≤ (γ (k + 1)).exitTime (exhauster V k) := by
        by_contra hlt; push_neg at hlt
        have hmem := (hreg.1 k).1.2.1 ((γ (k + 1)).exitTime (exhauster V k)) hlt
        have heq1 : (γ k).η (Ray.endTime V γ k) = (γ (k + 1)).η ((γ (k + 1)).exitTime (exhauster V k)) := by
          rw [← habs]; change (γ (k + 1)).η (min _ _) = _; rw [min_eq_left hlt.le]
        have heq2 : (γ k).η ((γ (k + 1)).exitTime (exhauster V k)) =
            (γ (k + 1)).η ((γ (k + 1)).exitTime (exhauster V k)) := by
          rw [← habs]; simp [PlaneRay.absolute]
        exact (hreg.1 k).1.1 (heq1 ▸ heq2 ▸ hmem)
      have hle2 : (γ (k + 1)).exitTime (exhauster V k) ≤ Ray.endTime V γ k := by
        refine csInf_le hbdd ?_
        have h1 : (γ k).η (Ray.endTime V γ k) ∉ points (exhauster V k) := (hreg.1 k).1.1
        rw [← hstep.2 (Ray.endTime V γ k) le_rfl] at h1
        exact h1
      exact le_antisymm hle2 hle1
    refine ⟨ih.1.trans hstep.1, fun t ht => ?_⟩
    have h1 := ih.2 t ht
    have h2_eta := hstep.2 t (ht.trans ih.1)
    have h2_U : (γ (k + 1)).U t = (γ k).U t := by
      rw [← habs]
      change (γ (k + 1)).U t = (γ (k + 1)).U (min ((γ (k + 1)).exitTime (exhauster V k)) t)
      rw [hTk, min_eq_right (ht.trans ih.1)]
    exact ⟨h2_eta.trans h1.1, h2_U.trans h1.2⟩

theorem logPath_eq_tipLog_of_le {V : Window} {γ : Ray}
    (hExh : Exhausts V (exhauster V)) (hreg : RayLogRegular V γ)
    {m : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime V γ m) :
    Ray.logPath V γ t = (γ m).tipLog t := by
  unfold Ray.logPath Ray.atClock
  set n := sInf {k | t ≤ Ray.endTime V γ k}
  have hn_le_m : n ≤ m := Nat.sInf_le ht
  have ht_le_n : t ≤ Ray.endTime V γ n := Nat.sInf_mem ⟨m, ht⟩
  have h1 : ((γ n).absolute t).tipLog t = (γ n).tipLog t := N29_1.tipLog_absolute le_rfl
  rw [h1]
  have hnm := consistent_U_and_eta_of_regular hExh hreg hn_le_m
  apply N29_1.tipLog_congr (hnm.2 t ht_le_n).2.symm
  unfold PlaneRay.trace
  ext w; simp only [mem_insert_iff, mem_image, mem_Iic]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, (hnm.2 s (hs.trans ht_le_n)).1.symm⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, (hnm.2 s (hs.trans ht_le_n)).1⟩

/-- Generalized `N29_1.logSecants_spec` for an open downward-closed interval `I ⊆ ℝ`. -/
theorem logSecants_spec_of_open_I {I : Set ℝ} {f : ℝ → ℂ}
    (hIo : IsOpen I) (hIdown : ∀ s t, s ≤ t → t ∈ I → s ∈ I) (hIne : I.Nonempty)
    (hfc : ContinuousOn f I) (hfi : InjOn f I) (hlo : Tendsto (Complex.re ∘ f) atBot atBot) :
    liftedSecants I f (logSecants I f) ∧
      ∀ t ∈ I, ∀ᶠ s in atBot, logSecants I f s t = (f t - f s).arg := by
  let D : Set (ℝ × ℝ) := secantDomain I
  let B : ℝ × ℝ → ℂ := fun p => f p.2 - f p.1
  have hDo : IsOpen D :=
    ((hIo.preimage continuous_fst).inter (hIo.preimage continuous_snd)).inter
      (isOpen_lt continuous_fst continuous_snd)
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hI_conv : Convex ℝ I := fun u hu v hv α β hα hβ hαβ =>
      hIdown _ (max u v) (by
        have h1 : α * u ≤ α * max u v := mul_le_mul_of_nonneg_left (le_max_left _ _) hα
        have h2 : β * v ≤ β * max u v := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
        calc α * u + β * v ≤ (α + β) * max u v := by linarith
          _ = max u v := by rw [hαβ, one_mul])
        (by rcases le_total u v with h | h <;> simp [max_eq_right, max_eq_left, h, hu, hv])
    refine ⟨hI_conv hx.1 hy.1 ha hb hab, hI_conv hx.2.1 hy.2.1 ha hb hab, ?_⟩
    change a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : 0 < b := by linarith
      simpa [← h] using mul_lt_mul_of_pos_left hy.2.2 hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 h) (mul_le_mul_of_nonneg_left hy.2.2.le hb)
  obtain ⟨t₀, ht₀⟩ := hIne
  have hDne : D.Nonempty := ⟨(t₀ - 1, t₀), hIdown _ t₀ (by linarith) ht₀, ht₀, by linarith⟩
  haveI : ContractibleSpace D := hDc.contractibleSpace hDne
  have hBc : ContinuousOn B D :=
    (hfc.comp continuousOn_snd fun _ hp => hp.2.1).sub (hfc.comp continuousOn_fst fun _ hp => hp.1)
  have hne : ∀ p ∈ D, B p ≠ 0 := fun p hp => sub_ne_zero.2 (hfi.ne hp.2.1 hp.1 hp.2.2.ne')
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) hDo hBc (by
      rintro ⟨p, hp, h⟩; exact hne p hp h)
  let G : Set (ℝ × ℝ) := {p ∈ D | 0 < (B p).re}
  let d : ℝ × ℝ → ℝ := fun p => (L p).im - (B p).arg
  have hd : ContinuousOn d G :=
    (Complex.continuous_im.comp_continuousOn (hL.mono inter_subset_left)).sub
      (Complex.continuousOn_arg.comp (hBc.mono inter_subset_left) fun p hp =>
        Complex.mem_slitPlane_iff.2 (Or.inl hp.2))
  have hint : ∀ p ∈ G, ∃ j : ℤ, d p = j * fullTurn := by
    intro p hp
    have heq : Complex.exp (L p) = Complex.exp (Complex.log (B p)) :=
      (hLexp hp.1).trans (Complex.exp_log (hne p hp.1)).symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [Complex.mul_im, Complex.log_im] at him
    simp only [d, fullTurn]; linarith
  have low (t : ℝ) (ht : t ∈ I) : ∃ m : ℝ, Iio m ×ˢ uIcc t₀ t ⊆ G := by
    have huIcc_sub : uIcc t₀ t ⊆ I := fun u hu => hIdown u (max t₀ t) hu.2
      (by rcases le_total t₀ t with h | h <;> simp [max_eq_right, max_eq_left, h, ht₀, ht])
    obtain ⟨v, _, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
      (Complex.continuous_re.comp_continuousOn (hfc.mono huIcc_sub))
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hlo.eventually (eventually_lt_atBot (f v).re))
    refine ⟨min m (min t₀ t), fun p hp => ?_⟩
    have hpm : p.1 < m := hp.1.trans_le (min_le_left _ _)
    have hpt : p.1 < p.2 := (hp.1.trans_le (min_le_right _ _)).trans_le hp.2.1
    have hp1I : p.1 ∈ I := hIdown p.1 p.2 hpt.le (huIcc_sub hp.2)
    have hpos : (f p.1).re < (f p.2).re := (hm p.1 hpm.le).trans_le (hmin hp.2)
    exact ⟨⟨hp1I, huIcc_sub hp.2, hpt⟩, by simpa [B, Complex.sub_re] using sub_pos.2 hpos⟩
  obtain ⟨m₀, hm₀⟩ := low t₀ ht₀
  let p₀ : ℝ × ℝ := (m₀ - 1, t₀)
  have hp₀ : p₀ ∈ Iio m₀ ×ˢ uIcc t₀ t₀ := ⟨by change m₀ - 1 < m₀; linarith, left_mem_uIcc⟩
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - d p₀
  have hnormalize (t : ℝ) (ht : t ∈ I) : ∀ᶠ s in atBot, a s t = (f t - f s).arg := by
    obtain ⟨m, hm⟩ := low t ht
    filter_upwards [eventually_lt_atBot m, eventually_lt_atBot m₀] with s hs hs₀
    have h1 : d (s, t) = d (s, t₀) := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm)
      (fun p hp => hint p (hm hp)) ⟨hs, right_mem_uIcc⟩ ⟨hs, left_mem_uIcc⟩
    have h2 : d (s, t₀) = d p₀ := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm₀)
      (fun p hp => hint p (hm₀ hp)) ⟨hs₀, left_mem_uIcc⟩ hp₀
    have h := h1.trans h2
    change (L (s, t)).im - (f t - f s).arg = d p₀ at h
    change (L (s, t)).im - d p₀ = (f t - f s).arg
    linarith
  obtain ⟨j, hj⟩ := hint p₀ (hm₀ hp₀)
  have ha : liftedSecants I f a := by
    refine ⟨(Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const, fun p hp => ?_⟩
    have hexp : Complex.exp (L p) = B p := hLexp hp
    have hnorm : ‖B p‖ = Real.exp (L p).re := by rw [← hexp, Complex.norm_exp]
    have harg : ArgOf (L p).im (B p) := by
      refine ⟨hne p hp, ?_⟩
      rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
      simp
    have ha' : a p.1 p.2 = (L p).im + (-j : ℤ) * fullTurn := by simp [a, hj, sub_eq_add_neg]
    rw [ha']
    exact (N29_1.argOf_add_int_mul (-j)).2 harg
  exact Classical.epsilon_spec ⟨a, ha, hnormalize⟩

/-- Exact membership equivalence for the centered window `around U z` (acyclic below `S27Arrival`). -/
theorem mem_around_iff' {U : Window} {z w : ℂ} : w ∈ points (around U z) ↔ w + z ∈ points U := by
  by_cases hU : U = ⊤
  · subst U; simp [around, points]
  · have ho : IsOpen ((· + z) ⁻¹' points U) := U.2.preimage (continuous_id.add continuous_const)
    unfold around
    rw [if_neg hU]
    change w ∈ interior ((· + z) ⁻¹' points U) ↔ w + z ∈ points U
    rw [ho.interior_eq]
    rfl

private theorem atClock_geometricTo' {U : Window} {γ : Ray} {T : ℝ} (h : Ray.live U γ T)
    (hgeo : ∀ n, (γ n).geometricTo (Ray.endTime U γ n)) : (Ray.atClock U γ T).geometricTo T :=
  N30_1PastGeometry.geometricTo_absolute (hgeo _) (Nat.sInf_mem (s := {n | T ≤ Ray.endTime U γ n}) h)

private theorem passage_pos_atClock' {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ t : ℝ}
    (hgeo : (Ray.atClock (around U z) γ t).geometricTo t)
    (hne : (Ray.atClock (around U z) γ t).η t ≠ 0) :
    (Passage.fromRay U z γ p θ 0).pos t = Ray.atPoint U z γ t := by
  have h := IGBlueprint.Lib.N29_1.exp_tipLog ((hgeo.2.2.2 t le_rfl).2.1) hne
  unfold Passage.fromRay Passage.project Passage.logLine Ray.logPath Ray.atPoint
  simp only [Function.comp_apply, deck, Int.cast_zero, mul_zero, zero_mul, add_zero]
  rw [h]

private theorem past_of_consistent' {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i + 1)))
    (hc : Ray.consistent (exhauster U) γ) {i j : ℕ} (hij : i ≤ j) :
    Ray.endTime U γ i ≤ Ray.endTime U γ j ∧
      EqOn (γ i).η (γ j).η (Iic (Ray.endTime U γ i)) := by
  have hadj : ∀ k, Ray.endTime U γ k ≤ Ray.endTime U γ (k + 1) ∧
      EqOn (γ k).η (γ (k + 1)).η (Iic (Ray.endTime U γ k)) := fun k => by
    let E := Ray.endTime U γ k
    let E' := Ray.endTime U γ (k + 1)
    let τ := (γ (k + 1)).exitTime (exhauster U k)
    have he (u : ℝ) : (γ k).η u = (γ (k + 1)).η (min τ u) :=
      (congrArg (fun a : PlaneRay => a.η u) (hc k).2).symm
    obtain ⟨hout, hbefore, -⟩ := (hc k).1
    have hτ : E ≤ τ := by
      by_contra! h
      have hinside := hbefore τ h
      have hEq : (γ k).η E = (γ k).η τ := by
        rw [he E, he τ, min_eq_left h.le, min_self]
      exact hout (hEq.symm ▸ hinside)
    have hEq : EqOn (γ k).η (γ (k + 1)).η (Iic E) := fun u hu => by
      rw [he, min_eq_right (hu.trans hτ)]
    refine ⟨?_, hEq⟩
    by_contra! h
    exact (hc (k + 1)).1.1 (hV k (hEq h.le ▸ hbefore E' h))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact ⟨le_rfl, fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨hE, hη⟩ := hadj (i + d)
    have hprev := ih (by omega)
    exact ⟨hprev.1.trans hE, hprev.2.trans (hη.mono (Iic_subset_Iic.2 hprev.1))⟩

/-- Complete passage regularity for `a := Passage.ray U z γ k θ` from `RayLogRegular`. -/
theorem passage_of_rayLogRegular {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ}
    (hExh : Exhausts (around U z) (exhauster (around U z)))
    (hreg : RayLogRegular (around U z) γ) :
    let a := Passage.ray U z γ k θ
    IsOpen a.I ∧ (∀ s t, s ≤ t → t ∈ a.I → s ∈ a.I) ∧
    (∀ m t, t ≤ Ray.endTime (around U z) γ m → a.pos t = (γ m).η t + z) ∧
    ContinuousOn a.pos a.I ∧ Tendsto a.pos atBot (𝓝 z) ∧
    (∀ s ∈ a.I, a.localArc s) ∧
    (∀ K ⊆ points U, IsCompact K → ∃ M ∈ a.I,
      ∀ y ∈ a.I, (∀ τ ∈ a.I, τ ≤ y → a.pos τ ∈ K) → y ≤ M) := by
  intro a
  set V := around U z
  obtain ⟨hIo, hIdown, hIiff⟩ := ray_live_open_downward hExh hreg
  have hpos_eq : ∀ m t, t ≤ Ray.endTime V γ m → a.pos t = (γ m).η t + z := fun m t ht => by
    have hlive : Ray.live V γ t := ⟨m, ht⟩
    have hgeo := atClock_geometricTo' hlive hreg.2.2.1
    set n := sInf {j | t ≤ Ray.endTime V γ j}
    have ht_n : t ≤ Ray.endTime V γ n := Nat.sInf_mem hlive
    have hnm : n ≤ m := Nat.sInf_le ht
    have hne : (Ray.atClock V γ t).η t ≠ 0 := by
      change (γ n).η (min t t) ≠ 0; rw [min_self]; exact hreg.2.2.2.2.1 n t ht_n
    have hp := passage_pos_atClock' (U := U) (z := z) (γ := γ) (p := .flow k 0 0) (θ := θ) hgeo hne
    change (Passage.fromRay U z γ (.flow k 0 0) θ 0).pos t = _
    rw [hp, Ray.atPoint]
    congr 1
    change (γ n).η (min t t) = (γ m).η t
    rw [min_self]
    exact (past_of_consistent' (fun i => subset_closure.trans (hExh.1 i).2.2) hreg.1 hnm).2 ht_n
  have ha_cont : ContinuousOn a.pos a.I := by
    intro s hs
    obtain ⟨m, hm⟩ := (hIiff s).1 hs
    have hcont_m : ContinuousOn (fun t => (γ m).η t + z) (Iio (Ray.endTime V γ m)) :=
      ((hreg.2.1 m).1.1.2.add continuous_const).continuousOn
    have hca : ContinuousAt a.pos s :=
      (hcont_m.continuousAt (isOpen_Iio.mem_nhds hm)).congr
        ((isOpen_Iio.mem_nhds hm).mono fun t ht => (hpos_eq m t ht.le).symm)
    exact hca.continuousWithinAt
  have ha_lim : Tendsto a.pos atBot (𝓝 z) := by
    have h1 : Tendsto (fun t => (γ 0).η t + z) atBot (𝓝 (0 + z)) :=
      (hreg.2.1 0).2.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot (Ray.endTime V γ 0)] with t ht
    exact (hpos_eq 0 t ht).symm
  let v : ℝ → ℂ := Ray.logPath V γ
  have hv_cont : ContinuousOn v a.I := by
    intro s hs
    obtain ⟨m, hm⟩ := (hIiff s).1 hs
    have hca : ContinuousAt v s :=
      ((hreg.2.2.2.2.2 m).continuousAt (Iic_mem_nhds hm)).congr
        ((isOpen_Iio.mem_nhds hm).mono fun t ht => (logPath_eq_tipLog_of_le hExh hreg ht.le).symm)
    exact hca.continuousWithinAt
  have hv_inj : InjOn v a.I := by
    intro s hs t ht hst
    obtain ⟨ms, hms⟩ := hs
    obtain ⟨mt, hmt⟩ := ht
    let m := max ms mt
    have hsm : s ≤ Ray.endTime V γ m := hms.trans ((endTime_strictMono_of_regular hExh hreg).monotone (le_max_left _ _))
    have htm : t ≤ Ray.endTime V γ m := hmt.trans ((endTime_strictMono_of_regular hExh hreg).monotone (le_max_right _ _))
    obtain ⟨l, hlc, hli, hle⟩ := hreg.2.2.2.1 m
    set S := Iic (Ray.endTime V γ m)
    have hd : ∀ u ∈ S, Complex.exp ((γ m).tipLog u - l u) = 1 := fun u hu => by
      rw [Complex.exp_sub, N29_1.exp_tipLog (((hreg.2.2.1 m).2.2.2 u hu).2.1) (hreg.2.2.2.2.1 m u hu),
        hle u hu, div_self (hreg.2.2.2.2.1 m u hu)]
    have hdc : ContinuousOn (fun u => (γ m).tipLog u - l u) S := (hreg.2.2.2.2.2 m).sub hlc
    haveI : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Iic
    have key := Complex.isCoveringMap_exp.eq_of_comp_eq
      (continuousOn_iff_continuous_restrict.1 hdc)
      (continuous_const (y := (γ m).tipLog (Ray.endTime V γ m) - l (Ray.endTime V γ m)))
      (funext fun u => Subtype.ext ((hd u u.2).trans (hd _ le_rfl).symm))
      ⟨Ray.endTime V γ m, le_rfl⟩ rfl
    have e1 := congrFun key ⟨s, hsm⟩
    have e2 := congrFun key ⟨t, htm⟩
    simp only [restrict_apply] at e1 e2
    rw [logPath_eq_tipLog_of_le hExh hreg hsm, logPath_eq_tipLog_of_le hExh hreg htm] at hst
    exact hli hsm htm (by have := e1.trans e2.symm; rw [hst] at this; linear_combination -this)
  have hv_lo : Tendsto (Complex.re ∘ v) atBot atBot := by
    have hre_eq : ∀ᶠ t in atBot, (v t).re = Real.log ‖(γ 0).η t‖ := by
      filter_upwards [eventually_le_atBot (Ray.endTime V γ 0)] with t ht
      rw [logPath_eq_tipLog_of_le hExh hreg ht]
      exact N29_1.re_tipLog (((hreg.2.2.1 0).2.2.2 t ht).2.1) (hreg.2.2.2.2.1 0 t ht)
    refine (Real.tendsto_log_nhdsGT_zero.comp ?_).congr' (hre_eq.mono fun _ h => h.symm)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [norm_zero] using (hreg.2.1 0).2.norm, ?_⟩
    filter_upwards [eventually_le_atBot (Ray.endTime V γ 0)] with t ht
    exact norm_pos_iff.2 (hreg.2.2.2.2.1 0 t ht)
  have hIne : a.I.Nonempty := ⟨Ray.endTime V γ 0, ⟨0, le_rfl⟩⟩
  have hv_sec := (logSecants_spec_of_open_I hIo hIdown hIne hv_cont hv_inj hv_lo).1
  have ha_loc : ∀ s ∈ a.I, a.localArc s := fun s hs => by
    obtain ⟨ε, hε, hpos⟩ := N29_1.exp_slope_pos
    let r := min 1 (ε / 3)
    have hr : 0 < r := lt_min one_pos (by linarith)
    have hr₁ : r ≤ 1 := min_le_left _ _
    have hv_at : ContinuousAt v s := hv_cont.continuousAt (hIo.mem_nhds hs)
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.1 hIo s hs
    obtain ⟨δ₂, hδ₂, hδ₂_c⟩ := Metric.continuousAt_iff.1 hv_at r hr
    let δ := min (δ₁ / 2) (δ₂ / 2)
    have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
    let J := Icc (s - δ) (s + δ)
    have hJ : J ⊆ a.I := fun t ht => hδ₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (δ₁ / 2) (δ₂ / 2)])
    have hrad (t : ℝ) (ht : t ∈ J) : dist (v t) (v s) < r := hδ₂_c (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_right (δ₁ / 2) (δ₂ / 2)])
    have hJball : MapsTo v J (Metric.ball (v s) 1) := fun t ht => (hrad t ht).trans_le hr₁
    have ha_pos_eq : ∀ t, a.pos t = Complex.exp (v t) + z := fun t => by
      simp [a, Passage.ray, Passage.fromRay, Passage.project, Passage.logLine, deck, v]
    have hinj : InjOn a.pos J := fun x hx y hy hxy => by
      rw [ha_pos_eq, ha_pos_eq] at hxy
      exact hv_inj (hJ hx) (hJ hy) (N29_1.exp_injOn_ball _ (hJball hx) (hJball hy) (add_right_cancel hxy))
    have hsub : secantDomain J ⊆ secantDomain a.I := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
    let d_fn := fun p : ℝ × ℝ => v p.2 - v p.1
    let q_fn := fun p => (Complex.exp (d_fn p) - 1) / d_fn p
    have hdc : ContinuousOn d_fn (secantDomain J) :=
      (hv_cont.comp continuousOn_snd fun _ hp => hJ hp.2.1).sub
        (hv_cont.comp continuousOn_fst fun _ hp => hJ hp.1)
    have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d_fn p ≠ 0 :=
      sub_ne_zero.2 (hv_inj.ne (hJ hp.2.1) (hJ hp.1) hp.2.2.ne')
    have hdlt (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : ‖d_fn p‖ < ε := by
      calc ‖d_fn p‖ ≤ dist (v p.2) (v s) + dist (v p.1) (v s) := by
            simpa [d_fn, dist_eq_norm, norm_sub_rev] using dist_triangle (v p.2) (v s) (v p.1)
        _ < ε := by linarith [hrad p.2 hp.2.1, hrad p.1 hp.1, min_le_right (1 : ℝ) (ε / 3)]
    have hqc : ContinuousOn q_fn (secantDomain J) :=
      ((Complex.continuous_exp.comp_continuousOn hdc).sub continuousOn_const).div hdc hdne
    have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q_fn p).re := hpos _ (hdlt p hp) (hdne p hp)
    have hqarg : ContinuousOn (fun p => (q_fn p).arg) (secantDomain J) :=
      Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
    have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
        a.arg p.1 p.2 = logSecants a.I v p.1 p.2 + ((v p.1).im + (q_fn p).arg) := by
      change logSecants a.I (deck 0 ∘ v) p.1 p.2 + expTurn ((deck 0 ∘ v) p.1) ((deck 0 ∘ v) p.2) = _
      have hdk : (deck 0 ∘ v) = v := by funext t; simp [deck]
      rw [hdk]
      simp [expTurn, q_fn, d_fn, hv_inj.ne (hJ hp.1) (hJ hp.2.1) hp.2.2.ne]
    refine ⟨δ, hδ, hJ, ha_cont.mono hJ, hinj, ?_, fun p hp => ?_⟩
    · exact ((hv_sec.1.mono hsub).add
        ((Complex.continuous_im.comp_continuousOn (hv_cont.comp continuousOn_fst fun _ h => hJ h.1)).add
          hqarg)).congr hrewrite
    · rw [hrewrite p hp]
      have heq : a.pos p.2 - a.pos p.1 = d_fn p * (Complex.exp (v p.1) * q_fn p) := by
        rw [ha_pos_eq, ha_pos_eq]
        have hne := hdne p hp
        dsimp only [d_fn, q_fn] at hne ⊢
        rw [Complex.exp_sub]; field_simp [hne, Complex.exp_ne_zero]; ring
      rw [heq]
      have hqne : q_fn p ≠ 0 := fun he => by simpa [he] using hqpos p hp
      exact N29_1.argOf_product (hv_sec.2 p (hsub hp))
        (N29_1.argOf_product (N29_1.argOf_exp_im _) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)
  -- Prefix compact confinement: `K ⊆ points U` compact ⇒ `K - z ⊆ points (exhauster V m₀)`,
  -- so any `y` whose entire past `≤ y` stays inside `K` must satisfy `y ≤ endTime V γ m₀`!
  have hcomp_bdd : ∀ K ⊆ points U, IsCompact K → ∃ M ∈ a.I,
      ∀ y ∈ a.I, (∀ τ ∈ a.I, τ ≤ y → a.pos τ ∈ K) → y ≤ M := by
    intro K hKU hKc
    let K' : Set ℂ := (fun w => w - z) '' K
    have hK'c : IsCompact K' := hKc.image (continuous_id.sub continuous_const)
    have hK'V : K' ⊆ points V := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_around_iff'.2 (by simpa using hKU hw)
    have hcov : K' ⊆ ⋃ m : ℕ, points (exhauster V m) := hK'V.trans (by rw [← hExh.2])
    obtain ⟨F, hF⟩ := hK'c.elim_finite_subcover (fun m => points (exhauster V m))
      (fun m => (exhauster V m).isOpen) hcov
    let m₀ : ℕ := F.sup id
    have hmono : ∀ a b, a ≤ b → points (exhauster V a) ⊆ points (exhauster V b) := fun a b hab => by
      induction hab with
      | refl => exact Subset.rfl
      | @step k _ ih => exact ih.trans (subset_closure.trans (hExh.1 k).2.2)
    have hK'm : K' ⊆ points (exhauster V m₀) := fun w hw => by
      obtain ⟨m, hmF, hwm⟩ := mem_iUnion₂.1 (hF hw)
      exact hmono m m₀ (Finset.le_sup (f := id) hmF) hwm
    refine ⟨Ray.endTime V γ m₀, ⟨m₀, le_rfl⟩, fun y hy hstay => ?_⟩
    by_contra hlt; push_neg at hlt
    have hm₀_mem : Ray.endTime V γ m₀ ∈ a.I := ⟨m₀, le_rfl⟩
    have hpos_m₀ : a.pos (Ray.endTime V γ m₀) ∈ K := hstay _ hm₀_mem hlt.le
    have hsub_eq : a.pos (Ray.endTime V γ m₀) - z = (γ m₀).η (Ray.endTime V γ m₀) := by
      rw [hpos_eq m₀ _ le_rfl, add_sub_cancel_right]
    have hin : (γ m₀).η (Ray.endTime V γ m₀) ∈ points (exhauster V m₀) :=
      hK'm ⟨a.pos (Ray.endTime V γ m₀), hpos_m₀, hsub_eq⟩
    exact (hreg.1 m₀).1.1 hin
  exact ⟨hIo, hIdown, hpos_eq, ha_cont, ha_lim, ha_loc, hcomp_bdd⟩

/-! ### Part 2: Stopping time `T x = min T_q (Ray.endTime V (X x) m)` and `markedRecord` measurability -/

theorem measurable_planeRay_addIndex_const (k : ℤ) :
    Measurable (fun e : PlaneRay => e.addIndex k) := by
  have h1 : Measurable (fun e : PlaneRay => fun t : ℝ => e.U t + (k : ℝ) * fullTurn) :=
    measurable_pi_iff.2 fun t => ((N20_0.measurable_planeEval t).1).add measurable_const
  have h2 : Measurable (fun e : PlaneRay => e.X) :=
    measurable_pi_iff.2 fun t => (N20_0.measurable_planeEval t).2.1
  have h3 : Measurable (fun e : PlaneRay => e.η) :=
    measurable_pi_iff.2 fun t => (N20_0.measurable_planeEval t).2.2
  exact (h1.prodMk (h2.prodMk h3)).comp measurable_id

theorem ray_individual_min_endTime {Ω : Type} [MeasurableSpace Ω]
    {V : Window} {P : Measure Ω} {X : Ω → Ray}
    (hX_m : AEMeasurable X P)
    (hreg : ∀ᵐ x ∂P, RayLogRegular V (X x))
    (T_q : ℝ) (m : ℕ) :
    Ray.individual V P X (fun x => min T_q (Ray.endTime V (X x) m)) := by
  let T : Ω → ℝ := fun x => min T_q (Ray.endTime V (X x) m)
  have hXm : AEMeasurable (fun x => X x m) P := (measurable_pi_apply m).comp_aemeasurable hX_m
  have hcont_m : ∀ᵐ x ∂P, X x m ∈ N20_0.planeCont := hreg.mono fun _ h => (h.2.1 m).1
  have hEnd_m : AEMeasurable (fun x => Ray.endTime V (X x) m) P :=
    N22_1.aemeasurable_exitTime hXm hcont_m (exhauster V m)
  have hT_m : AEMeasurable T P := aemeasurable_const.min hEnd_m
  refine ⟨⟨hT_m, fun t => ?_⟩, Eventually.of_forall fun x => ⟨m, min_le_right _ _⟩⟩
  by_cases hle : T_q ≤ t
  · refine ⟨univ, MeasurableSet.univ, Eventually.of_forall fun x => ?_⟩
    simp [T, min_le_iff, hle]
  · push_neg at hle
    -- `{x | T x ≤ t}` is `P`-a.e. equal to `(Ray.history V (X x) t) ⁻¹' {H | (H m).η t ∉ points (exhauster V m)}`!
    let S : Set Ray := {H : Ray | (H m).η t ∉ points (exhauster V m)}
    have hSm : MeasurableSet S :=
      (exhauster V m).isOpen.measurableSet.compl.preimage
        (((N20_0.measurable_planeEval t).2.2).comp (measurable_pi_apply m))
    refine ⟨(fun x => Ray.history V (X x) t) ⁻¹' S, ⟨S, hSm, rfl⟩, ?_⟩
    filter_upwards [hreg] with x hx
    have hT_iff : T x ≤ t ↔ Ray.endTime V (X x) m ≤ t := by
      simp only [T, min_le_iff, not_le.2 hle, false_or]
    rw [mem_setOf_eq, hT_iff, mem_preimage, mem_setOf_eq]
    have heta : (Ray.history V (X x) t m).η t = (X x m).η t := by
      simp [Ray.history, PlaneRay.addIndex, PlaneRay.absolute]
    rw [heta]
    have hstop := (hx.1 m).1
    constructor
    · intro hle'
      -- Since `X x m` is stopped at `endTime V (X x) m`, for `t ≥ endTime`, `η t = η (endTime) ∉ points (exhauster V m)`.
      have hst : ((X x m).absolute (Ray.endTime V (X x) m)).η t = (X x m).η t :=
        congrArg (fun e : PlaneRay => e.η t) hstop.2.2
      change (X x m).η (min (Ray.endTime V (X x) m) t) = (X x m).η t at hst
      rw [min_eq_left hle'] at hst
      rw [← hst]; exact hstop.1
    · intro hout
      by_contra hlt; push_neg at hlt
      exact hout (hstop.2.1 t hlt)

theorem aemeasurable_markedRecord {Ω : Type} [MeasurableSpace Ω]
    {V : Window} {P : Measure Ω} {X : Ω → Ray} {T : Ω → ℝ}
    (hX_m : AEMeasurable X P) (hT_m : AEMeasurable T P)
    (hcont : ∀ᵐ x ∂P, ∀ i, X x i ∈ N20_0.planeCont) :
    AEMeasurable (Ray.markedRecord V X T) P := by
  refine hT_m.prodMk (aemeasurable_pi_iff.2 fun i => ?_)
  -- Each coordinate is `((X x i).absolute (T x)).addIndex (-n x)`.
  let n_fn : Ω → ℤ := fun x =>
    if V = ⊤ then (X x 0).index (min (T x) (Ray.endTime V (X x) 0)) else 0
  have hn_m : AEMeasurable n_fn P := by
    by_cases hV : V = ⊤
    · simp only [n_fn, if_pos hV]
      have h0m : AEMeasurable (fun x => X x 0) P := (measurable_pi_apply 0).comp_aemeasurable hX_m
      have hEnd0 : AEMeasurable (fun x => Ray.endTime V (X x) 0) P :=
        N22_1.aemeasurable_exitTime h0m (hcont.mono fun _ h => h 0) (exhauster V 0)
      have hτm : AEMeasurable (fun x => min (T x) (Ray.endTime V (X x) 0)) P := hT_m.min hEnd0
      -- `e.index τ` depends only on `e.U τ`, which is measurable in `(e, τ)` on `planeCont`!
      have hU_m : AEMeasurable (fun x => (X x 0).U (min (T x) (Ray.endTime V (X x) 0))) P := by
        have hm : Measurable (fun p : PlaneRay × ℝ => (N20_0.planeContinuous p.1).U p.2) :=
          (N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.comp measurable_fst)
            (fun _ => N20_0.planeContinuous_cont _) measurable_snd).1
        refine (hm.comp_aemeasurable (h0m.prodMk hτm)).congr ?_
        filter_upwards [hcont] with x hx
        simp [N20_0.planeContinuous, hx 0]
      -- `PlaneRay.index e τ` equals `⌊(e.U τ - fracTurn (e.U τ)) / fullTurn + 1/2⌋`!
      have hidx_eq : ∀ u : ℝ, (Classical.epsilon fun k : ℤ => u = fracTurn u + k * fullTurn) =
          ⌊(u - fracTurn u) / fullTurn + 1 / 2⌋ := fun u => by
        have hex : ∃ k : ℤ, u = fracTurn u + k * fullTurn := by
          have h1 : Complex.exp ((u : ℂ) * Complex.I) = Complex.exp ((fracTurn u : ℂ) * Complex.I) := by
            have hn : ‖Complex.exp ((u : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I u
            have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((u : ℂ) * Complex.I))
            rw [hn, Complex.ofReal_one, one_mul] at h
            exact h.symm
          obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
          refine ⟨k, ?_⟩
          have him := congrArg Complex.im hk
          simp [fullTurn] at him
          linarith
        have hspec := Classical.epsilon_spec hex
        have hft : 0 < fullTurn := by unfold fullTurn; positivity
        set k := Classical.epsilon fun k : ℤ => u = fracTurn u + k * fullTurn
        have hdiv : (u - fracTurn u) / fullTurn = (k : ℝ) := by
          rw [hspec]; field_simp [hft.ne']; ring
        rw [hdiv]
        exact (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
      have hfrac_m : Measurable fracTurn :=
        Complex.measurable_arg.comp (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable).mul measurable_const))
      have hfl_m : Measurable (fun u : ℝ => ⌊(u - fracTurn u) / fullTurn + 1 / 2⌋) :=
        Int.measurable_floor.comp (((measurable_id.sub hfrac_m).div_const fullTurn).add measurable_const)
      exact (hfl_m.comp_aemeasurable hU_m).congr (Eventually.of_forall fun x => (hidx_eq _).symm)
    · simp only [n_fn, if_neg hV]; exact aemeasurable_const
  have habs_m : AEMeasurable (fun x => (X x i).absolute (T x)) P := by
    have hm_abs : Measurable (fun p : PlaneRay × ℝ => (N20_0.planeContinuous p.1).absolute p.2) := by
      refine measurable_comap_iff.2 (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
      · refine measurable_pi_iff.2 fun s =>
          (N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.comp measurable_fst)
            (fun _ => N20_0.planeContinuous_cont _) (measurable_snd.min measurable_const)).1
      · refine measurable_pi_iff.2 fun s =>
          (N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.comp measurable_fst)
            (fun _ => N20_0.planeContinuous_cont _) (measurable_snd.min measurable_const)).2.1
      · refine measurable_pi_iff.2 fun s =>
          (N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.comp measurable_fst)
            (fun _ => N20_0.planeContinuous_cont _) (measurable_snd.min measurable_const)).2.2
    refine (hm_abs.comp_aemeasurable (((measurable_pi_apply i).comp_aemeasurable hX_m).prodMk hT_m)).congr ?_
    filter_upwards [hcont] with x hx
    simp [N20_0.planeContinuous, hx i]
  -- `PlaneRay.addIndex` as a function of `PlaneRay × ℤ` is measurable because `ℤ` is countable discrete.
  have hadd_m : Measurable (fun p : PlaneRay × ℤ => p.1.addIndex (-p.2)) := by
    intro S hS
    have heq : (fun p : PlaneRay × ℤ => p.1.addIndex (-p.2)) ⁻¹' S =
        ⋃ k : ℤ, ((fun e : PlaneRay => e.addIndex (-k)) ⁻¹' S) ×ˢ ({k} : Set ℤ) := by
      ext ⟨e, k⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      (measurable_planeRay_addIndex_const (-k) hS).prod (measurableSet_singleton k)
  exact hadd_m.comp_aemeasurable (habs_m.prodMk hn_m)

/-! ### Part 3: Rational polygonal connectivity and measurable `i_fn` -/

/-- Convert a pair of rationals to a complex point. -/
def qPt (q : ℚ × ℚ) : ℂ := ⟨(q.1 : ℝ), (q.2 : ℝ)⟩

/-- Rational time points in `[s₀ - δ, s₀ + δ]`. -/
def ratInArc (s₀ δ : ℝ) : Set ℚ := {q : ℚ | s₀ - δ ≤ (q : ℝ) ∧ (q : ℝ) ≤ s₀ + δ}

/-- Rational parameters in `[0, 1]`. -/
def ratUnit : Set ℚ := {α : ℚ | 0 ≤ α ∧ α ≤ 1}

/-- Reading the ray position at time `τ` directly from the `m`-th component of `H = Ray.history`. -/
def posOf (z₀ : ℂ) (m : ℕ) (H : Ray) (τ : ℝ) : ℂ := (H m).η τ + z₀

/-- Closed line segment `[a, b]` misses the compact arc `posOf '' [s₀ - δ, s₀ + δ]` with uniform
positive clearance, expressed purely via countable rational quantifiers. -/
def segDisjArc (z₀ : ℂ) (m : ℕ) (s₀ δ : ℝ) (H : Ray) (a b : ℂ) : Prop :=
  ∃ k : ℕ, ∀ α : ℚ, α ∈ ratUnit → ∀ q : ℚ, q ∈ ratInArc s₀ δ →
    1 / ((k : ℝ) + 1) ≤ dist ((1 - (α : ℝ)) • a + (α : ℝ) • b) (posOf z₀ m H (q : ℝ))

/-- Rational polygonal chain condition for a waypoint list `L` from `a` to `b`. -/
def polyChain (z₀ : ℂ) (m : ℕ) (s₀ δ ε : ℝ) (H : Ray) : ℂ → ℂ → List (ℚ × ℚ) → Prop
  | a, b, [] =>
      dist a (posOf z₀ m H s₀) < ε ∧ dist b (posOf z₀ m H s₀) < ε ∧ segDisjArc z₀ m s₀ δ H a b
  | a, b, q :: L =>
      dist a (posOf z₀ m H s₀) < ε ∧ dist (qPt q) (posOf z₀ m H s₀) < ε ∧
        segDisjArc z₀ m s₀ δ H a (qPt q) ∧ polyChain z₀ m s₀ δ ε H (qPt q) b L

/-- Countable rational polygonal path connectivity in `ball (posOf s₀) ε \ posOf '' [s₀-δ, s₀+δ]`. -/
def polyConn (z₀ : ℂ) (m : ℕ) (s₀ δ ε : ℝ) (H : Ray) (a b : ℂ) : Prop :=
  ∃ L : List (ℚ × ℚ), polyChain z₀ m s₀ δ ε H a b L

theorem measurableSet_segDisjArc (z₀ : ℂ) (m : ℕ) (s₀ δ : ℝ) (a b : ℂ) :
    MeasurableSet {H : Ray | segDisjArc z₀ m s₀ δ H a b} := by
  have heq : {H : Ray | segDisjArc z₀ m s₀ δ H a b} =
      ⋃ k : ℕ, ⋂ α : ℚ, ⋂ (_ : α ∈ ratUnit), ⋂ q : ℚ, ⋂ (_ : q ∈ ratInArc s₀ δ),
        {H : Ray | 1 / ((k : ℝ) + 1) ≤ dist ((1 - (α : ℝ)) • a + (α : ℝ) • b) (posOf z₀ m H (q : ℝ))} := by
    ext H; simp [segDisjArc]
  rw [heq]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun α => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  have hpos_m : Measurable (fun H : Ray => posOf z₀ m H (q : ℝ)) :=
    (((N20_0.measurable_planeEval (q : ℝ)).2.2).comp (measurable_pi_apply m)).add measurable_const
  exact measurableSet_le measurable_const (measurable_const.dist hpos_m)

theorem measurableSet_polyChain (z₀ : ℂ) (m : ℕ) (s₀ δ ε : ℝ) (L : List (ℚ × ℚ)) :
    ∀ a b : ℂ, MeasurableSet {H : Ray | polyChain z₀ m s₀ δ ε H a b L} := by
  have hpos0 : Measurable (fun H : Ray => posOf z₀ m H s₀) :=
    (((N20_0.measurable_planeEval s₀).2.2).comp (measurable_pi_apply m)).add measurable_const
  induction L with
  | nil =>
    intro a b
    exact ((measurableSet_lt (measurable_const.dist hpos0) measurable_const).inter
      (measurableSet_lt (measurable_const.dist hpos0) measurable_const)).inter
      (measurableSet_segDisjArc z₀ m s₀ δ a b)
  | cons q L ih =>
    intro a b
    exact (((measurableSet_lt (measurable_const.dist hpos0) measurable_const).inter
      (measurableSet_lt (measurable_const.dist hpos0) measurable_const)).inter
      (measurableSet_segDisjArc z₀ m s₀ δ a (qPt q))).inter (ih (qPt q) b)

theorem measurableSet_polyConn (z₀ : ℂ) (m : ℕ) (s₀ δ ε : ℝ) (a b : ℂ) :
    MeasurableSet {H : Ray | polyConn z₀ m s₀ δ ε H a b} := by
  have heq : {H : Ray | polyConn z₀ m s₀ δ ε H a b} =
      ⋃ L : List (ℚ × ℚ), {H : Ray | polyChain z₀ m s₀ δ ε H a b L} := by
    ext H; simp [polyConn]
  rw [heq]
  exact MeasurableSet.iUnion fun L => measurableSet_polyChain z₀ m s₀ δ ε L a b

/-- Soundness of `segDisjArc`: if `posOf` is continuous on `[s₀ - δ, s₀ + δ]`, the entire closed
segment `[a, b]` avoids `posOf '' [s₀ - δ, s₀ + δ]`. -/
theorem segment_disjoint_of_segDisjArc {z₀ : ℂ} {m : ℕ} {s₀ δ : ℝ} {H : Ray} {a b : ℂ}
    (hδ : 0 < δ) (hcont : ContinuousOn (posOf z₀ m H) (Icc (s₀ - δ) (s₀ + δ)))
    (h : segDisjArc z₀ m s₀ δ H a b) :
    ∀ α ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (s₀ - δ) (s₀ + δ),
      (1 - α) • a + α • b ≠ posOf z₀ m H τ := by
  obtain ⟨k, hk⟩ := h
  intro α hα τ hτ heq
  let f : ℝ × ℝ → ℝ := fun p => dist ((1 - p.1) • a + p.1 • b) (posOf z₀ m H p.2)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) • a + p.1 • b) (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)) := by
      fun_prop
    have h2 : ContinuousOn (fun p : ℝ × ℝ => posOf z₀ m H p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)) :=
      hcont.comp continuousOn_snd fun _ hp => hp.2
    exact h1.dist h2
  have hf_zero : f (α, τ) = 0 := by simp [f, heq]
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  -- Pick rationals `αq ∈ [0, 1]` and `qq ∈ [s₀ - δ, s₀ + δ]` close to `(α, τ)` where `f < 1 / (k + 1)`!
  have hlt : ∀ᶠ p in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)] (α, τ), f p < 1 / ((k : ℝ) + 1) :=
    (hf_cont (α, τ) ⟨hα, hτ⟩).eventually (gt_mem_nhds (hf_zero.symm ▸ hpos))
  rw [Metric.eventually_nhdsWithin_iff] at hlt
  obtain ⟨ρ, hρ, hρf⟩ := hlt
  -- Find `αq : ℚ` in `[0, 1]` with `|αq - α| < ρ` and `qq : ℚ` in `[s₀ - δ, s₀ + δ]` with `|qq - τ| < ρ`.
  have hex_rat_Icc : ∀ {u v x : ℝ}, u < v → x ∈ Icc u v → ∃ q : ℚ, (q : ℝ) ∈ Icc u v ∧ |(q : ℝ) - x| < ρ := by
    intro u v x huv hx
    let lo := max u (x - ρ / 2)
    let hi := min v (x + ρ / 2)
    have hlo_lt_hi : lo < hi := by
      simp only [lo, hi, max_lt_iff, lt_min_iff]
      exact ⟨⟨huv, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt_hi
    refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
    rw [abs_lt]; constructor <;> linarith [le_max_right u (x - ρ / 2), min_le_right v (x + ρ / 2)]
  obtain ⟨αq, hαq_mem, hαq_d⟩ := hex_rat_Icc zero_lt_one hα
  obtain ⟨qq, hqq_mem, hqq_d⟩ := hex_rat_Icc (by linarith : s₀ - δ < s₀ + δ) hτ
  have hdist_lt : dist ((αq : ℝ), (qq : ℝ)) (α, τ) < ρ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hαq_d hqq_d
  have hflt := hρf hdist_lt ⟨hαq_mem, hqq_mem⟩
  have hαq_u : αq ∈ ratUnit := ⟨by exact_mod_cast hαq_mem.1, by exact_mod_cast hαq_mem.2⟩
  have hge := hk αq hαq_u qq hqq_mem
  exact not_lt.2 hge hflt

/-- Soundness of `polyConn`: if `w ∈ ball (posOf s₀) ε` satisfies `w ∈ arc ↔ (F w).im = 0`,
then `polyConn` preserves strict sign of `e.sign * (F w).im < 0`. -/
theorem sign_preserved_of_polyConn {z₀ : ℂ} {m : ℕ} {s₀ δ ε : ℝ} {H : Ray}
    {F : ℂ ≃ₜ ℂ} {e : Side} {a b : ℂ}
    (hδ : 0 < δ) (hcont : ContinuousOn (posOf z₀ m H) (Icc (s₀ - δ) (s₀ + δ)))
    (hbank : ∀ w ∈ ball (posOf z₀ m H s₀) ε, w ∈ posOf z₀ m H '' Icc (s₀ - δ) (s₀ + δ) ↔ (F w).im = 0)
    (hconn : polyConn z₀ m s₀ δ ε H a b)
    (ha : e.sign * (F a).im < 0) :
    e.sign * (F b).im < 0 := by
  have hstep : ∀ x y : ℂ, dist x (posOf z₀ m H s₀) < ε → dist y (posOf z₀ m H s₀) < ε →
      segDisjArc z₀ m s₀ δ H x y → e.sign * (F x).im < 0 → e.sign * (F y).im < 0 := by
    intro x y hx hy hseg hsignx
    let g : ℝ → ℝ := fun α => e.sign * (F ((1 - α) • x + α • y)).im
    have hgc : ContinuousOn g (Icc 0 1) := by
      have h1 : Continuous (fun α : ℝ => (1 - α) • x + α • y) := by fun_prop
      exact (continuous_const.mul (Complex.continuous_im.comp (F.continuous.comp h1))).continuousOn
    have hne0 : ∀ α ∈ Icc (0 : ℝ) 1, g α ≠ 0 := fun α hα h0 => by
      have hball : (1 - α) • x + α • y ∈ ball (posOf z₀ m H s₀) ε :=
        (convex_ball (posOf z₀ m H s₀) ε) (mem_ball.2 hx) (mem_ball.2 hy) (sub_nonneg.2 hα.2) hα.1 (by ring)
      have him0 : (F ((1 - α) • x + α • y)).im = 0 := by
        cases e <;> simp [g, Side.sign] at h0 <;> linarith
      obtain ⟨τ, hτ, hτeq⟩ := (hbank _ hball).2 him0
      exact segment_disjoint_of_segDisjArc hδ hcont hseg α hα τ hτ hτeq.symm
    by_contra hge; push_neg at hge
    have h0_mem : (0 : ℝ) ∈ Icc (g 0) (g 1) := ⟨by simpa [g] using hsignx.le, by simpa [g] using hge⟩
    obtain ⟨α, hα, hα0⟩ := intermediate_value_Icc zero_le_one hgc h0_mem
    exact hne0 α hα hα0
  obtain ⟨L, hL⟩ := hconn
  induction L generalizing a with
  | nil => exact hstep a b hL.1 hL.2.1 hL.2.2 ha
  | cons q L ih =>
    exact ih hL.2.2.2 (hstep a (qPt q) hL.1 hL.2.1 hL.2.2.1 ha)

/-- Completeness of `segDisjArc`: any closed segment disjoint from compact `posOf '' [s₀ - δ, s₀ + δ]`
satisfies `segDisjArc`. -/
theorem segDisjArc_of_disjoint {z₀ : ℂ} {m : ℕ} {s₀ δ : ℝ} {H : Ray} {a b : ℂ}
    (hδ : 0 < δ) (hcont : ContinuousOn (posOf z₀ m H) (Icc (s₀ - δ) (s₀ + δ)))
    (hdisj : ∀ α ∈ Icc (0 : ℝ) 1, (1 - α) • a + α • b ∉ posOf z₀ m H '' Icc (s₀ - δ) (s₀ + δ)) :
    segDisjArc z₀ m s₀ δ H a b := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSne : S.Nonempty := ⟨(0, s₀), ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩⟩
  let f : ℝ × ℝ → ℝ := fun p => dist ((1 - p.1) • a + p.1 • b) (posOf z₀ m H p.2)
  have hfc : ContinuousOn f S := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) • a + p.1 • b) S := by fun_prop
    have h2 : ContinuousOn (fun p : ℝ × ℝ => posOf z₀ m H p.2) S :=
      hcont.comp continuousOn_snd fun _ hp => hp.2
    exact h1.dist h2
  obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn hSne hfc
  have hfpos : 0 < f p₀ := dist_pos.2 fun heq => hdisj p₀.1 hp₀.1 ⟨p₀.2, hp₀.2, heq.symm⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hfpos
  refine ⟨k, fun α hα q hq => ?_⟩
  have hp_mem : ((α : ℝ), (q : ℝ)) ∈ S := ⟨⟨by exact_mod_cast hα.1, by exact_mod_cast hα.2⟩, hq⟩
  exact hk.le.trans (hmin hp_mem)

/-- Completeness of `polyConn`: every open connected subset `U ⊆ ball (posOf s₀) ε \ arc`
is rational-polygonally path-connected! -/
theorem polyConn_of_open_connected {z₀ : ℂ} {m : ℕ} {s₀ δ ε : ℝ} {H : Ray}
    {U : Set ℂ} (hδ : 0 < δ) (hcont : ContinuousOn (posOf z₀ m H) (Icc (s₀ - δ) (s₀ + δ)))
    (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hU_sub : U ⊆ ball (posOf z₀ m H s₀) ε \ posOf z₀ m H '' Icc (s₀ - δ) (s₀ + δ))
    {a : ℂ} (ha : a ∈ U) :
    ∀ b ∈ U, polyConn z₀ m s₀ δ ε H a b := by
  have hchain_append : ∀ L₁ L₂ x y w, polyChain z₀ m s₀ δ ε H x y L₁ →
      polyChain z₀ m s₀ δ ε H y w L₂ →
      ∀ q : ℚ × ℚ, qPt q = y → polyChain z₀ m s₀ δ ε H x w (L₁ ++ q :: L₂) := by
    intro L₁ L₂ x y w h1 h2 q hq
    induction L₁ generalizing x with
    | nil =>
      simp only [List.nil_append, polyChain]
      rw [hq]; exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
    | cons r L₁ ih =>
      simp only [List.cons_append, polyChain]
      exact ⟨h1.1, h1.2.1, h1.2.2.1, ih (qPt r) h1.2.2.2⟩
  have hchain_rev : ∀ L x y, polyChain z₀ m s₀ δ ε H x y L →
      polyChain z₀ m s₀ δ ε H y x L.reverse := by
    intro L
    induction L with
    | nil =>
      intro x y h
      refine ⟨h.2.1, h.1, ?_⟩
      obtain ⟨k, hk⟩ := h.2.2
      refine ⟨k, fun α hα q hq => ?_⟩
      have h1α : 1 - α ∈ ratUnit := ⟨sub_nonneg.2 hα.2, sub_le_self _ hα.1⟩
      have h := hk (1 - α) h1α q hq
      have heq : (1 - ((1 - α : ℚ) : ℝ)) • x + ((1 - α : ℚ) : ℝ) • y =
          (1 - (α : ℝ)) • y + (α : ℝ) • x := by
        push_cast; rw [sub_sub_cancel]; abel
      rwa [heq] at h
    | cons r L ih =>
      intro x y h
      simp only [List.reverse_cons]
      have h1 := ih (qPt r) y h.2.2.2
      have h2 : polyChain z₀ m s₀ δ ε H (qPt r) x [] := by
        refine ⟨h.2.1, h.1, ?_⟩
        obtain ⟨k, hk⟩ := h.2.2.1
        refine ⟨k, fun α hα q hq => ?_⟩
        have h1α : 1 - α ∈ ratUnit := ⟨sub_nonneg.2 hα.2, sub_le_self _ hα.1⟩
        have h' := hk (1 - α) h1α q hq
        have heq : (1 - ((1 - α : ℚ) : ℝ)) • x + ((1 - α : ℚ) : ℝ) • qPt r =
            (1 - (α : ℝ)) • qPt r + (α : ℝ) • x := by
          push_cast; rw [sub_sub_cancel]; abel
        rwa [heq] at h'
      exact hchain_append L.reverse [] y (qPt r) x h1 h2 r rfl
  -- Clean clopen proof using ONLY rational waypoints:
  -- Let `S := {w ∈ U | ∃ q : ℚ × ℚ, polyConn z₀ m s₀ δ ε H a (qPt q) ∧
  --   dist (qPt q) (posOf z₀ m H s₀) < ε ∧ dist w (posOf z₀ m H s₀) < ε ∧ segDisjArc z₀ m s₀ δ H (qPt q) w}`.
  -- Every `w ∈ S` satisfies `polyConn z₀ m s₀ δ ε H a w` (by appending `q` to the chain `a → qPt q`!).
  let S : Set ℂ := {w ∈ U | ∃ q : ℚ × ℚ, polyConn z₀ m s₀ δ ε H a (qPt q) ∧
    dist (qPt q) (posOf z₀ m H s₀) < ε ∧ dist w (posOf z₀ m H s₀) < ε ∧ segDisjArc z₀ m s₀ δ H (qPt q) w}
  have hS_imp : ∀ w ∈ S, polyConn z₀ m s₀ δ ε H a w := by
    rintro w ⟨_, q, ⟨L, hL⟩, hqd, hwd, hseg⟩
    exact ⟨L ++ [q], hchain_append L [] a (qPt q) w hL ⟨hqd, hwd, hseg⟩ q rfl⟩
  have hex_rat_in_ball : ∀ {c : ℂ} {ρ : ℝ}, 0 < ρ → ∃ q : ℚ × ℚ, qPt q ∈ ball c ρ := by
    intro c ρ hρ
    obtain ⟨q₁, hq₁_1, hq₁_2⟩ := exists_rat_btwn (show c.re - ρ / 2 < c.re + ρ / 2 by linarith)
    obtain ⟨q₂, hq₂_1, hq₂_2⟩ := exists_rat_btwn (show c.im - ρ / 2 < c.im + ρ / 2 by linarith)
    refine ⟨(q₁, q₂), ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hre : |(q₁ : ℝ) - c.re| < ρ / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have him : |(q₂ : ℝ) - c.im| < ρ / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    calc ‖qPt (q₁, q₂) - c‖ ≤ |(qPt (q₁, q₂) - c).re| + |(qPt (q₁, q₂) - c).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(q₁ : ℝ) - c.re| + |(q₂ : ℝ) - c.im| := by simp [qPt]
      _ < ρ / 2 + ρ / 2 := add_lt_add hre him
      _ = ρ := by ring
  have hseg_in_ball : ∀ {c u v : ℂ} {ρ : ℝ}, ball c ρ ⊆ U → u ∈ ball c ρ → v ∈ ball c ρ →
      segDisjArc z₀ m s₀ δ H u v := fun hsub hu hv =>
    segDisjArc_of_disjoint hδ hcont fun α hα =>
      (hU_sub (hsub ((convex_ball _ _) hu hv (sub_nonneg.2 hα.2) hα.1 (by ring)))).2
  -- `a ∈ S`
  have haS : a ∈ S := by
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hUo a ha
    obtain ⟨q, hq⟩ := hex_rat_in_ball (c := a) hρ
    have ha_b : a ∈ ball a ρ := mem_ball_self hρ
    have hseg_aq := hseg_in_ball hρU ha_b hq
    have hseg_qa := hseg_in_ball hρU hq ha_b
    exact ⟨ha, q, ⟨[], mem_ball.1 (hU_sub ha).1, mem_ball.1 (hU_sub (hρU hq)).1, hseg_aq⟩,
      mem_ball.1 (hU_sub (hρU hq)).1, mem_ball.1 (hU_sub ha).1, hseg_qa⟩
  -- `S` is open in `ℂ`!
  have hSo : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwU, q, ⟨L, hL⟩, hqd, hwd, hseg⟩
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hUo w hwU
    -- Actually, we can pick a rational `q'` in `ball w ρ` — wait: `q` might not be in `ball w ρ`,
    -- but `qPt q` and `w` are joined by `[qPt q, w]` which is at positive distance `d_seg > 0` from `arc`!
    -- Even easier: shrink `ρ` so `ball w ρ ⊆ U` AND every segment `[qPt q, w']` for `w' ∈ ball w ρ`
    -- misses `arc` (since `[qPt q, w]` is compact and disjoint from compact `arc`!)!
    have hseg_disj : Disjoint ((fun α : ℝ => (1 - α) • qPt q + α • w) '' Icc 0 1)
        (posOf z₀ m H '' Icc (s₀ - δ) (s₀ + δ)) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨α, hα, rfl⟩ ⟨τ, hτ, hτeq⟩
      exact segment_disjoint_of_segDisjArc hδ hcont hseg α hα τ hτ hτeq.symm
    have hK1 : IsCompact ((fun α : ℝ => (1 - α) • qPt q + α • w) '' Icc 0 1) :=
      isCompact_Icc.image (by fun_prop)
    have hK2 : IsCompact (posOf z₀ m H '' Icc (s₀ - δ) (s₀ + δ)) := isCompact_Icc.image_of_continuousOn hcont
    obtain ⟨ρ₁, hρ₁, hρ₁_disj⟩ : ∃ ρ₁ > 0, ∀ α ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (s₀ - δ) (s₀ + δ),
        ρ₁ ≤ dist ((1 - α) • qPt q + α • w) (posOf z₀ m H τ) := by
      let S' := Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)
      let f' : ℝ × ℝ → ℝ := fun p => dist ((1 - p.1) • qPt q + p.1 • w) (posOf z₀ m H p.2)
      have hf'c : ContinuousOn f' S' :=
        (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) • qPt q + p.1 • w) S').dist
          (hcont.comp continuousOn_snd fun _ hp => hp.2)
      obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
        ⟨(0, s₀), ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩⟩ hf'c
      have hpos : 0 < f' p₀ := dist_pos.2 fun heq =>
        Set.disjoint_left.1 hseg_disj ⟨p₀.1, hp₀.1, rfl⟩ ⟨p₀.2, hp₀.2, heq.symm⟩
      exact ⟨f' p₀, hpos, fun α hα τ hτ => hmin ⟨hα, hτ⟩⟩
    let ρ' := min ρ (ρ₁ / 2)
    have hρ' : 0 < ρ' := lt_min hρ (half_pos hρ₁)
    refine ⟨ρ', hρ', fun w' hw' => ?_⟩
    have hw'U : w' ∈ U := hρU (ball_subset_ball (min_le_left _ _) hw')
    have hseg' : segDisjArc z₀ m s₀ δ H (qPt q) w' := by
      refine segDisjArc_of_disjoint hδ hcont fun α hα ⟨τ, hτ, hτeq⟩ => ?_
      have h1 := hρ₁_disj α hα τ hτ
      have h2 : dist ((1 - α) • qPt q + α • w') ((1 - α) • qPt q + α • w) ≤ dist w' w := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : ((1 - α) • qPt q + α • w') - ((1 - α) • qPt q + α • w) = α • (w' - w) := by
          rw [smul_sub]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg hα.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hα.2
      have h3 : dist w' w < ρ₁ / 2 := (mem_ball.1 hw').trans_le (min_le_right _ _)
      rw [← hτeq] at h1
      have := dist_triangle ((1 - α) • qPt q + α • w) ((1 - α) • qPt q + α • w') ((1 - α) • qPt q + α • w')
      rw [dist_comm] at h2
      linarith [dist_self ((1 - α) • qPt q + α • w')]
    exact ⟨hw'U, q, ⟨L, hL⟩, hqd, mem_ball.1 (hU_sub hw'U).1, hseg'⟩
  -- `U \ S` is ALSO open in `ℂ`!
  have hUSo : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwU, hwS⟩
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hUo w hwU
    refine ⟨ρ, hρ, fun w' hw' => ⟨hρU hw', fun hw'S => hwS ?_⟩⟩
    -- If `w' ∈ S`, then `polyConn a w'` holds! Pick a rational `q ∈ ball w ρ`; then `w' → q` and `q → w`
    -- stay in `ball w ρ ⊆ U`, giving `w ∈ S`!
    obtain ⟨q, hq⟩ := hex_rat_in_ball (c := w) hρ
    have hconn_w' : polyConn z₀ m s₀ δ ε H a w' := hS_imp w' hw'S
    obtain ⟨q', ⟨L', hL'⟩, hq'd, hw'd, hseg'⟩ := hw'S.2
    -- Even better: `q` is rational and `w', w ∈ ball w ρ`!
    -- Wait: to connect `a → q`, we need `w' → q` appended to `a → w'` (`q' → w' → q`) —
    -- just take `q₁` rational inside `ball w' ρ'` where `ball w' ρ' ⊆ ball w ρ ∩ {z | segDisjArc q' z}`!
    have hdisj' : ∀ α ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (s₀ - δ) (s₀ + δ),
        (1 - α) • qPt q' + α • w' ≠ posOf z₀ m H τ :=
      segment_disjoint_of_segDisjArc hδ hcont hseg'
    let S' := Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)
    let f' : ℝ × ℝ → ℝ := fun p => dist ((1 - p.1) • qPt q' + p.1 • w') (posOf z₀ m H p.2)
    have hf'c : ContinuousOn f' S' :=
      (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) • qPt q' + p.1 • w') S').dist
        (hcont.comp continuousOn_snd fun _ hp => hp.2)
    obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(0, s₀), ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩⟩ hf'c
    have hρ₁ : 0 < f' p₀ := dist_pos.2 fun heq => hdisj' p₀.1 hp₀.1 p₀.2 hp₀.2 heq
    have hrad' : 0 < min (ρ - dist w' w) (f' p₀ / 2) :=
      lt_min (sub_pos.2 (mem_ball.1 hw')) (half_pos hρ₁)
    obtain ⟨q₁, hq₁⟩ := hex_rat_in_ball (c := w') hrad'
    have hq₁_in : qPt q₁ ∈ ball w ρ := by
      rw [mem_ball]
      calc dist (qPt q₁) w ≤ dist (qPt q₁) w' + dist w' w := dist_triangle _ _ _
        _ < (ρ - dist w' w) + dist w' w := add_lt_add_right ((mem_ball.1 hq₁).trans_le (min_le_left _ _)) _
        _ = ρ := sub_add_cancel _ _
    have hseg_q'q₁ : segDisjArc z₀ m s₀ δ H (qPt q') (qPt q₁) := by
      refine segDisjArc_of_disjoint hδ hcont fun α hα ⟨τ, hτ, hτeq⟩ => ?_
      have h1 : f' p₀ ≤ dist ((1 - α) • qPt q' + α • w') (posOf z₀ m H τ) := hmin ⟨hα, hτ⟩
      have h2 : dist ((1 - α) • qPt q' + α • qPt q₁) ((1 - α) • qPt q' + α • w') ≤ dist (qPt q₁) w' := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : ((1 - α) • qPt q' + α • qPt q₁) - ((1 - α) • qPt q' + α • w') = α • (qPt q₁ - w') := by
          rw [smul_sub]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg hα.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hα.2
      have h3 : dist (qPt q₁) w' < f' p₀ / 2 := (mem_ball.1 hq₁).trans_le (min_le_right _ _)
      rw [← hτeq, dist_comm] at h1
      linarith
    have hconn_q₁ : polyConn z₀ m s₀ δ ε H a (qPt q₁) :=
      ⟨L' ++ [q'], hchain_append L' [] a (qPt q') (qPt q₁) hL'
        ⟨hq'd, mem_ball.1 (hU_sub (hρU hq₁_in)).1, hseg_q'q₁⟩ q' rfl⟩
    exact ⟨hwU, q₁, hconn_q₁, mem_ball.1 (hU_sub (hρU hq₁_in)).1, mem_ball.1 (hU_sub hwU).1,
      hseg_in_ball hρU hq₁_in (mem_ball_self hρ)⟩
  -- Since `U` is preconnected, `U ⊆ S ∪ (U \ S)`, `S` and `U \ S` are open and disjoint, and `a ∈ U ∩ S`,
  -- we must have `U ⊆ S`!
  have hU_sub_S : U ⊆ S :=
    hUc.subset_left_of_subset_union hSo hUSo disjoint_sdiff_self_right
      (fun x hx => by by_cases hxS : x ∈ S; exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩) ⟨a, ha, haS⟩
  exact fun b hb => hS_imp b (hU_sub_S hb)

/-- Measurable least-index selector with default `0`. -/
def findOrZero {α : Type*} (P : ℕ → α → Prop) (x : α) : ℕ :=
  if h : ∃ j, P j x then Nat.find h else 0

theorem measurable_findOrZero {α : Type*} [MeasurableSpace α] {P : ℕ → α → Prop}
    (hP : ∀ j, MeasurableSet {x | P j x}) :
    Measurable (findOrZero P) := by
  refine measurable_to_countable fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have heq : findOrZero P ⁻¹' {0} = {x | P 0 x} ∪ (⋂ j : ℕ, {x | ¬ P j x}) := by
      ext x; simp only [mem_preimage, mem_singleton_iff, findOrZero, mem_union, mem_setOf_eq, mem_iInter]
      split_ifs with h
      · constructor
        · intro h0; left; have := Nat.find_spec h; rwa [h0] at this
        · rintro (h0 | hall)
          · exact Nat.eq_zero_of_le_zero (Nat.find_min' h h0)
          · obtain ⟨j, hj⟩ := h; exact (hall j hj).elim
      · push_neg at h; exact ⟨fun _ => Or.inr h, fun _ => rfl⟩
    rw [heq]
    exact (hP 0).union (MeasurableSet.iInter fun j => (hP j).compl)
  · have heq : findOrZero P ⁻¹' {k} = {x | P k x} ∩ (⋂ j < k, {x | ¬ P j x}) := by
      ext x; simp only [mem_preimage, mem_singleton_iff, findOrZero, mem_inter_iff, mem_setOf_eq, mem_iInter]
      split_ifs with h
      · constructor
        · intro hfk
          exact ⟨hfk ▸ Nat.find_spec h, fun j hj => Nat.find_min h (hfk.symm ▸ hj)⟩
        · rintro ⟨hkx, hmin⟩
          exact le_antisymm (Nat.find_min' h hkx)
            (not_lt.1 fun hlt => hmin (Nat.find h) hlt (Nat.find_spec h))
      · refine ⟨fun h0 => absurd h0.symm hk, fun ⟨hkx, _⟩ => (h ⟨k, hkx⟩).elim⟩
    rw [heq]
    exact (hP k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hP j).compl)

/-- Recursive measurable sequence selector `i_fn` returning indices `> 0` with distinct `z (i_fn H n)`
converging to `posOf s₀` and polygonally connected to `z (j₀ + 1)`. -/
def selectSeq (z : ℕ → ℂ) (m : ℕ) (s₀ δ ε : ℝ) (j₀ : ℕ) (H : Ray) : ℕ → ℕ :=
  let step : (n : ℕ) → (Fin n → ℕ) → ℕ := fun n prev =>
    1 + findOrZero (fun j (p : Ray × (Fin n → ℕ)) =>
      dist (z (j + 1)) (posOf (z 0) m p.1 s₀) < 1 / ((n : ℝ) + 1) ∧
      polyConn (z 0) m s₀ δ ε p.1 (z (j₀ + 1)) (z (j + 1)) ∧
      ∀ k : Fin n, z (j + 1) ≠ z (p.2 k)) (H, prev)
  let recVec : ∀ n : ℕ, Fin n → ℕ :=
    Nat.rec (fun k => k.elim0) (fun n prev k =>
      if h : k.1 < n then prev ⟨k.1, h⟩ else step n prev)
  fun n => recVec (n + 1) ⟨n, Nat.lt_succ_self n⟩

theorem selectSeq_ne_zero (z : ℕ → ℂ) (m : ℕ) (s₀ δ ε : ℝ) (j₀ : ℕ) (H : Ray) (n : ℕ) :
    selectSeq z m s₀ δ ε j₀ H n ≠ 0 := by
  unfold selectSeq
  dsimp only
  simp [Nat.lt_irrefl]

theorem measurable_selectSeq (z : ℕ → ℂ) (m : ℕ) (s₀ δ ε : ℝ) (j₀ : ℕ) :
    Measurable (selectSeq z m s₀ δ ε j₀) := by
  -- Prove by induction on `n` that `recVec n : Ray → (Fin n → ℕ)` is measurable!
  let step : (n : ℕ) → Ray × (Fin n → ℕ) → ℕ := fun n p =>
    1 + findOrZero (fun j (q : Ray × (Fin n → ℕ)) =>
      dist (z (j + 1)) (posOf (z 0) m q.1 s₀) < 1 / ((n : ℝ) + 1) ∧
      polyConn (z 0) m s₀ δ ε q.1 (z (j₀ + 1)) (z (j + 1)) ∧
      ∀ k : Fin n, z (j + 1) ≠ z (q.2 k)) p
  have hstep_m : ∀ n, Measurable (step n) := fun n => by
    refine measurable_const.add (measurable_findOrZero fun j => ?_)
    have hpos0 : Measurable (fun q : Ray × (Fin n → ℕ) => posOf (z 0) m q.1 s₀) :=
      ((((N20_0.measurable_planeEval s₀).2.2).comp (measurable_pi_apply m)).add measurable_const).comp
        measurable_fst
    have h1 : MeasurableSet {q : Ray × (Fin n → ℕ) | dist (z (j + 1)) (posOf (z 0) m q.1 s₀) < 1 / ((n : ℝ) + 1)} :=
      measurableSet_lt (measurable_const.dist hpos0) measurable_const
    have h2 : MeasurableSet {q : Ray × (Fin n → ℕ) | polyConn (z 0) m s₀ δ ε q.1 (z (j₀ + 1)) (z (j + 1))} :=
      (measurableSet_polyConn (z 0) m s₀ δ ε (z (j₀ + 1)) (z (j + 1))).preimage measurable_fst
    have h3 : MeasurableSet {q : Ray × (Fin n → ℕ) | ∀ k : Fin n, z (j + 1) ≠ z (q.2 k)} := by
      have heq : {q : Ray × (Fin n → ℕ) | ∀ k : Fin n, z (j + 1) ≠ z (q.2 k)} =
          ⋂ k : Fin n, (fun q : Ray × (Fin n → ℕ) => q.2 k) ⁻¹' {i : ℕ | z (j + 1) ≠ z i} := by
        ext q; simp
      rw [heq]
      exact MeasurableSet.iInter fun k =>
        (measurable_discrete _).preimage ((measurable_pi_apply k).comp measurable_snd)
    exact (h1.inter h2).inter h3
  let recVec : (n : ℕ) → Ray → (Fin n → ℕ) :=
    Nat.rec (fun _ k => k.elim0) (fun n prev H k =>
      if h : k.1 < n then prev H ⟨k.1, h⟩ else step n (H, prev H))
  have hrec_m : ∀ n, Measurable (recVec n) := fun n => by
    induction n with
    | zero => exact measurable_pi_iff.2 fun k => k.elim0
    | succ n ih =>
      refine measurable_pi_iff.2 fun k => ?_
      dsimp only [recVec]
      by_cases hk : k.1 < n
      · simp only [dif_pos hk]; exact (measurable_pi_apply ⟨k.1, hk⟩).comp ih
      · simp only [dif_neg hk]; exact (hstep_m n).comp (measurable_id.prodMk ih)
  refine measurable_pi_iff.2 fun n => ?_
  exact (measurable_pi_apply ⟨n, Nat.lt_succ_self n⟩).comp (hrec_m (n + 1))

/-- On a sample `H` where a nonempty open connected one-sided region `U₁ ⊆ points U ∩ (ball (posOf s₀) ε \ arc)`
touches `posOf s₀` and contains `z (j₀ + 1)`, `selectSeq` produces an injective approaching sequence! -/
theorem selectSeq_good {U : Window} {z : ℕ → ℂ} (hdense : denseList U (fun i : ℕ => z (i + 1)))
    {m : ℕ} {s₀ δ ε : ℝ} {j₀ : ℕ} {H : Ray} {F : Flattening} {e : Side}
    (hδ : 0 < δ) (hcont : ContinuousOn (posOf (z 0) m H) (Icc (s₀ - δ) (s₀ + δ)))
    (hbank : ∀ w ∈ ball (posOf (z 0) m H s₀) ε, w ∈ posOf (z 0) m H '' Icc (s₀ - δ) (s₀ + δ) ↔ (F.F w).im = 0)
    (hF0 : F.F (posOf (z 0) m H s₀) = 0)
    {U₁ : Set ℂ} (hU₁o : IsOpen U₁) (hU₁c : IsPreconnected U₁)
    (hU₁U : U₁ ⊆ points U)
    (hU₁_sub : U₁ ⊆ ball (posOf (z 0) m H s₀) ε \ posOf (z 0) m H '' Icc (s₀ - δ) (s₀ + δ))
    (hU₁_touch : ∀ ρ > 0, (U₁ ∩ ball (posOf (z 0) m H s₀) ρ).Nonempty)
    (hj₀_in : z (j₀ + 1) ∈ U₁) (hj₀_sign : e.sign * (F.F (z (j₀ + 1))).im < 0) :
    let i := selectSeq z m s₀ δ ε j₀ H
    Function.Injective (z ∘ i) ∧ (∀ n, i n ≠ 0) ∧
    Tendsto (z ∘ i) atTop (𝓝 (posOf (z 0) m H s₀)) ∧
    (∀ n, e.sign * (F.F (z (i n))).im < 0) := by
  intro i
  -- First prove every step `n` finds a valid witness `j`!
  let step : (n : ℕ) → (Fin n → ℕ) → ℕ := fun n prev =>
    1 + findOrZero (fun j (p : Ray × (Fin n → ℕ)) =>
      dist (z (j + 1)) (posOf (z 0) m p.1 s₀) < 1 / ((n : ℝ) + 1) ∧
      polyConn (z 0) m s₀ δ ε p.1 (z (j₀ + 1)) (z (j + 1)) ∧
      ∀ k : Fin n, z (j + 1) ≠ z (p.2 k)) (H, prev)
  let recVec : ∀ n : ℕ, Fin n → ℕ :=
    Nat.rec (fun k => k.elim0) (fun n prev k =>
      if h : k.1 < n then prev ⟨k.1, h⟩ else step n prev)
  have hrec_eq : ∀ n (k : Fin n), recVec n k = i k.1 := by
    intro n
    induction n with
    | zero => intro k; exact k.elim0
    | succ n ih =>
      intro k
      by_cases hk : k.1 < n
      · change (if h : k.1 < n then recVec n ⟨k.1, h⟩ else step n (recVec n)) = i k.1
        rw [dif_pos hk]; exact ih ⟨k.1, hk⟩
      · have hkeq : k.1 = n := le_antisymm (Nat.lt_succ_iff.1 k.2) (not_lt.1 hk)
        have : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkeq
        subst this; rfl
  have hex_step : ∀ n : ℕ, ∃ j : ℕ,
      dist (z (j + 1)) (posOf (z 0) m H s₀) < 1 / ((n : ℝ) + 1) ∧
      polyConn (z 0) m s₀ δ ε H (z (j₀ + 1)) (z (j + 1)) ∧
      ∀ k : Fin n, z (j + 1) ≠ z (recVec n k) := fun n => by
    let W : Set ℂ := (U₁ ∩ ball (posOf (z 0) m H s₀) (1 / ((n : ℝ) + 1))) \
      (Finset.univ.image (fun k : Fin n => z (recVec n k)) : Set ℂ)
    have hWo : IsOpen W :=
      (hU₁o.inter isOpen_ball).sdiff (Finset.finite_toSet _).isClosed
    have hWne : W.Nonempty := by
      obtain ⟨c, hc⟩ := hU₁_touch (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (hU₁o.inter isOpen_ball) c hc
      -- A nonempty open ball in `ℂ` is infinite, so it cannot be contained in a finite set!
      have hinf : (ball c ρ).Infinite := by
        intro hfin
        have hsub : (fun t : ℝ => c + (t : ℂ)) '' Ioo 0 ρ ⊆ ball c ρ := by
          rintro _ ⟨t, ht, rfl⟩
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          exact ht.2
        have hfin2 := (hfin.subset hsub).preimage (fun a _ b _ h => by
          simpa [Complex.ofReal_inj] using add_left_cancel h)
        exact (Set.Ioo_infinite hρ) hfin2
      obtain ⟨w, hw_b, hw_not⟩ := (hinf.diff (Finset.finite_toSet _)).nonempty
      exact ⟨w, hρsub hw_b, hw_not⟩
    obtain ⟨w, hw⟩ := hWne
    have hwU : w ∈ points U := hU₁U hw.1.1
    have hw_cl : w ∈ closure (range fun j : ℕ => z (j + 1)) := hdense.2 hwU
    obtain ⟨_, ⟨j, rfl⟩, hjW⟩ := mem_closure_iff.1 hw_cl W hWo hw
    refine ⟨j, mem_ball.1 hjW.1.2,
      polyConn_of_open_connected hδ hcont hU₁o hU₁c hU₁_sub hj₀_in (z (j + 1)) hjW.1.1,
      fun k heq => hjW.2 ?_⟩
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
    exact ⟨k, heq.symm⟩
  have hi_spec : ∀ n : ℕ,
      dist (z (i n)) (posOf (z 0) m H s₀) < 1 / ((n : ℝ) + 1) ∧
      polyConn (z 0) m s₀ δ ε H (z (j₀ + 1)) (z (i n)) ∧
      ∀ k < n, z (i n) ≠ z (i k) := fun n => by
    have hi_eq : i n = 1 + findOrZero (fun j (p : Ray × (Fin n → ℕ)) =>
        dist (z (j + 1)) (posOf (z 0) m p.1 s₀) < 1 / ((n : ℝ) + 1) ∧
        polyConn (z 0) m s₀ δ ε p.1 (z (j₀ + 1)) (z (j + 1)) ∧
        ∀ k : Fin n, z (j + 1) ≠ z (p.2 k)) (H, recVec n) := by
      change (if h : n < n then recVec n ⟨n, h⟩ else step n (recVec n)) = _
      rw [dif_neg (Nat.lt_irrefl n)]
    rw [hi_eq, findOrZero, dif_pos (hex_step n)]
    have hsp := Nat.find_spec (hex_step n)
    have h1 : 1 + Nat.find (hex_step n) = Nat.find (hex_step n) + 1 := Nat.add_comm _ _
    rw [h1]
    exact ⟨hsp.1, hsp.2.1, fun k hk => by rw [← hrec_eq n ⟨k, hk⟩]; exact hsp.2.2 ⟨k, hk⟩⟩
  refine ⟨?_, fun n => selectSeq_ne_zero z m s₀ δ ε j₀ H n, ?_, ?_⟩
  · intro n₁ n₂ heq
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact ((hi_spec n₂).2.2 n₁ hlt heq.symm).elim
    · rfl
    · exact ((hi_spec n₁).2.2 n₂ hgt heq).elim
  · rw [Metric.tendsto_atTop]
    intro ρ hρ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hi_spec n).1
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact h1.trans (h2.trans_lt hN)
  · intro n
    exact sign_preserved_of_polyConn hδ hcont hbank (hi_spec n).2.1 hj₀_sign

/-! ### Part 4: Main theorem `shortHelpers_of_hyps` -/

/-- Auxiliary: restricting an `ℕ`-indexed `OrdinaryFamily` to a pair `(0, i)` (`i : ℕ`) yields
a `Fin 2`-indexed `OrdinaryFamily`. -/
theorem ordinaryFamily_pair {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ}
    {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) (i : ℕ) (hi : i ≠ 0) :
    OrdinaryFamily b k P (fun c : Fin 2 => z (if c = 0 then 0 else i)) (fun _ => θ) h
      (fun x c => γ x (if c = 0 then 0 else i)) := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun c => ?_, ?_⟩
  · fin_cases c
    · simpa using hf.2.2.2.2.1 0
    · simpa using hf.2.2.2.2.1 i
  · -- `IndependentOver P h` passes to any injective reindexing `Fin 2 → ℕ`!
    -- Wait: let's check `IndependentOver` definition! `IndependentOver P h γ` is conditional independence
    -- of `γ · c` given `h` for distinct indices `c` — passing to an injective index map `idx : Fin 2 → ℕ`
    -- (namely `0 ↦ 0, 1 ↦ i`, injective because `i ≠ 0`) preserves `IndependentOver`!
    obtain ⟨K, hK_given, hK_prod⟩ := hf.2.2.2.2.2
    let idx : Fin 2 → ℕ := fun c => if c = 0 then 0 else i
    have hidx_inj : Function.Injective idx := by
      intro c₁ c₂ heq
      fin_cases c₁ <;> fin_cases c₂
      · rfl
      · exact (hi heq.symm).elim
      · exact (hi heq).elim
      · rfl
    let proj : (ℕ → Ray) → (Fin 2 → Ray) := fun r c => r (idx c)
    have hproj_m : Measurable proj := measurable_pi_iff.2 fun c => measurable_pi_apply (idx c)
    -- Disintegration of `proj ∘ γ` given `h` is `(K ·).map proj`, which is the product of marginals!
    refine ⟨fun u => (K u).map proj, ?_, ?_⟩
    · refine ⟨hK_given.1, hproj_m.comp_aemeasurable hK_given.2.1, ?_, ?_, ?_⟩
      · exact (Measure.measurable_map _ hproj_m).comp_aemeasurable hK_given.2.2.1
      · filter_upwards [hK_given.2.2.2.1] with u hu
        exact Measure.isProbabilityMeasure_map hproj_m.aemeasurable
      · intro A B hA hB
        have h1 := hK_given.2.2.2.2 A (proj ⁻¹' B) hA (hproj_m hB)
        refine h1.trans (setLIntegral_congr_fun (hK_given.1.measurableSet_preimage hA) ?_)
        -- wait: `hK_given.1` is `AEMeasurable`, use `Measure.map_apply hproj_m hB` pointwise!
        exact Eventually.of_forall fun x _ => (Measure.map_apply hproj_m hB).symm
    · filter_upwards [hK_prod, hK_given.2.2.2.1] with u hu hprob
      -- `K u` is an independent product over `ℕ`, so `(K u).map proj` is an independent product over `Fin 2`!
      haveI := hprob
      intro S hS
      rw [Measure.map_apply hproj_m (MeasurableSet.univ_pi hS)]
      have hpre : proj ⁻¹' Set.univ.pi S =
          Set.univ.pi (fun n : ℕ => if n = 0 then S 0 else if n = i then S 1 else univ) := by
        ext r; simp only [mem_preimage, mem_univ_pi, proj, idx]
        constructor
        · intro h n
          by_cases h0 : n = 0
          · subst h0; simpa using h 0
          · simp only [if_neg h0]
            by_cases hni : n = i
            · subst hni; simpa [h0] using h 1
            · simp [hni]
        · intro h c
          fin_cases c
          · simpa using h 0
          · simpa [hi] using h i
      rw [hpre]
      let T : ℕ → Set Ray := fun n => if n = 0 then S 0 else if n = i then S 1 else univ
      have hTm : ∀ n, MeasurableSet (T n) := fun n => by
        dsimp only [T]; split_ifs; exact hS 0; exact hS 1; exact MeasurableSet.univ
      have hTsupp : {n : ℕ | T n ≠ univ} ⊆ ({0, i} : Finset ℕ) := by
        intro n hn; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
        by_contra hnot; push_neg at hnot; exact hn (by simp [T, hnot.1, hnot.2])
      have hprod := hu ({0, i} : Finset ℕ) T hTm (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [T, hn.1, hn.2])
      rw [hprod, Finset.prod_pair hi.symm, Fin.prod_univ_two]
      have hT0 : T 0 = S 0 := by simp [T]
      have hTi : T i = S 1 := by simp [T, hi]
      rw [hT0, hTi]
      congr 1 <;> rw [Measure.map_apply (measurable_pi_apply _) (hS _),
        Measure.map_apply hproj_m (measurable_pi_apply _ (hS _))] <;> rfl

/-- **Main theorem of `N27_3ShortHelpers`**: `ShortHelpers k` proved strictly from
`ShrinkingTrials k`, `PairFreshRule k`, `Exhausts`, and `RayLogRegular`. -/
theorem shortHelpers_of_hyps {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} {P : Measure Ω}
    {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    (hdense : denseList b.U (fun i : ℕ => z (i + 1)))
    (hShrink : ShrinkingTrials k)
    (hPairRule : PairFreshRule k)
    (hExh : ∀ i : ℕ, Exhausts (around b.U (z i)) (exhauster (around b.U (z i))))
    (hReg : ∀ᵐ x ∂P, ∀ i : ℕ, RayLogRegular (around b.U (z i)) (γ x i)) :
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
      ∀ r u v, r < u → u < v → FreshInterval (a 0) r v →
        ∀ O ∈ 𝓝 ((a 0).pos r), ∃ i : ℕ, i ≠ 0 ∧ ConfinedHelper (a 0) (a i) k r u v O := by
  have hk : flowing k := hf.1
  let V := around b.U (z 0)
  let X : Ω → Ray := fun x => γ x 0
  have hX_m : AEMeasurable X P := (hf.2.2.2.2.1 0).2.1
  have hReg0 : ∀ᵐ x ∂P, RayLogRegular V (X x) := hReg.mono fun _ hx => hx 0
  have hcont0 : ∀ᵐ x ∂P, ∀ j, X x j ∈ N20_0.planeCont := hReg0.mono fun _ hx j => (hx.2.1 j).1
  -- 1. Countable intersection of `hPairRule` over all `i ≠ 0`.
  have hPair_all : ∀ᵐ x ∂P, ∀ i : ℕ, i ≠ 0 →
      let a₀ := Passage.ray b.U (z 0) (γ x 0) k θ
      let aᵢ := Passage.ray b.U (z i) (γ x i) k θ
      (∀ T s t, a₀.firstAt aᵢ T s t → a₀.rule aᵢ k s t) ∧
      (∀ s t, a₀.freshAt aᵢ s t → a₀.matchedIn aᵢ k s t → a₀.matchedOut aᵢ k s t) := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · exact (hPairRule b P _ _ h _ (ordinaryFamily_pair hf i hi)).mono fun x hx _ => by
        simpa [hi] using hx
  -- 2. Countable intersection of `hShrink` over all tuples `p = (T_q, m, s_q, δ_q, ε_q, j₀, e)`.
  let Params := ℚ × ℕ × ℚ × ℚ × ℚ × ℕ × Side
  have hShrink_all : ∀ᵐ x ∂P, ∀ (T_q : ℚ) (m : ℕ) (s_q δ_q ε_q : ℚ) (j₀ : ℕ) (e : Side),
      let T : ℝ := min (T_q : ℝ) (Ray.endTime V (X x) m)
      let i_seq : ℕ → ℕ := selectSeq z m (s_q : ℝ) (δ_q : ℝ) (ε_q : ℝ) j₀ (Ray.history V (X x) T)
      let a := fun j => Passage.ray b.U (z j) (γ x j) k θ
      (s_q : ℝ) < T → (a 0).isolatedIn ((a 0).I ∩ Iic T) (s_q : ℝ) →
      (a 0).pos (s_q : ℝ) ≠ z 0 → Function.Injective (z ∘ i_seq) → (∀ n, i_seq n ≠ 0) →
      (a 0).approaching (s_q : ℝ) e (z ∘ i_seq) →
      ∀ O' ∈ 𝓝 ((a 0).pos (s_q : ℝ)), ∃ᶠ n in atTop, (a 0).trial (a (i_seq n)) k e T O' := by
    rw [ae_all_iff]; intro T_q
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro s_q
    rw [ae_all_iff]; intro δ_q
    rw [ae_all_iff]; intro ε_q
    rw [ae_all_iff]; intro j₀
    rw [ae_all_iff]; intro e
    let T_fn : Ω → ℝ := fun x => min (T_q : ℝ) (Ray.endTime V (X x) m)
    let s_fn : Ω → ℝ := fun _ => (s_q : ℝ)
    let i_fn : Ω → ℕ → ℕ := fun x =>
      selectSeq z m (s_q : ℝ) (δ_q : ℝ) (ε_q : ℝ) j₀ (Ray.history V (X x) (T_fn x))
    have hInd : Ray.individual V P X T_fn := ray_individual_min_endTime hX_m hReg0 (T_q : ℝ) m
    have hRec : Recovers P (Ray.markedRecord V X T_fn) (fun x => (s_fn x, i_fn x)) := by
      refine ⟨aemeasurable_markedRecord hX_m hInd.1.1 hcont0,
        fun rec => ((s_q : ℝ), selectSeq z m (s_q : ℝ) (δ_q : ℝ) (ε_q : ℝ) j₀ rec.2),
        measurable_const.prodMk ((measurable_selectSeq z m (s_q : ℝ) (δ_q : ℝ) (ε_q : ℝ) j₀).comp measurable_snd),
        Eventually.of_forall fun _ => rfl⟩
    exact hShrink b P z θ h γ hf T_fn s_fn i_fn e hInd hRec
  -- 3. Pathwise argument on the single conull intersection!
  filter_upwards [hReg, hPair_all, hShrink_all] with x hxReg hxPair hxShrink
  intro a r u v hru huv hfr O hO
  obtain ⟨haI_o, haI_d, ha_pos_m, ha_cont, ha_lim, ha_loc, _⟩ := passage_of_rayLogRegular (hExh 0) (hxReg 0)
  -- Pick open `O_open ⊆ O ∩ points b.U` containing `(a 0).pos r`.
  have hpos_r_U : (a 0).pos r ∈ points b.U := by
    have hrI : r ∈ (a 0).I := hfr.2.1 ⟨le_rfl, (hru.trans huv).le⟩
    obtain ⟨m, hm⟩ := (ray_live_open_downward (hExh 0) (hxReg 0)).2.2 r |>.1 hrI
    rw [ha_pos_m m r hm.le]
    exact mem_around_iff'.1 (((hxReg 0).1 m).1.2.1 r hm)
  obtain ⟨O_open, hO_sub, hO_isOpen, hrO⟩ := mem_nhds_iff.1 (Filter.inter_mem hO (b.U.isOpen.mem_nhds hpos_r_U))
  -- Pick rational `s_q ∈ Ioo r u` with `(a 0).pos s_q ∈ O_open` and `(a 0).pos s_q ≠ z 0`!
  have hca0 := freshInterval_continuousOn hfr
  have hia0 := freshInterval_injOn hfr
  have hca_r : ContinuousWithinAt (a 0).pos (Icc r v) r := hca0 r ⟨le_rfl, (hru.trans huv).le⟩
  obtain ⟨u₁, hu₁_gt, hu₁_sub⟩ := mem_nhdsWithin_Ici_iff_exists_Ico_subset.1
    (hca_r.preimage_mem_nhdsWithin (hO_isOpen.mem_nhds hrO) |>
      Filter.mem_of_superset (nhdsWithin_mono r (Icc_subset_Ici_self)))
  -- Actually simpler: use `ContinuousAt (a 0).pos r` (since `a.I` is open)!
  have ha_at_r : ContinuousAt (a 0).pos r := ha_cont.continuousAt (haI_o.mem_nhds (hfr.2.1 ⟨le_rfl, (hru.trans huv).le⟩))
  obtain ⟨ρr, hρr, hρr_O⟩ := Metric.eventually_nhds_iff.1 (ha_at_r.eventually (hO_isOpen.mem_nhds hrO))
  let u' := min u (r + ρr / 2)
  have hru' : r < u' := lt_min hru (by linarith)
  -- Pick two distinct rationals in `(r, u')`; by `hia0`, at least one has `(a 0).pos s_q ≠ z 0`!
  obtain ⟨q₁, hq₁_1, hq₁_2⟩ := exists_rat_btwn hru'
  obtain ⟨q₂, hq₂_1, hq₂_2⟩ := exists_rat_btwn hq₁_2
  obtain ⟨s_q, hs_r, hs_u', hs_ne_z0⟩ : ∃ s_q : ℚ, r < (s_q : ℝ) ∧ (s_q : ℝ) < u' ∧ (a 0).pos (s_q : ℝ) ≠ z 0 := by
    by_cases h1 : (a 0).pos (q₁ : ℝ) ≠ z 0
    · exact ⟨q₁, hq₁_1, hq₁_2, h1⟩
    · push_neg at h1
      refine ⟨q₂, hq₁_1.trans hq₂_1, hq₂_2, fun h2 => hq₂_1.ne ?_⟩
      exact hia0 ⟨hq₁_1.le, (hq₁_2.trans_le (min_le_left _ _)).trans huv |>.le⟩
        ⟨(hq₁_1.trans hq₂_1).le, (hq₂_2.trans_le (min_le_left _ _)).trans huv |>.le⟩ (h1.trans h2.symm)
  have hs_u : (s_q : ℝ) < u := hs_u'.trans_le (min_le_left _ _)
  have hs_v : (s_q : ℝ) < v := hs_u.trans huv
  have hs_O : (a 0).pos (s_q : ℝ) ∈ O_open := hρr_O (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs_r)]; linarith [min_le_right u (r + ρr / 2)])
  -- Pick rational `T_q > v` close enough to `v` that `Icc v T_q ⊆ (a 0).I` AND `(a 0).pos s_q ∉ (a 0).pos '' Icc v T_q`!
  have hv_loc := (hfr.2.2 v ⟨(hru.trans huv).le, le_rfl⟩).1
  obtain ⟨dv, hdv, hdv_sub, hdv_cont, _, _⟩ := hv_loc
  have hne_sv : (a 0).pos (s_q : ℝ) ≠ (a 0).pos v := fun he =>
    hs_v.ne (hia0 ⟨hs_r.le, hs_v.le⟩ ⟨(hru.trans huv).le, le_rfl⟩ he)
  have hdist_sv : 0 < dist ((a 0).pos (s_q : ℝ)) ((a 0).pos v) := dist_pos.2 hne_sv
  have ha_at_v : ContinuousAt (a 0).pos v := hdv_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ηv, hηv, hηv_ball⟩ := Metric.continuousAt_iff.1 ha_at_v (dist ((a 0).pos (s_q : ℝ)) ((a 0).pos v) / 2) (half_pos hdist_sv)
  obtain ⟨T_q, hTq_gt, hTq_lt⟩ := exists_rat_btwn (show v < v + min dv ηv by linarith [lt_min hdv hηv])
  have hTq_I : (T_q : ℝ) ∈ (a 0).I := hdv_sub ⟨by linarith, (hTq_lt.trans_le (by linarith [min_le_left dv ηv])).le⟩
  obtain ⟨m, hm_ge⟩ := hTq_I
  have hT_eq : min (T_q : ℝ) (Ray.endTime V (X x) m) = (T_q : ℝ) := min_eq_left hm_ge
  -- Check `(a 0).isolatedIn ((a 0).I ∩ Iic T_q) s_q`!
  have hisol : (a 0).isolatedIn ((a 0).I ∩ Iic (T_q : ℝ)) (s_q : ℝ) := by
    have hfr_s := hfr.2.2 (s_q : ℝ) ⟨hs_r.le, hs_v.le⟩
    refine ⟨hfr_s.1, ⟨hfr.2.1 ⟨hs_r.le, hs_v.le⟩, (hs_v.trans hTq_gt).le⟩, fun N hN hcl => ?_⟩
    obtain ⟨ρN, hρN, hρN_sub⟩ := Metric.mem_nhds_iff.1 hN
    let J₁ := ((a 0).I ∩ Iic (s_q : ℝ)) \ N
    let J₂ := Icc ((s_q : ℝ) + min (ρN / 2) ((v - (s_q : ℝ)) / 2)) v
    let J₃ := Icc v (T_q : ℝ)
    have hsplit : ((a 0).I ∩ Iic (T_q : ℝ)) \ N ⊆ J₁ ∪ J₂ ∪ J₃ := fun t ⟨⟨htI, htT⟩, htN⟩ => by
      by_cases hle1 : t ≤ (s_q : ℝ)
      · exact Or.inl (Or.inl ⟨⟨htI, hle1⟩, htN⟩)
      · push_neg at hle1
        by_cases hle2 : t ≤ v
        · left; right
          refine ⟨?_, hle2⟩
          by_contra hlt; push_neg at hlt
          exact htN (hρN_sub (by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hle1)]
                                 linarith [min_le_left (ρN / 2) ((v - (s_q : ℝ)) / 2)]))
        · exact Or.inr ⟨le_of_not_ge hle2, htT⟩
    have hcl_sub := closure_mono (image_mono hsplit) hcl
    rw [image_union, image_union, closure_union, closure_union] at hcl_sub
    rcases hcl_sub with (h1 | h2) | h3
    · exact hfr_s.2.2 N hN h1
    · have hJ₂_sub : J₂ ⊆ Icc r v := fun t ht => ⟨by linarith [min_le_right (ρN / 2) ((v - (s_q : ℝ)) / 2), ht.1], ht.2⟩
      have hJ₂_c : IsCompact ((a 0).pos '' J₂) := isCompact_Icc.image_of_continuousOn (hca0.mono hJ₂_sub)
      rw [hJ₂_c.isClosed.closure_eq] at h2
      obtain ⟨t, ht, hteq⟩ := h2
      have := hia0 ⟨hs_r.le, hs_v.le⟩ (hJ₂_sub ht) hteq.symm
      have hpos_m : 0 < min (ρN / 2) ((v - (s_q : ℝ)) / 2) := lt_min (half_pos hρN) (half_pos (sub_pos.2 hs_v))
      linarith [ht.1]
    · have hJ₃_sub : J₃ ⊆ Icc (v - dv) (v + dv) := fun t ht =>
        ⟨by linarith [ht.1], ht.2.trans (hTq_lt.le.trans (by linarith [min_le_left dv ηv]))⟩
      have hJ₃_c : IsCompact ((a 0).pos '' J₃) := isCompact_Icc.image_of_continuousOn (hdv_cont.mono hJ₃_sub)
      rw [hJ₃_c.isClosed.closure_eq] at h3
      obtain ⟨t, ht, hteq⟩ := h3
      have hdt : dist t v < ηv := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2, min_le_right dv ηv]
      have hlt := hηv_ball hdt
      rw [hteq] at hlt
      linarith
  -- Construct a `Flattening` `F` straightening `a 0` at `s_q`!
  obtain ⟨F, hF⟩ := exists_flattening_of_localArc (hfr.2.2 (s_q : ℝ) ⟨hs_r.le, hs_v.le⟩).1
  -- Pick rational `δ_q > 0` so `[s_q - δ_q, s_q + δ_q] ⊆ Ioo r u ∩ N_F`!
  obtain ⟨_, hF0, NF, hNF, _, hNF_im⟩ := hF
  obtain ⟨ρF, hρF, hρF_sub⟩ := Metric.mem_nhds_iff.1 hNF
  let d_lim : ℝ := min (min ((s_q : ℝ) - r) (u - (s_q : ℝ))) (ρF / 2)
  have hd_lim : 0 < d_lim := lt_min (lt_min (sub_pos.2 hs_r) (sub_pos.2 hs_u)) (half_pos hρF)
  obtain ⟨δ_q, hδq_pos, hδq_lt⟩ := exists_rat_btwn hd_lim
  have hδq_sub_rv : Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)) ⊆ Icc r v := fun t ht =>
    ⟨by linarith [ht.1, min_le_left ((s_q : ℝ) - r) (u - (s_q : ℝ)), min_le_left (min ((s_q : ℝ) - r) (u - (s_q : ℝ))) (ρF / 2)],
     by linarith [ht.2, min_le_right ((s_q : ℝ) - r) (u - (s_q : ℝ)), min_le_left (min ((s_q : ℝ) - r) (u - (s_q : ℝ))) (ρF / 2)]⟩
  have hδq_sub_NF : Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)) ⊆ NF := fun t ht =>
    hρF_sub (by rw [mem_ball, Real.dist_eq, abs_le]; constructor <;>
      linarith [ht.1, ht.2, min_le_right (min ((s_q : ℝ) - r) (u - (s_q : ℝ))) (ρF / 2)] |>
      fun h => by linarith)
  -- Apply `exists_real_bank_of_local_line` to get a small ball `ball ((a 0).pos s_q) ε_q`
  -- where `w ∈ (a 0).pos '' [s_q - δ_q, s_q + δ_q] ↔ (F.F w).im = 0`!
  let w_arc : ℝ → ℂ := fun t => (a 0).pos ((s_q : ℝ) - (δ_q : ℝ) + 2 * (δ_q : ℝ) * t)
  have hw_maps : MapsTo (fun t : ℝ => (s_q : ℝ) - (δ_q : ℝ) + 2 * (δ_q : ℝ) * t)
      (Icc 0 1) (Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ))) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hwc : ContinuousOn w_arc (Icc 0 1) :=
    (hca0.mono hδq_sub_rv).comp (by fun_prop : Continuous fun t : ℝ => (s_q : ℝ) - (δ_q : ℝ) + 2 * (δ_q : ℝ) * t).continuousOn hw_maps
  have hwi : InjOn w_arc (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ he => by
    have := hia0 (hδq_sub_rv (hw_maps ht₁)) (hδq_sub_rv (hw_maps ht₂)) he; nlinarith [hδq_pos]
  have hw_mid : w_arc (1 / 2) = (a 0).pos (s_q : ℝ) := by dsimp only [w_arc]; congr 1; ring
  have hw_img : w_arc '' Icc 0 1 = (a 0).pos '' Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)) := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, hw_maps ht, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨(τ - ((s_q : ℝ) - (δ_q : ℝ))) / (2 * (δ_q : ℝ)),
        ⟨div_nonneg (by linarith [hτ.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hτ.2])⟩, ?_⟩
      dsimp only [w_arc]; congr 1; field_simp [hδq_pos.ne']; ring
  have hline : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), (F.F (w_arc t)).im = 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact hNF_im _ (hδq_sub_NF (hw_maps (Ioo_subset_Icc_self ht)))
  obtain ⟨N_bank, hN_bank_o, hN_bank_mem, hN_bank_iff⟩ :=
    exists_real_bank_of_local_line hwc hwi (by norm_num) F.F (hw_mid.symm ▸ hF0) hline
  rw [hw_mid] at hN_bank_mem
  obtain ⟨ε_raw, hε_raw, hε_sub⟩ := Metric.isOpen_iff.1 (hN_bank_o.inter hO_isOpen) ((a 0).pos (s_q : ℝ)) ⟨hN_bank_mem, hs_O⟩
  obtain ⟨ε_q, hεq_pos, hεq_lt⟩ := exists_rat_btwn hε_raw
  -- `posOf (z 0) m (Ray.history V (X x) T_q) τ = (a 0).pos τ` for all `τ ≤ T_q`!
  have hposOf_eq : ∀ τ ≤ (T_q : ℝ), posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) τ = (a 0).pos τ := fun τ hτ => by
    unfold posOf
    have h1 : (Ray.history V (X x) (T_q : ℝ) m).η τ = (X x m).η τ := by
      simp [Ray.history, PlaneRay.addIndex, PlaneRay.absolute, min_eq_right hτ]
    rw [h1, ha_pos_m m τ (hτ.trans hm_ge)]
  -- Pick `e := Side.right`, `r₁ > 0` with `F.F.symm '' ball 0 r₁ ⊆ ball ((a 0).pos s_q) ε_q`,
  -- and `j₀ : ℕ` with `z (j₀ + 1) ∈ U₁ := F.F.symm '' (ball 0 r₁ ∩ {ζ | e.sign * ζ.im < 0})`!
  let e : Side := Side.right
  have hFsymm_0 : F.F.symm 0 = (a 0).pos (s_q : ℝ) := F.F.symm_apply_eq.2 hF0.symm
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.1
    (isOpen_ball.preimage F.F.symm.continuous) (0 : ℂ) (by simp [hFsymm_0, hεq_pos])
  let H_half : Set ℂ := ball (0 : ℂ) r₁ ∩ {ζ : ℂ | e.sign * ζ.im < 0}
  have hH_o : IsOpen H_half :=
    isOpen_ball.inter (isOpen_lt (continuous_const.mul Complex.continuous_im) continuous_const)
  have hH_conv : Convex ℝ H_half := (convex_ball 0 r₁).inter (by
    intro x hx y hy α β hα hβ hαβ
    change e.sign * (α • x + β • y).im < 0
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have hx' : e.sign * x.im < 0 := hx
    have hy' : e.sign * y.im < 0 := hy
    have hmul : e.sign * (α * x.im + β * y.im) = α * (e.sign * x.im) + β * (e.sign * y.im) := by ring
    rw [hmul]
    rcases hα.eq_or_lt with rfl | hαp
    · have : β = 1 := by linarith
      subst this; simpa using hy'
    · exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg hαp hx') (mul_nonpos_of_nonneg_of_nonpos hβ hy'.le))
  let U₁ : Set ℂ := F.F.symm '' H_half
  have hU₁o : IsOpen U₁ := F.F.symm.isOpenMap _ hH_o
  have hU₁c : IsPreconnected U₁ := hH_conv.isPreconnected.image _ F.F.symm.continuous.continuousOn
  have hU₁_ball : U₁ ⊆ ball ((a 0).pos (s_q : ℝ)) (ε_q : ℝ) := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact hr₁_sub hζ.1
  have hU₁_U : U₁ ⊆ points b.U := fun w hw => (hO_sub (hε_sub (ball_subset_ball hεq_lt.le (hU₁_ball hw))).2).2
  have hU₁_sub : U₁ ⊆ ball (posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) (s_q : ℝ)) (ε_q : ℝ) \
      posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) '' Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)) := by
    rintro w ⟨ζ, hζ, rfl⟩
    have hwb := hr₁_sub hζ.1
    rw [hposOf_eq (s_q : ℝ) (hs_v.trans hTq_gt).le]
    refine ⟨hwb, ?_⟩
    rintro ⟨τ, hτ, hτeq⟩
    have hτle : τ ≤ (T_q : ℝ) := (hδq_sub_rv hτ).2.trans hTq_gt.le
    rw [hposOf_eq τ hτle] at hτeq
    have him0 : (F.F (F.F.symm ζ)).im = 0 := by
      rw [← hτeq]; exact hNF_im τ (hδq_sub_NF hτ)
    rw [F.F.apply_symm_apply] at him0
    have hlt := hζ.2; simp [him0] at hlt
  have hU₁_touch : ∀ ρ > 0, (U₁ ∩ ball (posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) (s_q : ℝ)) ρ).Nonempty := by
    intro ρ hρ
    rw [hposOf_eq (s_q : ℝ) (hs_v.trans hTq_gt).le]
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.continuousAt_iff.1 F.F.symm.continuous.continuousAt (x := 0) ρ hρ
    let t := min (r₁ / 2) (r₂ / 2)
    have ht : 0 < t := lt_min (half_pos hr₁) (half_pos hr₂)
    let ζ : ℂ := ⟨0, -e.sign * t⟩
    have hζ_norm : ‖ζ‖ = t := by
      have hsq : ‖ζ‖ ^ 2 = t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; cases e <;> simp [ζ, Side.sign] <;> ring
      nlinarith [norm_nonneg ζ]
    have hζ_H : ζ ∈ H_half := by
      refine ⟨by rw [mem_ball_zero_iff, hζ_norm]; linarith [min_le_left (r₁ / 2) (r₂ / 2)], ?_⟩
      cases e <;> simp [ζ, Side.sign] <;> linarith
    refine ⟨F.F.symm ζ, ⟨ζ, hζ_H, rfl⟩, ?_⟩
    rw [mem_ball, ← hFsymm_0]
    exact hr₂_sub (by rw [dist_zero_right, hζ_norm]; linarith [min_le_right (r₁ / 2) (r₂ / 2)])
  -- Pick `j₀ : ℕ` with `z (j₀ + 1) ∈ U₁` by density!
  obtain ⟨w₀, hw₀⟩ := hU₁_touch 1 zero_lt_one
  obtain ⟨_, ⟨j₀, rfl⟩, hj₀_in⟩ := mem_closure_iff.1 (hdense.2 (hU₁_U hw₀.1)) U₁ hU₁o hw₀.1
  have hj₀_sign : e.sign * (F.F (z (j₀ + 1))).im < 0 := by
    obtain ⟨ζ, hζ, hζeq⟩ := hj₀_in; rw [← hζeq, F.F.apply_symm_apply]; exact hζ.2
  -- Apply `selectSeq_good`!
  have hposOf_cont : ContinuousOn (posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)))
      (Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ))) :=
    (hca0.mono hδq_sub_rv).congr fun τ hτ => hposOf_eq τ ((hδq_sub_rv hτ).2.trans hTq_gt.le)
  have hposOf_bank : ∀ w ∈ ball (posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) (s_q : ℝ)) (ε_q : ℝ),
      w ∈ posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) '' Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)) ↔
      (F.F w).im = 0 := by
    intro w hw
    rw [hposOf_eq (s_q : ℝ) (hs_v.trans hTq_gt).le] at hw
    have himg : posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) '' Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)) =
        w_arc '' Icc 0 1 := by
      rw [hw_img]
      exact image_congr fun τ hτ => hposOf_eq τ ((hδq_sub_rv hτ).2.trans hTq_gt.le)
    rw [himg]
    exact hN_bank_iff w (hε_sub (ball_subset_ball hεq_lt.le hw)).1
  have hF0' : F.F (posOf (z 0) m (Ray.history V (X x) (T_q : ℝ)) (s_q : ℝ)) = 0 := by
    rw [hposOf_eq (s_q : ℝ) (hs_v.trans hTq_gt).le]; exact hF0
  obtain ⟨hi_inj, hi_ne0, hi_lim, hi_side⟩ :=
    selectSeq_good hdense hδq_pos hposOf_cont hposOf_bank hF0' hU₁o hU₁c hU₁_U hU₁_sub hU₁_touch hj₀_in hj₀_sign
  rw [hposOf_eq (s_q : ℝ) (hs_v.trans hTq_gt).le] at hi_lim
  let i_seq := selectSeq z m (s_q : ℝ) (δ_q : ℝ) (ε_q : ℝ) j₀ (Ray.history V (X x) (T_q : ℝ))
  have happ : (a 0).approaching (s_q : ℝ) e (z ∘ i_seq) :=
    ⟨hi_lim, F, hF, Eventually.of_forall hi_side⟩
  -- Use `trial_in_small_nhds_forces_time` to pick a tiny neighborhood `O'` of `(a 0).pos s_q` with `O' ⊆ O_open`
  -- such that every `trial` in `O'` has first-contact time `s' ∈ Ioo r u` and `closure O' ⊆ O_open`!
  obtain ⟨O_time, hO_time_nhds, hO_time_force⟩ :=
    trial_in_small_nhds_forces_time hfr hs_r hs_u huv hTq_gt
      (fun x hx => fun y hy => haI_d y x hy hx) ha_cont
  -- Pick `ρ_sm > 0` with `closedBall ((a 0).pos s_q) ρ_sm ⊆ O_open`, `ball ((a 0).pos s_q) ρ_sm ⊆ O_time`,
  -- and `z 0 ∉ ball ((a 0).pos s_q) ρ_sm`!
  obtain ⟨ρ_sm, hρ_sm, hρ_sm_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem (hO_isOpen.mem_nhds hs_O) hO_time_nhds)
      (isOpen_compl_singleton.mem_nhds hs_ne_z0))
  let O' : Set ℂ := ball ((a 0).pos (s_q : ℝ)) (ρ_sm / 2)
  have hO'_nhds : O' ∈ 𝓝 ((a 0).pos (s_q : ℝ)) := ball_mem_nhds _ (half_pos hρ_sm)
  have hO'_sub_O : O' ⊆ O := fun w hw => (hO_sub (hρ_sm_sub (ball_subset_ball (by linarith) hw)).1.1).1
  have hO'_not_z0 : z 0 ∉ O' := fun hw => (hρ_sm_sub (ball_subset_ball (by linarith) hw)).2 rfl
  have hO'_cl_U : closure O' ⊆ points b.U := fun w hw => by
    have hw_cb : w ∈ closedBall ((a 0).pos (s_q : ℝ)) (ρ_sm / 2) :=
      closure_minimal ball_subset_closedBall isClosed_closedBall hw
    exact (hO_sub (hρ_sm_sub (closedBall_subset_ball (by linarith) hw_cb)).1.1).2
  -- Fire `hxShrink`!
  have hfreq := hxShrink T_q m s_q δ_q ε_q j₀ e
  rw [hT_eq] at hfreq
  have hfreq' := hfreq (hs_v.trans hTq_gt) hisol hs_ne_z0 hi_inj hi_ne0 happ O' hO'_nhds
  -- Pick a sufficiently large `n` where `z (i_seq n) ∉ (a 0).earlier v`? Wait: `z (i_seq n)` is ALREADY off
  -- `(a 0).earlier v`? Actually `z (i_seq n) = z (i_seq n) ∈ U₁` and `U₁ ⊆ ball (a₀ s_q) ε_q \ arc`!
  -- Even simpler: since `(a 0).pos s_q ∈ O'`, for `n` with `z (i_seq n) ∈ O'` and `trial` holding:
  -- Wait: `trial` gives `b.earlier t' ⊆ O'`, and `z (i_seq n) = lim_{τ → -∞} b.pos τ ∈ b.earlier t'`,
  -- AND `z (i_seq n) ∈ ball (a₀ s_q) ε_q \ a₀ '' [s_q - δ_q, s_q + δ_q]` — wait: to know `z (i_seq n) ∉ (a 0).earlier v`,
  -- simply shrink `ε_q` (or pick `n` large enough) using `hisol`!
  -- Look: `hisol` says `(a 0).pos s_q ∉ closure ((a 0).pos '' (((a 0).I ∩ Iic T_q) \ Ioo (s_q - δ_q) (s_q + δ_q)))`!
  have hnot_rest : (a 0).pos (s_q : ℝ) ∉
      closure ((a 0).pos '' (((a 0).I ∩ Iic (T_q : ℝ)) \ Ioo ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)))) :=
    hisol.2.2 _ (Ioo_mem_nhds (by linarith) (by linarith))
  have hev_off_rest : ∀ᶠ n in atTop, z (i_seq n) ∉
      closure ((a 0).pos '' (((a 0).I ∩ Iic (T_q : ℝ)) \ Ioo ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)))) :=
    hi_lim.eventually (isClosed_closure.isOpen_compl.mem_nhds hnot_rest)
  have hev_in_ball : ∀ᶠ n in atTop, z (i_seq n) ∈ ball ((a 0).pos (s_q : ℝ)) (ε_q : ℝ) :=
    hi_lim.eventually (ball_mem_nhds _ hεq_pos)
  obtain ⟨n, htrial, hoff_rest, hin_ball⟩ := (hfreq'.and_eventually (hev_off_rest.and hev_in_ball)).exists
  set i_hit := i_seq n
  have hi_hit_ne0 : i_hit ≠ 0 := hi_ne0 n
  have hz_not_ev : z i_hit ∉ (a 0).earlier v := by
    intro hmem
    -- Split `(a 0).I ∩ Iic v` into `Icc (s_q - δ_q) (s_q + δ_q)` and the rest!
    have hsplit : (a 0).I ∩ Iic v ⊆
        Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ)) ∪
        (((a 0).I ∩ Iic (T_q : ℝ)) \ Ioo ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ))) := by
      intro t ⟨htI, htv⟩
      by_cases h1 : t ∈ Ioo ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ))
      · exact Or.inl (Ioo_subset_Icc_self h1)
      · exact Or.inr ⟨⟨htI, htv.trans hTq_gt.le⟩, h1⟩
    have hcl := closure_mono (image_mono hsplit) hmem
    rw [image_union, closure_union] at hcl
    rcases hcl with h1 | h2
    · have hK : IsCompact ((a 0).pos '' Icc ((s_q : ℝ) - (δ_q : ℝ)) ((s_q : ℝ) + (δ_q : ℝ))) :=
        isCompact_Icc.image_of_continuousOn (hca0.mono hδq_sub_rv)
      rw [hK.isClosed.closure_eq] at h1
      have him0 : (F.F (z i_hit)).im = 0 := by
        obtain ⟨τ, hτ, hτeq⟩ := h1; rw [← hτeq]; exact hNF_im τ (hδq_sub_NF hτ)
      have hsign := hi_side n
      simp [him0] at hsign
    · exact hoff_rest h2
  -- Extract `(s', t')` from `htrial`!
  obtain ⟨s', t', hfa, hearl_sub, hsig0, _⟩ := htrial
  have hs'_mem : s' ∈ Ioo r u := hO_time_force hfa (hearl_sub.trans fun w hw =>
    (hρ_sm_sub (ball_subset_ball (by linarith) hw)).1.2)
  have hpair := hxPair i_hit hi_hit_ne0
  have hrule := hpair.1 (T_q : ℝ) s' t' hfa
  have hmo : (a 0).matchedOut (a i_hit) k s' t' := rule_zero_gives_matchedOut hrule hsig0
  -- Disjointness `(a i_hit).pos '' (I ∩ Iio t')` from `(a 0).earlier v` (since `v < T_q`)!
  have hdisj_v : Disjoint ((a i_hit).pos '' ((a i_hit).I ∩ Iio t')) ((a 0).earlier v) := by
    refine Set.disjoint_left.2 ?_
    rintro w ⟨y, hy, rfl⟩ hw_ev
    -- `hfa` gives `Disjoint (b.pos '' (b.I ∩ Iio t')) (a.pos '' (a.I ∩ Iic T_q))`, and `a.earlier v ⊆ a.pos '' (a.I ∩ Iic T_q)`?
    -- Wait: `a.earlier v = closure (a.pos '' (a.I ∩ Iic v))`! By `closure_earlier_Iio_subset` (using `v < T_q`),
    -- `a.earlier v = insert (z 0) (a.pos '' (a.I ∩ Iic v))`!
    have hcl_a : (a 0).earlier v ⊆ insert (z 0) ((a 0).pos '' ((a 0).I ∩ Iic v)) := by
      intro p hp
      have h1 := closure_earlier_Iio_subset (a := a 0) (t' := v) (z₀ := z 0)
        (fun τ hτ => haI_d τ v hτ (hfr.2.1 ⟨(hru.trans huv).le, le_rfl⟩))
        (ha_cont.mono fun τ hτ => haI_d τ v hτ (hfr.2.1 ⟨(hru.trans huv).le, le_rfl⟩)) ha_lim
      -- Split `Iic v = Iio v ∪ {v}`!
      have hsp : (a 0).I ∩ Iic v = ((a 0).I ∩ Iio v) ∪ {v} := by
        ext τ; simp only [mem_inter_iff, mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
        constructor
        · rintro ⟨hI, hle⟩; rcases hle.eq_or_lt with rfl | hlt; exact Or.inr rfl; exact Or.inl ⟨hI, hlt⟩
        · rintro (⟨hI, hlt⟩ | rfl); exact ⟨hI, hlt.le⟩; exact ⟨hfr.2.1 ⟨(hru.trans huv).le, le_rfl⟩, le_rfl⟩
      rw [Passage.earlier, hsp, image_union, image_singleton, closure_union, closure_singleton] at hp
      rcases hp with hp1 | rfl
      · rcases h1 hp1 with rfl | ⟨τ, ⟨hτI, hτle⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨τ, ⟨hτI, hτle⟩, rfl⟩
      · exact Or.inr ⟨v, ⟨hfr.2.1 ⟨(hru.trans huv).le, le_rfl⟩, le_rfl⟩, rfl⟩
    rcases hcl_a hw_ev with heq_z0 | ⟨τ, ⟨hτI, hτv⟩, hτeq⟩
    · exact hO'_not_z0 (hearl_sub (heq_z0 ▸ subset_closure ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩))
    · exact Set.disjoint_left.1 hfa.2.2.2.2.2 ⟨y, hy, rfl⟩ ⟨τ, ⟨hτI, hτv.trans hTq_gt.le⟩, hτeq⟩
  -- Apply `agreesOn_max_extension` to get `w ∈ (a i_hit).I`!
  obtain ⟨hbI_o, hbI_d, _, hb_cont, hb_lim, hb_loc, hb_comp⟩ := passage_of_rayLogRegular (hExh i_hit) (hxReg i_hit)
  have hK_U : (a i_hit).earlier t' ∪ (a 0).pos '' Icc s' v ⊆ points b.U := by
    rintro w (hw | ⟨τ, hτ, rfl⟩)
    · exact hO'_cl_U (subset_closure (hearl_sub hw))
    · have hτI : τ ∈ (a 0).I := hfr.2.1 ⟨hs'_mem.1.le.trans hτ.1, hτ.2⟩
      obtain ⟨mτ, hmτ⟩ := (ray_live_open_downward (hExh 0) (hxReg 0)).2.2 τ |>.1 hτI
      rw [ha_pos_m mτ τ hmτ.le]
      exact mem_around_iff'.1 (((hxReg 0).1 mτ).1.2.1 τ hmτ)
  have hK_comp : IsCompact ((a i_hit).earlier t' ∪ (a 0).pos '' Icc s' v) := by
    refine IsCompact.union ?_ (isCompact_Icc.image_of_continuousOn (hca0.mono (Icc_subset_Icc_left hs'_mem.1.le)))
    exact (isCompact_closedBall ((a 0).pos (s_q : ℝ)) (ρ_sm / 2)).of_isClosed_subset isClosed_closure
      (hearl_sub.trans ball_subset_closedBall)
  obtain ⟨w, hwI, ht'w, hag, hfr_b, hdisj_final⟩ :=
    agreesOn_max_extension hk hfr hs'_mem.1 (hs'_mem.2.trans huv) hTq_gt hfa hmo hpair.2 hdisj_v
      (fun τ hτ => fun y hy => haI_d y τ hy hτ) ha_cont
      (fun τ hτ => fun y hy => hbI_d y τ hy hτ) hb_cont hb_lim hz_not_ev hb_loc
      (hb_comp _ hK_U hK_comp)
  exact ⟨i_hit, hi_hit_ne0, s', hs'_mem, t', hfa.2.2.2.1.2.1.1, w, hwI, ht'w,
    hearl_sub.trans hO'_sub_O, hag, hfr_b, hdisj_final⟩

end IGBlueprint.Lib.N27_3
