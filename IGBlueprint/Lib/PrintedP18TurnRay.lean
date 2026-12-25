import IGBlueprint.Lib.PrintedP4AnyOrder
import IGBlueprint.Lib.P4R1DRay
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N29_1TurnConstant

/-!
# Two passages with the same positions

Two passages run through the same points, perhaps with different clocks, and the arguments of the directed
secants of the second are those of the first plus one number `d` (`Reclock`). Then the flow line heights of
the second are those of the first plus `χ d` (`Reclock.bankedShift`).

Two regular lines from one interior point whose positions agree at the rational times of an open set of early
times agree there up to one whole number `n` of turns, so `d = 2π n` (`reclock_ray`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.PrintedIV.P18Turn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N27_1Fin
open IGBlueprint.Lib.N62_8Fin

/-- On the open set `S` of times the passage `c'`, read with the clock `g`, has the points of `c`, and its
secants have the arguments of the secants of `c` plus `d`. -/
structure Reclock (c c' : Passage) (S : Set ℝ) (g : ℝ → ℝ) (d : ℝ) : Prop where
  op : IsOpen S
  live : ∀ t ∈ S, g t ∈ c'.I
  cont : ContinuousOn g S
  mono : StrictMonoOn g S
  pos : ∀ t ∈ S, c'.pos (g t) = c.pos t
  arg : ∀ u ∈ S, ∀ w ∈ S, u < w → c'.arg (g u) (g w) = c.arg u w + d
  offset : c'.offset = c.offset

/-- The heights of the second passage are those of the first plus `χ d`. -/
theorem Reclock.bankedShift {c c' : Passage} {S : Set ℝ} {g : ℝ → ℝ} {d τ : ℝ} (hA : Reclock c c' S g d)
    (hτ : τ ∈ S) {k : ℝ} {U : Window} (h : Fld U) (V : Set ℂ) (hb : BankedIn k h c' V (g τ)) :
    BankedShift k h c V τ (chi k * d) := by
  intro σ r Φ L α ρ sc hΦ
  have hρc : ContinuousAt ρ 0 :=
    sc.time.continuousAt (Ioo_mem_nhds (neg_lt_zero.2 sc.pos) sc.pos)
  have hρ0 : ρ 0 ∈ S := by rw [sc.at_]; exact hτ
  obtain ⟨δ, hδ, hδρ⟩ := Metric.eventually_nhds_iff_ball.1
    (hρc.eventually (hA.op.mem_nhds hρ0))
  set m := min δ r with hm
  have hm0 : 0 < m := lt_min hδ sc.pos
  have hmr : m ≤ r := min_le_right _ _
  have hmI : Ioo (-m) m ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hmr) hmr
  have hS : ∀ x ∈ Ioo (-m) m, ρ x ∈ S := fun x hx => hδρ x (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_lt.2 hx).trans_le (min_le_left _ _))
  have hb1 : base m ⊆ base r := fun z hz => ⟨hz.1, hz.2.trans_le hmr⟩
  have hh1 : halfDisk m ⊆ halfDisk r := N26_2.halfDisk_mono hmr
  have hsc : SideChart c' σ (g τ) m Φ L α (g ∘ ρ) := by
    refine ⟨hm0, sc.cont.mono hb1, sc.inj.mono hb1, sc.diff.mono hh1,
      ⟨sc.pair.1.mono fun z hz => ⟨hb1 hz.1, hb1 hz.2.1, hz.2.2⟩,
        fun z hz w hw hne => sc.pair.2 z (hb1 hz) w (hb1 hw) hne⟩,
      fun z hz => sc.diag z (hh1 hz), congrArg g sc.at_, hA.cont.comp (sc.time.mono hmI) hS, ?_,
      fun x hx => ⟨hA.live _ (hS x hx), ?_⟩⟩
    · intro x hx y hy hxy
      have h1 := sc.mono (hmI hx) (hmI hy) hxy
      cases σ
      · simp only [Side.opp, Side.sign, one_mul] at h1
        simp only [Side.opp, Side.sign, one_mul, Function.comp]
        exact hA.mono (hS x hx) (hS y hy) h1
      · simp only [Side.opp, Side.sign, neg_mul, one_mul, neg_lt_neg_iff] at h1
        simp only [Side.opp, Side.sign, neg_mul, one_mul, neg_lt_neg_iff, Function.comp]
        exact hA.mono (hS y hy) (hS x hx) h1
    · exact (sc.mem x (hmI hx)).2.trans (hA.pos _ (hS x hx)).symm
  obtain ⟨r', hr', hbv⟩ := hb σ m Φ L α (g ∘ ρ) hsc (hΦ.mono_left hh1)
  refine ⟨r', ⟨hr'.1, hr'.2.trans hmr⟩, fun x hx y hy hxy => ?_⟩
  have hx' : x ∈ Ioo (-m) m := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hx
  have hy' : y ∈ Ioo (-m) m := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hy
  have e : bankHeight k c' σ L (g ∘ ρ) x y = bankHeight k c σ L ρ x y + chi k * d := by
    have hne : ρ x ≠ ρ y := fun h => by
      have h1 := sc.mono (hmI hx') (hmI hy') hxy
      simp only [h, lt_self_iff_false] at h1
    have hmin : min (ρ x) (ρ y) ∈ S := by
      rcases min_choice (ρ x) (ρ y) with e | e <;> rw [e]
      exacts [hS x hx', hS y hy']
    have hmax : max (ρ x) (ρ y) ∈ S := by
      rcases max_choice (ρ x) (ρ y) with e | e <;> rw [e]
      exacts [hS x hx', hS y hy']
    have e1 : min (g (ρ x)) (g (ρ y)) = g (min (ρ x) (ρ y)) :=
      (hA.mono.monotoneOn.map_min (hS x hx') (hS y hy')).symm
    have e2 : max (g (ρ x)) (g (ρ y)) = g (max (ρ x) (ρ y)) :=
      (hA.mono.monotoneOn.map_max (hS x hx') (hS y hy')).symm
    unfold bankHeight
    simp only [Function.comp]
    rw [e1, e2, hA.arg _ hmin _ hmax (min_lt_max.2 hne), hA.offset]
    ring
  rw [← e]
  exact hbv x hx y hy hxy

/-- Without a turn the heights are the same. -/
theorem Reclock.banked {c c' : Passage} {S : Set ℝ} {g : ℝ → ℝ} {τ : ℝ} (hA : Reclock c c' S g 0)
    (hτ : τ ∈ S) {k : ℝ} {U : Window} (h : Fld U) (V : Set ℂ) (hb : BankedIn k h c' V (g τ)) :
    BankedIn k h c V τ := by
  intro σ r Φ L α ρ sc hΦ
  obtain ⟨r', hr', hbv⟩ := hA.bankedShift hτ h V hb σ r Φ L α ρ sc hΦ
  refine ⟨r', hr', fun x hx y hy hxy => ?_⟩
  have := hbv x hx y hy hxy
  rwa [mul_zero, add_zero] at this

/-- Two logarithms of one curve along a connected set differ by a whole number of turns. -/
theorem exists_deck {S : Set ℝ} (hS : IsPreconnected S) {a b : ℝ → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (he : ∀ t ∈ S, Complex.exp (a t) = Complex.exp (b t)) :
    ∃ n : ℤ, ∀ t ∈ S, b t = deck n (a t) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · exact ⟨0, fun t ht => absurd ht (notMem_empty t)⟩
  have key : ∀ t ∈ S, ∃ m : ℤ, b t = deck m (a t) := fun t ht => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he t ht).symm
    refine ⟨m, hm.trans ?_⟩
    unfold deck fullTurn
    push_cast
    ring
  have him : ∀ (m : ℤ) (w : ℂ), (deck m w - w).im = m * fullTurn := fun m w => by
    simp [deck]
    ring
  obtain ⟨n, hn⟩ := key t₀ h₀
  refine ⟨n, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := key t ht
  have hc : ContinuousOn (fun s => (b s - a s).im) S :=
    Complex.continuous_im.comp_continuousOn (hb.sub ha)
  have h1 := N29_1.connected_turn_constant hS hc (fun s hs => by
    obtain ⟨j, hj⟩ := key s hs
    exact ⟨j, by rw [hj, him]⟩) ht h₀
  simp only [hm, hn, him] at h1
  have h2 : (m : ℝ) = n := mul_right_cancel₀ (by unfold fullTurn; positivity) h1
  rw [hm, Int.cast_injective h2]

/-- Two continuous curves which agree at the rational times of an open set agree there. -/
theorem eqOn_of_rat {S : Set ℝ} (ho : IsOpen S) {a b : ℝ → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (h : ∀ q : ℚ, (q : ℝ) ∈ S → a q = b q) : EqOn a b S := by
  have hd : S ⊆ closure (S ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter ho
  have hq : EqOn a b (S ∩ range ((↑) : ℚ → ℝ)) := by
    rintro t ⟨ht, q, rfl⟩
    exact h q ht
  exact hq.of_subset_closure ha hb inter_subset_left hd

/-- Two logarithm arcs with the same positions at the rational times of an open set `D` of early times agree
there up to one whole number of turns. A dead time is recorded with the logarithm `0`. -/
theorem logArc_turn {I I' : Set ℝ} {v v' : ℝ → ℂ} (h : LogArc I v) (h' : LogArc I' v') {D : Set ℝ}
    (hD : IsOpen D) (hlow : ∀ t ∈ D, Iic t ⊆ D)
    (hr : ∀ q : ℚ, (q : ℝ) ∈ D → Complex.exp (if (q : ℝ) ∈ I then v q else 0)
      = Complex.exp (if (q : ℝ) ∈ I' then v' q else 0)) :
    I ∩ D = I' ∩ D ∧ ∃ n : ℤ, ∀ t ∈ I ∩ D, v' t = deck n (v t) := by
  have key : ∀ (J J' : Set ℝ) (w w' : ℝ → ℂ), LogArc J w → LogArc J' w' →
      (∀ q : ℚ, (q : ℝ) ∈ D → Complex.exp (if (q : ℝ) ∈ J then w q else 0)
        = Complex.exp (if (q : ℝ) ∈ J' then w' q else 0)) → J ∩ D ⊆ J' := by
    intro J J' w w' hw hw' hq t ht
    by_contra htJ'
    -- between `t` and a slightly larger live time the first arc would stay at the logarithm of one
    obtain ⟨u, htu, hu⟩ : ∃ u, t < u ∧ Ico t u ⊆ J ∩ D :=
      exists_Ico_subset_of_mem_nhds
        (Filter.inter_mem (hw.op.mem_nhds ht.1) (hD.mem_nhds ht.2)) (exists_gt t)
    have hsub : Ioo t u ⊆ J ∩ D := Ioo_subset_Ico_self.trans hu
    have hcw : ContinuousOn w (Ioo t u) := hw.cont.mono fun s hs => (hsub hs).1
    have hz : EqOn (fun s => Complex.exp (w s)) (fun _ => Complex.exp 0) (Ioo t u) := by
      refine eqOn_of_rat isOpen_Ioo (Complex.continuous_exp.comp_continuousOn hcw)
        continuousOn_const fun q hqm => ?_
      have h1 := hsub hqm
      have h3 : (q : ℝ) ∉ J' := fun h3 => htJ' (hw'.low _ h3 (mem_Iic.2 hqm.1.le))
      have h4 := hq q h1.2
      rwa [ite_eq_left h1.1, ite_eq_right h3] at h4
    obtain ⟨n, hn⟩ := exists_deck isPreconnected_Ioo (a := fun _ => 0) continuousOn_const hcw
      fun s hs => (hz hs).symm
    obtain ⟨s₁, hs₁⟩ := exists_between htu
    obtain ⟨s₂, hs₂⟩ := exists_between hs₁.2
    have m1 : s₁ ∈ Ioo t u := hs₁
    have m2 : s₂ ∈ Ioo t u := ⟨hs₁.1.trans hs₂.1, hs₂.2⟩
    exact hs₂.1.ne (hw.inj (hsub m1).1 (hsub m2).1 ((hn _ m1).trans (hn _ m2).symm))
  have h1 : I ∩ D ⊆ I' := key I I' v v' h h' hr
  have h2 : I' ∩ D ⊆ I := key I' I v' v h' h fun q hq => (hr q hq).symm
  have hS : I ∩ D = I' ∩ D :=
    Subset.antisymm (fun t ht => ⟨h1 ht, ht.2⟩) fun t ht => ⟨h2 ht, ht.2⟩
  have hc := h.cont.mono (inter_subset_left (t := D))
  have hc' : ContinuousOn v' (I ∩ D) := h'.cont.mono fun t ht => h1 ht
  have hE : EqOn (fun s => Complex.exp (v s)) (fun s => Complex.exp (v' s)) (I ∩ D) := by
    refine eqOn_of_rat (h.op.inter hD) (Complex.continuous_exp.comp_continuousOn hc)
      (Complex.continuous_exp.comp_continuousOn hc') fun q hq => ?_
    have h4 := hr q hq.2
    rwa [ite_eq_left hq.1, ite_eq_left (h1 hq)] at h4
  have hcon : IsPreconnected (I ∩ D) :=
    (show (I ∩ D).OrdConnected from
      ⟨fun _ _ y hy _ hz => ⟨h.low y hy.1 hz.2, hlow y hy.2 hz.2⟩⟩).isPreconnected
  exact ⟨hS, exists_deck hcon hc hc' hE⟩

/-- **Two regular lines from one interior point with the same positions** at the rational times of an open set
of early times agree there up to one whole number of turns. -/
theorem reclock_ray {z : ℂ} {a a' : Ray} {k θ : ℝ} (hf : Fine (around hWin z) a)
    (hf' : Fine (around hWin z) a') {D : Set ℝ} (hD : IsOpen D) (hlow : ∀ t ∈ D, Iic t ⊆ D)
    (hr : ∀ q : ℚ, (q : ℝ) ∈ D →
      Complex.exp (if (q : ℝ) ∈ (Passage.ray hWin z a k θ).I then Ray.logPath (around hWin z) a q else 0)
      = Complex.exp (if (q : ℝ) ∈ (Passage.ray hWin z a' k θ).I
          then Ray.logPath (around hWin z) a' q else 0)) :
    (Passage.ray hWin z a k θ).I ∩ D = (Passage.ray hWin z a' k θ).I ∩ D ∧
    ∃ n : ℤ, Reclock (Passage.ray hWin z a k θ) (Passage.ray hWin z a' k θ)
      ((Passage.ray hWin z a k θ).I ∩ D) id (fullTurn * n) := by
  have h0 : ∀ a : Ray, deck 0 ∘ Ray.logPath (around hWin z) a = Ray.logPath (around hWin z) a :=
    fun a => funext fun t => by simp [deck]
  have h := hf.logArc 0
  have h' := hf'.logArc 0
  rw [h0] at h h'
  obtain ⟨hS, n, hE⟩ := logArc_turn h h' hD hlow hr
  refine ⟨hS, n, ?_⟩
  have hn := hf.logArc n
  set I := Alive (around hWin z) a with hI
  set I' := Alive (around hWin z) a' with hI'
  set v := Ray.logPath (around hWin z) a with hv
  set v' := Ray.logPath (around hWin z) a' with hv'
  have hpos : ∀ a : Ray, (Passage.ray hWin z a k θ).pos
      = fun t => Complex.exp (Ray.logPath (around hWin z) a t) + z := fun a => by
    funext t
    show Complex.exp ((deck 0 ∘ Ray.logPath (around hWin z) a) t) + z = _
    rw [h0]
  have harg : ∀ a : Ray, (Passage.ray hWin z a k θ).arg = fun s t =>
      logSecants (Alive (around hWin z) a) (Ray.logPath (around hWin z) a) s t
        + expTurn (Ray.logPath (around hWin z) a s) (Ray.logPath (around hWin z) a t) := fun a => by
    funext s t
    show logSecants (Alive (around hWin z) a) (deck 0 ∘ Ray.logPath (around hWin z) a) s t
        + expTurn ((deck 0 ∘ Ray.logPath (around hWin z) a) s)
          ((deck 0 ∘ Ray.logPath (around hWin z) a) t) = _
    rw [h0]
  have hexp : ∀ w : ℂ, Complex.exp (deck n w) = Complex.exp w := fun w => by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    unfold deck fullTurn
    push_cast
    ring
  refine ⟨h.op.inter hD, fun t ht => (hS ▸ ht : t ∈ I' ∩ D).1, continuousOn_id, strictMono_id.strictMonoOn _,
    fun t ht => ?_, fun u hu w hw huw => ?_, rfl⟩
  · rw [hpos, hpos]
    show Complex.exp (v' t) + z = Complex.exp (v t) + z
    rw [hE t ht, hexp]
  have hw' : w ∈ I' ∩ D := hS ▸ hw
  have hsub : Iic w ⊆ I ∩ D := fun s hs => ⟨h.low w hw.1 hs, hlow w hw.2 hs⟩
  have e1 := N27_1.Q025.logSecants_restrict (J := I) (L := deck n ∘ v) (L' := v') (T := w) hn.op
    ⟨w, hw.1⟩ hn.low hn.cont hn.inj hn.far hw.1 (fun s hs => hE s (hsub hs)) u w huw le_rfl
  have e2 := N27_1.Q025.logSecants_restrict (J := I') (L := v') (L' := v') (T := w) h'.op
    ⟨w, hw'.1⟩ h'.low h'.cont h'.inj h'.far hw'.1 (fun _ _ => rfl) u w huw le_rfl
  rw [harg, harg]
  show logSecants I' v' u w + expTurn (v' u) (v' w) = logSecants I v u w + expTurn (v u) (v w) + fullTurn * n
  rw [← e2, e1, N29_1.logSecants_deck, hE u hu, hE w hw, N29_1.expTurn_deck]
  ring

end IGBlueprint.PrintedIV.P18Turn
