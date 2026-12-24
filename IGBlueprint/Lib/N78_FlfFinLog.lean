import IGBlueprint.Lib.N81_2FinGro
import IGBlueprint.Lib.N78_DiskLift
import IGBlueprint.Lib.N79_1PosTubEdg

/-!
# 78.1, the lift of the first path: the logarithm of the strip reading

`exists_log`: the reading `logPoint` of the strip of a marked cut has a continuous logarithm `Λ` on the closed strip, away from the
points read as 0 or as the pole, and one turn up adds one turn. `along`: along a path of the closed strip `Λ` is any continuous
logarithm of the read path, up to one fixed number of turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib

/-- The points of the closed strip which are read as a finite number other than 0. -/
def Fine (I : AnnularCut) : Set ℂ := {w | w.re ∈ Icc 0 I.modulus ∧ I.logPoint w ≠ pt 0 ∧ I.logPoint w ≠ pole}

theorem deck_re (n : ℤ) (w : ℂ) : (deck n w).re = w.re := by simp [deck]

theorem deck_im (n : ℤ) (w : ℂ) : (deck n w).im = w.im + fullTurn * n := by simp [deck]

theorem deck_cont (n : ℤ) : Continuous (deck n) := by unfold deck; fun_prop

theorem deck_deck (m n : ℤ) (w : ℂ) : deck m (deck n w) = deck (m + n) w := by
  simp only [deck]; push_cast; ring

theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]

theorem turn_ne : fullTurn ≠ 0 := by unfold fullTurn; positivity

theorem deck_inj_int {m n : ℤ} {w : ℂ} (h : deck m w = deck n w) : m = n := by
  have h1 := congrArg Complex.im h
  rw [deck_im, deck_im] at h1
  exact_mod_cast mul_left_cancel₀ turn_ne (add_left_cancel h1)

theorem deck_inj (n : ℤ) {w w' : ℂ} (h : deck n w = deck n w') : w = w' := by simpa [deck] using h

theorem exp_deck (n : ℤ) (w : ℂ) : exp (deck n w) = exp w := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  simp only [deck, fullTurn]; push_cast; ring

/-- Two logarithms of one number differ by a number of turns. -/
theorem deck_of_exp {w w' : ℂ} (h : exp w = exp w') : ∃ n : ℤ, w = deck n w' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by rw [hn]; simp only [deck, fullTurn]; push_cast; ring⟩

theorem logPoint_deck (I : AnnularCut) (n : ℤ) (w : ℂ) : I.logPoint (deck n w) = I.logPoint w := by
  have h : exp (deck n w - (I.modulus : ℂ)) = exp (w - (I.modulus : ℂ)) := by
    rw [Complex.exp_sub, exp_deck, ← Complex.exp_sub]
  unfold AnnularCut.logPoint; rw [h]

theorem mem_open {I : AnnularCut} {w : ℂ} : w ∈ I.openStrip ↔ w.re ∈ Ioo 0 I.modulus := Iff.rfl

theorem fine_deck {I : AnnularCut} {w : ℂ} (h : w ∈ Fine I) (n : ℤ) : deck n w ∈ Fine I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deck_re]; exact h.1
  · rw [logPoint_deck]; exact h.2.1
  · rw [logPoint_deck]; exact h.2.2

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx; rfl

theorem value_at {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)

/-- The open strip lies in the good points. -/
theorem open_fine {I : AnnularCut} (hI : I.marked) : I.openStrip ⊆ Fine I := fun w hw => by
  have h := (QGrow.strip_facts I hI).mem w hw
  refine ⟨Ioo_subset_Icc_self hw, fun h0 => ?_, fun h0 => ?_⟩
  · exact h.2 (h0 ▸ N78_Member.zero_mem_fill I hI)
  · exact N78_Member.pole_notMem_region I hI (h0 ▸ h.1)

theorem fine_closure {I : AnnularCut} (hI : I.marked) : Fine I ⊆ closure I.openStrip := fun w hw => by
  have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hI.2.2.2.1.ne]
  exact hw.1

theorem read_cont {I : AnnularCut} (hI : I.marked) : ContinuousOn (fun w => value (I.logPoint w)) (Fine I) := fun w hw =>
  (value_at hw.2.2).comp_continuousWithinAt (((QGrow.strip_facts I hI).cont.mono fun _ h => h.1) w hw)

theorem read_ne {I : AnnularCut} {w : ℂ} (hw : w ∈ Fine I) : value (I.logPoint w) ≠ 0 := fun h =>
  hw.2.1 (by rw [← pt_value hw.2.2, h])

/-- A logarithm of the reading on the open strip, which moves with the turns. -/
theorem open_log {I : AnnularCut} (hI : I.marked) : ∃ l : ℂ → ℂ, ContinuousOn l I.openStrip ∧
    (∀ w ∈ I.openStrip, exp (l w) = value (I.logPoint w)) ∧ ∀ w ∈ I.openStrip, l (deck 1 w) = deck 1 (l w) := by
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := QGrow.chart_facts I hI
  set X := localCoord I.outer.diskChart with hX
  have h0b : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hXd : 0 < (deriv X 0).re := hI.1.2.2.2.2.1
  have hk : DifferentiableOn ℂ (dslope X 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0b)).2 hDd
  have hkn : ∀ u ∈ ball (0:ℂ) 1, dslope X 0 u ≠ 0 := by
    intro u hu
    by_cases h : u = 0
    · subst h
      rw [dslope_same]
      intro h; rw [h] at hXd; exact lt_irrefl _ hXd
    · rw [dslope_of_ne _ h, slope_def_field]
      refine div_ne_zero (sub_ne_zero.2 fun e => h (hDi hu h0b e)) (sub_ne_zero.2 h)
  obtain ⟨g, hg, hge⟩ := N78_Member.exists_holo_log isOpen_ball (convex_ball (0:ℂ) 1) ⟨0, h0b⟩ hk hkn
  obtain ⟨hζ, hζe, -⟩ := N78_Member.diskLift_spec I hI
  have hdl : ∀ w ∈ I.openStrip, I.diskLog w ∈ ball (0:ℂ) 1 ∧ X (I.diskLog w) = value (I.logPoint w) := by
    intro w hw
    have h1 := ((QGrow.strip_facts I hI).mem w hw).1
    rw [← hDimg] at h1
    obtain ⟨v, ⟨u, hu, rfl⟩, h2⟩ := h1
    have h3 : I.diskLog w = u := by
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = u
      rw [← h2, value_pt, ← hDv u hu]
      have hex : ∃ y, y ∈ disc ∧ I.outer.diskChart y = I.outer.diskChart (pt u) := ⟨pt u, ⟨u, hu, rfl⟩, rfl⟩
      have h4 := Classical.epsilon_spec hex
      have : InverseOn I.outer.diskChart disc (I.outer.diskChart (pt u)) = pt u :=
        hI.1.2.2.2.1.1.2.2.1.injOn h4.1 ⟨u, hu, rfl⟩ h4.2
      rw [this]; rfl
    rw [h3]
    exact ⟨hu, by rw [← h2]; rfl⟩
  refine ⟨fun w => I.diskLift w + g (I.diskLog w), ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine hζ.continuousOn.add (hg.continuousOn.comp ?_ fun w hw => (hdl w hw).1)
    exact (N78_Member.diskLog_diff I hI).1.continuousOn
  · have h1 := (N78_Member.diskLog_diff I hI).2 w hw
    rw [Complex.exp_add, hζe w hw, hge _ (hdl w hw).1, dslope_of_ne _ h1, slope_def_field, hD0, sub_zero, sub_zero,
      mul_div_cancel₀ _ h1]
    exact (hdl w hw).2
  · have e : deck 1 w = w + fullTurn * Complex.I := by simp [deck]
    have h1 : I.diskLift (deck 1 w) = deck 1 (I.diskLift w) := by
      rw [e, QMeas.liftTurn I hI w hw]; simp [deck]
    have h2 : I.diskLog (deck 1 w) = I.diskLog w := by rw [e]; exact N79_1Pos.diskLog_turn w
    show I.diskLift (deck 1 w) + g (I.diskLog (deck 1 w)) = deck 1 (I.diskLift w + g (I.diskLog w))
    rw [h1, h2]; simp only [deck]; ring


/-- A continuous function on a preconnected set with `exp = 1` is a fixed number of turns. -/
theorem turns_const {S : Set ℝ} (hS : IsPreconnected S) {x y : ℝ → ℂ} (hx : ContinuousOn x S) (hy : ContinuousOn y S)
    (h : ∀ t ∈ S, exp (x t) = exp (y t)) : ∃ n : ℤ, ∀ t ∈ S, x t = deck n (y t) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, fun t ht => ht.elim⟩
  obtain ⟨n, hn⟩ := deck_of_exp (h a ha)
  refine ⟨n, fun t ht => ?_⟩
  have h1 := QMeas.exp_one_const hS (δ := fun t => x t - y t) (hx.sub hy) (fun t ht => by
    rw [Complex.exp_sub, h t ht, div_self (Complex.exp_ne_zero _)]) ht ha
  have h2 : x t - y t = x a - y a := h1
  rw [hn] at h2
  simp only [deck] at h2 ⊢
  linear_combination h2

/-- **The logarithm of the reading**, up to the edges of the strip. -/
theorem exists_log {I : AnnularCut} (hI : I.marked) : ∃ Λ : ℂ → ℂ, ContinuousOn Λ (Fine I) ∧
    (∀ w ∈ Fine I, exp (Λ w) = value (I.logPoint w)) ∧ ∀ w ∈ Fine I, ∀ n : ℤ, Λ (deck n w) = deck n (Λ w) := by
  obtain ⟨l, hl, hle, hld⟩ := open_log hI
  have hcl := fine_closure hI
  have hlim : ∀ w ∈ Fine I, ∃ y, Tendsto l (𝓝[I.openStrip] w) (𝓝 y) ∧ exp y = value (I.logPoint w) := by
    intro w hw
    have h1 : Tendsto (fun w => value (I.logPoint w)) (𝓝[I.openStrip] w) (𝓝 (value (I.logPoint w))) :=
      (read_cont hI w hw).mono_left (nhdsWithin_mono _ (open_fine hI))
    obtain ⟨y, hy, he⟩ := QMeas.log_lim (QMeas.openStrip_convex I) (hcl hw) hl hle h1 (read_ne hw)
    exact ⟨y, hy, he⟩
  have hext : ∀ w ∈ Fine I, ∀ y, Tendsto l (𝓝[I.openStrip] w) (𝓝 y) → extendFrom I.openStrip l w = y := fun w hw y hy =>
    extendFrom_eq (hcl hw) hy
  refine ⟨extendFrom I.openStrip l, continuousOn_extendFrom hcl fun w hw => (hlim w hw).imp fun _ h => h.1,
    fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨y, hy, he⟩ := hlim w hw
    rw [hext w hw y hy, he]
  · have h1 : ∀ v ∈ Fine I, extendFrom I.openStrip l (deck 1 v) = deck 1 (extendFrom I.openStrip l v) := by
      intro v hv
      obtain ⟨y, hy, -⟩ := hlim v hv
      rw [hext v hv y hy]
      refine hext _ (fine_deck hv 1) _ ?_
      have h2 : Tendsto (deck (-1)) (𝓝[I.openStrip] (deck 1 v)) (𝓝[I.openStrip] v) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 := (deck_cont (-1)).tendsto (deck 1 v)
          rw [deck_deck, neg_add_cancel, deck_zero] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          rw [mem_open, deck_re]; exact hu
      refine (((deck_cont 1).tendsto y).comp (hy.comp h2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have h4 := hld (deck (-1) u) (by rw [mem_open, deck_re]; exact hu)
      rw [deck_deck, add_neg_cancel, deck_zero] at h4
      exact h4.symm
    intro n
    induction n using Int.induction_on with
    | zero => rw [deck_zero, deck_zero]
    | succ k ih => rw [add_comm (k:ℤ) 1, ← deck_deck 1 k w, h1 _ (fine_deck hw k), ih, deck_deck]
    | pred k ih =>
      have h3 := h1 _ (fine_deck hw (-(k:ℤ) - 1))
      rw [deck_deck, show (1:ℤ) + (-(k:ℤ) - 1) = -k by ring, ih] at h3
      apply deck_inj 1
      rw [← h3, deck_deck]; congr 1; ring

/-- **Along a path** the logarithm of the reading is any continuous logarithm of the read path, up to one number of turns. -/
theorem along {I : AnnularCut} {Λ : ℂ → ℂ} (hΛ : ContinuousOn Λ (Fine I))
    (hΛe : ∀ w ∈ Fine I, exp (Λ w) = value (I.logPoint w)) {S : Set ℝ} (hS : IsPreconnected S) {β α : ℝ → ℂ}
    (hβ : ContinuousOn β S) (hα : ContinuousOn α S) (hre : ∀ t ∈ S, (β t).re ∈ Icc 0 I.modulus)
    (h : ∀ t ∈ S, I.logPoint (β t) = pt (exp (α t))) :
    (∀ t ∈ S, β t ∈ Fine I) ∧ ∃ n : ℤ, ∀ t ∈ S, Λ (β t) = deck n (α t) := by
  have hf : ∀ t ∈ S, β t ∈ Fine I := fun t ht =>
    ⟨hre t ht, by rw [h t ht]; exact fun e => Complex.exp_ne_zero _ (OnePoint.coe_injective e),
      by rw [h t ht]; exact OnePoint.coe_ne_infty _⟩
  refine ⟨hf, turns_const hS (hΛ.comp hβ hf) hα fun t ht => ?_⟩
  show exp (Λ (β t)) = _
  rw [hΛe _ (hf t ht), h t ht]; rfl

end IGBlueprint.Lib.N78_FlfFin
