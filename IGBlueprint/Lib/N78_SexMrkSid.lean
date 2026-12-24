import IGBlueprint.Lib.N78_FlfFinFrc

/-!
# 78.1, `MarkStep`: the sides of the open strip along the two banks

`Setup.force_sides`: near the force the open strip is read between two neighbouring translates of the line of the path (the first part of the proof of
`Way.force`). `spread`: the side is constant along an interval of the inner edge. `Setup.bank_up`, `Setup.bank_down`: so along the first bank, up to the
force, the open strip is read above the line, and along the second bank below its next translate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_SexMrk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N78_FlfFin

variable {I : AnnularCut} {A : Curve} {f : ℝ → ℂ} {σ : ℝ → ℝ} {t₁ : ℝ} {m₁ m₂ : ℝ → ℝ} {Λ : ℂ → ℂ} {n : ℤ}

/-- The logarithm of the reading, with its values on the two banks. -/
structure Logs (I : AnnularCut) (f : ℝ → ℂ) (σ : ℝ → ℝ) (t₁ : ℝ) (m₁ m₂ : ℝ → ℝ) (Λ : ℂ → ℂ) (n : ℤ) : Prop where
  cont : ContinuousOn Λ (Fine I)
  exp : ∀ w ∈ Fine I, Complex.exp (Λ w) = value (I.logPoint w)
  one : ∀ y ∈ Icc I.driver I.force, I.logPoint (y * Complex.I) ≠ pt 0 →
    0 < m₁ y ∧ (y:ℂ) * Complex.I ∈ Fine I ∧ Λ (y * Complex.I) = deck n (f (σ (t₁ * m₁ y)))
  two : ∀ y ∈ Icc I.force (I.driver + fullTurn), I.logPoint (y * Complex.I) ≠ pt 0 →
    0 < m₂ y ∧ (y:ℂ) * Complex.I ∈ Fine I ∧ Λ (y * Complex.I) = deck (n + 1) (f (σ (t₁ * m₂ y)))

/-- Near the point `y` of the inner edge the open strip is read in `U`. -/
def Near (I : AnnularCut) (Λ : ℂ → ℂ) (U : Set ℂ) (y : ℝ) : Prop := ∃ r > 0, ∀ w ∈ I.openStrip, w ∈ ball ((y:ℂ) * Complex.I) r → Λ w ∈ U

theorem axis_cont : Continuous fun y : ℝ => (y:ℂ) * Complex.I := by fun_prop

theorem isOpen_near (U : Set ℂ) : IsOpen {y | Near I Λ U y} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro y ⟨r, hr, h⟩
  have h1 : ∀ᶠ z : ℝ in 𝓝 y, (z:ℂ) * Complex.I ∈ ball ((y:ℂ) * Complex.I) (r / 2) := (axis_cont.tendsto y) (ball_mem_nhds _ (by linarith))
  filter_upwards [h1] with z hz
  exact ⟨r / 2, by linarith, fun w hw hb => h w hw (by
    rw [mem_ball] at hz hb ⊢; linarith [dist_triangle w ((z:ℂ) * Complex.I) ((y:ℂ) * Complex.I)])⟩

theorem near_strip (hI : I.marked) (y : ℝ) {r : ℝ} (hr : 0 < r) : ∃ w ∈ I.openStrip, w ∈ ball ((y:ℂ) * Complex.I) r := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have h : (y:ℂ) * Complex.I ∈ closure I.openStrip := by
    have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simp [hm.le]
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 h r hr
  exact ⟨w, hw, by rwa [mem_ball, dist_comm]⟩

/-- **One side along an interval of the inner edge.** -/
theorem spread (hI : I.marked) (hΛ : ContinuousOn Λ (Fine I)) {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) {S : Set ℝ}
    (hS : IsPreconnected S) (hoff : ∀ y ∈ S, Near I Λ (U ∪ V) y) {y₀ : ℝ} (h0 : y₀ ∈ S) (h1 : Near I Λ U y₀) : ∀ y ∈ S, Near I Λ U y := by
  refine hS.subset_left_of_subset_union (v := {y | Near I Λ V y}) (isOpen_near U) (isOpen_near V) ?_ ?_ ⟨y₀, h0, h1⟩
  · refine disjoint_left.2 ?_
    rintro y ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    obtain ⟨w, hw, hb⟩ := near_strip hI y (lt_min hr hr')
    exact disjoint_left.1 hd (h w hw (ball_subset_ball (min_le_left _ _) hb)) (h' w hw (ball_subset_ball (min_le_right _ _) hb))
  · intro y hy
    obtain ⟨r, hr, h⟩ := hoff y hy
    have hN : IsPreconnected (Λ '' (I.openStrip ∩ ball ((y:ℂ) * Complex.I) r)) :=
      ((QMeas.openStrip_convex I).inter (convex_ball _ _)).isPreconnected.image _ (hΛ.mono fun w hw => open_fine hI hw.1)
    rcases hN.subset_or_subset hU hV hd (by rintro _ ⟨w, hw, rfl⟩; exact h w hw.1 hw.2) with h2 | h2
    · exact Or.inl ⟨r, hr, fun w hw hb => h2 ⟨w, ⟨hw, hb⟩, rfl⟩⟩
    · exact Or.inr ⟨r, hr, fun w hw hb => h2 ⟨w, ⟨hw, hb⟩, rfl⟩⟩

/-- Between the driver and its next translate the tip is not read. -/
theorem lt_one_of (H : Setup I A f σ t₁) (K : N78_FlfFin.Marks I m₁ m₂) {y v : ℝ} (hy : y ∈ Ioo I.driver (I.driver + fullTurn))
    (hv : v ∈ Icc (0:ℝ) 1) (h : I.logPoint (y * Complex.I) = I.stub.run v) : v < 1 := by
  refine lt_of_le_of_ne hv.2 fun e => ?_
  rw [e, H.stub 1 ⟨zero_le_one, le_rfl⟩, mul_one] at h
  obtain ⟨k, hk⟩ := H.tip_height K h
  have hT : 0 < fullTurn := N79_1Pos.turn_pos
  have h1 : (0:ℝ) < k := by by_contra hn; nlinarith [hy.1]
  have h2 : (k:ℝ) < 1 := by by_contra hn; nlinarith [hy.2]
  have h3 : 0 < k := by exact_mod_cast h1
  have h4 : k < 1 := by exact_mod_cast h2
  omega

/-- Near a point of the first bank the open strip is read off the line. -/
theorem off_one (H : Setup I A f σ t₁) (K : N78_FlfFin.Marks I m₁ m₂) (G : Logs I f σ t₁ m₁ m₂ Λ n) {y : ℝ} (hy : y ∈ Ioc I.driver I.force)
    (h0 : I.logPoint (y * Complex.I) ≠ pt 0) : Near I Λ (upSet (deck n ∘ f) ∪ downSet (deck n ∘ f)) y := by
  have hy' := Ioc_subset_Icc_self hy
  obtain ⟨p, hF, l⟩ := G.one y hy' h0
  have h1 := lt_one_of H K ⟨hy.1, hy.2.trans_lt H.lt.2⟩ (K.r1 y hy').1 (K.r1 y hy').2
  obtain ⟨r, hr, h⟩ := H.sector G.cont G.exp hF ⟨mul_pos H.mem.1 p, mul_lt_of_lt_one_right H.mem.1 h1⟩ l
  exact ⟨r, hr, fun w hw hb => by rw [(proper_deck H.cuts.line n).sides'.2.2.2.1]; exact h w hw hb⟩

theorem off_two (H : Setup I A f σ t₁) (K : N78_FlfFin.Marks I m₁ m₂) (G : Logs I f σ t₁ m₁ m₂ Λ n) {y : ℝ} (hy : y ∈ Ico I.force (I.driver + fullTurn))
    (h0 : I.logPoint (y * Complex.I) ≠ pt 0) : Near I Λ (upSet (deck (n + 1) ∘ f) ∪ downSet (deck (n + 1) ∘ f)) y := by
  have hy' := Ico_subset_Icc_self hy
  obtain ⟨p, hF, l⟩ := G.two y hy' h0
  have h1 := lt_one_of H K ⟨H.lt.1.trans_le hy.1, hy.2⟩ (K.r2 y hy').1 (K.r2 y hy').2
  obtain ⟨r, hr, h⟩ := H.sector G.cont G.exp hF ⟨mul_pos H.mem.1 p, mul_lt_of_lt_one_right H.mem.1 h1⟩ l
  exact ⟨r, hr, fun w hw hb => by rw [(proper_deck H.cuts.line (n + 1)).sides'.2.2.2.1]; exact h w hw hb⟩

/-- **The sides near the force.** -/
theorem force_sides (H : Setup I A f σ t₁) (K : N78_FlfFin.Marks I m₁ m₂) (G : Logs I f σ t₁ m₁ m₂ Λ n) (h0 : I.logPoint (I.force * Complex.I) ≠ pt 0) :
    Near I Λ (upSet (deck n ∘ f)) I.force ∧ Near I Λ (downSet (deck (n + 1) ∘ f)) I.force := by
  obtain ⟨hdf, hfd⟩ := H.lt
  set w₀ : ℂ := I.force * Complex.I with hw₀
  obtain ⟨-, hF, -⟩ := G.one _ ⟨hdf.le, le_rfl⟩ h0
  obtain ⟨r1, hr1, s1⟩ := off_one H K G ⟨hdf, le_rfl⟩ h0
  obtain ⟨r2, hr2, s2⟩ := off_two H K G ⟨le_rfl, hfd⟩ h0
  have hm : 0 < I.modulus := H.marked.2.2.2.1
  have hnear : ∀ᶠ y : ℝ in 𝓝 I.force, I.logPoint (y * Complex.I) ≠ pt 0 := by
    have h3 : ContinuousWithinAt I.logPoint {w | w.re ∈ Icc 0 I.modulus} w₀ := (QGrow.strip_facts I H.marked).cont w₀ hF.1
    have h4 : Tendsto (fun y : ℝ => (y:ℂ) * Complex.I) (𝓝 I.force) (𝓝[{w | w.re ∈ Icc 0 I.modulus}] w₀) :=
      tendsto_nhdsWithin_iff.2 ⟨axis_cont.tendsto _, Eventually.of_forall fun y => by simp [hm.le]⟩
    exact (h3.tendsto.comp h4).eventually_ne h0
  set r := min r1 r2 with hr
  have hr0 : 0 < r := lt_min hr1 hr2
  have hball : ∀ᶠ y : ℝ in 𝓝 I.force, (y:ℂ) * Complex.I ∈ ball w₀ r := (axis_cont.tendsto _) (ball_mem_nhds _ hr0)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (hnear.and hball)
  set N : Set ℂ := Λ '' (I.openStrip ∩ ball w₀ r) with hN
  have hNc : IsPreconnected N := ((QMeas.openStrip_convex I).inter (convex_ball _ _)).isPreconnected.image _
    (G.cont.mono fun w hw => open_fine H.marked hw.1)
  have o1 : ∀ z ∈ N, z ∉ range (deck n ∘ f) := by
    rintro _ ⟨w, hw, rfl⟩
    have h := s1 w hw.1 (ball_subset_ball (min_le_left _ _) hw.2)
    rwa [(proper_deck H.cuts.line n).sides'.2.2.2.1] at h
  have o2 : ∀ z ∈ N, z ∉ range (deck (n + 1) ∘ f) := by
    rintro _ ⟨w, hw, rfl⟩
    have h := s2 w hw.1 (ball_subset_ball (min_le_right _ _) hw.2)
    rwa [(proper_deck H.cuts.line (n + 1)).sides'.2.2.2.1] at h
  have hcross : ∀ {q q' : ℤ} {x : ℝ}, q ≠ q' → (∀ j : ℤ, j ≠ 0 → f x ∉ range (deck j ∘ f)) → deck q (f x) ∉ range (deck q' ∘ f) := by
    rintro q q' x hqq hx ⟨y, hy⟩
    refine hx (q' - q) (sub_ne_zero.2 (Ne.symm hqq)) ⟨y, deck_inj q ?_⟩
    show deck q (deck (q' - q) (f y)) = _
    rw [N78_FlfFin.deck_deck, add_sub_cancel]; exact hy
  have hle : Below (deck n ∘ f) (deck (n + 1) ∘ f) := H.cuts.le (by omega)
  constructor
  · set b := min (I.force + δ / 2) (I.driver + fullTurn) with hb
    have hab : I.force < b := lt_min (by linarith) hfd
    have hnb : ∀ y ∈ Icc I.force b, I.logPoint (y * Complex.I) ≠ pt 0 ∧ (y:ℂ) * Complex.I ∈ ball w₀ r := fun y hy =>
      hδb (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]
        linarith [hy.2.trans (min_le_left _ _)])
    have hsub : ∀ y ∈ Icc I.force b, y ∈ Icc I.force (I.driver + fullTurn) := fun y hy => ⟨hy.1, hy.2.trans (min_le_right _ _)⟩
    obtain ⟨y, hy, hoff⟩ := H.arc_off hab (K.c2.mono hsub) fun y hy =>
      ⟨⟨(G.two y (hsub y hy) (hnb y hy).1).1, (K.r2 y (hsub y hy)).1.2⟩, (K.r2 y (hsub y hy)).2⟩
    obtain ⟨-, hyF, hyl⟩ := G.two y (hsub y hy) (hnb y hy).1
    have up : N ⊆ upSet (deck n ∘ f) := by
      refine side_up (proper_deck H.cuts.line n) hNc o1 (edge_closure H.marked G.cont hyF (hnb y hy).2) ?_ ?_
      · rw [hyl]; exact hcross (by omega) hoff
      · rw [hyl]; exact hle.up (proper_deck H.cuts.line (n + 1)) _
    exact ⟨r, hr0, fun w hw hb => up ⟨w, ⟨hw, hb⟩, rfl⟩⟩
  · set b := max (I.force - δ / 2) I.driver with hb
    have hab : b < I.force := max_lt (by linarith) hdf
    have hnb : ∀ y ∈ Icc b I.force, I.logPoint (y * Complex.I) ≠ pt 0 ∧ (y:ℂ) * Complex.I ∈ ball w₀ r := fun y hy =>
      hδb (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy.2)]
        linarith [(le_max_left _ _).trans hy.1])
    have hsub : ∀ y ∈ Icc b I.force, y ∈ Icc I.driver I.force := fun y hy => ⟨(le_max_right _ _).trans hy.1, hy.2⟩
    obtain ⟨y, hy, hoff⟩ := H.arc_off hab (K.c1.mono hsub) fun y hy =>
      ⟨⟨(G.one y (hsub y hy) (hnb y hy).1).1, (K.r1 y (hsub y hy)).1.2⟩, (K.r1 y (hsub y hy)).2⟩
    obtain ⟨-, hyF, hyl⟩ := G.one y (hsub y hy) (hnb y hy).1
    have down : N ⊆ downSet (deck (n + 1) ∘ f) := by
      refine side_down (proper_deck H.cuts.line (n + 1)) hNc o2 (edge_closure H.marked G.cont hyF (hnb y hy).2) ?_ ?_
      · rw [hyl]; exact hcross (by omega) hoff
      · rw [hyl]; exact hle.down (proper_deck H.cuts.line n) _
    exact ⟨r, hr0, fun w hw hb => down ⟨w, ⟨hw, hb⟩, rfl⟩⟩

/-- The point 0 is read only at the parameter 0 of the stub. -/
theorem stub_zero (H : Setup I A f σ t₁) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : I.stub.run v = pt 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hne
    have h1 := H.mul_mem ⟨lt_of_le_of_ne hv.1 (Ne.symm hne), hv.2⟩
    rw [H.stub v hv, H.run _ h1] at h
    exact Complex.exp_ne_zero _ (OnePoint.coe_injective h)
  · rintro rfl
    rw [H.stub 0 hv, mul_zero, H.zero]

/-- **Along the first bank** the open strip is read above the line. -/
theorem bank_up (H : Setup I A f σ t₁) (K : N78_FlfFin.Marks I m₁ m₂) (G : Logs I f σ t₁ m₁ m₂ Λ n) (h0 : I.logPoint (I.force * Complex.I) ≠ pt 0)
    {y : ℝ} (hy : y ∈ Ioc I.driver I.force) : Near I Λ (upSet (deck n ∘ f)) y := by
  obtain ⟨hdf, -⟩ := H.lt
  obtain ⟨hU, hD, hd, -⟩ := (proper_deck H.cuts.line n).sides'
  have p := (G.one _ ⟨hdf.le, le_rfl⟩ h0).1
  refine spread H.marked G.cont hU hD hd isPreconnected_Icc (S := Icc y I.force) (fun z hz => ?_) ⟨hy.2, le_rfl⟩ (force_sides H K G h0).1 y ⟨le_rfl, hy.2⟩
  have hz' : z ∈ Ioc I.driver I.force := ⟨hy.1.trans_le hz.1, hz.2⟩
  have hz1 := Ioc_subset_Icc_self hz'
  refine off_one H K G hz' fun e => ?_
  rw [(K.r1 z hz1).2, stub_zero H (K.r1 z hz1).1] at e
  linarith [K.a1 hz1 ⟨hdf.le, le_rfl⟩ hz.2]

/-- **Along the second bank** the open strip is read below the next translate of the line. -/
theorem bank_down (H : Setup I A f σ t₁) (K : N78_FlfFin.Marks I m₁ m₂) (G : Logs I f σ t₁ m₁ m₂ Λ n) (h0 : I.logPoint (I.force * Complex.I) ≠ pt 0)
    {y : ℝ} (hy : y ∈ Ico I.force (I.driver + fullTurn)) : Near I Λ (downSet (deck (n + 1) ∘ f)) y := by
  obtain ⟨-, hfd⟩ := H.lt
  obtain ⟨hU, hD, hd, -⟩ := (proper_deck H.cuts.line (n + 1)).sides'
  have p := (G.two _ ⟨le_rfl, hfd.le⟩ h0).1
  refine spread H.marked G.cont hD hU hd.symm isPreconnected_Icc (S := Icc I.force y) (fun z hz => ?_) ⟨le_rfl, hy.1⟩ (force_sides H K G h0).2 y ⟨hy.1, le_rfl⟩
  have hz' : z ∈ Ico I.force (I.driver + fullTurn) := ⟨hz.1, hz.2.trans_lt hy.2⟩
  have hz1 := Ico_subset_Icc_self hz'
  rw [union_comm]
  refine off_two H K G hz' fun e => ?_
  rw [(K.r2 z hz1).2, stub_zero H (K.r2 z hz1).1] at e
  linarith [K.a2 ⟨le_rfl, hfd.le⟩ hz1 hz.1]

end IGBlueprint.Lib.N78_SexMrk
