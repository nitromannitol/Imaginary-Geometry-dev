import IGBlueprint.Lib.N78_FlfFinWay
import IGBlueprint.Lib.N29_5Orient

/-!
# 78.1, the lift of the first path: off the translates of the force

`Way.force`: the lift does not meet a translate of the force. The point read at the force is the contact of two neighbouring translates of the old
piece of the line, at the times `τ₁`, `τ₂`. Near the force the open strip is read between these two translates (`sector`, `above`, `below`). Every other
translate of the line lies above the upper one or below the lower one, and the two lines themselves are not in the open strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

variable {I : AnnularCut} {A : Curve} {f : ℝ → ℂ} {σ : ℝ → ℝ} {t₁ t₂ : ℝ} {m₁ m₂ : ℝ → ℝ} {β : ℝ → ℂ} {Λ : ℂ → ℂ}

/-- A connected set off a line which has points in the closure of one side, off the line, lies on that side. -/
theorem side_up {g : ℝ → ℂ} (hg : ProperLine g) {N : Set ℂ} (hN : IsPreconnected N) (hoff : ∀ z ∈ N, z ∉ range g) {z : ℂ}
    (hz : z ∈ closure N) (h1 : z ∉ range g) (h2 : z ∉ downSet g) : N ⊆ upSet g := by
  obtain ⟨hU, hD, hd, hc, -⟩ := hg.sides'
  have hsub : N ⊆ upSet g ∪ downSet g := fun w hw => hc ▸ hoff w hw
  rcases hN.subset_or_subset hU hD hd hsub with h | h
  · exact h
  · exact absurd (mem_range_of_notMem hg ((mem_closure_downSet hg).1 (closure_mono h hz)) h2) h1

theorem side_down {g : ℝ → ℂ} (hg : ProperLine g) {N : Set ℂ} (hN : IsPreconnected N) (hoff : ∀ z ∈ N, z ∉ range g) {z : ℂ}
    (hz : z ∈ closure N) (h1 : z ∉ range g) (h2 : z ∉ upSet g) : N ⊆ downSet g := by
  obtain ⟨hU, hD, hd, hc, -⟩ := hg.sides'
  have hsub : N ⊆ upSet g ∪ downSet g := fun w hw => hc ▸ hoff w hw
  rcases hN.subset_or_subset hU hD hd hsub with h | h
  · exact absurd (mem_range_of_notMem hg h2 ((mem_closure_upSet hg).1 (closure_mono h hz))) h1
  · exact h

/-- Near a point which a translate of the line reaches at a time before the tip, the open strip is read off this translate. -/
theorem Setup.sector (H : Setup I A f σ t₁) (hΛ : ContinuousOn Λ (Fine I)) (hΛe : ∀ w ∈ Fine I, exp (Λ w) = value (I.logPoint w))
    {w₀ : ℂ} (hw₀ : w₀ ∈ Fine I) {q : ℤ} {τ : ℝ} (hτ : τ ∈ Ioo 0 t₁) (h : Λ w₀ = deck q (f (σ τ))) :
    ∃ r > 0, ∀ w ∈ I.openStrip, w ∈ ball w₀ r → Λ w ∉ range (deck q ∘ f) := by
  have hq := proper_deck H.cuts.line q
  have hτI : τ ∈ Ioo (0:ℝ) 1 := ⟨hτ.1, hτ.2.trans H.mem.2⟩
  have hcl : IsClosed ((deck q ∘ f) '' Ici (σ t₁)) := isClosed_image_line hq isClosed_Ici
  have hnot : Λ w₀ ∉ (deck q ∘ f) '' Ici (σ t₁) := by
    rintro ⟨x, hx, e⟩
    rw [h] at e
    exact (H.mono hτI H.mem hτ.2).not_ge ((hq.inj e) ▸ hx)
  have h1 : ∀ᶠ w in 𝓝[Fine I] w₀, Λ w ∉ (deck q ∘ f) '' Ici (σ t₁) := (hΛ w₀ hw₀) (hcl.isOpen_compl.mem_nhds hnot)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨r, hr, fun w hw hwr => ?_⟩
  have hwF := open_fine H.marked hw
  rintro ⟨x, hx⟩
  refine hb ⟨hwr, hwF⟩ ⟨x, ?_, hx⟩
  obtain ⟨τ', hτ', rfl⟩ := H.onto x
  by_contra hlt
  have hlt' : τ' < t₁ := (H.mono.lt_iff_lt hτ' H.mem).1 (not_le.1 hlt)
  have h2 : I.logPoint w = A.run τ' := by
    rw [H.run τ' hτ', ← exp_deck q, show deck q (f (σ τ')) = Λ w from hx, hΛe w hwF, pt_value hwF.2.2]
  have h3 := (QGrow.strip_facts I H.marked).mem w hw
  have h4 : I.logPoint w ∈ I.stub.trace := by
    have hv : τ' / t₁ ∈ Icc (0:ℝ) 1 := ⟨(div_pos hτ'.1 H.mem.1).le, (div_le_one H.mem.1).2 hlt'.le⟩
    exact ⟨τ' / t₁, hv, by rw [H.stub _ hv, mul_div_cancel₀ _ H.mem.1.ne', h2]⟩
  exact h3.2 fun hc => connectedComponentIn_subset _ _ hc h4

/-- On an interval of a bank there is a height which is read, on the line, off all other translates. -/
theorem Setup.arc_off (H : Setup I A f σ t₁) {m : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn m (Icc a b))
    (hm : ∀ y ∈ Icc a b, m y ∈ Ioc (0:ℝ) 1 ∧ I.logPoint (y * Complex.I) = I.stub.run (m y)) :
    ∃ y ∈ Icc a b, ∀ j : ℤ, j ≠ 0 → f (σ (t₁ * m y)) ∉ range (deck j ∘ f) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ Icc a b, m y ≠ m a := by
    by_contra hcon
    push Not at hcon
    exact QMeas.inner_not_const I H.marked hab fun y hy => by rw [(hm y hy).2, (hm a ha).2, hcon y hy]
  have key : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, m u < m v → ∃ y ∈ Icc a b, ∀ j : ℤ, j ≠ 0 → f (σ (t₁ * m y)) ∉ range (deck j ∘ f) := by
    intro u hu v hv huv
    have h1 := H.mul_mem (hm u hu).1
    have h2 := H.mul_mem (hm v hv).1
    obtain ⟨x, hx, hj⟩ := H.cuts.thin _ _ (H.mono h1 h2 (mul_lt_mul_of_pos_left huv H.mem.1))
    obtain ⟨τ, hτ, rfl⟩ := H.onto x
    have h3 : t₁ * m u < τ := (H.mono.lt_iff_lt h1 hτ).1 hx.1
    have h4 : τ < t₁ * m v := (H.mono.lt_iff_lt hτ h2).1 hx.2
    obtain ⟨z, hz, hzm⟩ := isPreconnected_Icc.intermediate_value hu hv hc
      (show τ / t₁ ∈ Icc (m u) (m v) from ⟨((lt_div_iff₀' H.mem.1).2 h3).le, ((div_lt_iff₀' H.mem.1).2 h4).le⟩)
    exact ⟨z, hz, fun j hj0 => by rw [hzm, mul_div_cancel₀ _ H.mem.1.ne']; exact hj j hj0⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key y hy a ha h
  · exact key a ha y hy h

/-- A point of the inner edge near `w₀` is in the closure of the open strip near `w₀`, also after the logarithm. -/
theorem edge_closure (hI : I.marked) (hΛ : ContinuousOn Λ (Fine I)) {w₀ w : ℂ} {r : ℝ} (hw : w ∈ Fine I) (hr : w ∈ ball w₀ r) :
    Λ w ∈ closure (Λ '' (I.openStrip ∩ ball w₀ r)) := by
  have h1 : w ∈ closure (I.openStrip ∩ ball w₀ r) := by
    have := isOpen_ball.inter_closure ⟨hr, fine_closure hI hw⟩
    rwa [inter_comm] at this
  exact ((hΛ w hw).mono fun v hv => open_fine hI hv.1).mem_closure_image h1

/-- **Off the translates of the force.** -/
theorem Way.force (W : Way I A t₁ t₂ β) (H : Setup I A f σ t₁) (K : Marks I m₁ m₂) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (j : ℤ) :
    β u ≠ deck j (I.force * Complex.I) := by
  obtain ⟨k, hk⟩ := W.driver H K
  obtain ⟨Λ, n, hΛ, hΛe, hΛd, h1, h2, h⟩ := W.logs H K hk
  obtain ⟨hdf, hfd⟩ := H.lt
  have hT : 0 < fullTurn := N79_1Pos.turn_pos
  have huI : u ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hu
  set w₀ : ℂ := I.force * Complex.I with hw₀
  intro e
  have hback : deck (-j) (β u) = w₀ := by rw [e, deck_deck, neg_add_cancel, deck_zero]
  have hF : w₀ ∈ Fine I := hback ▸ fine_deck (h u huI).1 (-j)
  have hread : I.logPoint w₀ = A.run (t₁ + (t₂ - t₁) * u) := by rw [← hback, logPoint_deck, W.reads u huI]
  have hf1 : I.force ∈ Icc I.driver I.force := ⟨hdf.le, le_rfl⟩
  have hf2 : I.force ∈ Icc I.force (I.driver + fullTurn) := ⟨le_rfl, hfd.le⟩
  obtain ⟨p1, -, l1⟩ := h1 _ hf1 hF.2.1
  obtain ⟨p2, -, l2⟩ := h2 _ hf2 hF.2.1
  -- the force is read at two times before the tip
  have hlt : ∀ v ∈ Icc (0:ℝ) 1, I.logPoint w₀ = I.stub.run v → v < 1 := fun v hv e1 => by
    refine lt_of_le_of_ne hv.2 fun e2 => ?_
    rw [e2, H.stub 1 ⟨zero_le_one, le_rfl⟩, mul_one, hread] at e1
    exact (W.after hu.1).ne' (H.single _ (Ioo_subset_Icc_self (W.time H.mem.1 huI)) e1)
  have t1 : t₁ * m₁ I.force ∈ Ioo 0 t₁ :=
    ⟨mul_pos H.mem.1 p1, mul_lt_of_lt_one_right H.mem.1 (hlt _ (K.r1 _ hf1).1 (K.r1 _ hf1).2)⟩
  have t2 : t₁ * m₂ I.force ∈ Ioo 0 t₁ :=
    ⟨mul_pos H.mem.1 p2, mul_lt_of_lt_one_right H.mem.1 (hlt _ (K.r2 _ hf2).1 (K.r2 _ hf2).2)⟩
  obtain ⟨r1, hr1, s1⟩ := H.sector hΛ hΛe hF t1 l1
  obtain ⟨r2, hr2, s2⟩ := H.sector hΛ hΛe hF t2 l2
  -- the points of the axis near the force are not read as 0
  have hax : Continuous fun y : ℝ => (y:ℂ) * Complex.I := by fun_prop
  have hm : 0 < I.modulus := H.marked.2.2.2.1
  have hnear : ∀ᶠ y : ℝ in 𝓝 I.force, I.logPoint (y * Complex.I) ≠ pt 0 := by
    have h3 : ContinuousWithinAt I.logPoint {w | w.re ∈ Icc 0 I.modulus} w₀ := (QGrow.strip_facts I H.marked).cont w₀ hF.1
    have h4 : Tendsto (fun y : ℝ => (y:ℂ) * Complex.I) (𝓝 I.force) (𝓝[{w | w.re ∈ Icc 0 I.modulus}] w₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hax.tendsto _, Eventually.of_forall fun y => by simp [hm.le]⟩
    exact (h3.tendsto.comp h4).eventually_ne hF.2.1
  set r := min r1 r2 with hr
  have hr0 : 0 < r := lt_min hr1 hr2
  have hball : ∀ᶠ y : ℝ in 𝓝 I.force, (y:ℂ) * Complex.I ∈ ball w₀ r := (hax.tendsto _) (ball_mem_nhds _ hr0)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (hnear.and hball)
  set N : Set ℂ := Λ '' (I.openStrip ∩ ball w₀ r) with hN
  have hNc : IsPreconnected N := ((QMeas.openStrip_convex I).inter (convex_ball _ _)).isPreconnected.image _
    (hΛ.mono fun w hw => open_fine H.marked hw.1)
  have o1 : ∀ z ∈ N, z ∉ range (deck n ∘ f) := by
    rintro _ ⟨w, hw, rfl⟩; exact s1 w hw.1 (ball_subset_ball (min_le_left _ _) hw.2)
  have o2 : ∀ z ∈ N, z ∉ range (deck (n + 1) ∘ f) := by
    rintro _ ⟨w, hw, rfl⟩; exact s2 w hw.1 (ball_subset_ball (min_le_right _ _) hw.2)
  have hcross : ∀ {q q' : ℤ} {x : ℝ}, q ≠ q' → (∀ j : ℤ, j ≠ 0 → f x ∉ range (deck j ∘ f)) → deck q (f x) ∉ range (deck q' ∘ f) := by
    rintro q q' x hqq hx ⟨y, hy⟩
    refine hx (q' - q) (sub_ne_zero.2 (Ne.symm hqq)) ⟨y, deck_inj q ?_⟩
    show deck q (deck (q' - q) (f y)) = _
    rw [deck_deck, add_sub_cancel]; exact hy
  have hle : Below (deck n ∘ f) (deck (n + 1) ∘ f) := H.cuts.le (by omega)
  -- the open strip near the force lies above the lower line
  have up : N ⊆ upSet (deck n ∘ f) := by
    set b := min (I.force + δ / 2) (I.driver + fullTurn) with hb
    have hab : I.force < b := lt_min (by linarith) hfd
    have hnb : ∀ y ∈ Icc I.force b, I.logPoint (y * Complex.I) ≠ pt 0 ∧ (y:ℂ) * Complex.I ∈ ball w₀ r := fun y hy =>
      hδb (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]
        linarith [hy.2.trans (min_le_left _ _)])
    have hsub : ∀ y ∈ Icc I.force b, y ∈ Icc I.force (I.driver + fullTurn) := fun y hy => ⟨hy.1, hy.2.trans (min_le_right _ _)⟩
    obtain ⟨y, hy, hoff⟩ := H.arc_off hab (K.c2.mono hsub) fun y hy =>
      ⟨⟨(h2 y (hsub y hy) (hnb y hy).1).1, (K.r2 y (hsub y hy)).1.2⟩, (K.r2 y (hsub y hy)).2⟩
    obtain ⟨-, hyF, hyl⟩ := h2 y (hsub y hy) (hnb y hy).1
    refine side_up (proper_deck H.cuts.line n) hNc o1 (edge_closure H.marked hΛ hyF (hnb y hy).2) ?_ ?_
    · rw [hyl]; exact hcross (by omega) hoff
    · rw [hyl]; exact hle.up (proper_deck H.cuts.line (n + 1)) _
  -- and below the upper line
  have down : N ⊆ downSet (deck (n + 1) ∘ f) := by
    set b := max (I.force - δ / 2) I.driver with hb
    have hab : b < I.force := max_lt (by linarith) hdf
    have hnb : ∀ y ∈ Icc b I.force, I.logPoint (y * Complex.I) ≠ pt 0 ∧ (y:ℂ) * Complex.I ∈ ball w₀ r := fun y hy =>
      hδb (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy.2)]
        linarith [(le_max_left _ _).trans hy.1])
    have hsub : ∀ y ∈ Icc b I.force, y ∈ Icc I.driver I.force := fun y hy => ⟨(le_max_right _ _).trans hy.1, hy.2⟩
    obtain ⟨y, hy, hoff⟩ := H.arc_off hab (K.c1.mono hsub) fun y hy =>
      ⟨⟨(h1 y (hsub y hy) (hnb y hy).1).1, (K.r1 y (hsub y hy)).1.2⟩, (K.r1 y (hsub y hy)).2⟩
    obtain ⟨-, hyF, hyl⟩ := h1 y (hsub y hy) (hnb y hy).1
    refine side_down (proper_deck H.cuts.line (n + 1)) hNc o2 (edge_closure H.marked hΛ hyF (hnb y hy).2) ?_ ?_
    · rw [hyl]; exact hcross (by omega) hoff
    · rw [hyl]; exact hle.down (proper_deck H.cuts.line n) _
  -- a time near `u` at which the lift is in the open strip
  have hβ : ∀ᶠ v in 𝓝[Icc 0 1] u, deck (-j) (β v) ∈ ball w₀ r := by
    have := ((deck_cont (-j)).tendsto (β u)).comp (W.cont u huI)
    rw [hback] at this
    exact this (ball_mem_nhds _ hr0)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hβ
  obtain ⟨v, ⟨hv, hvo⟩, hvu⟩ := Metric.mem_closure_iff.1 (W.free u huI) ε hε
  have hz : Λ (deck (-j) (β v)) ∈ N := ⟨_, ⟨by rw [mem_open, deck_re]; exact hvo, hb ⟨by rwa [mem_ball, dist_comm], hv⟩⟩, rfl⟩
  have e2 : Λ (deck (-j) (β v)) = deck (-j + (n + k)) (f (σ (t₁ + (t₂ - t₁) * v))) := by
    rw [hΛd _ (h v hv).1, (h v hv).2, deck_deck]
  rcases lt_or_ge n (-j + (n + k)) with hq | hq
  · have h5 : Below (deck (n + 1) ∘ f) (deck (-j + (n + k)) ∘ f) := H.cuts.le (by omega)
    exact h5.up (proper_deck H.cuts.line _) _ (e2 ▸ down hz)
  · have h5 : Below (deck (-j + (n + k)) ∘ f) (deck n ∘ f) := H.cuts.le hq
    exact h5.down (proper_deck H.cuts.line _) _ (e2 ▸ up hz)

end IGBlueprint.Lib.N78_FlfFin
