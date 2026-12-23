import IGBlueprint.Lib.N34_5FinPinDk
import IGBlueprint.Lib.N27_3FinPiece
import IGBlueprint.Lib.N31_8FinArc
import IGBlueprint.Lib.N31_5FinDefsB
import IGBlueprint.S31Banks

/-!
# Node 34.5, step `PinStep`: two rays of one field on a common arc

`arg_match`: the secant arguments of two rays agree along a common arc on which they run in the same direction, from the values on the
two banks (node 31.5) for equal fields.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib

/-- Two passages which follow each other on an interval. -/
theorem along_of {A B : Passage} (IA : A.I = univ) (IB : B.I = univ) (cA : Continuous A.pos) (cB : Continuous B.pos) {T₁ T₂ : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (c₁ : ContinuousOn T₁ (Icc a b)) (c₂ : ContinuousOn T₂ (Icc a b)) (m₁ : StrictMonoOn T₁ (Icc a b))
    (m₂ : StrictMonoOn T₂ (Icc a b)) (he : ∀ s ∈ Icc a b, A.pos (T₁ s) = B.pos (T₂ s)) (iA : InjOn A.pos (Icc (T₁ a) (T₁ b)))
    (iB : InjOn B.pos (Icc (T₂ a) (T₂ b))) : A.along B (T₁ a) (T₁ b) (T₂ a) (T₂ b) := by
  have h1 : T₁ a < T₁ b := m₁ (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have h2 : T₂ a < T₂ b := m₂ (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  set C : Passage := ⟨univ, fun s => A.pos (T₁ s), fun _ _ => 0, 0⟩ with hC
  have cC : ContinuousOn C.pos (Icc a b) := cA.comp_continuousOn c₁
  have p1 : C.piece a b = A.piece (T₁ a) (T₁ b) :=
    N27_3Fin.piece_of_follow hab cC cA.continuousOn ⟨T₁, c₁, m₁, rfl, rfl, fun _ _ => rfl⟩
  have p2 : C.piece a b = B.piece (T₂ a) (T₂ b) :=
    N27_3Fin.piece_of_follow hab cC cB.continuousOn ⟨T₂, c₂, m₂, rfl, rfl, fun s hs => (he s hs).symm⟩
  refine ⟨h1, h2.ne, by rw [IA]; exact subset_univ _, by rw [IB]; exact subset_univ _, ?_, p1.symm.trans p2, iA, ?_⟩
  · exact N31_8Fin.simple_arc (x := A.pos) h1 cA.continuousOn iA
  · rwa [uIcc_of_lt h2]

/-- **Equal arguments along a common arc.** -/
theorem arg_match {A B : Passage} {k θ : ℝ} (hχ : 0 < chi k) (IA : A.I = univ) (IB : B.I = univ) (lA : ∀ s, A.localArc s)
    (lB : ∀ s, B.localArc s) (cA : Continuous A.pos) (cB : Continuous B.pos) (hO : A.offset = B.offset) {U : Window}
    (hU : points U = univ) (hb : A.bankDeltas B (0 : Fld U) k θ θ) {T₁ T₂ : ℝ → ℝ} {t r : ℝ} (hr : 0 < r)
    (c₁ : ContinuousOn T₁ (Ioo (t-r) (t+r))) (c₂ : ContinuousOn T₂ (Ioo (t-r) (t+r))) (m₁ : StrictMonoOn T₁ (Ioo (t-r) (t+r)))
    (m₂ : StrictMonoOn T₂ (Ioo (t-r) (t+r))) (he : ∀ s ∈ Ioo (t-r) (t+r), A.pos (T₁ s) = B.pos (T₂ s)) :
    ∀ᶠ s in 𝓝[>] t, A.arg (T₁ t) (T₁ s) = B.arg (T₂ t) (T₂ s) := by
  have ht : Ioo (t-r) (t+r) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have k₁ : ContinuousAt T₁ t := c₁.continuousAt ht
  have k₂ : ContinuousAt T₂ t := c₂.continuousAt ht
  obtain ⟨d₁, hd₁, -, -, i₁, -⟩ := lA (T₁ t)
  obtain ⟨d₂, hd₂, -, -, i₂, -⟩ := lB (T₂ t)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (inter_mem (k₁ (Icc_mem_nhds (show T₁ t - d₁ < T₁ t by linarith)
    (show T₁ t < T₁ t + d₁ by linarith))) (k₂ (Icc_mem_nhds (show T₂ t - d₂ < T₂ t by linarith) (show T₂ t < T₂ t + d₂ by linarith)))))
  set a := t - ρ / 2 with ha
  set b := t + ρ / 2 with hb'
  have hat : a < t := by rw [ha]; linarith
  have htb : t < b := by rw [hb']; linarith
  have hI : ∀ s ∈ Icc a b, s ∈ ball t ρ := fun s hs => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hI' : Icc a b ⊆ Ioo (t-r) (t+r) := fun s hs => (hsub (hI s hs)).1
  have ma := left_mem_Icc.2 (hat.trans htb).le
  have mb := right_mem_Icc.2 (hat.trans htb).le
  have mt : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have n₁ := m₁.mono hI'
  have n₂ := m₂.mono hI'
  have hal := along_of IA IB cA cB (hat.trans htb) (c₁.mono hI') (c₂.mono hI') n₁ n₂ (fun s hs => he s (hI' hs))
    (i₁.mono (Icc_subset_Icc (hsub (hI a ma)).2.1.1 (hsub (hI b mb)).2.1.2))
    (i₂.mono (Icc_subset_Icc (hsub (hI a ma)).2.2.1 (hsub (hI b mb)).2.2.2))
  obtain ⟨n, hn⟩ := hb _ _ _ _ hal
  have h1 : T₁ t ∈ Ioo (T₁ a) (T₁ b) := ⟨n₁ ma mt hat, n₁ mt mb htb⟩
  have huv : T₂ a < T₂ b := n₂ ma mb (hat.trans htb)
  have h2 : T₂ t ∈ uIoo (T₂ a) (T₂ b) := by rw [uIoo_of_lt huv]; exact ⟨n₂ ma mt hat, n₂ mt mb htb⟩
  obtain ⟨G, hG⟩ := N27_3Fin.exists_straight (lA (T₁ t))
  have h3 := hn _ h1 _ h2 (he t (hI' mt)) .left
  have h4 := h3.2 G hG 1 one_pos (by rw [hU]; exact subset_univ _) 0 fun ψ _ => by simp
  rw [← h4] at h3
  have h5 := h3.1
  simp only [ite_eq_left huv] at h5
  have h6 : Tendsto (fun s => (T₁ s, T₂ s)) (𝓝[>] t) (𝓝 (T₁ t, T₂ t)) := (k₁.prodMk k₂).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [h6.eventually h5, Ioo_mem_nhdsGT htb] with s hs hsI
  have ms : s ∈ Icc a b := ⟨hat.le.trans hsI.1.le, hsI.2.le⟩
  have h7 := hs (n₁ mt ms hsI.1) (n₁ ms mb hsI.2)
    (by rw [uIoo_of_lt huv]; exact ⟨n₂ ma ms (hat.trans hsI.1), n₂ ms mb hsI.2⟩) (he s (hI' ms))
  have h8 := n₂ mt ms hsI.1
  rw [min_eq_left h8.le, max_eq_right h8.le, hO] at h7
  unfold straightValue at h7
  have h9 : chi k * (A.arg (T₁ t) (T₁ s) - B.arg (T₂ t) (T₂ s)) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left hχ.ne')

open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-- The passage of a ray from a point, in the logarithmic coordinate of the plane ray. -/
theorem ray_info {E : PlaneRay} (h : Nice E) (m : ℤ) (z : ℂ) (k θ : ℝ) :
    (Passage.ray ⊤ z (E.addIndex m).sequence k θ).I = univ ∧
    (Passage.ray ⊤ z (E.addIndex m).sequence k θ).pos = (fun s => Complex.exp (line E m s) + z) ∧
    (∀ s, (Passage.ray ⊤ z (E.addIndex m).sequence k θ).localArc s) ∧
    ∀ s t, (Passage.ray ⊤ z (E.addIndex m).sequence k θ).arg s t =
      logSecants univ (line E 0) s t + expTurn (line E m s) (line E m t) := by
  have ha : around ⊤ z = ⊤ := N25_1Fin.around_top rfl z
  have e1 : Passage.ray ⊤ z (E.addIndex m).sequence k θ = (sheets (Seed.flow k 0 0) θ (E.addIndex m).sequence 0).project z := by
    unfold Passage.ray Passage.fromRay sheets; rw [ha]
  have e2 := sheet_pos h (Seed.flow k 0 0) θ m 0
  rw [add_zero] at e2
  have e3 : (sheets (Seed.flow k 0 0) θ (E.addIndex m).sequence 0).I = univ := N29_1.logLine_I (logProps h).toTipProps m 0 _ θ
  have e4 : (sheets (Seed.flow k 0 0) θ (E.addIndex m).sequence 0).arg = logSecants univ (line E 0) := by
    have h1 : (sheets (Seed.flow k 0 0) θ (E.addIndex m).sequence 0).arg =
        logSecants (sheets (Seed.flow k 0 0) θ (E.addIndex m).sequence 0).I
          (sheets (Seed.flow k 0 0) θ (E.addIndex m).sequence 0).pos := rfl
    rw [h1, e3, e2, show line E m = deck m ∘ line E 0 from funext fun t => line_deck E m t, N29_1.logSecants_deck]
  have hI : (Passage.ray ⊤ z (E.addIndex m).sequence k θ).I = univ := by rw [e1]; exact e3
  refine ⟨hI, ?_, fun s => (h.fine m z).isPath.arc s (by
    change s ∈ (Passage.ray ⊤ z (E.addIndex m).sequence k θ).I; rw [hI]; trivial), fun s t => ?_⟩
  · rw [e1]; show (fun t => Complex.exp ((sheets _ θ _ 0).pos t) + z) = _; rw [e2]
  · rw [e1]
    show (sheets _ θ _ 0).arg s t + expTurn ((sheets _ θ _ 0).pos s) ((sheets _ θ _ 0).pos t) = _
    rw [e4, e2]

/-- The phase of a lens at two points of one side, by the ray along this side. -/
theorem phs_eq {E : PlaneRay} (h : Nice E) (n a : ℤ) (z : ℂ) (k θ θ' : ℝ) {l : Lens} {e : Side}
    (hl : l.agrees (sheets (Seed.flow k 0 0) θ' (E.addIndex n).sequence 0) e) {x y : ℝ} (hx : x ∈ e.ray) (hy : y ∈ e.ray) {s t : ℝ}
    (hst : s < t) (hs : l.liftMap x = line E n s) (ht : l.liftMap y = line E n t) :
    phs l x y = (Passage.ray ⊤ z (E.addIndex (n + a)).sequence k θ).arg s t - a * fullTurn - e.select π 0 := by
  have e2 := sheet_pos h (Seed.flow k 0 0) θ' n 0
  rw [add_zero] at e2
  have e3 : (sheets (Seed.flow k 0 0) θ' (E.addIndex n).sequence 0).I = univ := N29_1.logLine_I (logProps h).toTipProps n 0 _ θ'
  have h1 := hl s (by rw [e3]; trivial) t (by rw [e3]; trivial) hst x hx y hy (by rw [e2]; exact hs) (by rw [e2]; exact ht)
  have e4 : (sheets (Seed.flow k 0 0) θ' (E.addIndex n).sequence 0).arg = logSecants univ (line E 0) := by
    have h1 : (sheets (Seed.flow k 0 0) θ' (E.addIndex n).sequence 0).arg =
        logSecants (sheets (Seed.flow k 0 0) θ' (E.addIndex n).sequence 0).I
          (sheets (Seed.flow k 0 0) θ' (E.addIndex n).sequence 0).pos := rfl
    rw [h1, e3, e2, show line E n = deck n ∘ line E 0 from funext fun t => line_deck E n t, N29_1.logSecants_deck]
  have e5 : ∀ t, line E (n + a) t = deck a (line E n t) := fun t => by rw [line_add]; rfl
  rw [e4] at h1
  rw [(ray_info h (n + a) z k θ).2.2.2, e5, e5, N29_1.expTurn_deck, h1, phs, hs, ht]
  ring

theorem line_cont {E : PlaneRay} (h : Nice E) (n : ℤ) : Continuous (line E n) := (properLine h n).cont

/-- **Two rays of one field on a common arc of two lenses.** -/
theorem bank_side {E₁ E₂ : PlaneRay} (h₁ : Nice E₁) (h₂ : Nice E₂) {n₁ n₂ a₁ a₂ : ℤ} {z₁ z₂ : ℂ} {k θ : ℝ} (hk : flowing k)
    {l₁ l₂ : Lens} {e : Side} {U : Window} (hU : points U = univ)
    (hb : (Passage.ray ⊤ z₁ (E₁.addIndex (n₁ + a₁)).sequence k θ).bankDeltas
      (Passage.ray ⊤ z₂ (E₂.addIndex (n₂ + a₂)).sequence k θ) (0 : Fld U) k θ θ)
    (g₁ : l₁.agrees (sheets (Seed.flow k 0 0) θ (E₁.addIndex n₁).sequence 0) e)
    (g₂ : l₂.agrees (sheets (Seed.flow k 0 0) θ (E₂.addIndex n₂).sequence 0) e)
    {T₁ T₂ x₁ x₂ : ℝ → ℝ} {t r : ℝ} (hr : 0 < r) (c₁ : ContinuousOn T₁ (Ioo (t-r) (t+r))) (c₂ : ContinuousOn T₂ (Ioo (t-r) (t+r)))
    (m₁ : StrictMonoOn T₁ (Ioo (t-r) (t+r))) (m₂ : StrictMonoOn T₂ (Ioo (t-r) (t+r)))
    (hx : ∀ s ∈ Ioo (t-r) (t+r), x₁ s ∈ e.ray ∧ x₂ s ∈ e.ray ∧
      Complex.exp (l₁.liftMap (x₁ s)) + z₁ = Complex.exp (l₂.liftMap (x₂ s)) + z₂)
    (hT₁ : ∀ s ∈ Ioo (t-r) (t+r), l₁.liftMap (x₁ s) = line E₁ n₁ (T₁ s))
    (hT₂ : ∀ s ∈ Ioo (t-r) (t+r), l₂.liftMap (x₂ s) = line E₂ n₂ (T₂ s)) :
    ∀ᶠ s in 𝓝[>] t, phs l₂ (x₂ t) (x₂ s) - phs l₁ (x₁ t) (x₁ s) = ((-a₂) - (-a₁) : ℤ) * fullTurn := by
  obtain ⟨I₁, p₁, r₁, -⟩ := ray_info h₁ (n₁ + a₁) z₁ k θ
  obtain ⟨I₂, p₂, r₂, -⟩ := ray_info h₂ (n₂ + a₂) z₂ k θ
  have q₁ : ∀ E n a t, Complex.exp (line E (n + a) t) = Complex.exp (line E n t) := fun E n a t => by
    rw [line_add]
    exact (Complex.exp_eq_exp_iff_exists_int).2 ⟨a, by unfold fullTurn; push_cast; ring⟩
  have hm := arg_match (N31_5Fin.chi_pos hk) I₁ I₂ r₁ r₂ (by
      rw [p₁]; exact (Complex.continuous_exp.comp (line_cont h₁ _)).add continuous_const) (by
      rw [p₂]; exact (Complex.continuous_exp.comp (line_cont h₂ _)).add continuous_const)
    (by rw [N31_5Fin.offset_ray, N31_5Fin.offset_ray]) hU hb hr c₁ c₂ m₁ m₂ fun s hs => by
      rw [p₁, p₂]
      show Complex.exp (line E₁ _ _) + z₁ = Complex.exp (line E₂ _ _) + z₂
      rw [q₁, q₁, ← hT₁ s hs, ← hT₂ s hs]; exact (hx s hs).2.2
  have mt : t ∈ Ioo (t-r) (t+r) := ⟨by linarith, by linarith⟩
  filter_upwards [hm, Ioo_mem_nhdsGT (show t < t + r by linarith)] with s hs hsI
  have ms : s ∈ Ioo (t-r) (t+r) := ⟨by linarith [hsI.1], hsI.2⟩
  rw [phs_eq h₁ n₁ a₁ z₁ k θ θ g₁ (hx t mt).1 (hx s ms).1 (m₁ mt ms hsI.1) (hT₁ t mt) (hT₁ s ms),
    phs_eq h₂ n₂ a₂ z₂ k θ θ g₂ (hx t mt).2.1 (hx s ms).2.1 (m₂ mt ms hsI.1) (hT₂ t mt) (hT₂ s ms), hs]
  push_cast
  ring

/-- **Two rays of one field have the same argument along a common arc.** -/
theorem bankPiece : BankPiece := by
  intro k u q L R B i j
  have hP : MeasureTheory.IsProbabilityMeasure (plaw (sd k)) := isProb_plaw (good B.flow)
  have o1 := IGBlueprint.n31_5 (plaw (sd k)) hP k (π / 2) (π / 2) B.flow (.plane (period k)) (.plane (period k)) (q i) (q j) id id
    (L i) (L j) (B.left i).2 (B.left j).2
  have o2 := IGBlueprint.n31_5 (plaw (sd k)) hP k (-π / 2) (-π / 2) B.flow (.plane (period k)) (.plane (period k)) (q i) (q j) id id
    (R i) (R j) (B.right i).2 (B.right j).2
  filter_upwards [o1, o2, B.geo] with h hl hr hG _ _ ai aj
  obtain ⟨E₁, E₁', a₁, n₁, N₁, N₁', eL₁, eR₁, G₁, W₁⟩ := rays_of_geo hG i
  obtain ⟨E₂, E₂', a₂, n₂, N₂, N₂', eL₂, eR₂, G₂, W₂⟩ := rays_of_geo hG j
  change (len k u q L R i h).atWalls k (wls (L i h) (R i h)) .right at ai
  change (len k u q L R j h).atWalls k (wls (L j h) (R j h)) .right at aj
  rw [W₁] at ai
  rw [W₂] at aj
  obtain ⟨-, τ₁, σ₁, w₁⟩ := walls_of N₁ N₁' ai
  obtain ⟨-, τ₂, σ₂, w₂⟩ := walls_of N₂ N₂' aj
  have hl1 := hl.1
  have hr1 := hr.1
  rw [sub_self] at hl1 hr1
  intro x₁ x₂ t r e hr0 c₁ c₂ m₁ m₂ hx
  rw [G₁, G₂]
  have mt : t ∈ Ioo (t-r) (t+r) := ⟨by linarith, by linarith⟩
  cases e
  · have hu : ∀ s ∈ Ioo (t-r) (t+r), 2 * t - s ∈ Ioo (t-r) (t+r) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have s₁ : ∀ s ∈ Ioo (t-r) (t+r), x₁ s ∈ Iio (0 : ℝ) := fun s hs => N29_7Fin.mem_ray.2.1 (hx s hs).1
    have s₂ : ∀ s ∈ Ioo (t-r) (t+r), x₂ s ∈ Iio (0 : ℝ) := fun s hs => N29_7Fin.mem_ray.2.1 (hx s hs).2.1
    have hc : ContinuousOn (fun s => 2 * t - s) (Ioo (t-r) (t+r)) := by fun_prop
    have key := bank_side (n₁ := 0) (n₂ := 0) (a₁ := a₁) (a₂ := a₂) (z₁ := q i) (z₂ := q j) (θ := π / 2) (e := .left) (r := r)
      (T₁ := fun s => σ₁ (x₁ (2 * t - s))) (T₂ := fun s => σ₂ (x₂ (2 * t - s)))
      (x₁ := fun s => x₁ (2 * t - s)) (x₂ := fun s => x₂ (2 * t - s)) (t := t) N₁ N₂ B.flow
      (U := (⊤ : Window) ⊓ ⊤) (eq_univ_of_forall fun x => ⟨trivial, trivial⟩)
      (by rw [zero_add, zero_add, ← eL₁, ← eL₂]; exact hl1) (by rw [N26_1Fin.addIndex_zero]; exact ai.2.2)
      (by rw [N26_1Fin.addIndex_zero]; exact aj.2.2) hr0
      (w₁.lc.comp (c₁.comp hc hu) fun s hs => s₁ _ (hu s hs)) (w₂.lc.comp (c₂.comp hc hu) fun s hs => s₂ _ (hu s hs))
      (fun s hs s' hs' hlt => w₁.la (s₁ _ (hu s' hs')) (s₁ _ (hu s hs)) (m₁ (hu s' hs') (hu s hs) (by linarith)))
      (fun s hs s' hs' hlt => w₂.la (s₂ _ (hu s' hs')) (s₂ _ (hu s hs)) (m₂ (hu s' hs') (hu s hs) (by linarith)))
      (fun s hs => hx _ (hu s hs)) (fun s hs => w₁.left _ (s₁ _ (hu s hs))) (fun s hs => w₂.left _ (s₂ _ (hu s hs)))
    rw [show 2 * t - t = t by ring] at key
    have hrf : Tendsto (fun s => 2 * t - s) (𝓝[<] t) (𝓝[>] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => 2 * t - s) (𝓝 t) (𝓝 (2 * t - t)) := (by fun_prop : Continuous fun s : ℝ => 2 * t - s).tendsto t
        rw [show 2 * t - t = t by ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        show t < 2 * t - s
        have : s < t := hs
        linarith
    have k2 := (hrf.eventually key).frequently.filter_mono (nhdsWithin_mono t fun s (hs : s < t) => hs.ne)
    refine k2.mono fun s hs => ?_
    rwa [show 2 * t - (2 * t - s) = s by ring] at hs
  · have s₁ : ∀ s ∈ Ioo (t-r) (t+r), x₁ s ∈ Ioi (0 : ℝ) := fun s hs => N29_7Fin.mem_ray.1.1 (hx s hs).1
    have s₂ : ∀ s ∈ Ioo (t-r) (t+r), x₂ s ∈ Ioi (0 : ℝ) := fun s hs => N29_7Fin.mem_ray.1.1 (hx s hs).2.1
    have key := bank_side (a₁ := a₁) (a₂ := a₂) (z₁ := q i) (z₂ := q j) (θ := -π / 2) (e := .right) (r := r)
      (T₁ := τ₁ ∘ x₁) (T₂ := τ₂ ∘ x₂) (x₁ := x₁) (x₂ := x₂) (t := t) N₁' N₂' B.flow
      (U := (⊤ : Window) ⊓ ⊤) (eq_univ_of_forall fun x => ⟨trivial, trivial⟩)
      (by rw [← eR₁, ← eR₂]; exact hr1) ai.2.1 aj.2.1 hr0
      (w₁.rc.comp c₁ s₁) (w₂.rc.comp c₂ s₂)
      (fun s hs s' hs' hlt => w₁.rm (s₁ _ hs) (s₁ _ hs') (m₁ hs hs' hlt))
      (fun s hs s' hs' hlt => w₂.rm (s₂ _ hs) (s₂ _ hs') (m₂ hs hs' hlt))
      hx (fun s hs => w₁.right _ (s₁ _ hs)) (fun s hs => w₂.right _ (s₂ _ hs))
    exact key.frequently.filter_mono (nhdsWithin_mono t fun s (hs : t < s) => hs.ne')

end IGBlueprint.Lib.N34_5Fin.Pin
