import IGBlueprint.Lib.N30_1FinKoebeLimitTools

/-!
# One step of the Koebe iteration tends to the identity

`lim_intA`, `lim_intB`: two exact integrals over the ring of the hole `sg n i` which is made round in
step `i`. Along a convergent subsequence both have the same limit, so the maps after `i` and `i + 1`
steps have the same limit (`lim_step`), and one subsequence serves for a whole cycle (`lim_all`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

variable {n : ℕ} [NeZero n] {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ} {c : ℕ → ℂ}
  {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}

omit [NeZero n] in
theorem lim_dom_open {L : Fin n → Set ℂ} (hL : Config L) : IsOpen (dom L) :=
  (isClosed_iUnion_of_finite fun j => (hL.comp j).isClosed).isOpen_compl

theorem lim_it_diff (hs : Setup K q R ψ c r h) (i : ℕ) :
    DifferentiableOn ℂ (it h i) (dom (K 0)) := (hs.tot i).diff

theorem lim_far (hs : Setup K q R ψ c r h) {x : ℂ} (hx : R ≤ ‖x‖) : x ∈ dom (K 0) := by
  intro h1
  obtain ⟨j, hj⟩ := mem_iUnion.1 h1
  exact absurd (mem_ball_zero_iff.1 (hs.far 0 j (Or.inl hj))) (not_lt.2 hx)

theorem lim_ring_sub (hs : Setup K q R ψ c r h) (j : Fin n) : MapsTo (ψ j) (Ann 1 q) (dom (K 0)) :=
  fun ζ hζ => (hs.rings 0).sub_dom j ⟨ζ, hζ, rfl⟩

theorem lim_ring_diff (hs : Setup K q R ψ c r h) (j : Fin n) : DifferentiableOn ℂ (ψ j) (Ann 1 q) :=
  ((hs.rings 0).ring j).diff

/-- The images of the rings lie in the ball of radius `R`. -/
theorem lim_ring_bd (hs : Setup K q R ψ c r h) (i : ℕ) (j : Fin n) {ζ : ℂ} (hζ : ζ ∈ Ann 1 q) :
    ‖it h i (ψ j ζ)‖ < R :=
  mem_ball_zero_iff.1 (hs.far i j (Or.inr ⟨ζ, hζ, rfl⟩))

theorem lim_out (hs : Setup K q R ψ c r h) (i : ℕ) {x : ℂ} (hx : 2 * R + 1 ≤ ‖x‖) :
    R + 1 ≤ ‖it h i x‖ := by
  have h1 := hs.bd i x (lim_far hs (by linarith [hs.one_le]))
  have h2 := norm_sub_norm_le x (it h i x)
  rw [norm_sub_rev] at h1
  linarith

theorem lim_sub {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {D : Set ℂ} (hf : TendstoLocallyUniformlyOn f F atTop D)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    TendstoLocallyUniformlyOn (fun k => f (v k)) F atTop D := by
  intro w hw x hx
  obtain ⟨t, ht, H⟩ := hf w hw x hx
  exact ⟨t, ht, hv.eventually H⟩

/-- **Normal family.** -/
theorem lim_normal (hs : Setup K q R ψ c r h) (u : ℕ → ℕ) : ∃ (v : ℕ → ℕ) (F : ℂ → ℂ),
    StrictMono v ∧ DifferentiableOn ℂ F (dom (K 0)) ∧
      TendstoLocallyUniformlyOn (fun k => it h (u (v k))) F atTop (dom (K 0)) := by
  refine QuantumZipper.CA.montel (F := fun k => it h (u k)) (lim_dom_open (hs.cfg 0))
    (fun k => lim_it_diff hs _) fun C hC hCc => ?_
  obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn continuousOn_id
  refine ⟨R + M, fun k z hz => ?_⟩
  have h1 := hs.bd (u k) z (hC hz)
  have h2 : ‖z‖ ≤ M := hM z hz
  calc ‖it h (u k) z‖ = ‖(it h (u k) z - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

theorem lim_bd (hs : Setup K q R ψ c r h) {u : ℕ → ℕ} {F : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn (fun k => it h (u k)) F atTop (dom (K 0))) {x : ℂ}
    (hx : x ∈ dom (K 0)) : ‖F x - x‖ ≤ R :=
  le_of_tendsto ((hF.tendsto_at hx).sub_const x).norm (Eventually.of_forall fun _ => hs.bd _ x hx)

theorem lim_sg {i m : ℕ} (hm : m + 1 < n) : sg n (i + 1 + m) ≠ sg n i := by
  intro e
  have h1 : (i + 1 + m) % n = i % n := by
    simpa [sg, Fin.ofNat] using congrArg Fin.val e
  have h2 : i + (m + 1) ≡ i + 0 [MOD n] := by
    rw [Nat.ModEq, add_zero, ← h1]
    congr 1
    ring
  have h3 := (Nat.ModEq.add_left_cancel' i h2)
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hm] at h3
  omega

/-- The steps after the hole `sg n i` was made round are holomorphic on that hole and its ring. -/
theorem lim_trans (hs : Setup K q R ψ c r h) (i : ℕ) {m : ℕ} (hm : m < n) : ∃ T : ℂ → ℂ,
    DifferentiableOn ℂ T (K (i + 1) (sg n i) ∪ (it h (i + 1) ∘ ψ (sg n i)) '' Ann 1 q) ∧
      T '' K (i + 1) (sg n i) = K (i + 1 + m) (sg n i) ∧
      ∀ x, T (it h (i + 1) x) = it h (i + 1 + m) x := by
  induction m with
  | zero => exact ⟨id, differentiableOn_id, image_id _, fun x => rfl⟩
  | succ m ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih (by omega)
    have hne : sg n i ≠ sg n (i + 1 + m) := (lim_sg hm).symm
    refine ⟨h (i + 1 + m) ∘ T, (hs.uni (i + 1 + m)).diff.comp h1 fun z hz hc => ?_, ?_, fun x => ?_⟩
    · refine (hs.rings (i + 1 + m)).filled hne (z := T z) ?_ (Or.inl hc)
      rcases hz with hz | ⟨ζ, hζ, rfl⟩
      · exact Or.inl (h2 ▸ mem_image_of_mem T hz)
      · exact Or.inr ⟨ζ, hζ, (h3 _).symm⟩
    · rw [image_comp, h2]
      exact (hs.next (i + 1 + m) (sg n i) hne).symm
    · simp only [Function.comp, h3]
      rfl

/-- The integral over the ring of the hole made round in step `i`, for the pole `it h i x`. -/
theorem lim_intA (hs : Setup K q R ψ c r h) (i : ℕ) {x : ℂ} (hx : 2 * R + 1 ≤ ‖x‖) {s : ℝ}
    (h1 : 1 < s) (h2 : s < q) :
    (∮ ζ in C(0, s), (it h (i + 1) (ψ (sg n i) ζ) - it h i (ψ (sg n i) ζ)) /
      (it h i (ψ (sg n i) ζ) - it h i x) * deriv (fun ζ => it h i (ψ (sg n i) ζ)) ζ) =
      -(2 * π * I * (it h (i + 1) x - it h i x)) := by
  set l := sg n i with hl
  set z := it h i x with hz
  have hzR : R + 1 ≤ ‖z‖ := lim_out hs i hx
  have hzf : z ∉ K i l ∪ (it h i ∘ ψ l) '' Ann 1 q := fun hc => by
    have := mem_ball_zero_iff.1 (hs.far i l hc)
    linarith
  have hKo : IsOpen (K i l)ᶜ := ((hs.cfg i).comp l).isClosed.isOpen_compl
  have hdom : dom (fun _ : Fin 1 => K i l) = (K i l)ᶜ := by
    simp [dom, iUnion_const]
  have hRg : Rings (fun _ : Fin 1 => K i l) q (fun _ => it h i ∘ ψ l) :=
    { one_lt := (hs.rings i).one_lt
      ring := fun _ => (hs.rings i).ring l
      off := fun j l' e => absurd (Subsingleton.elim j l') e
      disj := fun j l' e => absurd (Subsingleton.elim j l') e
      holes := fun j l' e => absurd (Subsingleton.elim j l') e }
  have hu := hs.uni i
  have hzK : z ∈ (K i l)ᶜ := fun hc => hzf (Or.inl hc)
  have key := goalResidue 1 (fun _ => K i l) q (fun _ => it h i ∘ ψ l) hRg
    (fun w => (h i w - w) / (w - z)) z (h i z - z) (by rw [hdom]; exact hzK)
    (fun _ hc => hzf (Or.inr hc)) ?_ ?_ ?_ (fun _ => s) fun _ => ⟨h1, h2⟩
  · rw [Fin.sum_univ_one] at key
    exact key
  · rw [hdom]
    exact ((hu.diff.mono sdiff_subset).sub differentiableOn_id).div
      (differentiableOn_id.sub_const z) fun w hw => sub_ne_zero.2 hw.2
  · have hct : ContinuousAt (fun w => h i w - w) z :=
      (hu.diff.differentiableAt (hKo.mem_nhds hzK)).continuousAt.sub continuousAt_id
    refine (hct.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have : w - z ≠ 0 := sub_ne_zero.2 hw
    field_simp
  · have h3 : Tendsto (fun w : ℂ => w - z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      simp [sub_eq_add_neg]
    have h4 := ((tendsto_inv₀_cobounded (α := ℂ)).comp h3).const_mul z |>.const_add 1
    have h5 := hu.inf.mul h4
    rw [zero_mul] at h5
    refine h5.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖z‖] with w hw
    have hne : w - z ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact lt_irrefl _ hw)
    simp only [Function.comp]
    field_simp
    ring

/-- The same integral for the maps after `i + n` and `i + 1` steps vanishes. -/
theorem lim_intB (hs : Setup K q R ψ c r h) (i : ℕ) {z : ℂ} (hz : R + 1 ≤ ‖z‖) {s : ℝ}
    (h1 : 1 < s) (h2 : s < q) :
    (∮ ζ in C(0, s), (it h (i + 1) (ψ (sg n i) ζ) - it h (i + n) (ψ (sg n i) ζ)) /
      (it h (i + n) (ψ (sg n i) ζ) - z) * deriv (fun ζ => it h (i + n) (ψ (sg n i) ζ)) ζ) = 0 := by
  set l := sg n i with hl
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨T, hT, hTK, hTi⟩ := lim_trans hs i (m := n - 1) (by omega)
  have en : i + 1 + (n - 1) = i + n := by omega
  rw [en] at hTK hTi
  have hRg := (hs.rings (i + 1)).ring l
  have hU := isOpen_ann 1 q
  have hOo : IsOpen (K (i + 1) l ∪ (it h (i + 1) ∘ ψ l) '' Ann 1 q) :=
    hRg.opn q (hs.rings 0).one_lt le_rfl
  have hne : ∀ w ∈ K (i + 1) l ∪ (it h (i + 1) ∘ ψ l) '' Ann 1 q, T w - z ≠ 0 := by
    intro w hw h0
    have h3 : T w ∈ K (i + n) l ∪ (it h (i + n) ∘ ψ l) '' Ann 1 q := by
      rcases hw with hw | ⟨ζ, hζ, rfl⟩
      · exact Or.inl (hTK ▸ mem_image_of_mem T hw)
      · exact Or.inr ⟨ζ, hζ, (hTi _).symm⟩
    have := mem_ball_zero_iff.1 (hs.far (i + n) l h3)
    rw [sub_eq_zero.1 h0] at this
    linarith
  have key := (goalInner _ q _ (hs.rings 0).one_lt hRg s h1 h2).1
    (fun w => (w - T w) / (T w - z) * deriv T w)
    (((differentiableOn_id.sub hT).div (hT.sub_const z) hne).mul (hT.deriv hOo))
  refine Eq.trans ?_ key
  refine circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
  have hm := sphere_sub_ann h1 h2 hζ
  have hd1 : DifferentiableAt ℂ (it h (i + 1) ∘ ψ l) ζ := hRg.diff.differentiableAt (hU.mem_nhds hm)
  have hd2 : DifferentiableAt ℂ T ((it h (i + 1) ∘ ψ l) ζ) :=
    hT.differentiableAt (hOo.mem_nhds (Or.inr ⟨ζ, hm, rfl⟩))
  have h3 : (fun ζ => it h (i + n) (ψ l ζ)) = T ∘ (it h (i + 1) ∘ ψ l) := by
    funext ξ; simp only [Function.comp, hTi]
  rw [h3, deriv_comp ζ hd2 hd1]
  simp only [Function.comp, hTi]
  ring

/-- The common limit of the two integrals. -/
theorem lim_int {a b : ℕ → ℂ → ℂ} {A B : ℂ → ℂ} {z : ℕ → ℂ} {Z : ℂ} {s : ℝ} (h1 : 1 < s) (h2 : s < q)
    (ha : ∀ k, DifferentiableOn ℂ (a k) (Ann 1 q)) (hb : ∀ k, DifferentiableOn ℂ (b k) (Ann 1 q))
    (haR : ∀ k, ∀ ζ ∈ Ann 1 q, ‖a k ζ‖ ≤ R) (hbR : ∀ k, ∀ ζ ∈ Ann 1 q, ‖b k ζ‖ ≤ R)
    (hz : ∀ k, R + 1 ≤ ‖z k‖) (hA : TendstoLocallyUniformlyOn a A atTop (Ann 1 q))
    (hB : ∀ ζ ∈ Ann 1 q, Tendsto (fun k => b k ζ) atTop (𝓝 (B ζ))) (hZ : Tendsto z atTop (𝓝 Z)) :
    Tendsto (fun k => ∮ ζ in C(0, s), (b k ζ - a k ζ) / (a k ζ - z k) * deriv (a k) ζ) atTop
      (𝓝 (∮ ζ in C(0, s), (B ζ - A ζ) / (A ζ - Z) * deriv A ζ)) := by
  have hU := isOpen_ann 1 q
  have hsA := sphere_sub_ann h1 h2
  obtain ⟨M, hM⟩ := lim_deriv_bound (R := R) h1 h2
  have hlow : ∀ k, ∀ ζ ∈ Ann 1 q, 1 ≤ ‖a k ζ - z k‖ := fun k ζ hζ => by
    have h3 := norm_sub_norm_le (z k) (a k ζ)
    rw [norm_sub_rev] at h3
    linarith [hz k, haR k ζ hζ]
  have hne : ∀ k, ∀ ζ ∈ Ann 1 q, a k ζ - z k ≠ 0 := fun k ζ hζ h0 => by
    have := hlow k ζ hζ
    rw [h0, norm_zero] at this
    linarith
  have hd := hA.deriv (Eventually.of_forall ha) hU
  refine lim_circle (C := 2 * R * M) (by linarith) (Eventually.of_forall fun k => ?_)
    (Eventually.of_forall fun k ζ hζ => ?_) fun ζ hζ => ?_
  · exact ((((hb k).continuousOn.sub (ha k).continuousOn).div
      ((ha k).continuousOn.sub continuousOn_const) (hne k)).mul
        ((ha k).deriv hU).continuousOn).mono hsA
  · have hm := hsA hζ
    have h3 : ‖b k ζ - a k ζ‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith [haR k ζ hm, hbR k ζ hm])
    rw [norm_mul, norm_div]
    refine mul_le_mul ?_ (hM _ (ha k) (haR k) ζ hζ) (norm_nonneg _) ((norm_nonneg _).trans h3)
    exact (div_le_self (norm_nonneg _) (hlow k ζ hm)).trans h3
  · have hm := hsA hζ
    have hAt := hA.tendsto_at hm
    have h4 : A ζ - Z ≠ 0 := fun h0 => by
      have := ge_of_tendsto (hAt.sub hZ).norm (Eventually.of_forall fun k => hlow k ζ hm)
      rw [h0, norm_zero] at this
      linarith
    exact (((hB ζ hm).sub hAt).div (hAt.sub hZ) h4).mul (hd.tendsto_at hm)

/-- **The maps after `u k` and `u k + 1` steps have the same limit.** -/
theorem lim_step (hs : Setup K q R ψ c r h) (hdec : Decay n R h) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) {l : Fin n} (hl : ∀ k, sg n (u k) = l) {F : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn (fun k => it h (u k)) F atTop (dom (K 0))) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      TendstoLocallyUniformlyOn (fun k => it h (u (v k) + 1)) F atTop (dom (K 0)) := by
  have hDo := lim_dom_open (hs.cfg 0)
  have hR1 := hs.one_le
  obtain ⟨v₁, B, hv₁, hBd, hB⟩ := lim_normal hs fun k => u k + 1
  obtain ⟨v₂, A, hv₂, hAd, hA⟩ := lim_normal hs fun k => u (v₁ k) + n
  set v : ℕ → ℕ := fun k => v₁ (v₂ k)
  have hv : StrictMono v := hv₁.comp hv₂
  have huv : Tendsto (fun k => u (v k)) atTop atTop := hu.comp hv.tendsto_atTop
  have hF' : TendstoLocallyUniformlyOn (fun k => it h (u (v k))) F atTop (dom (K 0)) :=
    lim_sub hF hv.tendsto_atTop
  have hB' : TendstoLocallyUniformlyOn (fun k => it h (u (v k) + 1)) B atTop (dom (K 0)) :=
    lim_sub hB hv₂.tendsto_atTop
  have hFd : DifferentiableOn ℂ F (dom (K 0)) :=
    hF.differentiableOn (Eventually.of_forall fun k => lim_it_diff hs _) hDo
  have hpre := (hs.cfg 0).dom.isPreconnected
  obtain ⟨p, hp⟩ : ∃ p : ℂ, 2 * R + 1 < ‖p‖ :=
    ⟨((2 * R + 2 : ℝ) : ℂ), by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith⟩
  have hpD : p ∈ dom (K 0) := lim_far hs (by linarith)
  have hnear : ∀ᶠ x in 𝓝 p, 2 * R + 1 < ‖x‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hp
  -- by `Decay`, `A = F`
  have hAF : EqOn A F (dom (K 0)) := by
    refine lim_ident hDo hpre hAd hFd hpD ?_
    filter_upwards [hnear] with x hx
    have hxD : x ∈ dom (K 0) := lim_far hs (by linarith)
    have h1 := (hA.tendsto_at hxD).sub (hF'.tendsto_at hxD)
    have h2 : Tendsto (fun k => it h (u (v k) + n) x - it h (u (v k)) x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
      intro e he
      obtain ⟨N, hN⟩ := hdec (e / 2) (half_pos he)
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (huv.eventually_ge_atTop N)
      refine ⟨k₀, fun k hk => ?_⟩
      rw [dist_zero_right, norm_norm]
      exact (hN _ (hk₀ k hk) x hx.le).trans_lt (half_lt_self he)
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  have hA' : TendstoLocallyUniformlyOn (fun k => it h (u (v k) + n)) F atTop (dom (K 0)) :=
    hA.congr_right hAF
  refine ⟨v, hv, hB'.congr_right (lim_ident hDo hpre hBd hFd hpD ?_)⟩
  filter_upwards [hnear] with x hx
  have hxD : x ∈ dom (K 0) := lim_far hs (by linarith)
  obtain ⟨s, h1, h2⟩ := exists_between (hs.rings 0).one_lt
  have hma := lim_ring_sub hs l
  have hψc := (lim_ring_diff hs l).continuousOn
  have hd : ∀ i, DifferentiableOn ℂ (fun ζ => it h i (ψ l ζ)) (Ann 1 q) := fun i =>
    (lim_it_diff hs i).comp (lim_ring_diff hs l) hma
  have hbd : ∀ i, ∀ ζ ∈ Ann 1 q, ‖it h i (ψ l ζ)‖ ≤ R := fun i ζ hζ => (lim_ring_bd hs i l hζ).le
  have hBt : ∀ ζ ∈ Ann 1 q, Tendsto (fun k => it h (u (v k) + 1) (ψ l ζ)) atTop (𝓝 (B (ψ l ζ))) :=
    fun ζ hζ => hB'.tendsto_at (hma hζ)
  have hz : ∀ k, R + 1 ≤ ‖it h (u (v k)) x‖ := fun k => lim_out hs _ hx.le
  have hzt := hF'.tendsto_at hxD
  have l1 := lim_int (B := fun ζ => B (ψ l ζ)) (A := fun ζ => F (ψ l ζ)) h1 h2 (fun k => hd (u (v k)))
    (fun k => hd (u (v k) + 1)) (fun k => hbd _) (fun k => hbd _) hz (hF'.comp (ψ l) hma hψc) hBt hzt
  have l2 := lim_int (B := fun ζ => B (ψ l ζ)) (A := fun ζ => F (ψ l ζ)) h1 h2
    (fun k => hd (u (v k) + n)) (fun k => hd (u (v k) + 1)) (fun k => hbd _) (fun k => hbd _) hz
    (hA'.comp (ψ l) hma hψc) hBt hzt
  have e1 : ∀ k, _ = _ := fun k => lim_intA hs (u (v k)) hx.le h1 h2
  have e2 : ∀ k, _ = _ := fun k => lim_intB hs (u (v k)) (hz k) h1 h2
  simp only [hl] at e1 e2
  simp only [e1] at l1
  simp only [e2] at l2
  have h3 := tendsto_nhds_unique l1
    ((((hB'.tendsto_at hxD).sub hzt).const_mul (2 * π * I)).neg)
  have h4 := tendsto_nhds_unique l2 tendsto_const_nhds
  rw [h3] at h4
  have h5 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  exact sub_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 h4)).resolve_left h5)

/-- **One subsequence for a whole cycle**, with the same limit. -/
theorem lim_all (hs : Setup K q R ψ c r h) (hdec : Decay n R h) : ∃ (u : ℕ → ℕ) (F : ℂ → ℂ),
    Tendsto u atTop atTop ∧ (∀ k, n ∣ u k) ∧ DifferentiableOn ℂ F (dom (K 0)) ∧
      (∀ x ∈ dom (K 0), ‖F x - x‖ ≤ R) ∧
      ∀ l ≤ n, TendstoLocallyUniformlyOn (fun k => it h (u k + l)) F atTop (dom (K 0)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨v, F, hv, hFd, hF⟩ := lim_normal hs fun k => n * k
  have key : ∀ L ≤ n, ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ (∀ k, n ∣ u k) ∧
      ∀ l ≤ L, TendstoLocallyUniformlyOn (fun k => it h (u k + l)) F atTop (dom (K 0)) := by
    intro L
    induction L with
    | zero =>
      refine fun _ => ⟨fun k => n * v k, ?_, fun k => dvd_mul_right _ _, fun l hl => ?_⟩
      · exact tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ hn) hv.tendsto_atTop
      · rw [Nat.le_zero.1 hl]; exact hF
    | succ L ih =>
      intro hL
      obtain ⟨u, hu, hud, hul⟩ := ih (by omega)
      have hsg : ∀ k, sg n (u k + L) = Fin.ofNat n L := by
        intro k
        obtain ⟨m, hm⟩ := hud k
        ext
        simp [sg, Fin.ofNat, hm]
      obtain ⟨w, hw, hwF⟩ := lim_step hs hdec (tendsto_atTop_mono (fun k => Nat.le_add_right _ L) hu) hsg (hul L le_rfl)
      refine ⟨fun k => u (w k), hu.comp hw.tendsto_atTop, fun k => hud _, fun l hl => ?_⟩
      rcases Nat.lt_or_ge l (L + 1) with h1 | h1
      · exact lim_sub (hul l (by omega)) hw.tendsto_atTop
      · rw [le_antisymm hl h1]; exact hwF
  obtain ⟨u, hu, hud, hul⟩ := key n le_rfl
  exact ⟨u, F, hu, hud, hFd, fun x hx => lim_bd hs hF hx, hul⟩

end IGBlueprint.Lib.N30_1FinKoebe
