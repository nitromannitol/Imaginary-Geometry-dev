import IGBlueprint.Lib.N30_1FinKoebeLimitStep

/-!
# The limit discs of the Koebe iteration

`LimData`: a subsequence along which the maps after `u k + l` steps, `l ≤ n`, have one limit `F` and
the centres and radii of the discs made in one cycle converge to `C j`, `ρ j`. The limit `F` is
univalent and omits the limit discs (`LimData.omit`), these are disjoint (`LimData.disj`, by winding
numbers), and after a full cycle all holes are close to them (`LimData.near`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

variable {n : ℕ} [NeZero n] {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ} {c : ℕ → ℂ}
  {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}

/-- The data of the limit. -/
structure LimData (K : ℕ → Fin n → Set ℂ) (R : ℝ) (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ)
    (u : ℕ → ℕ) (F : ℂ → ℂ) (C : Fin n → ℂ) (ρ : Fin n → ℝ) : Prop where
  dvd : ∀ k, n ∣ u k
  diff : DifferentiableOn ℂ F (dom (K 0))
  bd : ∀ x ∈ dom (K 0), ‖F x - x‖ ≤ R
  conv : ∀ l ≤ n, TendstoLocallyUniformlyOn (fun k => it h (u k + l)) F atTop (dom (K 0))
  cen : ∀ j : Fin n, Tendsto (fun k => c (u k + j)) atTop (𝓝 (C j))
  rad : ∀ j : Fin n, Tendsto (fun k => r (u k + j)) atTop (𝓝 (ρ j))

theorem lim_disc_bd (hs : Setup K q R ψ c r h) (i : ℕ) : ‖c i‖ ≤ R ∧ r i ∈ Icc 0 (2 * R) := by
  have h1 : closedBall (c i) (r i) ⊆ ball 0 R := by
    rw [← hs.hole i]
    exact subset_union_left.trans (hs.far (i + 1) (sg n i))
  have h2 := mem_ball_zero_iff.1 (h1 (mem_closedBall_self (hs.pos i).le))
  have h3 := mem_ball_zero_iff.1 (h1 (a := c i + r i) (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hs.pos i)]))
  refine ⟨h2.le, (hs.pos i).le, ?_⟩
  have h4 := norm_sub_le (c i + r i) (c i)
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs.pos i)] at h4
  linarith

/-- **The data exist.** -/
theorem lim_data (hs : Setup K q R ψ c r h) (hdec : Decay n R h) :
    ∃ u F C ρ, LimData K R c r h u F C ρ := by
  obtain ⟨u, F, -, hud, hFd, hFb, hF⟩ := lim_all hs hdec
  have hcpt : IsCompact (univ.pi fun _ : Fin n => closedBall (0 : ℂ) R ×ˢ Icc (0 : ℝ) (2 * R)) :=
    isCompact_univ_pi fun _ => (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨y, -, v, hv, hy⟩ := hcpt.tendsto_subseq
    (x := fun k (j : Fin n) => (c (u k + j), r (u k + j))) fun k j _ =>
      ⟨mem_closedBall_zero_iff.2 (lim_disc_bd hs _).1, (lim_disc_bd hs _).2⟩
  have hy' := fun j => tendsto_pi_nhds.1 hy j
  exact ⟨fun k => u (v k), F, fun j => (y j).1, fun j => (y j).2, fun k => hud _, hFd, hFb,
    fun l hl => lim_sub (hF l hl) hv.tendsto_atTop,
    fun j => (continuous_fst.tendsto _).comp (hy' j),
    fun j => (continuous_snd.tendsto _).comp (hy' j)⟩

variable {u : ℕ → ℕ} {F : ℂ → ℂ} {C : Fin n → ℂ} {ρ : Fin n → ℝ}

theorem LimData.sg_eq (hd : LimData K R c r h u F C ρ) (k : ℕ) (j : Fin n) :
    sg n (u k + j) = j := by
  obtain ⟨m, hm⟩ := hd.dvd k
  ext
  simp [sg, Fin.ofNat, hm, Nat.mod_eq_of_lt j.2]

/-- The hole `j` just after it was made round. -/
theorem LimData.hole (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) (k : ℕ) (j : Fin n) :
    K (u k + j + 1) j = closedBall (c (u k + j)) (r (u k + j)) := by
  have := hs.hole (u k + j)
  rwa [hd.sg_eq] at this

theorem LimData.rad_nonneg (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) (j : Fin n) :
    0 ≤ ρ j := ge_of_tendsto (hd.rad j) (Eventually.of_forall fun _ => (hs.pos _).le)

omit [NeZero n] in
theorem LimData.conv' (hd : LimData K R c r h u F C ρ) (j : Fin n) :
    TendstoLocallyUniformlyOn (fun k => it h (u k + j + 1)) F atTop (dom (K 0)) :=
  hd.conv (j + 1) j.2

/-- `F` is univalent. -/
theorem LimData.inj (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) :
    InjOn F (dom (K 0)) := by
  refine QuantumZipper.CA.hurwitz_injOn (lim_dom_open (hs.cfg 0)) (hs.cfg 0).dom.isPreconnected
    (fun k => lim_it_diff hs _) (fun k => (hs.tot _).inj) (hd.conv 0 (Nat.zero_le _)) ?_
  rintro ⟨a, ha⟩
  have hR := hs.one_le
  set x : ℂ := ((‖a‖ + R + 1 : ℝ) : ℂ) with hx
  have hxn : ‖x‖ = ‖a‖ + R + 1 := by
    rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hxD : x ∈ dom (K 0) := lim_far hs (by rw [hxn]; linarith [norm_nonneg a])
  have h1 := hd.bd x hxD
  rw [ha hxD, norm_sub_rev] at h1
  linarith [norm_sub_norm_le x a]

/-- A point of the limit disc is a limit of points of the discs. -/
theorem LimData.pt (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) {j : Fin n} {w : ℂ}
    (hw : w ∈ closedBall (C j) (ρ j)) :
    ∃ p : ℕ → ℂ, (∀ k, p k ∈ K (u k + j + 1) j) ∧ Tendsto p atTop (𝓝 w) := by
  have h0 := hd.rad_nonneg hs j
  rw [mem_closedBall, dist_eq_norm] at hw
  refine ⟨fun k => c (u k + j) + ((r (u k + j) / ρ j : ℝ) : ℂ) * (w - C j), fun k => ?_, ?_⟩
  · rw [hd.hole hs, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hs.pos _).le h0), div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ h0 (hs.pos _).le (mul_le_mul_of_nonneg_left hw (hs.pos _).le)
  · have h1 : Tendsto (fun k => ((r (u k + j) / ρ j : ℝ) : ℂ)) atTop (𝓝 ((ρ j / ρ j : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((hd.rad j).div_const _)
    have h2 := (hd.cen j).add (h1.mul_const (w - C j))
    have e : C j + ((ρ j / ρ j : ℝ) : ℂ) * (w - C j) = w := by
      rcases h0.eq_or_lt with h3 | h3
      · rw [← h3] at hw
        rw [sub_eq_zero.1 (norm_le_zero_iff.1 hw)]
        ring
      · rw [div_self h3.ne']
        push_cast
        ring
    rwa [e] at h2

/-- **`F` omits the limit discs.** -/
theorem LimData.omits (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) {x : ℂ}
    (hx : x ∈ dom (K 0)) (j : Fin n) : F x ∉ closedBall (C j) (ρ j) := by
  intro hw
  obtain ⟨p, hp, hpt⟩ := hd.pt hs hw
  have hDo := lim_dom_open (hs.cfg 0)
  have h1 : TendstoLocallyUniformlyOn (fun k z => it h (u k + j + 1) z - p k) (fun z => F z - F x)
      atTop (dom (K 0)) :=
    (hd.conv' j).sub (hpt.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
  have h2 := QuantumZipper.CA.hurwitz_eventually_exists_eq hDo
    (fun k => (lim_it_diff hs (u k + j + 1)).sub_const (p k)) h1 hx (sub_self _) (fun hc =>
      QuantumZipper.CA.not_eventually_eq_of_injOn hDo (hd.inj hs) hx
        (hc.mono fun z hz => sub_eq_zero.1 hz)) one_pos
  obtain ⟨k, z, hz, -, hzp⟩ := h2.exists
  have h3 := (hs.onto (u k + j + 1)).mapsTo hz
  rw [sub_eq_zero.1 hzp] at h3
  exact h3 (mem_iUnion.2 ⟨j, hp k⟩)

/-- Winding numbers pass to the limit. -/
theorem lim_wind {a : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {p : ℕ → ℂ} {w : ℂ} {s : ℝ} (h1 : 1 < s) (h2 : s < q)
    (ha : ∀ k, DifferentiableOn ℂ (a k) (Ann 1 q)) (haR : ∀ k, ∀ ζ ∈ Ann 1 q, ‖a k ζ‖ ≤ R)
    (hA : TendstoLocallyUniformlyOn a A atTop (Ann 1 q)) (hp : Tendsto p atTop (𝓝 w))
    (hw : w ∉ A '' sphere 0 s) :
    Tendsto (fun k => ∮ ζ in C(0, s), deriv (a k) ζ / (a k ζ - p k)) atTop
      (𝓝 (∮ ζ in C(0, s), deriv A ζ / (A ζ - w))) := by
  have hU := isOpen_ann 1 q
  have hsA := sphere_sub_ann h1 h2
  have hAd := hA.differentiableOn (Eventually.of_forall ha) hU
  have hcA : IsCompact (A '' sphere (0 : ℂ) s) :=
    (isCompact_sphere _ _).image_of_continuousOn (hAd.continuousOn.mono hsA)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hcA.isClosed.isOpen_compl w hw
  have hlA : ∀ ζ ∈ sphere (0 : ℂ) s, e ≤ ‖A ζ - w‖ := fun ζ hζ => by
    by_contra hc
    exact hball (by rw [mem_ball, dist_eq_norm]; exact not_le.1 hc) ⟨ζ, hζ, rfl⟩
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hA _ hsA (isCompact_sphere _ _)
  have hlow : ∀ᶠ k in atTop, ∀ ζ ∈ sphere (0 : ℂ) s, e / 3 ≤ ‖a k ζ - p k‖ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (e / 3) (by positivity),
      Metric.tendsto_nhds.1 hp (e / 3) (by positivity)] with k hk hk' ζ hζ
    have h3 := hk ζ hζ
    have h4 := hlA ζ hζ
    rw [dist_eq_norm] at h3 hk'
    have h5 : A ζ - w = (A ζ - a k ζ) + (a k ζ - p k) + (p k - w) := by ring
    have h6 := norm_add₃_le (a := A ζ - a k ζ) (b := a k ζ - p k) (c := p k - w)
    rw [← h5] at h6
    linarith
  obtain ⟨M, hM⟩ := lim_deriv_bound (R := R) h1 h2
  have hdv := hA.deriv (Eventually.of_forall ha) hU
  refine lim_circle (C := M / (e / 3)) (by linarith) ?_ ?_ fun ζ hζ => ?_
  · filter_upwards [hlow] with k hk
    refine (((ha k).deriv hU).continuousOn.mono hsA).div
      (((ha k).continuousOn.mono hsA).sub continuousOn_const) fun ζ hζ h0 => ?_
    have := hk ζ hζ
    rw [h0, norm_zero] at this
    linarith
  · filter_upwards [hlow] with k hk ζ hζ
    have h3 := hM _ (ha k) (haR k) ζ hζ
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans h3) h3 (by positivity) (hk ζ hζ)
  · refine (hdv.tendsto_at (hsA hζ)).div ((hA.tendsto_at (hsA hζ)).sub hp) fun h0 => ?_
    have := hlA ζ hζ
    rw [h0, norm_zero] at this
    linarith

/-- **The limit discs are disjoint**: the winding number of `F ∘ ψ l` is `1` on the disc `l` and `0`
on the others. -/
theorem LimData.disj (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) {l j : Fin n}
    (hlj : l ≠ j) : Disjoint (closedBall (C l) (ρ l)) (closedBall (C j) (ρ j)) := by
  rw [disjoint_left]
  intro w hwl hwj
  obtain ⟨s, h1, h2⟩ := exists_between (hs.rings 0).one_lt
  obtain ⟨p, hp, hpt⟩ := hd.pt hs hwl
  obtain ⟨p', hp', hpt'⟩ := hd.pt hs hwj
  have hma := lim_ring_sub hs l
  have hw : w ∉ (F ∘ ψ l) '' sphere 0 s := by
    rintro ⟨ζ, hζ, rfl⟩
    exact hd.omits hs (hma (sphere_sub_ann h1 h2 hζ)) l hwl
  have hψc := (lim_ring_diff hs l).continuousOn
  have hda : ∀ i, DifferentiableOn ℂ (it h i ∘ ψ l) (Ann 1 q) := fun i =>
    (lim_it_diff hs i).comp (lim_ring_diff hs l) hma
  have hbd : ∀ i, ∀ ζ ∈ Ann 1 q, ‖(it h i ∘ ψ l) ζ‖ ≤ R := fun i ζ hζ => (lim_ring_bd hs i l hζ).le
  have l1 := lim_wind h1 h2 (fun k => hda (u k + l + 1)) (fun k => hbd _)
    ((hd.conv' l).comp (ψ l) hma hψc) hpt hw
  have l2 := lim_wind h1 h2 (fun k => hda (u k + j + 1)) (fun k => hbd _)
    ((hd.conv' j).comp (ψ l) hma hψc) hpt' hw
  have hI := fun i => goalInner _ q _ (hs.rings i).one_lt ((hs.rings i).ring l) s h1 h2
  have e1 := fun k => (hI (u k + l + 1)).2.1 (p k) (hp k)
  have e2 := fun k => (hI (u k + j + 1)).2.2 (p' k) fun hc =>
    (hs.rings (u k + j + 1)).filled hlj (hc.imp id fun ⟨ζ, hζ, e⟩ =>
      ⟨ζ, ⟨hζ.1, hζ.2.trans_lt h2⟩, e⟩) (Or.inl (hp' k))
  simp only [e1] at l1
  simp only [e2] at l2
  have h3 := (tendsto_nhds_unique l1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique l2 tendsto_const_nhds)
  exact Complex.two_pi_I_ne_zero h3

/-- **After a full cycle all holes are close to the limit discs.** -/
theorem LimData.near (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) (j : Fin n) {e : ℝ}
    (he : 0 < e) : ∀ᶠ k in atTop, K (u k + n) j ⊆ closedBall (C j) (ρ j + e) := by
  obtain ⟨s, h1, h2⟩ := exists_between (hs.rings 0).one_lt
  have hsA := sphere_sub_ann h1 h2
  have hma := lim_ring_sub hs j
  have hcp : IsCompact (ψ j '' sphere (0 : ℂ) s) :=
    (isCompact_sphere _ _).image_of_continuousOn ((lim_ring_diff hs j).continuousOn.mono hsA)
  have hsub : ψ j '' sphere (0 : ℂ) s ⊆ dom (K 0) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hma (hsA hζ)
  have hDo := lim_dom_open (hs.cfg 0)
  have e4 : 0 < e / 4 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).1 (hd.conv n le_rfl) _ hsub hcp) _ e4,
    Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).1 (hd.conv' j) _ hsub hcp) _ e4,
    Metric.tendsto_nhds.1 (hd.cen j) _ e4, Metric.tendsto_nhds.1 (hd.rad j) _ e4] with k k1 k2 k3 k4
  have hj := j.2
  obtain ⟨T, hT, hTK, hTi⟩ := lim_trans hs (u k + j) (m := n - 1 - j) (by omega)
  have en : u k + j + 1 + (n - 1 - j) = u k + n := by omega
  rw [hd.sg_eq] at hT hTK
  rw [en] at hTK hTi
  have hmax := ((hs.rings (u k + j + 1)).ring j).max_le (C := e / 2) h1 h2
    (f := fun z => T z - z) (hT.sub differentiableOn_id) fun ζ hζ => by
      simp only [Function.comp, hTi]
      have h3 := k1 _ ⟨ζ, hζ, rfl⟩
      have h4 := k2 _ ⟨ζ, hζ, rfl⟩
      rw [← dist_eq_norm]
      have h5 := dist_triangle_left (it h (u k + n) (ψ j ζ)) (it h (u k + j + 1) (ψ j ζ)) (F (ψ j ζ))
      linarith
  rw [← hTK]
  rintro _ ⟨z, hz, rfl⟩
  have h3 := hmax z hz
  rw [hd.hole hs, mem_closedBall] at hz
  rw [Real.dist_eq] at k4
  rw [← dist_eq_norm] at h3
  rw [mem_closedBall]
  have h4 := dist_triangle4 (T z) z (c (u k + j)) (C j)
  linarith [(abs_lt.1 k4).2]

end IGBlueprint.Lib.N30_1FinKoebe
